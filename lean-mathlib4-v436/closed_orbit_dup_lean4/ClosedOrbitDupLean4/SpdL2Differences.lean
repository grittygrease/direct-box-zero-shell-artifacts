module
public import ClosedOrbitDupLean4.ModQShellInjection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

open scoped BigOperators Matrix
open Matrix Polynomial Complex

namespace ClosedOrbitDupLean4

/-! ## Part 1 — Real quadratic form on integer vectors and `2ℤ^s`-coset minima -/

/-- Real quadratic form `vᵀ Y v = ∑ᵢ ∑ⱼ (v i : ℝ) * Y i j * (v j : ℝ)` for an integer vector
`v : Fin s → ℤ`. -/
noncomputable def quadFormR {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℤ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, (v i : ℝ) * Y i j * (v j : ℝ)

lemma quadFormR_eq_qf {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℤ) :
    quadFormR Y v = qf Y (fun i => (v i : ℝ)) := by
  rw [qf_eq_sum]
  rfl

lemma quadFormR_zero {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) :
    quadFormR Y (0 : Fin s → ℤ) = 0 := by
  simp [quadFormR]

lemma quadFormR_neg {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℤ) :
    quadFormR Y (-v) = quadFormR Y v := by
  simp only [quadFormR, Pi.neg_apply, Int.cast_neg]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma quadFormR_nonneg {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (v : Fin s → ℤ) : 0 ≤ quadFormR Y v := by
  by_cases hv : v = 0
  · subst hv
    rw [quadFormR_zero]
  · rw [quadFormR_eq_qf]
    apply le_of_lt
    apply qf_pos hY
    intro h
    apply hv
    funext i
    have hi := congrFun h i
    have hi' : (v i : ℝ) = 0 := by simpa using hi
    exact_mod_cast hi'

lemma quadFormR_pos {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    {v : Fin s → ℤ} (hv : v ≠ 0) : 0 < quadFormR Y v := by
  rw [quadFormR_eq_qf]
  apply qf_pos hY
  intro h
  apply hv
  funext i
  have hi := congrFun h i
  have hi' : (v i : ℝ) = 0 := by simpa using hi
  exact_mod_cast hi'

/-- `v` minimizes the quadratic form in its `2ℤ^s`-coset `v + 2ℤ^s`. -/
noncomputable def IsCosetMin2 {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℤ) : Prop :=
  ∀ w : Fin s → ℤ, quadFormR Y v ≤ quadFormR Y (v + 2 • w)

lemma isCosetMin2_iff_isL2Min {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℤ) :
    IsCosetMin2 Y v ↔ IsL2Min Y v := by
  unfold IsCosetMin2 IsL2Min
  have harg : ∀ (w : Fin s → ℤ),
      (fun i => (((v + 2 • w) i : ℤ) : ℝ)) =
        fun i => ((v i + 2 * w i : ℤ) : ℝ) := by
    intro w
    funext i
    simp [Pi.add_apply]
  constructor
  · intro h w
    have h1 := h w
    rw [quadFormR_eq_qf, quadFormR_eq_qf, harg w] at h1
    exact h1
  · intro h w
    have h1 := h w
    rw [quadFormR_eq_qf, quadFormR_eq_qf, harg w]
    exact h1

lemma isCosetMin2_neg {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} {v : Fin s → ℤ}
    (h : IsCosetMin2 Y v) : IsCosetMin2 Y (-v) := by
  intro w
  have hkey := h (-w)
  have harg : (-v) + 2 • w = -(v + 2 • (-w)) := by
    funext i
    simp [Pi.add_apply, Pi.neg_apply]
    ring
  rw [harg, quadFormR_neg, quadFormR_neg]
  exact hkey

lemma isCosetMin2_zero_of_posDef {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) :
    IsCosetMin2 Y 0 := by
  intro w
  rw [quadFormR_zero]
  exact quadFormR_nonneg hY _

/-- In the zero `2ℤ^s`-coset (`v = 2 • w`), positive definiteness forces `v = 0`. -/
lemma eq_zero_of_isCosetMin2_of_two_dvd {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {v : Fin s → ℤ} (hmin : IsCosetMin2 Y v)
    (hdvd : ∀ i : Fin s, (2 : ℤ) ∣ v i) : v = 0 := by
  classical
  choose w hw using hdvd
  have hvw : v = 2 • w := by
    funext i
    simp [hw i]
  have hle0 : quadFormR Y v ≤ 0 := by
    have hkey := hmin (-w)
    have harg : v + 2 • (-w) = 0 := by
      rw [hvw]
      funext i
      simp [Pi.add_apply]
    rw [harg, quadFormR_zero] at hkey
    exact hkey
  have hnonneg := quadFormR_nonneg hY v
  have hq0 : quadFormR Y v = 0 := le_antisymm hle0 hnonneg
  by_contra hvne
  have hpos := quadFormR_pos hY hvne
  linarith

/-- Any sublevel set `{v : Fin s → ℤ | quadFormR Y v ≤ B}` of a positive definite real
quadratic form is finite. -/
lemma finite_quadFormR_le {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (hY : Y.PosDef) (B : ℝ) :
    Set.Finite {v : Fin s → ℤ | quadFormR Y v ≤ B} := by
  classical
  by_cases hB : B < 0
  · refine Set.Finite.subset (Set.finite_empty) ?_
    intro v hv
    have h0 := quadFormR_nonneg hY v
    have : quadFormR Y v ≤ B := hv
    linarith
  push Not at hB
  let yR : (Fin s → ℤ) → (Fin s → ℝ) := fun v i => (v i : ℝ)
  have hcs : ∀ (v : Fin s → ℤ) (i : Fin s),
      ((Y *ᵥ yR v) i) ^ 2 ≤ Y i i * quadFormR Y v := by
    intro v i
    let x : Fin s → ℝ := Pi.single i (1 : ℝ)
    have hcs0 := hY.star_dotProduct_mulVec_mul_le x (yR v)
    have hx_left : x ⬝ᵥ (Y *ᵥ yR v) = (Y *ᵥ yR v) i := by
      simp [x, dotProduct, Pi.single_apply]
    have hx_right : x ⬝ᵥ (Y *ᵥ x) = Y i i := by
      simp [x, dotProduct, mulVec, Pi.single_apply]
    have hqfv : yR v ⬝ᵥ (Y *ᵥ yR v) = quadFormR Y v := by
      rw [quadFormR_eq_qf, qf]
    have hcs1 : ((Y *ᵥ yR v) i) * ((Y *ᵥ yR v) i) ≤
        (x ⬝ᵥ (Y *ᵥ x)) * (yR v ⬝ᵥ (Y *ᵥ yR v)) := by
      simpa [star_trivial, hx_left] using hcs0
    rw [hx_right, hqfv] at hcs1
    simpa [sq] using hcs1
  have hdet : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
  let M : Matrix (Fin s) (Fin s) ℝ := Y⁻¹
  have hMY : M * Y = 1 := by
    simpa [M] using Matrix.nonsing_inv_mul Y hdet
  have hC_bound : ∀ (v : Fin s → ℤ), quadFormR Y v ≤ B →
      ∀ i : Fin s, |(Y *ᵥ yR v) i| ≤ Real.sqrt (Y i i * B) := by
    intro v hv i
    have hsq : ((Y *ᵥ yR v) i) ^ 2 ≤ (Real.sqrt (Y i i * B)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hY.diag_pos.le hB)]
      exact le_trans (hcs v i) (mul_le_mul_of_nonneg_left hv hY.diag_pos.le)
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.sqrt_nonneg _)] at this
    exact this
  let C : Fin s → ℝ := fun j =>
    ∑ i : Fin s, |M j i| * Real.sqrt (Y i i * B)
  have hC_nonneg : ∀ j, 0 ≤ C j := fun j =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ j : Fin s, C j)
  have hK_gt : ∀ j : Fin s, C j < (K : ℝ) := by
    intro j
    have hle : C j ≤ ∑ j' : Fin s, C j' :=
      Finset.single_le_sum (fun j' _ => hC_nonneg j') (Finset.mem_univ j)
    linarith
  let box : Finset (Fin s → ℤ) :=
    Fintype.piFinset (fun _ : Fin s => Finset.Icc (-(K : ℤ)) (K : ℤ))
  have hsub : {v : Fin s → ℤ | quadFormR Y v ≤ B} ⊆ (box : Set (Fin s → ℤ)) := by
    intro v hv
    have hrecon : yR v = M *ᵥ (Y *ᵥ yR v) := by
      calc yR v = (1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ yR v := by simp
        _ = (M * Y) *ᵥ yR v := by rw [hMY]
        _ = M *ᵥ (Y *ᵥ yR v) := by rw [Matrix.mulVec_mulVec]
    have hcoord : ∀ j : Fin s, |v j| < (K : ℤ) := by
      intro j
      have hval : (v j : ℝ) = (M *ᵥ (Y *ᵥ yR v)) j := by
        rw [← hrecon]
      have h1 : |(v j : ℝ)| ≤ C j := by
        rw [hval, Matrix.mulVec, dotProduct]
        calc |∑ i : Fin s, M j i * (Y *ᵥ yR v) i|
            ≤ ∑ i : Fin s, |M j i * (Y *ᵥ yR v) i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin s, |M j i| * Real.sqrt (Y i i * B) := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hC_bound v hv i) (abs_nonneg _)
      have h2 : |(v j : ℝ)| < (K : ℝ) := lt_of_le_of_lt h1 (hK_gt j)
      have h3 : ((|v j| : ℤ) : ℝ) < (K : ℝ) := by
        simpa [Int.cast_abs] using h2
      have h4 : |v j| < (K : ℤ) := by exact_mod_cast h3
      exact h4
    change v ∈ box
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have := abs_lt.mp (hcoord j)
    omega
  exact (Finset.finite_toSet box).subset hsub

/-- Finiteness of the set of nonzero `2ℤ^s`-coset minima of a positive definite form. -/
lemma l2MinNonzero_finite {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) :
    Set.Finite {v : Fin s → ℤ | v ≠ 0 ∧ IsCosetMin2 Y v} := by
  classical
  let box01 : Finset (Fin s → ℤ) :=
    Fintype.piFinset (fun _ : Fin s => ({0, 1} : Finset ℤ))
  let B : ℝ := ∑ r ∈ box01, quadFormR Y r
  have hB : ∀ r ∈ box01, quadFormR Y r ≤ B := fun r hr =>
    Finset.single_le_sum (fun x _ => quadFormR_nonneg hY x) hr
  have hsub : {v : Fin s → ℤ | v ≠ 0 ∧ IsCosetMin2 Y v} ⊆
      {v : Fin s → ℤ | quadFormR Y v ≤ B} := by
    intro v hv
    rcases hv with ⟨_, hmin⟩
    let r : Fin s → ℤ := fun i => v i % 2
    let w : Fin s → ℤ := fun i => -(v i / 2)
    have hvw : v + 2 • w = r := by
      funext i
      have hsimp : (v + 2 • w) i = v i + 2 * (-(v i / 2)) := by simp [w]
      rw [hsimp]
      change v i + 2 * (-(v i / 2)) = v i % 2
      have hmod := Int.mul_ediv_add_emod (v i) 2
      omega
    have hr_mem : r ∈ box01 := by
      rw [Fintype.mem_piFinset]
      intro i
      rcases Int.emod_two_eq_zero_or_one (v i) with h | h
      · simp [r, h]
      · simp [r, h]
    have hle : quadFormR Y v ≤ quadFormR Y r := by
      have hkey := hmin w
      rwa [hvw] at hkey
    exact le_trans hle (hB r hr_mem)
  exact (finite_quadFormR_le Y hY B).subset hsub

/-- Finite set of minimal nonzero `2ℤ^s`-coset vectors of `Y` (empty if `Y` is not
positive definite). -/
noncomputable def L2MinNonzero {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) : Finset (Fin s → ℤ) := by
  classical
  exact if hY : Y.PosDef then (l2MinNonzero_finite hY).toFinset else ∅

lemma mem_L2MinNonzero {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    {v : Fin s → ℤ} :
    v ∈ L2MinNonzero Y ↔ v ≠ 0 ∧ IsCosetMin2 Y v := by
  classical
  rw [L2MinNonzero]
  simp only [dite_eq_left hY]
  rw [Set.Finite.mem_toFinset]
  rfl

/-- The signed `L2` difference set (all nonzero `2ℤ^s`-coset minima). -/
noncomputable def D_L2_signed {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) : Finset (Fin s → ℤ) :=
  L2MinNonzero Y

/-- Lexicographic positivity: the first nonzero coordinate is positive. -/
def lexPos {s : ℕ} (v : Fin s → ℤ) : Prop :=
  ∃ i : Fin s, (∀ j : Fin s, j < i → v j = 0) ∧ 0 < v i

instance lexPosDecidablePred {s : ℕ} : DecidablePred (@lexPos s) := by
  intro v
  unfold lexPos
  infer_instance

/-- Antipodal-pair difference set: canonical representative (`lexPos`) of each `±` pair
of nonzero `2ℤ^s`-coset minima. -/
noncomputable def D_L2_pairs {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) : Finset (Fin s → ℤ) := by
  classical
  exact (D_L2_signed Y).filter (fun v => lexPos v)

lemma lexPos_neg_iff {s : ℕ} {v : Fin s → ℤ} (hv : v ≠ 0) :
    lexPos (-v) ↔ ¬ lexPos v := by
  constructor
  · intro hneg hpos
    rcases hneg with ⟨i, hi0, hipos⟩
    rcases hpos with ⟨j, hj0, hjpos⟩
    rcases lt_trichotomy i j with hij | heq | hji
    · have hvi : v i = 0 := hj0 i hij
      have hzero : (-v) i = 0 := by simp [hvi]
      rw [hzero] at hipos
      exact lt_irrefl _ hipos
    · subst heq
      simp only [Pi.neg_apply] at hipos
      omega
    · have hnvj : (-v) j = 0 := hi0 j hji
      have hvj : v j = 0 := by simpa using hnvj
      rw [hvj] at hjpos
      exact lt_irrefl _ hjpos
  · intro hnotpos
    classical
    let T : Finset (Fin s) := Finset.univ.filter (fun i => v i ≠ 0)
    have hTne : T.Nonempty := by
      by_contra hT
      apply hv
      funext i
      have hvi : v i = 0 := by
        by_contra hi
        exact hT ⟨i, by simp [T, hi]⟩
      simpa using hvi
    let i : Fin s := T.min' hTne
    have hiT : v i ≠ 0 := by
      have := Finset.min'_mem T hTne
      simpa [T] using this
    have hbefore : ∀ j : Fin s, j < i → v j = 0 := by
      intro j hj
      by_contra hne
      have hmem : j ∈ T := by simp [T, hne]
      have hle : i ≤ j := Finset.min'_le T j hmem
      omega
    have hneg : v i < 0 := by
      rcases lt_or_gt_of_ne hiT with hlt | hgt
      · exact hlt
      · exfalso
        apply hnotpos
        exact ⟨i, hbefore, hgt⟩
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      simp [hbefore j hj]
    · simp [hneg]

lemma card_filter_lexPos_of_neg_closed {s : ℕ} (S : Finset (Fin s → ℤ))
    (hne : ∀ v ∈ S, v ≠ 0) (hneg : ∀ v ∈ S, -v ∈ S) :
    2 * (S.filter lexPos).card = S.card := by
  classical
  let A : Finset (Fin s → ℤ) := S.filter lexPos
  let B : Finset (Fin s → ℤ) := S.filter (fun v => ¬ lexPos v)
  have hsplit : A.card + B.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := lexPos)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun v _ => -v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hneg v hv.1, ?_⟩
      have hiff := lexPos_neg_iff (hne v hv.1)
      intro h
      exact (hiff.mp h) hv.2
    · intro v₁ _ v₂ _ h
      exact neg_inj.mp h
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hwne : w ≠ 0 := hne w hw.1
      refine ⟨-w, ?_, neg_neg w⟩
      rw [Finset.mem_filter]
      refine ⟨hneg w hw.1, ?_⟩
      exact (lexPos_neg_iff hwne).mpr hw.2
  change 2 * A.card = S.card
  omega

theorem card_L2MinNonzero_eq_two_mul_pairs {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) :
    2 * (D_L2_pairs Y).card = (L2MinNonzero Y).card := by
  classical
  by_cases hY : Y.PosDef
  · have hne : ∀ v ∈ L2MinNonzero Y, v ≠ 0 := by
      intro v hv
      exact ((mem_L2MinNonzero hY).mp hv).1
    have hneg : ∀ v ∈ L2MinNonzero Y, -v ∈ L2MinNonzero Y := by
      intro v hv
      rw [mem_L2MinNonzero hY] at hv ⊢
      exact ⟨neg_ne_zero.mpr hv.1, isCosetMin2_neg hv.2⟩
    have h := card_filter_lexPos_of_neg_closed (L2MinNonzero Y) hne hneg
    simpa [D_L2_pairs, D_L2_signed] using h
  · have hL : L2MinNonzero Y = ∅ := by
      rw [L2MinNonzero]
      simp [dite_eq_right hY]
    have hD : D_L2_pairs Y = ∅ := by
      simp [D_L2_pairs, D_L2_signed, hL]
    rw [hL, hD]
    simp

theorem card_D_L2_pairs_eq_signed_div_two {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) :
    (D_L2_pairs Y).card = (D_L2_signed Y).card / 2 := by
  have h : 2 * (D_L2_pairs Y).card = (D_L2_signed Y).card := by
    simpa [D_L2_signed] using card_L2MinNonzero_eq_two_mul_pairs Y
  rw [← h]
  exact (Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)).symm

/-! ## Part 2 — Tie-free `2ℤ^s`-coset minima -/

/-- Tie-freeness of `2ℤ^s`-coset minima: every nonzero `2ℤ^s`-coset has a unique minimal
`±`-pair. -/
noncomputable def IsTieFreeCosetMin2 {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ r : Fin s → ZMod 2, r ≠ 0 →
    ∃ v : Fin s → ℤ,
      (∀ i : Fin s, ((v i : ℤ) : ZMod 2) = r i) ∧
      IsCosetMin2 Y v ∧
      ∀ w : Fin s → ℤ,
        (∀ i : Fin s, ((w i : ℤ) : ZMod 2) = r i) →
        IsCosetMin2 Y w → w = v ∨ w = -v

lemma card_cosets_zmod2 (s : ℕ) :
    Fintype.card {r : Fin s → ZMod 2 // r ≠ 0} = 2 ^ s - 1 := by
  classical
  have htot : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by
    rw [Fintype.card_fun]
    simp [Fintype.card_fin, ZMod.card]
  have hcard_erase :
      ((Finset.univ : Finset (Fin s → ZMod 2)).erase 0).card = 2 ^ s - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htot]
  rw [← hcard_erase]
  rw [Fintype.card_subtype]
  congr 1
  ext r
  simp [Finset.mem_erase]

theorem card_L2MinNonzero_of_tieFree {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (hTie : IsTieFreeCosetMin2 Y) :
    (L2MinNonzero Y).card = 2 * (2 ^ s - 1) := by
  classical
  let C := {r : Fin s → ZMod 2 // r ≠ 0}
  let rep : C → (Fin s → ℤ) := fun c => Classical.choose (hTie c.1 c.2)
  have hrep_mod : ∀ c i, ((rep c i : ℤ) : ZMod 2) = c.1 i :=
    fun c => (Classical.choose_spec (hTie c.1 c.2)).1
  have hrep_min : ∀ c, IsCosetMin2 Y (rep c) :=
    fun c => (Classical.choose_spec (hTie c.1 c.2)).2.1
  have hrep_uniq : ∀ c w, (∀ i, ((w i : ℤ) : ZMod 2) = c.1 i) →
      IsCosetMin2 Y w → w = rep c ∨ w = -rep c :=
    fun c w hw hmin => (Classical.choose_spec (hTie c.1 c.2)).2.2 w hw hmin
  have hrep_ne : ∀ c, rep c ≠ 0 := by
    intro c h0
    apply c.2
    funext i
    have hi := hrep_mod c i
    rw [h0] at hi
    simpa using hi.symm
  let F : C × Bool → (Fin s → ℤ) := fun p => if p.2 then rep p.1 else -rep p.1
  have hF_mod : ∀ (c : C) (b : Bool) (i : Fin s),
      ((F (c, b) i : ℤ) : ZMod 2) = c.1 i := by
    intro c b i
    cases b
    · dsimp [F]
      have h2 : (-(c.1 i) : ZMod 2) = c.1 i := by
        have h2zero : (2 : ZMod 2) = 0 := by decide
        have : c.1 i + c.1 i = 0 := by
          have := congrArg (fun x : ZMod 2 => x * c.1 i) h2zero
          simpa [two_mul] using this
        exact neg_eq_iff_add_eq_zero.mpr this
      simp only [Int.cast_neg, hrep_mod c i]
      exact h2
    · dsimp [F]
      exact hrep_mod c i
  have hF_mem : ∀ p : C × Bool, F p ∈ L2MinNonzero Y := by
    intro p
    rcases p with ⟨c, b⟩
    cases b
    · dsimp [F]
      rw [mem_L2MinNonzero hY]
      exact ⟨fun h => hrep_ne c (neg_eq_zero.mp h), isCosetMin2_neg (hrep_min c)⟩
    · dsimp [F]
      rw [mem_L2MinNonzero hY]
      exact ⟨hrep_ne c, hrep_min c⟩
  have hF_inj : Function.Injective F := by
    intro p₁ p₂ hEq
    rcases p₁ with ⟨c₁, b₁⟩
    rcases p₂ with ⟨c₂, b₂⟩
    have hc : c₁ = c₂ := by
      apply Subtype.ext
      funext i
      rw [← hF_mod c₁ b₁ i, ← hF_mod c₂ b₂ i, congrFun hEq i]
    subst hc
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hval : rep c₁ = -rep c₁ := by
          simpa [F] using hEq.symm
        have hzero : rep c₁ = 0 := by
          funext i
          change rep c₁ i = 0
          have hi := congrFun hval i
          change rep c₁ i = -rep c₁ i at hi
          omega
        exact hrep_ne c₁ hzero
      · exfalso
        have hval : rep c₁ = -rep c₁ := by
          simpa [F] using hEq
        have hzero : rep c₁ = 0 := by
          funext i
          change rep c₁ i = 0
          have hi := congrFun hval i
          change rep c₁ i = -rep c₁ i at hi
          omega
        exact hrep_ne c₁ hzero
      · rfl
    subst hb
    rfl
  let T : Finset (Fin s → ℤ) := (Finset.univ : Finset (C × Bool)).image F
  have hT_eq : T = L2MinNonzero Y := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
      exact hF_mem p
    · intro hv
      rw [mem_L2MinNonzero hY] at hv
      rcases hv with ⟨hvne, hvmin⟩
      let r : Fin s → ZMod 2 := fun i => ((v i : ℤ) : ZMod 2)
      have hrne : r ≠ 0 := by
        intro h0
        have hdvd : ∀ i : Fin s, (2 : ℤ) ∣ v i := by
          intro i
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp (by
            simpa [r] using congrFun h0 i)
        exact hvne (eq_zero_of_isCosetMin2_of_two_dvd hY hvmin hdvd)
      let c : C := ⟨r, hrne⟩
      have hmod_v : ∀ i, ((v i : ℤ) : ZMod 2) = c.1 i := fun i => rfl
      rcases hrep_uniq c v hmod_v hvmin with hv_eq | hv_eqneg
      · refine Finset.mem_image.mpr ⟨(c, true), Finset.mem_univ _, ?_⟩
        simp [F, hv_eq]
      · refine Finset.mem_image.mpr ⟨(c, false), Finset.mem_univ _, ?_⟩
        simp [F, hv_eqneg]
  rw [← hT_eq, Finset.card_image_of_injective _ hF_inj]
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  have hcardC : Fintype.card C = 2 ^ s - 1 := by
    simp [C]
  rw [hcardC, mul_comm]

theorem card_D_L2_pairs_of_tieFree {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (hTie : IsTieFreeCosetMin2 Y) :
    (D_L2_pairs Y).card = 2 ^ s - 1 := by
  have h1 := card_L2MinNonzero_of_tieFree hY hTie
  have h2 := card_L2MinNonzero_eq_two_mul_pairs Y
  omega

/-- **Positive tie-free Bertrand bound:** for every `s` and every prime
`p ∈ (2 * 2^s, 4 * 2^s]`, a tie-free SPD form has both
`|D_L2_pairs Y| = 2^s - 1 < p` and `|L2MinNonzero Y| = 2 * (2^s - 1) < p`. -/
theorem tieFree_card_lt_bertrand_prime {s p : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (hTie : IsTieFreeCosetMin2 Y)
    (_hp : p.Prime) (hp_big : 2 * 2 ^ s < p) (_hp_le : p ≤ 4 * 2 ^ s) :
    (D_L2_pairs Y).card = 2 ^ s - 1 ∧ (D_L2_pairs Y).card < p ∧
    (L2MinNonzero Y).card = 2 * (2 ^ s - 1) ∧ (L2MinNonzero Y).card < p := by
  have h1 := card_L2MinNonzero_of_tieFree hY hTie
  have h2 := card_D_L2_pairs_of_tieFree hY hTie
  have hpow1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h3 : 2 ^ s - 1 < p := by omega
  have h4 : 2 * (2 ^ s - 1) < p := by omega
  exact ⟨h2, by rw [h2]; exact h3, h1, by rw [h1]; exact h4⟩

/-- Existence of a Bertrand prime `p ∈ (2 * 2^s, 4 * 2^s]` for every `s`, from
Mathlib's `Nat.exists_prime_lt_and_le_two_mul`. -/
theorem exists_bertrand_prime_interval (s : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 * 2 ^ s < p ∧ p ≤ 4 * 2 ^ s := by
  have h := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ s) (by positivity)
  rcases h with ⟨p, hp, hlt, hle⟩
  refine ⟨p, hp, hlt, ?_⟩
  calc p ≤ 2 * (2 * 2 ^ s) := hle
    _ = 4 * 2 ^ s := by ring

/-! ## Part 3 — Refutation for general SPD matrices allowing ties (`Y = 1`) -/

lemma one_posDef (s : ℕ) : (1 : Matrix (Fin s) (Fin s) ℝ).PosDef := Matrix.PosDef.one

/-- Integer cube shell `{-1, 0, 1}^s`. -/
def cubeShell3 (s : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ : Fin s => ({-1, 0, 1} : Finset ℤ))

/-- Binary parity shell `{0, -1}^s`. -/
def parityShell (s : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ : Fin s => ({0, -1} : Finset ℤ))

lemma mem_cubeShell3 {s : ℕ} {v : Fin s → ℤ} :
    v ∈ cubeShell3 s ↔ ∀ i : Fin s, v i = -1 ∨ v i = 0 ∨ v i = 1 := by
  simp [cubeShell3, Fintype.mem_piFinset]

lemma mem_parityShell {s : ℕ} {v : Fin s → ℤ} :
    v ∈ parityShell s ↔ ∀ i : Fin s, v i = 0 ∨ v i = -1 := by
  simp [parityShell, Fintype.mem_piFinset]

lemma card_cubeShell3 (s : ℕ) : (cubeShell3 s).card = 3 ^ s := by
  rw [cubeShell3, Fintype.card_piFinset]
  simp

lemma card_parityShell (s : ℕ) : (parityShell s).card = 2 ^ s := by
  rw [parityShell, Fintype.card_piFinset]
  simp

lemma int_mul_add_one_nonneg (b : ℤ) : 0 ≤ b * (b + 1) := by
  rcases le_or_gt 0 b with hb | hb
  · exact mul_nonneg hb (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma int_mul_sub_one_nonneg (b : ℤ) : 0 ≤ b * (b - 1) := by
  rcases le_or_gt b 0 with hb | hb
  · exact mul_nonneg_of_nonpos_of_nonpos hb (by omega)
  · exact mul_nonneg (by omega) (by omega)

lemma int_sq_le_add_two_mul_sq (a b : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1) :
    a ^ 2 ≤ (a + 2 * b) ^ 2 := by
  rcases ha with rfl | rfl | rfl
  · have h := int_mul_sub_one_nonneg b
    nlinarith
  · nlinarith [sq_nonneg b]
  · have h := int_mul_add_one_nonneg b
    nlinarith

lemma quadFormR_one {s : ℕ} (v : Fin s → ℤ) :
    quadFormR (1 : Matrix (Fin s) (Fin s) ℝ) v = ∑ i : Fin s, (v i : ℝ) ^ 2 := by
  rw [quadFormR_eq_qf]
  exact qf_one_eq_sum_sq (fun i => (v i : ℝ))

lemma isCosetMin2_one_of_mem_cubeShell3 {s : ℕ} {v : Fin s → ℤ}
    (hv : v ∈ cubeShell3 s) :
    IsCosetMin2 (1 : Matrix (Fin s) (Fin s) ℝ) v := by
  intro w
  rw [quadFormR_one, quadFormR_one]
  apply Finset.sum_le_sum
  intro i _
  have hvi : v i = -1 ∨ v i = 0 ∨ v i = 1 := (mem_cubeShell3.mp hv) i
  have hw : ((v + 2 • w) i : ℤ) = v i + 2 * w i := by
    simp [Pi.add_apply]
  have hInt : v i ^ 2 ≤ (v i + 2 * w i) ^ 2 := int_sq_le_add_two_mul_sq (v i) (w i) hvi
  have hR : ((v i : ℤ) : ℝ) ^ 2 ≤ ((v i + 2 * w i : ℤ) : ℝ) ^ 2 := by exact_mod_cast hInt
  simpa [hw] using hR

lemma mem_cubeShell3_of_mem_L2MinNonzero_one {s : ℕ} {v : Fin s → ℤ}
    (hv : v ∈ L2MinNonzero (1 : Matrix (Fin s) (Fin s) ℝ)) :
    v ∈ cubeShell3 s := by
  have hY : (1 : Matrix (Fin s) (Fin s) ℝ).PosDef := Matrix.PosDef.one
  rw [mem_L2MinNonzero hY] at hv
  rcases hv with ⟨_, hmin⟩
  rw [mem_cubeShell3]
  intro k
  let z : Fin s → ℤ := fun i => if i = k then -(v i / 2) else 0
  have hvz : (v + 2 • z) k = v k % 2 := by
    have hk : (v + 2 • z) k = v k + 2 * (-(v k / 2)) := by simp [z]
    rw [hk]
    have hmod := Int.mul_ediv_add_emod (v k) 2
    omega
  have hu_other : ∀ i : Fin s, i ≠ k → (v + 2 • z) i = v i := by
    intro i hik
    have hz : z i = 0 := by simp [z, hik]
    simp [hz]
  have hsum_split : ∀ x : Fin s → ℤ,
      quadFormR (1 : Matrix (Fin s) (Fin s) ℝ) x =
        (x k : ℝ) ^ 2 + ∑ i ∈ Finset.univ.erase k, (x i : ℝ) ^ 2 := by
    intro x
    rw [quadFormR_one]
    exact (Finset.add_sum_erase Finset.univ (fun i => (x i : ℝ) ^ 2)
      (Finset.mem_univ k)).symm
  have hle := hmin z
  rw [hsum_split v, hsum_split (v + 2 • z)] at hle
  have herase_eq : ∑ i ∈ Finset.univ.erase k, ((v + 2 • z) i : ℝ) ^ 2 =
      ∑ i ∈ Finset.univ.erase k, (v i : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [hu_other i hik]
  rw [herase_eq, hvz] at hle
  have hsq_le : (v k : ℝ) ^ 2 ≤ ((v k % 2 : ℤ) : ℝ) ^ 2 := by linarith
  have hInt : v k ^ 2 ≤ (v k % 2) ^ 2 := by exact_mod_cast hsq_le
  have hmod := Int.mul_ediv_add_emod (v k) 2
  rcases Int.emod_two_eq_zero_or_one (v k) with hr0 | hr1
  · rw [hr0] at hmod hInt
    have hsq0 : v k ^ 2 ≤ 0 := hInt
    have hv0 : v k = 0 := by nlinarith [sq_nonneg (v k)]
    exact Or.inr (Or.inl hv0)
  · rw [hr1] at hmod hInt
    have hsq1 : v k ^ 2 ≤ 1 := by simpa using hInt
    have hval : v k = 2 * (v k / 2) + 1 := by omega
    have hprod_le : 4 * ((v k / 2) * (v k / 2 + 1)) ≤ 0 := by
      have hsq' : (2 * (v k / 2) + 1) ^ 2 ≤ 1 := by rw [← hval]; exact hsq1
      have hdiff : (2 * (v k / 2) + 1) ^ 2 - 1 =
          4 * ((v k / 2) * (v k / 2 + 1)) := by ring
      linarith
    have hprod_nonneg : 0 ≤ (v k / 2) * (v k / 2 + 1) :=
      int_mul_add_one_nonneg (v k / 2)
    have hprod0 : (v k / 2) * (v k / 2 + 1) = 0 := by
      apply le_antisymm
      · nlinarith
      · exact hprod_nonneg
    rcases mul_eq_zero.mp hprod0 with hz | hm1
    · have hv1 : v k = 1 := by rw [hz] at hval; omega
      exact Or.inr (Or.inr hv1)
    · have hnegone : v k / 2 = -1 := by omega
      have hvm1 : v k = -1 := by rw [hnegone] at hval; omega
      exact Or.inl hvm1

theorem L2MinNonzero_one_eq_cubeShell3_erase {s : ℕ} :
    L2MinNonzero (1 : Matrix (Fin s) (Fin s) ℝ) = (cubeShell3 s).erase 0 := by
  have hY : (1 : Matrix (Fin s) (Fin s) ℝ).PosDef := Matrix.PosDef.one
  ext v
  constructor
  · intro hv
    have hv' := hv
    rw [mem_L2MinNonzero hY] at hv
    rw [Finset.mem_erase]
    exact ⟨hv.1, mem_cubeShell3_of_mem_L2MinNonzero_one hv'⟩
  · intro hv
    rw [Finset.mem_erase] at hv
    rw [mem_L2MinNonzero hY]
    exact ⟨hv.1, isCosetMin2_one_of_mem_cubeShell3 hv.2⟩

theorem card_L2MinNonzero_one (s : ℕ) :
    (L2MinNonzero (1 : Matrix (Fin s) (Fin s) ℝ)).card = 3 ^ s - 1 := by
  rw [L2MinNonzero_one_eq_cubeShell3_erase]
  have h0 : (0 : Fin s → ℤ) ∈ cubeShell3 s := by
    rw [mem_cubeShell3]
    intro i
    exact Or.inr (Or.inl rfl)
  rw [Finset.card_erase_of_mem h0, card_cubeShell3]

theorem card_D_L2_signed_one (s : ℕ) :
    (D_L2_signed (1 : Matrix (Fin s) (Fin s) ℝ)).card = 3 ^ s - 1 := by
  simpa [D_L2_signed] using card_L2MinNonzero_one s

/-- Differences of the binary parity shell `{0, -1}^s` fill the cube shell `{-1, 0, 1}^s`. -/
theorem parityDiff_eq_cubeShell3 (s : ℕ) :
    ((parityShell s ×ˢ parityShell s).image (fun p => p.1 - p.2)) = cubeShell3 s := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    rw [mem_cubeShell3]
    intro i
    have ha : a i = 0 ∨ a i = -1 := (mem_parityShell.mp hab.1) i
    have hb : b i = 0 ∨ b i = -1 := (mem_parityShell.mp hab.2) i
    rcases ha with ha0 | ham1
    · rcases hb with hb0 | hbm1
      · simp [ha0, hb0]
      · simp [ha0, hbm1]
    · rcases hb with hb0 | hbm1
      · simp [ham1, hb0]
      · simp [ham1, hbm1]
  · intro hv
    rw [mem_cubeShell3] at hv
    let a : Fin s → ℤ := fun i => if v i = 1 then 0 else if v i = 0 then 0 else -1
    let b : Fin s → ℤ := fun i => if v i = 1 then -1 else 0
    have ha_mem : a ∈ parityShell s := by
      rw [mem_parityShell]
      intro i
      rcases hv i with h | h | h <;> simp [a, h]
    have hb_mem : b ∈ parityShell s := by
      rw [mem_parityShell]
      intro i
      rcases hv i with h | h | h <;> simp [b, h]
    refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨ha_mem, hb_mem⟩
    · funext i
      rcases hv i with h | h | h <;> simp [a, b, h]

theorem card_parityDiff_erase_zero (s : ℕ) :
    ((((parityShell s ×ˢ parityShell s).image (fun p => p.1 - p.2))).erase 0).card
      = 3 ^ s - 1 := by
  rw [parityDiff_eq_cubeShell3]
  have h0 : (0 : Fin s → ℤ) ∈ cubeShell3 s := by
    rw [mem_cubeShell3]
    intro i
    exact Or.inr (Or.inl rfl)
  rw [Finset.card_erase_of_mem h0, card_cubeShell3]

theorem card_D_L2_pairs_one (s : ℕ) :
    (D_L2_pairs (1 : Matrix (Fin s) (Fin s) ℝ)).card = (3 ^ s - 1) / 2 := by
  have h2 := card_L2MinNonzero_eq_two_mul_pairs (1 : Matrix (Fin s) (Fin s) ℝ)
  have h1 := card_L2MinNonzero_one s
  have h3 : 2 * (D_L2_pairs (1 : Matrix (Fin s) (Fin s) ℝ)).card = 3 ^ s - 1 := by
    rw [h2, h1]
  rw [← h3]
  omega

lemma odd_three_pow (s : ℕ) : Odd (3 ^ s) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
      rw [pow_succ']
      exact Odd.mul (by norm_num : Odd 3) ih

theorem three_pow_gt_eight_two_pow {s : ℕ} (hs : 6 ≤ s) :
    8 * 2 ^ s + 1 < 3 ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h2 : 2 ^ (6 + (k + 1)) = 2 * 2 ^ (6 + k) := by
        rw [show 6 + (k + 1) = 6 + k + 1 by omega, pow_succ']
      have h3 : 3 ^ (6 + (k + 1)) = 3 * 3 ^ (6 + k) := by
        rw [show 6 + (k + 1) = 6 + k + 1 by omega, pow_succ']
      rw [h2, h3]
      have ih' : 8 * 2 ^ (6 + k) + 1 < 3 ^ (6 + k) := ih (by omega)
      have hpos : 0 < 2 ^ (6 + k) := pow_pos (by norm_num) _
      nlinarith [ih', hpos]

/-- **Refutation for `Y = I_s` (for `s ≥ 6` and any prime `p ≤ 4 * 2^s`):**
the antipodal-pair difference set has `(3^s - 1) / 2 > p` elements, so `|D_L2| < p` is FALSE. -/
theorem prime_lt_half_three_pow {s p : ℕ} (hs : 6 ≤ s) (_hp : p.Prime)
    (hp_le : p ≤ 4 * 2 ^ s) :
    p < (3 ^ s - 1) / 2 := by
  have hgt := three_pow_gt_eight_two_pow hs
  have h2p : 2 * p ≤ 8 * 2 ^ s := by omega
  have hlt : 2 * p < 3 ^ s - 1 := by omega
  rcases odd_three_pow s with ⟨k, hk⟩
  have hsub : 3 ^ s - 1 = 2 * k := by omega
  have hpk : p < k := by omega
  rw [hsub]
  have hdiv : (2 * k) / 2 = k := by omega
  rwa [hdiv]

theorem refute_card_lt_prime_I_six {s p : ℕ} (hs : 6 ≤ s) (hp : p.Prime)
    (hp_le : p ≤ 4 * 2 ^ s) :
    ¬ ((L2MinNonzero (1 : Matrix (Fin s) (Fin s) ℝ)).card < p) ∧
    ¬ ((D_L2_pairs (1 : Matrix (Fin s) (Fin s) ℝ)).card < p) := by
  have hlt := prime_lt_half_three_pow hs hp hp_le
  have h1 := card_L2MinNonzero_one s
  have h2 := card_D_L2_pairs_one s
  constructor
  · rw [h1]
    omega
  · rw [h2]
    omega

theorem bertrand_prime_37 :
    Nat.Prime 37 ∧ 2 * 2 ^ 4 < 37 ∧ 37 ≤ 4 * 2 ^ 4 ∧
      37 ≤ (3 ^ 4 - 1) / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem bertrand_prime_67 :
    Nat.Prime 67 ∧ 2 * 2 ^ 5 < 67 ∧ 67 ≤ 4 * 2 ^ 5 ∧
      67 ≤ (3 ^ 5 - 1) / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem refute_s4_p37 :
    Nat.Prime 37 ∧ 2 * 2 ^ 4 < 37 ∧ 37 ≤ 4 * 2 ^ 4 ∧
      ¬ ((D_L2_pairs (1 : Matrix (Fin 4) (Fin 4) ℝ)).card < 37) := by
  have h := bertrand_prime_37
  have hcard := card_D_L2_pairs_one 4
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [hcard]
  omega

theorem refute_s5_p67 :
    Nat.Prime 67 ∧ 2 * 2 ^ 5 < 67 ∧ 67 ≤ 4 * 2 ^ 5 ∧
      ¬ ((D_L2_pairs (1 : Matrix (Fin 5) (Fin 5) ℝ)).card < 67) := by
  have h := bertrand_prime_67
  have hcard := card_D_L2_pairs_one 5
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [hcard]
  omega

/-! ## Part 4 — Exact odd-character DFT framework

The following definitions and theorems `dftPhase`, `oddDft`, `oddDftRecon`, `signedPairCount`,
`odd_dft_inversion`, `odd_dft_exact_rounding`, and the mod-`q` reconstruction theorems are
ported verbatim (same names and conventions) from
`OddDftAndDelsarteLean4.OddCharDftRounding` in the companion project
`.private/lean/odd_dft_and_delsarte_lean4/`. -/

noncomputable section

/-! ### Part 1: Exact Odd-Character DFT Rounding over `(ZMod q)ˣ` -/

/-- Phase factor `exp(2π i k s / (2 m))` for the DFT of order `2 m = q - 1`. -/
def dftPhase (m : ℕ) (k s : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ) / (2 * (m : ℂ)))

/-- Odd-character DFT sum `S_k = ∑_{s=0}^{2m-1} N(g^s) exp(2π i k s / (2m))`. -/
def oddDft {q : ℕ} (m : ℕ) (g : (ZMod q)ˣ) (N : ZMod q → ℤ) (k : ℕ) : ℂ :=
  ∑ s : Fin (2 * m),
    (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) * dftPhase m (k : ℤ) (s : ℤ)

/-- Reconstructed signed pair count from odd-character DFT values `S̃ j` at `k = 2j + 1`. -/
def oddDftRecon (m : ℕ) (S : Fin m → ℂ) (t : Fin (2 * m)) : ℂ :=
  (1 / (m : ℂ)) * ∑ j : Fin m, dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) * S j

/-- Exact signed pair multiplicity `M_t = N(g^t) - N(-g^t)`. -/
def signedPairCount {q : ℕ} (g : (ZMod q)ˣ) (N : ZMod q → ℤ) (t : ℕ) : ℤ :=
  N ((g ^ t : (ZMod q)ˣ) : ZMod q) - N (-((g ^ t : (ZMod q)ˣ) : ZMod q))

lemma norm_dftPhase (m : ℕ) (k s : ℤ) : ‖dftPhase m k s‖ = 1 := by
  unfold dftPhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ) / (2 * (m : ℂ)) =
      ((2 * Real.pi * (k : ℝ) * (s : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma dftPhase_mul (m : ℕ) (k₁ s₁ k₂ s₂ : ℤ) :
    dftPhase m k₁ s₁ * dftPhase m k₂ s₂ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((k₁ * s₁ + k₂ * s₂ : ℤ) : ℂ) / (2 * (m : ℂ))) := by
  unfold dftPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma dftPhase_neg_conj (m : ℕ) (k s : ℤ) :
    starRingEnd ℂ (dftPhase m k s) = dftPhase m (-k) s := by
  unfold dftPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast, map_natCast]
  push_cast
  ring

lemma dftPhase_add_period {m : ℕ} (hm : 0 < m) (k s : ℤ) :
    dftPhase m (k + 2 * (m : ℤ)) s = dftPhase m k s := by
  unfold dftPhase
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2m : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hmC
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((k + 2 * (m : ℤ) : ℤ) : ℂ) * (s : ℂ) /
        (2 * (m : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ) / (2 * (m : ℂ)) +
        (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [h2m]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma dftPhase_sub_period {m : ℕ} (hm : 0 < m) (k s : ℤ) :
    dftPhase m (2 * (m : ℤ) - k) s = dftPhase m (-k) s := by
  have h := dftPhase_add_period hm (-k) s
  have hrew : -k + 2 * (m : ℤ) = 2 * (m : ℤ) - k := by ring
  rwa [hrew] at h

/-- Conjugate symmetry of exact odd-character DFT values:
`S_{q-1-k} = conj(S_k)` with `q - 1 = 2m` and `k = 2j + 1`. -/
theorem oddDft_conj_symm {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (N : ZMod q → ℤ)
    (j : Fin m) :
    oddDft m g N (2 * (m - 1 - (j : ℕ)) + 1) = starRingEnd ℂ (oddDft m g N (2 * (j : ℕ) + 1)) := by
  have hidx : ((2 * (m - 1 - (j : ℕ)) + 1 : ℕ) : ℤ) =
      2 * (m : ℤ) - ((2 * (j : ℕ) + 1 : ℕ) : ℤ) := by
    omega
  unfold oddDft
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [map_mul, map_intCast, dftPhase_neg_conj, hidx, dftPhase_sub_period hm]

/-- Odd-character orthogonality sum over `k = 2j + 1` for `j ∈ Fin m`. -/
lemma sum_odd_phase_eq {m : ℕ} (hm : 0 < m) (u t : Fin (2 * m)) :
    (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) ((u : ℤ) - (t : ℤ))) =
      if (u : ℕ) = (t : ℕ) then (m : ℂ)
      else if (u : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (u : ℕ) + m then -(m : ℂ)
      else 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2mC : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hmC
  let d : ℤ := (u : ℤ) - (t : ℤ)
  let base : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (2 * (m : ℂ)))
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (m : ℂ))
  have hterm : ∀ j : Fin m,
      dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d = base * ω ^ (j : ℕ) := by
    intro j
    unfold dftPhase
    dsimp [base, ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hmC, h2mC]
    ring
  have hsum_eq : (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d) =
      base * ∑ j ∈ Finset.range m, ω ^ j := by
    calc (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d)
        = ∑ j : Fin m, base * ω ^ (j : ℕ) := Finset.sum_congr rfl (fun j _ => hterm j)
      _ = base * ∑ j : Fin m, ω ^ (j : ℕ) := by rw [← Finset.mul_sum]
      _ = base * ∑ j ∈ Finset.range m, ω ^ j := by rw [Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d) = _
  rw [hsum_eq]
  have hω_pow : ω ^ m = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hexp : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (m : ℂ)) =
        (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hmC]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  by_cases h1 : (u : ℕ) = (t : ℕ)
  · simp only [h1, ↓reduceIte]
    have hd0 : d = 0 := by dsimp [d]; omega
    have hbase1 : base = 1 := by simp [base, hd0]
    have hω1 : ω = 1 := by simp [ω, hd0]
    simp [hbase1, hω1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (u : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (u : ℕ) + m
    · simp only [h2, ↓reduceIte]
      rcases h2 with hpos | hneg
      · have hd : d = (m : ℤ) := by dsimp [d]; omega
        have hω1 : ω = 1 := by
          dsimp [ω]
          rw [hd]
          have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) / (m : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I := by
            push_cast
            field_simp [hmC]
          rw [this, Complex.exp_two_pi_mul_I]
        have hbase_neg : base = -1 := by
          dsimp [base]
          rw [hd]
          have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) / (2 * (m : ℂ)) =
              (Real.pi : ℂ) * Complex.I := by
            push_cast
            field_simp [hmC, h2mC]
          rw [this, Complex.exp_pi_mul_I]
        simp [hbase_neg, hω1]
      · have hd : d = -(m : ℤ) := by dsimp [d]; omega
        have hω1 : ω = 1 := by
          dsimp [ω]
          rw [hd]
          push_cast
          have : 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) / (m : ℂ) =
              ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            field_simp [hmC]
            push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        have hbase_neg : base = -1 := by
          dsimp [base]
          rw [hd]
          push_cast
          have : 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) / (2 * (m : ℂ)) =
              -((Real.pi : ℂ) * Complex.I) := by
            field_simp [hmC, h2mC]
          rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        simp [hbase_neg, hω1]
    · simp only [h2, ↓reduceIte]
      have hω_ne : ω ≠ 1 := by
        intro hω1
        dsimp [ω] at hω1
        rw [Complex.exp_eq_one_iff] at hω1
        obtain ⟨n, hn⟩ := hω1
        have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hd_eq : (d : ℂ) / (m : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ hpiI
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (m : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (m : ℂ) := by ring
            _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
        have hd_mul : (d : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp hd_eq
        have hd_int : d = n * (m : ℤ) := by exact_mod_cast hd_mul
        have hu_lt : (u : ℕ) < 2 * m := u.isLt
        have ht_lt : (t : ℕ) < 2 * m := t.isLt
        have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by
          have : -(2 * (m : ℤ)) < n * (m : ℤ) ∧ n * (m : ℤ) < 2 * (m : ℤ) := by
            constructor <;> omega
          have h1' : -2 < n := by nlinarith
          have h2' : n < 2 := by nlinarith
          omega
        rcases hn_cases with rfl | rfl | rfl
        · exact h2 (Or.inr (by dsimp [d] at hd_int; omega))
        · exact h1 (by dsimp [d] at hd_int; omega)
        · exact h2 (Or.inl (by dsimp [d] at hd_int; omega))
      rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div, mul_zero]

/-- **Theorem 1 (Exact Odd-DFT Inversion Identity):**
For any odd `q = 2m + 1` (`m > 0`), any unit `g : (ZMod q)ˣ` with `g^m = -1`,
any integer weighting `N : ZMod q → ℤ`, and any `t : Fin (2m)`:
`(2 / (q - 1)) * ∑_{k odd} exp(-2π i k t / (q - 1)) S_k = N(g^t) - N(-g^t)`. -/
theorem odd_dft_inversion {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (hgm : g ^ m = -1)
    (N : ZMod q → ℤ) (t : Fin (2 * m)) :
    oddDftRecon m (fun j => oddDft m g N (2 * (j : ℕ) + 1)) t =
      (signedPairCount g N (t : ℕ) : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold oddDftRecon oddDft
  have hswap :
      (∑ j : Fin m, dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
          ∑ s : Fin (2 * m), (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
            dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ)) =
      ∑ s : Fin (2 * m), (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
          ∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) ((s : ℤ) - (t : ℤ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro s _
    refine Finset.sum_congr rfl ?_
    intro j _
    have hph : dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
        dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ) =
        dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) ((s : ℤ) - (t : ℤ)) := by
      rw [dftPhase_mul]
      unfold dftPhase
      congr 1
      push_cast
      ring
    calc dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
            ((N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
              dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ))
        = (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
            (dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
              dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ)) := by ring
      _ = _ := by rw [hph]
  rw [hswap]
  simp_rw [sum_odd_phase_eq hm]
  let tOpp : Fin (2 * m) :=
    if hlt : (t : ℕ) < m then ⟨(t : ℕ) + m, by omega⟩ else ⟨(t : ℕ) - m, by omega⟩
  have htOpp_ne : tOpp ≠ t := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [tOpp] at this
    split_ifs at this <;> simp at this <;> omega
  have hg2m : g ^ (2 * m) = 1 := by
    rw [show 2 * m = m + m by omega, pow_add, hgm]
    simp
  have hg_tOpp : g ^ (tOpp : ℕ) = -(g ^ (t : ℕ)) := by
    dsimp [tOpp]
    split_ifs with hlt
    · change g ^ ((t : ℕ) + m) = -(g ^ (t : ℕ))
      rw [pow_add, hgm, mul_neg, mul_one]
    · change g ^ ((t : ℕ) - m) = -(g ^ (t : ℕ))
      have ht_eq : (t : ℕ) = ((t : ℕ) - m) + m := by omega
      calc g ^ ((t : ℕ) - m) = -(-(g ^ ((t : ℕ) - m))) := by simp
        _ = -(g ^ ((t : ℕ) - m) * (-1)) := by rw [mul_neg, mul_one]
        _ = -(g ^ ((t : ℕ) - m) * g ^ m) := by rw [hgm]
        _ = -(g ^ (((t : ℕ) - m) + m)) := by rw [pow_add]
        _ = -(g ^ (t : ℕ)) := by rw [← ht_eq]
  have hcond : ∀ s : Fin (2 * m),
      ((s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m) ↔ s = tOpp := by
    intro s
    constructor
    · intro h
      apply Fin.ext
      dsimp [tOpp]
      have hs_lt : (s : ℕ) < 2 * m := s.isLt
      have ht_lt : (t : ℕ) < 2 * m := t.isLt
      split_ifs with hlt <;> simp <;> omega
    · intro hs
      subst hs
      dsimp [tOpp]
      split_ifs with hlt
      · simp
      · simp; omega
  have hsum_pair :
      (∑ s : Fin (2 * m),
          (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
            if (s : ℕ) = (t : ℕ) then (m : ℂ)
            else if (s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m then -(m : ℂ)
            else 0) =
        (m : ℂ) * (signedPairCount g N (t : ℕ) : ℂ) := by
    have hsubset :
        (∑ s : Fin (2 * m),
            (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
              if (s : ℕ) = (t : ℕ) then (m : ℂ)
              else if (s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m then -(m : ℂ)
              else 0) =
          ∑ s ∈ ({t, tOpp} : Finset (Fin (2 * m))),
            (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
              if (s : ℕ) = (t : ℕ) then (m : ℂ)
              else if (s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m then -(m : ℂ)
              else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro s _ hs
      have hne_t : (s : ℕ) ≠ (t : ℕ) := fun h =>
        hs (by simp [Fin.ext h])
      have hne_o : ¬ ((s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m) := fun h =>
        hs (by simp [(hcond s).mp h])
      simp [hne_t, hne_o]
    rw [hsubset, Finset.sum_pair htOpp_ne.symm]
    have h1 : (t : ℕ) = (t : ℕ) := rfl
    have h2 : (tOpp : ℕ) ≠ (t : ℕ) := fun h => htOpp_ne (Fin.ext h)
    have h3 : (tOpp : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (tOpp : ℕ) + m := (hcond tOpp).mpr rfl
    simp only [h2, h3, ↓reduceIte]
    have hval : ((g ^ (tOpp : ℕ) : (ZMod q)ˣ) : ZMod q) = -((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q) := by
      rw [hg_tOpp, Units.val_neg]
    rw [hval]
    unfold signedPairCount
    push_cast
    ring
  rw [hsum_pair]
  field_simp [hmC]

/-- **Theorem 2a (q-independent complex error bound):**
If `‖S̃ j - S j‖ ≤ ε` for all odd indices `j : Fin m`, then the reconstructed value
`M̃_t` satisfies `‖M̃_t - M_t‖ ≤ ε`, completely independent of `q` (even without conjugate symmetry). -/
theorem odd_dft_approx_norm_bound {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (hgm : g ^ m = -1)
    (N : ZMod q → ℤ) (S_tilde : Fin m → ℂ) {ε : ℝ}
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε)
    (t : Fin (2 * m)) :
    ‖oddDftRecon m S_tilde t - (signedPairCount g N (t : ℕ) : ℂ)‖ ≤ ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv := odd_dft_inversion hm g hgm N t
  rw [← hinv]
  unfold oddDftRecon
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hnorm_pref : ‖(1 : ℂ) / (m : ℂ)‖ = (m : ℝ)⁻¹ := by
    simp
  rw [hnorm_pref]
  have hsum_le :
      ‖∑ j : Fin m,
          (dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) * S_tilde j -
            dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
              oddDft m g N (2 * (j : ℕ) + 1))‖ ≤ (m : ℝ) * ε := by
    calc ‖∑ j : Fin m,
            (dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) * S_tilde j -
              dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
                oddDft m g N (2 * (j : ℕ) + 1))‖
        ≤ ∑ j : Fin m,
            ‖dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
              (S_tilde j - oddDft m g N (2 * (j : ℕ) + 1))‖ := by
          refine le_trans (norm_sum_le _ _) ?_
          refine Finset.sum_le_sum ?_
          intro j _
          rw [mul_sub]
      _ = ∑ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [norm_mul, norm_dftPhase, one_mul]
      _ ≤ ∑ _j : Fin m, ε := Finset.sum_le_sum (fun j _ => herr j)
      _ = (m : ℝ) * ε := by simp
  calc (m : ℝ)⁻¹ * _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
    _ = ε := by field_simp [hm_pos.ne']

/-- **Theorem 2b (Conjugate symmetry implies strictly real reconstruction):**
If `S̃(m - 1 - j) = conj(S̃(j))` (equivalently `δ_{q-1-k} = conj(δ_k)`),
then `oddDftRecon m S̃ t` has zero imaginary part. -/
theorem odd_dft_recon_im_eq_zero_of_conj_symm {m : ℕ} (hm : 0 < m) (S_tilde : Fin m → ℂ)
    (hsym : ∀ j : Fin m, S_tilde ⟨m - 1 - (j : ℕ), by omega⟩ = starRingEnd ℂ (S_tilde j))
    (t : Fin (2 * m)) :
    (oddDftRecon m S_tilde t).im = 0 := by
  have hfix : starRingEnd ℂ (oddDftRecon m S_tilde t) = oddDftRecon m S_tilde t := by
    unfold oddDftRecon
    simp only [map_mul, map_div₀, map_one, map_natCast, map_sum]
    congr 1
    let σ : Fin m ≃ Fin m :=
      { toFun := fun j => ⟨m - 1 - (j : ℕ), by omega⟩
        invFun := fun j => ⟨m - 1 - (j : ℕ), by omega⟩
        left_inv := fun j => Fin.ext (by dsimp; omega)
        right_inv := fun j => Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hjσ : (σ j : ℕ) = m - 1 - (j : ℕ) := rfl
    have hphase_eq :
        starRingEnd ℂ (dftPhase m (-((2 * (σ j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ)) =
          dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) := by
      rw [dftPhase_neg_conj]
      have hneg : - -((2 * (σ j : ℕ) + 1 : ℕ) : ℤ) =
          -((2 * (j : ℕ) + 1 : ℕ) : ℤ) + 2 * (m : ℤ) := by
        have : (σ j : ℕ) = m - 1 - (j : ℕ) := rfl
        omega
      rw [hneg]
      exact dftPhase_add_period hm (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ)
    rw [hphase_eq, show S_tilde (σ j) = starRingEnd ℂ (S_tilde j) from hsym j,
      Complex.conj_conj]
  have him := congrArg Complex.im hfix
  simp only [Complex.conj_im] at him
  linarith

/-- **Theorem 2c (Exact Integer Rounding):**
If `‖S̃ j - S j‖ ≤ ε` for all odd `j : Fin m` with `ε < 1/2`, then rounding the real part
of `oddDftRecon m S̃ t` recovers the exact integer `M_t = N(g^t) - N(-g^t)`. -/
theorem odd_dft_exact_rounding {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (hgm : g ^ m = -1)
    (N : ZMod q → ℤ) (S_tilde : Fin m → ℂ) {ε : ℝ} (hε : ε < 1 / 2)
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε)
    (t : Fin (2 * m)) :
    round (oddDftRecon m S_tilde t).re = signedPairCount g N (t : ℕ) := by
  have hnorm : ‖oddDftRecon m S_tilde t - (signedPairCount g N (t : ℕ) : ℂ)‖ ≤ ε :=
    odd_dft_approx_norm_bound hm g hgm N S_tilde herr t
  have hre : |(oddDftRecon m S_tilde t).re - (signedPairCount g N (t : ℕ) : ℝ)| ≤ ε := by
    have hsub : (oddDftRecon m S_tilde t - (signedPairCount g N (t : ℕ) : ℂ)).re =
        (oddDftRecon m S_tilde t).re - (signedPairCount g N (t : ℕ) : ℝ) := by
      simp
    rw [← hsub]
    exact le_trans (Complex.abs_re_le_norm _) hnorm
  have hlt : |(oddDftRecon m S_tilde t).re - (signedPairCount g N (t : ℕ) : ℝ)| < 1 / 2 :=
    lt_of_le_of_lt hre hε
  rw [round_eq_iff]
  have habs := abs_lt.mp hlt
  constructor <;> linarith

/-- Corollary combining conjugate symmetry (real-valued `M̃_t`) and exact rounding. -/
theorem odd_dft_exact_rounding_of_conj_symm {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ)
    (hgm : g ^ m = -1) (N : ZMod q → ℤ) (S_tilde : Fin m → ℂ) {ε : ℝ} (hε : ε < 1 / 2)
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε)
    (hsym : ∀ j : Fin m, S_tilde ⟨m - 1 - (j : ℕ), by omega⟩ = starRingEnd ℂ (S_tilde j))
    (t : Fin (2 * m)) :
    (oddDftRecon m S_tilde t).im = 0 ∧
      round (oddDftRecon m S_tilde t).re = signedPairCount g N (t : ℕ) :=
  ⟨odd_dft_recon_im_eq_zero_of_conj_symm hm S_tilde hsym t,
    odd_dft_exact_rounding hm g hgm N S_tilde hε herr t⟩

/-- For an odd prime `q = 2m + 1`, any primitive root `g` satisfies `g ^ m = -1`. -/
lemma primitive_root_half_eq_neg_one {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) :
    g ^ m = -1 := by
  have hm_pos : 0 < m := by
    have hge := (Fact.out : q.Prime).two_le
    omega
  have hsq : (g ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hord]
    exact pow_orderOf_eq_one g
  have hne : g ^ m ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  have hval_sq : ((g ^ m : (ZMod q)ˣ) : ZMod q) ^ 2 = 1 := by
    have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hsq
    simpa [Units.val_pow_eq_pow_val] using this
  have hval_cases : ((g ^ m : (ZMod q)ˣ) : ZMod q) = 1 ∨
      ((g ^ m : (ZMod q)ˣ) : ZMod q) = -1 :=
    sq_eq_one_iff.mp hval_sq
  rcases hval_cases with h1 | hneg1
  · exfalso
    exact hne (Units.ext (by simpa using h1))
  · exact Units.ext (by simpa using hneg1)

/-- Bijection between `Fin (2 * m)` and `(ZMod q)ˣ` induced by a primitive root `g`. -/
def powEquivUnits {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) :
    Fin (2 * m) ≃ (ZMod q)ˣ := by
  refine Equiv.ofBijective (fun t : Fin (2 * m) => g ^ (t : ℕ)) ?_
  have hinj : Function.Injective (fun t : Fin (2 * m) => g ^ (t : ℕ)) := by
    intro a b hab
    apply Fin.ext
    have hpow := pow_eq_pow_iff_modEq.mp hab
    rw [hord] at hpow
    have ha : (a : ℕ) % (2 * m) = (a : ℕ) := Nat.mod_eq_of_lt a.isLt
    have hb : (b : ℕ) % (2 * m) = (b : ℕ) := Nat.mod_eq_of_lt b.isLt
    rw [Nat.ModEq, ha, hb] at hpow
    exact hpow
  have hcard : Fintype.card (Fin (2 * m)) = Fintype.card (ZMod q)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- **Theorem 3a (Exact reconstruction in `ZMod q`):**
For any odd prime `q = 2m + 1` and primitive root `g : (ZMod q)ˣ`,
`∑_{t=0}^{m-1} g^t M_t = ∑_{c=1}^{q-1} c N(c)` in `ZMod q`. -/
theorem odd_dft_mod_q_reconstruction {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) (N : ZMod q → ℤ) :
    (∑ t : Fin m, ((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q) * (signedPairCount g N (t : ℕ) : ZMod q)) =
      ∑ c ∈ Finset.Ico 1 q, (c : ZMod q) * (N (c : ZMod q) : ZMod q) := by
  have hgm := primitive_root_half_eq_neg_one hq g hord
  let f : (ZMod q)ˣ → ZMod q := fun u => (u : ZMod q) * (N (u : ZMod q) : ZMod q)
  have hstep1 :
      (∑ t : Fin m, ((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q) *
          (signedPairCount g N (t : ℕ) : ZMod q)) =
        ∑ t : Fin m, (f (g ^ (t : ℕ)) + f (-(g ^ (t : ℕ)))) := by
    refine Finset.sum_congr rfl ?_
    intro t _
    dsimp [f, signedPairCount]
    push_cast
    ring
  have hstep2 :
      (∑ t : Fin m, (f (g ^ (t : ℕ)) + f (-(g ^ (t : ℕ))))) =
        ∑ s : Fin (2 * m), f (g ^ (s : ℕ)) := by
    rw [Finset.sum_add_distrib]
    have heq : (∑ s : Fin (2 * m), f (g ^ (s : ℕ))) =
        (∑ s : Fin m, f (g ^ (s : ℕ))) + (∑ s : Fin m, f (g ^ ((s : ℕ) + m))) := by
      rw [← Equiv.sum_comp (finCongr (show m + m = 2 * m by omega)), Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro s _
        simp [add_comm]
    rw [heq]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro s _
    have hneg : g ^ ((s : ℕ) + m) = -(g ^ (s : ℕ)) := by
      rw [pow_add, hgm, mul_neg, mul_one]
    rw [hneg]
  have hstep3 :
      (∑ s : Fin (2 * m), f (g ^ (s : ℕ))) = ∑ u : (ZMod q)ˣ, f u :=
    Equiv.sum_comp (powEquivUnits hq g hord) f
  have hstep4 :
      (∑ u : (ZMod q)ˣ, f u) =
        ∑ c ∈ Finset.Ico 1 q, (c : ZMod q) * (N (c : ZMod q) : ZMod q) := by
    have hne : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    have hbi : ∑ u : (ZMod q)ˣ, f u = ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        x * (N x : ZMod q) := by
      refine Finset.sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h
        exact Units.ext h
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
      · intro u _
        rfl
    rw [hbi]
    symm
    refine Finset.sum_bij (fun c _ => (c : ZMod q)) ?_ ?_ ?_ ?_
    · intro c hc
      have hc1 : 1 ≤ c := (Finset.mem_Ico.mp hc).1
      have hcq : c < q := (Finset.mem_Ico.mp hc).2
      have hne0 : (c : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ c := (ZMod.natCast_eq_zero_iff c q).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : c₁ < q := (Finset.mem_Ico.mp hc₁).2
      have h2 : c₂ < q := (Finset.mem_Ico.mp hc₂).2
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine ⟨x.val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
      by_contra hlt
      have hv0 : x.val = 0 := by omega
      exact hx0 (by rw [← ZMod.natCast_zmod_val x, hv0]; simp)
    · intro c _
      rfl
  rw [hstep1, hstep2, hstep3, hstep4]

/-- **Theorem 3b (Exact integer congruence mod `q`):**
`∑_{t=0}^{m-1} (g^t mod q) * M_t ≡ ∑_{c=1}^{q-1} c * N(c) [ZMOD q]`. -/
theorem odd_dft_int_mod_q_congr {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) (N : ZMod q → ℤ) :
    Int.ModEq q
      (∑ t : Fin m, ((((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q).val : ℤ)) *
        signedPairCount g N (t : ℕ))
      (∑ c ∈ Finset.Ico 1 q, (c : ℤ) * N (c : ZMod q)) := by
  have hcast :
      (((∑ t : Fin m, ((((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q).val : ℤ)) *
          signedPairCount g N (t : ℕ) : ℤ) : ZMod q)) =
      (((∑ c ∈ Finset.Ico 1 q, (c : ℤ) * N (c : ZMod q) : ℤ) : ZMod q)) := by
    have h := odd_dft_mod_q_reconstruction hq g hord N
    push_cast
    simpa [ZMod.natCast_zmod_val] using h
  exact (ZMod.intCast_eq_intCast_iff _ _ q).mp hcast

/-- **End-to-end Priority C Part 1 Theorem:**
For any odd prime `q = 2m + 1`, primitive root `g`, integer counts `N`, and
approximate odd-character DFT values `S̃` with uniform error `≤ ε < 1/2`,
rounding each `oddDftRecon m S̃ t` recovers `M_t = N(g^t) - N(-g^t)` exactly,
and summing `g^t * round(M̃_t.re)` matches `∑_{c=1}^{q-1} c * N(c) (mod q)`. -/
theorem odd_dft_end_to_end_mod_q {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) (N : ZMod q → ℤ)
    (S_tilde : Fin m → ℂ) {ε : ℝ} (hε : ε < 1 / 2)
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε) :
    Int.ModEq q
      (∑ t : Fin m, ((((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q).val : ℤ)) *
        round (oddDftRecon m S_tilde ⟨(t : ℕ), by omega⟩).re)
      (∑ c ∈ Finset.Ico 1 q, (c : ℤ) * N (c : ZMod q)) := by
  have hm : 0 < m := by
    have hge := (Fact.out : q.Prime).two_le
    omega
  have hgm := primitive_root_half_eq_neg_one hq g hord
  have hround : ∀ t : Fin m,
      round (oddDftRecon m S_tilde ⟨(t : ℕ), by omega⟩).re = signedPairCount g N (t : ℕ) :=
    fun t => odd_dft_exact_rounding hm g hgm N S_tilde hε herr ⟨(t : ℕ), by omega⟩
  simp_rw [hround]
  exact odd_dft_int_mod_q_congr hq g hord N

end

/-! ## Part 5 — Link to `odd_dft_and_delsarte_lean4`: recovery and separation on `ZMod p` -/

/-- Indicator weight `1_A : ZMod p → ℤ` of a finite subset `A ⊆ ZMod p`. -/
noncomputable def indWeight {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℤ := by
  classical
  exact if x ∈ A then 1 else 0

lemma indWeight_eq_one {p : ℕ} {A : Finset (ZMod p)} {x : ZMod p} (hx : x ∈ A) :
    indWeight A x = 1 := by
  classical
  simp [indWeight, hx]

lemma indWeight_eq_zero {p : ℕ} {A : Finset (ZMod p)} {x : ZMod p} (hx : x ∉ A) :
    indWeight A x = 0 := by
  classical
  simp [indWeight, hx]

/-- A subset `A ⊆ ZMod p` is antipodally disjoint if it contains no pair `{x, -x}`. -/
def AntipodalDisjoint {p : ℕ} (A : Finset (ZMod p)) : Prop :=
  ∀ x ∈ A, -x ∉ A

lemma antipodalDisjoint_zero_not_mem {p : ℕ} {A : Finset (ZMod p)}
    (hA : AntipodalDisjoint A) : (0 : ZMod p) ∉ A := by
  intro h0
  exact hA 0 h0 (by simpa using h0)

lemma antipodalDisjoint_card_lt {p : ℕ} (hp : 0 < p) {A : Finset (ZMod p)}
    (hA : AntipodalDisjoint A) : A.card < p := by
  classical
  have : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  have h0 := antipodalDisjoint_zero_not_mem hA
  have hsub : A ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hx0 => h0 (hx0 ▸ hx), Finset.mem_univ x⟩
  calc A.card ≤ ((Finset.univ : Finset (ZMod p)).erase 0).card := Finset.card_le_card hsub
    _ = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    _ < p := by omega

lemma exists_primitive_root_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (m : ℕ) (g : (ZMod p)ˣ), 0 < m ∧ p = 2 * m + 1 ∧ orderOf g = 2 * m := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  have hodd : Odd p := hp.odd_iff.mpr (by have hge : 2 ≤ p := hp.two_le; omega)
  rcases hodd with ⟨m, hm⟩
  have hm0 : 0 < m := by
    have hge : 2 ≤ p := hp.two_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  refine ⟨m, g, hm0, by omega, ?_⟩
  omega

/-- **Exact odd-character DFT recovery for any weight on `ZMod p`:**
for every odd prime `p = 2m + 1` and primitive root `g` of order `2m`, the odd-character
DFT values `S_j = oddDft m g N (2j + 1)` recover the signed pair counts
`M_t = N(g^t) - N(-g^t)` exactly via `oddDftRecon`. -/
theorem oddDft_recovery_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (m : ℕ) (g : (ZMod p)ˣ), 0 < m ∧ p = 2 * m + 1 ∧ orderOf g = 2 * m ∧
      ∀ (N : ZMod p → ℤ) (t : Fin (2 * m)),
        oddDftRecon m (fun j => oddDft m g N (2 * (j : ℕ) + 1)) t =
          (signedPairCount g N (t : ℕ) : ℂ) := by
  obtain ⟨m, g, hm, hq, hord⟩ := exists_primitive_root_odd_prime hp hp2
  refine ⟨m, g, hm, hq, hord, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hgm : g ^ m = -1 := primitive_root_half_eq_neg_one hq g hord
  intro N t
  exact odd_dft_inversion hm g hgm N t

lemma signedDiff_eq_of_oddDft_eq {p : ℕ} (hp : p.Prime)
    {m : ℕ} {g : (ZMod p)ˣ} (hm : 0 < m) (hq : p = 2 * m + 1)
    (hord : orderOf g = 2 * m) {N₁ N₂ : ZMod p → ℤ}
    (h : ∀ j : Fin m, oddDft m g N₁ (2 * (j : ℕ) + 1) =
      oddDft m g N₂ (2 * (j : ℕ) + 1)) :
    ∀ x : ZMod p, N₁ x - N₁ (-x) = N₂ x - N₂ (-x) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hgm : g ^ m = -1 := primitive_root_half_eq_neg_one hq g hord
  let N : ZMod p → ℤ := fun y => N₁ y - N₂ y
  have hN : ∀ j : Fin m, oddDft m g N (2 * (j : ℕ) + 1) = 0 := by
    intro j
    have hsub : oddDft m g N (2 * (j : ℕ) + 1) =
        oddDft m g N₁ (2 * (j : ℕ) + 1) - oddDft m g N₂ (2 * (j : ℕ) + 1) := by
      unfold oddDft
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [N]
      push_cast
      ring
    rw [hsub, h j, sub_self]
  intro x
  by_cases hx : x = 0
  · subst hx
    simp
  · let u : (ZMod p)ˣ := Units.mk0 x hx
    let e := powEquivUnits hq g hord
    let t : Fin (2 * m) := e.symm u
    have hgt : g ^ (t : ℕ) = u := by
      dsimp [t]
      exact (powEquivUnits hq g hord).apply_symm_apply u
    have hxval : ((g ^ (t : ℕ) : (ZMod p)ˣ) : ZMod p) = x := by
      rw [hgt]
      rfl
    have hrec0 : oddDftRecon m (fun j => oddDft m g N (2 * (j : ℕ) + 1)) t = 0 := by
      unfold oddDftRecon
      simp [hN]
    have hM0 : signedPairCount g N (t : ℕ) = 0 := by
      have hc : (signedPairCount g N (t : ℕ) : ℂ) = 0 := by
        rw [← odd_dft_inversion hm g hgm N t, hrec0]
      exact_mod_cast hc
    unfold signedPairCount at hM0
    rw [hxval] at hM0
    dsimp [N] at hM0
    omega

/-- **Exact odd-character DFT recovery for subsets of `ZMod p` of cardinality `< p`:**
for any subset `A ⊆ ZMod p` with `|A| < p`, the odd-character DFT of its indicator
recovers the signed pair count function `x ↦ 1_A(x) - 1_A(-x)`, and two subsets with
the same odd DFT have identical signed difference functions. -/
theorem oddDft_recovery_subset_lt_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A : Finset (ZMod p)) (_hA : A.card < p) :
    ∃ (m : ℕ) (g : (ZMod p)ˣ), 0 < m ∧ p = 2 * m + 1 ∧ orderOf g = 2 * m ∧
      (∀ t : Fin (2 * m),
        oddDftRecon m (fun j => oddDft m g (indWeight A) (2 * (j : ℕ) + 1)) t =
          (signedPairCount g (indWeight A) (t : ℕ) : ℂ)) ∧
      (∀ B : Finset (ZMod p),
        (∀ j : Fin m, oddDft m g (indWeight A) (2 * (j : ℕ) + 1) =
          oddDft m g (indWeight B) (2 * (j : ℕ) + 1)) →
        ∀ x : ZMod p, indWeight A x - indWeight A (-x) =
          indWeight B x - indWeight B (-x)) := by
  obtain ⟨m, g, hm, hq, hord, hrec⟩ := oddDft_recovery_mod_p hp hp2
  refine ⟨m, g, hm, hq, hord, ?_, ?_⟩
  · intro t
    exact hrec (indWeight A) t
  · intro B hB
    exact signedDiff_eq_of_oddDft_eq hp hm hq hord hB

/-- **Odd-character DFT separation on antipodally disjoint subsets of `ZMod p`:**
for an odd prime `p`, two antipodally disjoint subsets `A, B ⊆ ZMod p` (each automatically
of cardinality `< p`) have the same odd-character DFT iff `A = B`. -/
theorem oddDft_separates_antipodal_subsets {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A B : Finset (ZMod p)) (hAd : AntipodalDisjoint A) (hBd : AntipodalDisjoint B) :
    ∃ (m : ℕ) (g : (ZMod p)ˣ), 0 < m ∧ p = 2 * m + 1 ∧ orderOf g = 2 * m ∧
      ((∀ j : Fin m, oddDft m g (indWeight A) (2 * (j : ℕ) + 1) =
          oddDft m g (indWeight B) (2 * (j : ℕ) + 1)) ↔ A = B) := by
  obtain ⟨m, g, hm, hq, hord⟩ := exists_primitive_root_odd_prime hp hp2
  refine ⟨m, g, hm, hq, hord, ?_⟩
  constructor
  · intro h
    have hsd := signedDiff_eq_of_oddDft_eq hp hm hq hord h
    apply Finset.ext
    intro x
    constructor
    · intro hx
      have hnotneg : -x ∉ A := hAd x hx
      have h1 : indWeight A x - indWeight A (-x) = 1 := by
        rw [indWeight_eq_one hx, indWeight_eq_zero hnotneg]
        norm_num
      have h2 : indWeight B x - indWeight B (-x) = 1 := by
        rw [← hsd x, h1]
      by_cases hxB : x ∈ B
      · exact hxB
      · exfalso
        have h0x : indWeight B x = 0 := indWeight_eq_zero hxB
        rw [h0x] at h2
        by_cases hnxB : -x ∈ B
        · rw [indWeight_eq_one hnxB] at h2
          norm_num at h2
        · rw [indWeight_eq_zero hnxB] at h2
          norm_num at h2
    · intro hx
      have hnotneg : -x ∉ B := hBd x hx
      have h1 : indWeight B x - indWeight B (-x) = 1 := by
        rw [indWeight_eq_one hx, indWeight_eq_zero hnotneg]
        norm_num
      have h2 : indWeight A x - indWeight A (-x) = 1 := by
        rw [hsd x, h1]
      by_cases hxA : x ∈ A
      · exact hxA
      · exfalso
        have h0x : indWeight A x = 0 := indWeight_eq_zero hxA
        rw [h0x] at h2
        by_cases hnxA : -x ∈ A
        · rw [indWeight_eq_one hnxA] at h2
          norm_num at h2
        · rw [indWeight_eq_zero hnxA] at h2
          norm_num at h2
  · intro hAB
    subst hAB
    intro j
    rfl

/-- A nonempty antipodally disjoint subset of `ZMod p` has some nonvanishing odd-character
DFT coefficient. -/
theorem oddDft_nonzero_of_antipodalDisjoint_nonempty {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A : Finset (ZMod p)) (hAd : AntipodalDisjoint A) (hAne : A.Nonempty) :
    ∃ (m : ℕ) (g : (ZMod p)ˣ), 0 < m ∧ p = 2 * m + 1 ∧ orderOf g = 2 * m ∧
      ∃ j : Fin m, oddDft m g (indWeight A) (2 * (j : ℕ) + 1) ≠ 0 := by
  classical
  have hempty : AntipodalDisjoint (∅ : Finset (ZMod p)) := by
    intro x hx
    simp at hx
  obtain ⟨m, g, hm, hq, hord, hsep⟩ :=
    oddDft_separates_antipodal_subsets hp hp2 A ∅ hAd hempty
  refine ⟨m, g, hm, hq, hord, ?_⟩
  by_contra hno
  push Not at hno
  have hEq : ∀ j : Fin m, oddDft m g (indWeight A) (2 * (j : ℕ) + 1) =
      oddDft m g (indWeight (∅ : Finset (ZMod p))) (2 * (j : ℕ) + 1) := by
    intro j
    rw [hno j]
    unfold oddDft
    symm
    apply Finset.sum_eq_zero
    intro s _
    have hzero : indWeight (∅ : Finset (ZMod p)) ((g ^ (s : ℕ) : (ZMod p)ˣ) : ZMod p) = 0 := by
      exact indWeight_eq_zero (by simp)
    rw [hzero]
    simp
  have hAeq : A = ∅ := hsep.mp hEq
  rcases hAne with ⟨x, hx⟩
  rw [hAeq] at hx
  simp at hx

/-- Explicit binary-box injectivity yields a subset of `ZMod p` of cardinality `|S| < p`. -/
theorem binary_box_image_card_lt_p {s p : ℕ} (hp_big : 2 * 2 ^ s < p)
    {S : Finset (Fin s → ℤ)}
    (hS : ∀ n ∈ S, ∀ i : Fin s, n i = 0 ∨ n i = -1) :
    (S.image (fun n : Fin s → ℤ => (binDot n : ZMod p))).card = S.card ∧ S.card < p := by
  have hinj : Set.InjOn (fun n : Fin s → ℤ => (binDot n : ZMod p)) (S : Set (Fin s → ℤ)) :=
    binary_box_zmod_injOn hp_big hS
  have hcard : (S.image (fun n : Fin s → ℤ => (binDot n : ZMod p))).card = S.card :=
    Finset.card_image_of_injOn hinj
  refine ⟨hcard, ?_⟩
  have hsub : S ⊆ parityShell s := by
    intro n hn
    rw [mem_parityShell]
    exact hS n hn
  have hle : S.card ≤ 2 ^ s := by
    calc S.card ≤ (parityShell s).card := Finset.card_le_card hsub
      _ = 2 ^ s := card_parityShell s
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

lemma binDot_add_abs_lt {s p : ℕ} (hp_big : 2 * 2 ^ s < p)
    {n₁ n₂ : Fin s → ℤ}
    (h₁ : ∀ i, n₁ i = 0 ∨ n₁ i = -1) (h₂ : ∀ i, n₂ i = 0 ∨ n₂ i = -1) :
    |binDot n₁ + binDot n₂| < (p : ℤ) := by
  let b₁ : Fin s → ℕ := fun i => if n₁ i = -1 then 1 else 0
  let b₂ : Fin s → ℕ := fun i => if n₂ i = -1 then 1 else 0
  have hb₁ : ∀ i, b₁ i ≤ 1 := by intro i; simp only [b₁]; split_ifs <;> omega
  have hb₂ : ∀ i, b₂ i ≤ 1 := by intro i; simp only [b₂]; split_ifs <;> omega
  have hD₁ : binDot n₁ = - (binarySum b₁ : ℤ) := binDot_eq_neg_binarySum h₁
  have hD₂ : binDot n₂ = - (binarySum b₂ : ℤ) := binDot_eq_neg_binarySum h₂
  have hle₁ : binarySum b₁ ≤ 2 ^ s - 1 := binarySum_le b₁ hb₁
  have hle₂ : binarySum b₂ ≤ 2 ^ s - 1 := binarySum_le b₂ hb₂
  have hsum_le : binarySum b₁ + binarySum b₂ ≤ 2 * (2 ^ s - 1) := by omega
  have hp_pos : 0 < p := by
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  have hlt_nat : binarySum b₁ + binarySum b₂ < p := by
    have h1 : 2 * (2 ^ s - 1) < p := by omega
    omega
  rw [hD₁, hD₂, ← neg_add, abs_neg]
  have hsum_nonneg : (0 : ℤ) ≤ (binarySum b₁ : ℤ) + (binarySum b₂ : ℤ) := by
    have h1 : (0 : ℤ) ≤ (binarySum b₁ : ℤ) := by exact_mod_cast Nat.zero_le _
    have h2 : (0 : ℤ) ≤ (binarySum b₂ : ℤ) := by exact_mod_cast Nat.zero_le _
    linarith
  rw [abs_of_nonneg hsum_nonneg]
  have hlt_int : ((binarySum b₁ + binarySum b₂ : ℕ) : ℤ) < (p : ℤ) := by
    exact_mod_cast hlt_nat
  push_cast at hlt_int
  exact hlt_int

/-- For a Bertrand prime `p ∈ (2 * 2^s, 4 * 2^s]`, the image of a nonempty
`S ⊆ {0, -1}^s` avoiding `0` under the binary-weight map `binDot` is antipodally disjoint
in `ZMod p`, has cardinality `|S| < p`, and therefore has a nonvanishing odd-character
DFT coefficient. -/
theorem bertrand_binary_box_antipodalDisjoint {s p : ℕ} (hp : p.Prime)
    (hp_big : 2 * 2 ^ s < p)
    {S : Finset (Fin s → ℤ)} (hS : ∀ n ∈ S, ∀ i : Fin s, n i = 0 ∨ n i = -1)
    (h0 : (0 : Fin s → ℤ) ∉ S) :
    AntipodalDisjoint (S.image (fun n : Fin s → ℤ => (binDot n : ZMod p))) ∧
      (S.image (fun n : Fin s → ℤ => (binDot n : ZMod p))).card = S.card ∧
      S.card < p := by
  classical
  have hcard := binary_box_image_card_lt_p hp_big hS
  refine ⟨?_, hcard.1, hcard.2⟩
  intro x hx hnegx
  rcases Finset.mem_image.mp hx with ⟨n₁, hn₁, rfl⟩
  rcases Finset.mem_image.mp hnegx with ⟨n₂, hn₂, h₂eq⟩
  have hzero_mod : ((binDot n₁ + binDot n₂ : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [h₂eq]
    ring
  have hdvd : (p : ℤ) ∣ binDot n₁ + binDot n₂ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (binDot n₁ + binDot n₂) p).mp hzero_mod
  have habs_lt := binDot_add_abs_lt hp_big (hS n₁ hn₁) (hS n₂ hn₂)
  have hsum_zero : binDot n₁ + binDot n₂ = 0 := by
    by_contra hne
    rcases hdvd with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hne
      rw [hk, hk0]
      ring
    have hk_abs : (1 : ℤ) ≤ |k| := by
      have hpos : 0 < |k| := abs_pos.mpr hk_ne
      omega
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by
      have hle : 1 ≤ p := hp.one_lt.le
      exact_mod_cast hle
    have hge : (p : ℤ) ≤ |binDot n₁ + binDot n₂| := by
      rw [hk, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (p : ℤ))]
      nlinarith
    omega
  let b₁ : Fin s → ℕ := fun i => if n₁ i = -1 then 1 else 0
  let b₂ : Fin s → ℕ := fun i => if n₂ i = -1 then 1 else 0
  have hD₁ : binDot n₁ = - (binarySum b₁ : ℤ) := binDot_eq_neg_binarySum (hS n₁ hn₁)
  have hD₂ : binDot n₂ = - (binarySum b₂ : ℤ) := binDot_eq_neg_binarySum (hS n₂ hn₂)
  have hsumZ : (binarySum b₁ : ℤ) + (binarySum b₂ : ℤ) = 0 := by
    have := hsum_zero
    rw [hD₁, hD₂] at this
    omega
  have hsumNat : binarySum b₁ + binarySum b₂ = 0 := by
    have hcast : ((binarySum b₁ + binarySum b₂ : ℕ) : ℤ) = 0 := by
      push_cast
      exact hsumZ
    exact_mod_cast hcast
  have hb₁zero : binarySum b₁ = 0 := by omega
  have hb₁_eq_zero : b₁ = 0 := by
    funext i
    rw [binarySum] at hb₁zero
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun k : Fin s => 2 ^ k.val * b₁ k) (fun k _ => Nat.zero_le _)).mp hb₁zero i
      (Finset.mem_univ i)
    rcases Nat.mul_eq_zero.mp hzero with hpow | hb
    · exact absurd hpow (pow_ne_zero _ (by norm_num))
    · exact hb
  have hn1zero : n₁ = 0 := by
    funext i
    have hbi : b₁ i = 0 := congrFun hb₁_eq_zero i
    rcases hS n₁ hn₁ i with h | h
    · exact h
    · have hb : b₁ i = 1 := by simp [b₁, h]
      rw [hbi] at hb
      norm_num at hb
  exact h0 (hn1zero ▸ hn₁)

theorem bertrand_binary_box_oddDft_nonzero {s p : ℕ} (hp : p.Prime)
    (hp_big : 2 * 2 ^ s < p)
    {S : Finset (Fin s → ℤ)} (hS : ∀ n ∈ S, ∀ i : Fin s, n i = 0 ∨ n i = -1)
    (hSne : S.Nonempty) (h0 : (0 : Fin s → ℤ) ∉ S) :
    ∃ (m : ℕ) (g : (ZMod p)ˣ), 0 < m ∧ p = 2 * m + 1 ∧ orderOf g = 2 * m ∧
      ∃ j : Fin m,
        oddDft m g (indWeight (S.image (fun n : Fin s → ℤ => (binDot n : ZMod p))))
          (2 * (j : ℕ) + 1) ≠ 0 := by
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hp2 : p ≠ 2 := by omega
  have hbb := bertrand_binary_box_antipodalDisjoint hp hp_big hS h0
  have hne_img : (S.image (fun n : Fin s → ℤ => (binDot n : ZMod p))).Nonempty := by
    rcases hSne with ⟨x, hx⟩
    exact ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  exact oddDft_nonzero_of_antipodalDisjoint_nonempty hp hp2 _ hbb.1 hne_img

lemma D_L2_pairs_isL2Min {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) :
    ∀ d ∈ D_L2_pairs Y, d ≠ 0 ∧ IsL2Min Y d := by
  intro d hd
  have hmem : d ∈ L2MinNonzero Y := by
    have hd' := hd
    unfold D_L2_pairs at hd'
    exact (Finset.mem_filter.mp hd').1
  rcases (mem_L2MinNonzero hY).mp hmem with ⟨hne, hmin⟩
  exact ⟨hne, (isCosetMin2_iff_isL2Min Y d).mp hmin⟩

/-- **Tie-free SPD Bertrand corollary:** when `Y` is tie-free and `p ∈ (2 * 2^s, 4 * 2^s]`
is a Bertrand prime, `D_L2_pairs Y` has `2^s - 1 < p` elements, so the existing cyclic
subgroup Chebotarev theorem `tie_free_SPD_cyclic_subgroup_ge_half` applies verbatim. -/
theorem tieFree_cyclic_subgroup_of_bertrand {s p : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (hTie : IsTieFreeCosetMin2 Y)
    (hp : p.Prime) (hp_big : 2 * 2 ^ s < p) (hp_le : p ≤ 4 * 2 ^ s) :
    ∃ w : Fin s → ZMod p,
      ∀ R0 : Fin s → Fin 2, ∀ S : Finset (Fin s → ℤ), S.Nonempty →
        (∀ n ∈ S, IsParityMin Y R0 n) →
        (∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≠ n₂ →
          (n₁ - n₂) ∈ D_L2_pairs Y ∨ -(n₁ - n₂) ∈ D_L2_pairs Y) →
        Set.InjOn (fun n : Fin s → ℤ =>
            ∑ i : Fin s, w i * ((n i : ℤ) : ZMod p)) (S : Set (Fin s → ℤ)) ∧
        ∀ c : (Fin s → ℤ) → ℂ, (∀ n ∈ S, c n ≠ 0) →
          p - 2 ^ s + 1 ≤
            (Finset.univ.filter (fun m : Fin p =>
              ∑ n ∈ S, c n * (omega p) ^
                ((m.val : ℤ) * (∑ i : Fin s, ((w i).val : ℤ) * n i)) ≠ 0)).card := by
  have hcard : (D_L2_pairs Y).card < p :=
    (tieFree_card_lt_bertrand_prime hY hTie hp hp_big hp_le).2.1
  exact tie_free_SPD_cyclic_subgroup_ge_half hY hp hp_big (D_L2_pairs Y)
    (D_L2_pairs_isL2Min hY) hcard

/-- **Exact `|D_L2| < p` dichotomy for SPD matrices and Bertrand primes `p ≤ 4 * 2^s`:**
for every `s`, some Bertrand prime `p ∈ (2 * 2^s, 4 * 2^s]` satisfies both cardinality
bounds for every tie-free SPD form, while for `Y = I_s` and all `s ≥ 6` every prime
`p ≤ 4 * 2^s` violates them because `(3^s - 1) / 2 > p`. -/
theorem spd_l2_bertrand_dichotomy (s : ℕ) :
    (∃ p : ℕ, p.Prime ∧ 2 * 2 ^ s < p ∧ p ≤ 4 * 2 ^ s ∧
      ∀ {Y : Matrix (Fin s) (Fin s) ℝ}, Y.PosDef → IsTieFreeCosetMin2 Y →
        (D_L2_pairs Y).card < p ∧ (L2MinNonzero Y).card < p) ∧
    (6 ≤ s → ∀ p : ℕ, p.Prime → p ≤ 4 * 2 ^ s →
      ¬ ((D_L2_pairs (1 : Matrix (Fin s) (Fin s) ℝ)).card < p) ∧
      ¬ ((L2MinNonzero (1 : Matrix (Fin s) (Fin s) ℝ)).card < p)) := by
  constructor
  · obtain ⟨p, hp, hlt, hle⟩ := exists_bertrand_prime_interval s
    refine ⟨p, hp, hlt, hle, ?_⟩
    intro Y hY hTie
    exact ⟨(tieFree_card_lt_bertrand_prime hY hTie hp hlt hle).2.1,
      (tieFree_card_lt_bertrand_prime hY hTie hp hlt hle).2.2.2⟩
  · intro hs p hp hle
    obtain ⟨h1, h2⟩ := refute_card_lt_prime_I_six hs hp hle
    exact ⟨h2, h1⟩

#print axioms one_posDef
#print axioms card_L2MinNonzero_eq_two_mul_pairs
#print axioms card_D_L2_pairs_eq_signed_div_two
#print axioms card_L2MinNonzero_of_tieFree
#print axioms card_D_L2_pairs_of_tieFree
#print axioms tieFree_card_lt_bertrand_prime
#print axioms exists_bertrand_prime_interval
#print axioms L2MinNonzero_one_eq_cubeShell3_erase
#print axioms card_L2MinNonzero_one
#print axioms card_D_L2_signed_one
#print axioms parityDiff_eq_cubeShell3
#print axioms card_parityDiff_erase_zero
#print axioms card_D_L2_pairs_one
#print axioms three_pow_gt_eight_two_pow
#print axioms prime_lt_half_three_pow
#print axioms refute_card_lt_prime_I_six
#print axioms bertrand_prime_37
#print axioms bertrand_prime_67
#print axioms refute_s4_p37
#print axioms refute_s5_p67
#print axioms odd_dft_inversion
#print axioms odd_dft_exact_rounding
#print axioms odd_dft_mod_q_reconstruction
#print axioms odd_dft_end_to_end_mod_q
#print axioms oddDft_recovery_mod_p
#print axioms signedDiff_eq_of_oddDft_eq
#print axioms oddDft_recovery_subset_lt_p
#print axioms oddDft_separates_antipodal_subsets
#print axioms oddDft_nonzero_of_antipodalDisjoint_nonempty
#print axioms binary_box_image_card_lt_p
#print axioms binDot_add_abs_lt
#print axioms bertrand_binary_box_antipodalDisjoint
#print axioms bertrand_binary_box_oddDft_nonzero
#print axioms D_L2_pairs_isL2Min
#print axioms tieFree_cyclic_subgroup_of_bertrand
#print axioms spd_l2_bertrand_dichotomy

end ClosedOrbitDupLean4
