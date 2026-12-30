import VoronoiHalving6sFullLean4.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice-modular definitions

* `IsMinMod H m x`: `x` is a minimum of the quadratic form `qZ H` in its coset `x + m Λ`.
* `IsRelevant H x`: `x ≠ 0` and `IsMinMod H 2 x` (strict Voronoi relevant vector,
  one antipodal pair per nonzero `2`-coset under the no-tie hypothesis).
* `box M`: the finite integer box `{x : ‖x‖_∞ ≤ M}`.
* `toV x`: reduction modulo `3` into `(ZMod 3)^s`.
-/

namespace VoronoiHalving6sFullLean4

open scoped BigOperators

/-- `x` minimizes the quadratic form `qZ H` in its coset `x + m Λ` (all minimizers included). -/
def IsMinMod {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (m : ℕ) (x : ZVec s) : Prop :=
  ∀ z : ZVec s, qZ H x ≤ qZ H (x + smulZ m z)

/-- Strict Voronoi-relevant vectors: nonzero minimal representatives of `2`-cosets. -/
def IsRelevant {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : ZVec s) : Prop :=
  x ≠ 0 ∧ IsMinMod H 2 x

/-- Finite integer box `[-M, M]^s`. -/
def box {s : ℕ} (M : ℕ) : Finset (ZVec s) :=
  Fintype.piFinset (fun _ : Fin s => Finset.Icc (-(M : ℤ)) (M : ℤ))

lemma mem_box {s M : ℕ} {x : ZVec s} :
    x ∈ box (s := s) M ↔ ∀ i : Fin s, |x i| ≤ (M : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

lemma box_zero_mem {s M : ℕ} : (0 : ZVec s) ∈ box (s := s) M := by
  rw [mem_box]
  intro i
  simp

lemma box_neg_mem {s M : ℕ} {x : ZVec s} (hx : x ∈ box (s := s) M) :
    -x ∈ box (s := s) M := by
  rw [mem_box] at hx ⊢
  intro i
  simpa using hx i

lemma box_smulZ_neg_mem {s M : ℕ} {x : ZVec s} (hx : x ∈ box (s := s) M) (m : ℕ) :
    smulZ m x ∈ box (s := s) (m * M) := by
  rw [mem_box] at hx ⊢
  intro i
  have h1 : |x i| ≤ (M : ℤ) := hx i
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
  simp only [smulZ, abs_mul, abs_of_nonneg hm0]
  calc (m : ℤ) * |x i| ≤ (m : ℤ) * (M : ℤ) := by
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((m * M : ℕ) : ℤ) := by push_cast; ring

/-- `IsMinMod` is invariant under negation when the coset is even. -/
lemma IsMinMod.neg {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {m : ℕ} {x : ZVec s}
    (hx : IsMinMod H m x) : IsMinMod H m (-x) := by
  intro z
  have h := hx (-z)
  have harg : -x + smulZ m z = -(x + smulZ m (-z)) := by
    ext i
    simp [smulZ]
    ring
  rw [harg]
  simp only [qZ_neg]
  exact h

lemma IsMinMod.map_neg_right {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {m : ℕ} {x : ZVec s}
    (hx : IsMinMod H m x) (z : ZVec s) :
    qZ H x ≤ qZ H (x - smulZ m z) := by
  simpa [sub_eq_add_neg, smulZ_neg] using hx (-z)

/-- Reduction modulo `3` of integer vectors into `(ZMod 3)^s`. -/
def toV {s : ℕ} (x : ZVec s) : Fin s → ZMod 3 := fun i => (x i : ZMod 3)

@[simp] lemma toV_zero {s : ℕ} : toV (0 : ZVec s) = 0 := by
  ext i; simp [toV]

@[simp] lemma toV_add {s : ℕ} (x y : ZVec s) : toV (x + y) = toV x + toV y := by
  ext i; simp [toV]

@[simp] lemma toV_sub {s : ℕ} (x y : ZVec s) : toV (x - y) = toV x - toV y := by
  ext i; simp [toV]

@[simp] lemma toV_neg {s : ℕ} (x : ZVec s) : toV (-x) = -toV x := by
  ext i; simp [toV]

@[simp] lemma toV_smulZ {s : ℕ} (m : ℕ) (x : ZVec s) :
    toV (smulZ m x) = (m : ZMod 3) • toV x := by
  ext i
  simp [toV, smulZ]

lemma toV_smulZ_three {s : ℕ} (x : ZVec s) : toV (smulZ 3 x) = 0 := by
  ext i
  simp only [toV, smulZ, Pi.zero_apply]
  have h3 : ((3 : ℤ) : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨1, by norm_num⟩
  change (((3 : ℤ) * x i : ℤ) : ZMod 3) = 0
  rw [Int.cast_mul, h3, zero_mul]

lemma toV_eq_iff_modEq {s : ℕ} (x y : ZVec s) :
    toV x = toV y ↔ ∀ i : Fin s, x i ≡ y i [ZMOD 3] := by
  constructor
  · intro h i
    have hi := congr_fun h i
    simpa [toV] using (ZMod.intCast_eq_intCast_iff (x i) (y i) 3).mp hi
  · intro h
    ext i
    exact (ZMod.intCast_eq_intCast_iff (x i) (y i) 3).mpr (h i)

lemma exists_eq_add_smulZ_three_of_toV_eq {s : ℕ} {x y : ZVec s}
    (h : toV x = toV y) : ∃ z : ZVec s, y = x + smulZ 3 z := by
  have hmod := (toV_eq_iff_modEq x y).mp h
  have hk' : ∀ i : Fin s, ∃ z : ℤ, y i - x i = (3 : ℤ) * z := by
    intro i
    have hdvd : (3 : ℤ) ∣ y i - x i := (Int.modEq_iff_dvd.mp (hmod i))
    exact hdvd
  choose z hz using hk'
  refine ⟨z, ?_⟩
  ext i
  have hi := hz i
  simp only [Pi.add_apply, smulZ]
  change y i = x i + (3 : ℤ) * z i
  linarith

end VoronoiHalving6sFullLean4
