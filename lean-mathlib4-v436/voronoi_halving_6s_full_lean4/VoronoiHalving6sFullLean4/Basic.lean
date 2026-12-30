import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-!
# Basic definitions and bilinear-form helpers

Common vector/matrix conventions for the `Λ / 4Λ` lexicographic halving formalization:
* `ZVec s = Fin s → ℤ` (lattice coordinates),
* `RVec s = Fin s → ℝ`,
* `qfR H x = xᵀ H x`, `ipH H x y = xᵀ H y`, and their integer-lattice counterparts
  `qZ H x`, `ipZ H x y`.
-/

namespace VoronoiHalving6sFullLean4

open scoped BigOperators
open Matrix

/-- Integer coordinate vectors of dimension `s`. -/
abbrev ZVec (s : ℕ) := Fin s → ℤ

/-- Real coordinate vectors of dimension `s`. -/
abbrev RVec (s : ℕ) := Fin s → ℝ

/-- Cast an integer vector to a real vector. -/
def castR {s : ℕ} (x : ZVec s) : RVec s := fun i => (x i : ℝ)

/-- Multiplication of an integer vector by a natural number. -/
def smulZ {s : ℕ} (m : ℕ) (x : ZVec s) : ZVec s := fun i => (m : ℤ) * x i

/-- Cast an integer matrix to a real matrix. -/
def matZtoR {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) : Matrix (Fin s) (Fin s) ℝ :=
  A.map (Int.castRingHom ℝ)

@[simp] lemma castR_zero {s : ℕ} : castR (0 : ZVec s) = 0 := by
  ext i; simp [castR]

@[simp] lemma castR_add {s : ℕ} (x y : ZVec s) :
    castR (x + y) = castR x + castR y := by
  ext i; simp [castR]

@[simp] lemma castR_sub {s : ℕ} (x y : ZVec s) :
    castR (x - y) = castR x - castR y := by
  ext i; simp [castR]

@[simp] lemma castR_neg {s : ℕ} (x : ZVec s) : castR (-x) = -castR x := by
  ext i; simp [castR]

@[simp] lemma castR_smulZ {s : ℕ} (m : ℕ) (x : ZVec s) :
    castR (smulZ m x) = (m : ℝ) • castR x := by
  ext i; simp [castR, smulZ]

@[simp] lemma smulZ_zero {s : ℕ} (m : ℕ) : smulZ m (0 : ZVec s) = 0 := by
  ext i; simp [smulZ]

@[simp] lemma smulZ_add {s : ℕ} (m : ℕ) (x y : ZVec s) :
    smulZ m (x + y) = smulZ m x + smulZ m y := by
  ext i; simp [smulZ]; ring

@[simp] lemma smulZ_neg {s : ℕ} (m : ℕ) (x : ZVec s) :
    smulZ m (-x) = -smulZ m x := by
  ext i; simp [smulZ]

@[simp] lemma smulZ_sub {s : ℕ} (m : ℕ) (x y : ZVec s) :
    smulZ m (x - y) = smulZ m x - smulZ m y := by
  ext i; simp [smulZ]; ring

@[simp] lemma matZtoR_apply {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (i j : Fin s) :
    matZtoR A i j = (A i j : ℝ) := rfl

lemma matZtoR_transpose {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) :
    (matZtoR A)ᵀ = matZtoR Aᵀ := by
  ext i j; simp [matZtoR, Matrix.transpose_apply]

/-- Quadratic form of a real matrix `H` on a real vector `x`. -/
def qfR {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : RVec s) : ℝ :=
  x ⬝ᵥ (H *ᵥ x)

/-- Bilinear form of a real matrix `H`. -/
def ipH {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : RVec s) : ℝ :=
  x ⬝ᵥ (H *ᵥ y)

/-- Quadratic form of `H` on integer coordinate vectors. -/
def qZ {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : ZVec s) : ℝ :=
  qfR H (castR x)

/-- Bilinear form of `H` on integer coordinate vectors. -/
def ipZ {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : ZVec s) : ℝ :=
  ipH H (castR x) (castR y)

lemma qZ_def {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : ZVec s) :
    qZ H x = ∑ i : Fin s, ∑ j : Fin s, (x i : ℝ) * H i j * (x j : ℝ) := by
  simp [qZ, qfR, castR, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma ipZ_def {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : ZVec s) :
    ipZ H x y = ∑ i : Fin s, ∑ j : Fin s, (x i : ℝ) * H i j * (y j : ℝ) := by
  simp [ipZ, ipH, castR, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

@[simp] lemma qZ_zero {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) : qZ H 0 = 0 := by
  simp [qZ_def]

@[simp] lemma ipZ_zero_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (y : ZVec s) :
    ipZ H 0 y = 0 := by
  simp [ipZ_def]

@[simp] lemma ipZ_zero_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : ZVec s) :
    ipZ H x 0 = 0 := by
  simp [ipZ_def]

/-- Symmetry of the bilinear form `ipH` when `Hᵀ = H`. -/
lemma ipH_comm {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H) (x y : RVec s) :
    ipH H x y = ipH H y x := by
  have hsym : H.IsSymm := hHt
  simpa [ipH, castR] using Matrix.IsSymm.dotProduct_mulVec_comm hsym (x := x) (y := y)

lemma ipZ_comm {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H) (x y : ZVec s) :
    ipZ H x y = ipZ H y x := by
  simpa [ipZ] using ipH_comm hHt (castR x) (castR y)

/-- Matrix-vector linearity helper for `ipH`. -/
lemma ipH_add_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : RVec s) :
    ipH H (x + y) z = ipH H x z + ipH H y z := by
  unfold ipH
  rw [add_dotProduct]

lemma ipH_add_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : RVec s) :
    ipH H x (y + z) = ipH H x y + ipH H x z := by
  unfold ipH
  rw [Matrix.mulVec_add, dotProduct_add]

lemma ipH_sub_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : RVec s) :
    ipH H (x - y) z = ipH H x z - ipH H y z := by
  unfold ipH
  rw [sub_dotProduct]

lemma ipH_sub_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : RVec s) :
    ipH H x (y - z) = ipH H x y - ipH H x z := by
  unfold ipH
  rw [Matrix.mulVec_sub, dotProduct_sub]

lemma ipH_neg_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : RVec s) :
    ipH H (-x) y = -ipH H x y := by
  unfold ipH
  rw [neg_dotProduct]

lemma ipH_neg_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : RVec s) :
    ipH H x (-y) = -ipH H x y := by
  unfold ipH
  rw [Matrix.mulVec_neg, dotProduct_neg]

lemma ipH_smul_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (c : ℝ) (x y : RVec s) :
    ipH H (c • x) y = c * ipH H x y := by
  unfold ipH
  rw [smul_dotProduct, smul_eq_mul]

lemma ipH_smul_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (c : ℝ) (x y : RVec s) :
    ipH H x (c • y) = c * ipH H x y := by
  unfold ipH
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Quadratic form expansion of a sum (requires symmetric `H`). -/
lemma qfR_add {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H) (x y : RVec s) :
    qfR H (x + y) = qfR H x + 2 * ipH H x y + qfR H y := by
  have hsym : H.IsSymm := hHt
  unfold qfR ipH
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  rw [Matrix.IsSymm.dotProduct_mulVec_comm hsym (x := y) (y := x)]
  ring

lemma qfR_sub {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H) (x y : RVec s) :
    qfR H (x - y) = qfR H x - 2 * ipH H x y + qfR H y := by
  have hsym : H.IsSymm := hHt
  unfold qfR ipH
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  rw [Matrix.IsSymm.dotProduct_mulVec_comm hsym (x := y) (y := x)]
  ring

lemma qfR_neg {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : RVec s) :
    qfR H (-x) = qfR H x := by
  unfold qfR
  rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

lemma qfR_smul {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (c : ℝ) (x : RVec s) :
    qfR H (c • x) = c ^ 2 * qfR H x := by
  unfold qfR
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

lemma qZ_add {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H) (x y : ZVec s) :
    qZ H (x + y) = qZ H x + 2 * ipZ H x y + qZ H y := by
  simpa [qZ, ipZ] using qfR_add hHt (castR x) (castR y)

lemma qZ_sub {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H) (x y : ZVec s) :
    qZ H (x - y) = qZ H x - 2 * ipZ H x y + qZ H y := by
  simpa [qZ, ipZ] using qfR_sub hHt (castR x) (castR y)

lemma qZ_neg {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : ZVec s) :
    qZ H (-x) = qZ H x := by
  simpa [qZ] using qfR_neg H (castR x)

lemma qZ_smulZ {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (m : ℕ) (x : ZVec s) :
    qZ H (smulZ m x) = (m : ℝ) ^ 2 * qZ H x := by
  simpa [qZ, smulZ] using qfR_smul H (m : ℝ) (castR x)

lemma ipZ_add_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : ZVec s) :
    ipZ H (x + y) z = ipZ H x z + ipZ H y z := by
  simpa [ipZ] using ipH_add_left H (castR x) (castR y) (castR z)

lemma ipZ_add_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : ZVec s) :
    ipZ H x (y + z) = ipZ H x y + ipZ H x z := by
  simpa [ipZ] using ipH_add_right H (castR x) (castR y) (castR z)

lemma ipZ_sub_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : ZVec s) :
    ipZ H (x - y) z = ipZ H x z - ipZ H y z := by
  simpa [ipZ] using ipH_sub_left H (castR x) (castR y) (castR z)

lemma ipZ_sub_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y z : ZVec s) :
    ipZ H x (y - z) = ipZ H x y - ipZ H x z := by
  simpa [ipZ] using ipH_sub_right H (castR x) (castR y) (castR z)

lemma ipZ_neg_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : ZVec s) :
    ipZ H (-x) y = -ipZ H x y := by
  simpa [ipZ] using ipH_neg_left H (castR x) (castR y)

lemma ipZ_neg_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : ZVec s) :
    ipZ H x (-y) = -ipZ H x y := by
  simpa [ipZ] using ipH_neg_right H (castR x) (castR y)

lemma ipZ_smulZ_left {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (m : ℕ) (x y : ZVec s) :
    ipZ H (smulZ m x) y = (m : ℝ) * ipZ H x y := by
  simpa [ipZ, smulZ] using ipH_smul_left H (m : ℝ) (castR x) (castR y)

lemma ipZ_smulZ_right {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (m : ℕ) (x y : ZVec s) :
    ipZ H x (smulZ m y) = (m : ℝ) * ipZ H x y := by
  simpa [ipZ, smulZ] using ipH_smul_right H (m : ℝ) (castR x) (castR y)

end VoronoiHalving6sFullLean4
