import SiegelGeomP1.MobiusCancellation

/-!
# Operator-Norm Bridge for `SiegelGeomP1`

This module identifies the local definitions `SiegelGeomP1.opNorm2C` and
`SiegelGeomP1.opNorm2R` with

* Mathlib's scoped matrix L2 operator norm `‖·‖` from `Matrix.Norms.L2Operator`,
* the operator norm of the continuous linear map
  `(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap`, and
* the operator norm of the bundled star-algebra equivalence
  `Matrix.toEuclideanCLM (𝕜 := 𝕜) A` in the square case.

It also records variational (`le_iff`, `sInf`, `sSup_unitBall`, `mulVec_le`),
algebraic/C*-algebraic (`zero`, `add_le`, `smul`, `neg`, `mul_le`, `conjTranspose`,
`conjTranspose_mul_self`, `diagonal`, `one`, entry bounds, Frobenius bound), and
real-to-complexification (`opNorm2C_ofReal_eq_opNorm2R`) characterizations.

The following declarations are already provided by
`SiegelGeomP1.MobiusCancellation` and are therefore reused rather than redeclared:
`opNorm2C_nonneg`, `opNorm2R_nonneg`, `opNorm2C_add_le`, `opNorm2R_add_le`,
`opNorm2C_mul_le`, `opNorm2R_mul_le`, `opNorm2C_conjTranspose`, `opNorm2R_transpose`,
`opNorm2C_zero`, `opNorm2C_le_frobenius`, `opNorm2R_le_frobenius`.
-/

namespace SiegelGeomP1

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ## 1. Definitional and scoped-instance bridges -/

/-- `opNorm2C` coincides with Mathlib's scoped L2 matrix operator norm on `ℂ`. -/
lemma opNorm2C_eq_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm2C A = ‖A‖ := by
  rw [opNorm2C, Matrix.l2_opNorm_def]
  rfl

/-- `opNorm2R` coincides with Mathlib's scoped L2 matrix operator norm on `ℝ`. -/
lemma opNorm2R_eq_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm2R A = ‖A‖ := by
  rw [opNorm2R, Matrix.l2_opNorm_def]
  rfl

/-- `opNorm2C` is the operator norm of the continuous linear map `toEuclideanLin`. -/
lemma opNorm2C_eq_toEuclideanLin_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm2C A = ‖(Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap‖ := rfl

/-- `opNorm2R` is the operator norm of the continuous linear map `toEuclideanLin`. -/
lemma opNorm2R_eq_toEuclideanLin_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm2R A = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ := rfl

/-- In the square case, `opNorm2C` is the operator norm of `Matrix.toEuclideanCLM`. -/
lemma opNorm2C_eq_toEuclideanCLM_norm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    opNorm2C A = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  rw [opNorm2C_eq_l2OpNorm, ← Matrix.l2_opNorm_toEuclideanCLM]

/-- In the square case, `opNorm2R` is the operator norm of `Matrix.toEuclideanCLM`. -/
lemma opNorm2R_eq_toEuclideanCLM_norm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    opNorm2R A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  rw [opNorm2R_eq_l2OpNorm, ← Matrix.l2_opNorm_toEuclideanCLM]

/-! ## 2. Variational and operator-action characterizations -/

/-- Action bound for complex matrices on Euclidean space. -/
lemma opNorm2C_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x)‖ ≤ opNorm2C A * ‖x‖ := by
  rw [opNorm2C_eq_l2OpNorm]
  exact Matrix.l2_opNorm_mulVec A x

/-- Action bound for real matrices on Euclidean space. -/
lemma opNorm2R_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ≤ opNorm2R A * ‖x‖ := by
  rw [opNorm2R_eq_l2OpNorm]
  exact Matrix.l2_opNorm_mulVec A x

/-- Variational characterization of `opNorm2C` as the least nonnegative action bound. -/
lemma opNorm2C_le_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c) :
    opNorm2C A ≤ c ↔ ∀ x : EuclideanSpace ℂ n,
      ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x)‖ ≤ c * ‖x‖ := by
  rw [opNorm2C_eq_toEuclideanLin_opNorm]
  rw [ContinuousLinearMap.opNorm_le_iff hc]
  exact forall_congr' fun x => Iff.rfl

/-- Variational characterization of `opNorm2R` as the least nonnegative action bound. -/
lemma opNorm2R_le_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    opNorm2R A ≤ c ↔ ∀ x : EuclideanSpace ℝ n,
      ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ≤ c * ‖x‖ := by
  rw [opNorm2R_eq_toEuclideanLin_opNorm]
  rw [ContinuousLinearMap.opNorm_le_iff hc]
  exact forall_congr' fun x => Iff.rfl

/-- `opNorm2C` as the infimum of all nonnegative action bounds (`ContinuousLinearMap.norm_def`). -/
lemma opNorm2C_eq_sInf {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    opNorm2C A = sInf {c : ℝ | 0 ≤ c ∧ ∀ x : EuclideanSpace ℂ n,
      ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x)‖ ≤ c * ‖x‖} := by
  rw [opNorm2C]
  change ‖(Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap‖ = _
  rw [ContinuousLinearMap.norm_def]
  rfl

/-- `opNorm2R` as the infimum of all nonnegative action bounds (`ContinuousLinearMap.norm_def`). -/
lemma opNorm2R_eq_sInf {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    opNorm2R A = sInf {c : ℝ | 0 ≤ c ∧ ∀ x : EuclideanSpace ℝ n,
      ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ≤ c * ‖x‖} := by
  rw [opNorm2R]
  change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ = _
  rw [ContinuousLinearMap.norm_def]
  rfl

/-- `opNorm2C` as the supremum of the action norms over the closed unit ball. -/
lemma opNorm2C_eq_sSup_unitBall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    opNorm2C A = sSup ((fun x : EuclideanSpace ℂ n =>
      ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x)‖) '' Metric.closedBall 0 1) := by
  rw [opNorm2C]
  change _ = sSup ((fun x : EuclideanSpace ℂ n =>
    ‖(Matrix.toEuclideanLin (𝕜 := ℂ) A) x‖) '' Metric.closedBall 0 1)
  exact (ContinuousLinearMap.sSup_unitClosedBall_eq_norm _).symm

/-- `opNorm2R` as the supremum of the action norms over the closed unit ball. -/
lemma opNorm2R_eq_sSup_unitBall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    opNorm2R A = sSup ((fun x : EuclideanSpace ℝ n =>
      ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖) '' Metric.closedBall 0 1) := by
  rw [opNorm2R]
  change _ = sSup ((fun x : EuclideanSpace ℝ n =>
    ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖) '' Metric.closedBall 0 1)
  exact (ContinuousLinearMap.sSup_unitClosedBall_eq_norm _).symm

/-! ## 3. Algebraic, C*-algebra, and real-to-complexification bridges -/

/-- The zero real matrix has zero operator norm. -/
lemma opNorm2R_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    opNorm2R (0 : Matrix m n ℝ) = 0 := by
  rw [opNorm2R_eq_l2OpNorm, norm_zero]

/-- `opNorm2C A = 0` iff `A = 0`. -/
lemma opNorm2C_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm2C A = 0 ↔ A = 0 := by
  rw [opNorm2C_eq_l2OpNorm, norm_eq_zero]

/-- `opNorm2R A = 0` iff `A = 0`. -/
lemma opNorm2R_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm2R A = 0 ↔ A = 0 := by
  rw [opNorm2R_eq_l2OpNorm, norm_eq_zero]

/-- Homogeneity of `opNorm2C` under complex scalars. -/
lemma opNorm2C_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix m n ℂ) :
    opNorm2C (c • A) = ‖c‖ * opNorm2C A := by
  rw [opNorm2C_eq_l2OpNorm, opNorm2C_eq_l2OpNorm, norm_smul]

/-- Homogeneity of `opNorm2R` under real scalars. -/
lemma opNorm2R_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) :
    opNorm2R (c • A) = ‖c‖ * opNorm2R A := by
  rw [opNorm2R_eq_l2OpNorm, opNorm2R_eq_l2OpNorm, norm_smul]

/-- Negation invariance of `opNorm2C`. -/
lemma opNorm2C_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm2C (-A) = opNorm2C A := by
  rw [opNorm2C_eq_l2OpNorm, opNorm2C_eq_l2OpNorm, norm_neg]

/-- Negation invariance of `opNorm2R`. -/
lemma opNorm2R_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm2R (-A) = opNorm2R A := by
  rw [opNorm2R_eq_l2OpNorm, opNorm2R_eq_l2OpNorm, norm_neg]

/-- C*-identity for complex matrices: `‖Aᴴ A‖₂ = ‖A‖₂²`. -/
lemma opNorm2C_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm2C (Aᴴ * A) = (opNorm2C A) ^ 2 := by
  rw [opNorm2C_eq_l2OpNorm, opNorm2C_eq_l2OpNorm, Matrix.l2_opNorm_conjTranspose_mul_self]
  ring

/-- Real C*-identity: `‖Aᵀ A‖₂ = ‖A‖₂²`. -/
lemma opNorm2R_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm2R (Aᵀ * A) = (opNorm2R A) ^ 2 := by
  rw [opNorm2R_eq_l2OpNorm, opNorm2R_eq_l2OpNorm]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (𝕜 := ℝ) A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [h, sq]

/-- The 2-operator norm of a complex diagonal matrix is the sup norm of its entries. -/
lemma opNorm2C_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    opNorm2C (Matrix.diagonal v) = ‖v‖ := by
  rw [opNorm2C_eq_l2OpNorm]
  exact Matrix.l2_opNorm_diagonal v

/-- The 2-operator norm of a real diagonal matrix is the sup norm of its entries. -/
lemma opNorm2R_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    opNorm2R (Matrix.diagonal v) = ‖v‖ := by
  rw [opNorm2R_eq_l2OpNorm]
  exact Matrix.l2_opNorm_diagonal v

/-- The complex identity matrix has 2-operator norm `1` when the index is nonempty. -/
lemma opNorm2C_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    opNorm2C (1 : Matrix n n ℂ) = 1 := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (1 : Matrix n n ℂ)).toContinuousLinearMap
  have hT : opNorm2C (1 : Matrix n n ℂ) = ‖T‖ := rfl
  rw [hT]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) ?_
    intro x
    have hx : T x = x := by
      apply WithLp.ofLp_injective 2
      funext i
      simp [T, Matrix.toEuclideanLin]
    rw [hx, one_mul]
  · obtain ⟨i⟩ := ‹Nonempty n›
    let x : EuclideanSpace ℂ n := EuclideanSpace.single i (1 : ℂ)
    have hTx : T x = x := by
      apply WithLp.ofLp_injective 2
      funext k
      simp [T, x, Matrix.toEuclideanLin]
    have hxnorm : ‖x‖ = 1 := by simp [x]
    have hle := ContinuousLinearMap.le_opNorm T x
    rw [hTx, hxnorm, mul_one] at hle
    change 1 ≤ ‖T‖
    exact hle

/-- The real identity matrix has 2-operator norm `1` when the index is nonempty.

The name `opNorm2R_one` is already used in `SiegelGeomP1.MobiusCancellation` for the
specialized shape `Fin s ⊕ Fin s`, so this general `[Nonempty n]` version carries the
suffix `_nonempty`. -/
lemma opNorm2R_one_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    opNorm2R (1 : Matrix n n ℝ) = 1 := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (1 : Matrix n n ℝ)).toContinuousLinearMap
  have hT : opNorm2R (1 : Matrix n n ℝ) = ‖T‖ := rfl
  rw [hT]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) ?_
    intro x
    have hx : T x = x := by
      apply WithLp.ofLp_injective 2
      funext i
      simp [T, Matrix.toEuclideanLin]
    rw [hx, one_mul]
  · obtain ⟨i⟩ := ‹Nonempty n›
    let x : EuclideanSpace ℝ n := EuclideanSpace.single i (1 : ℝ)
    have hTx : T x = x := by
      apply WithLp.ofLp_injective 2
      funext k
      simp [T, x, Matrix.toEuclideanLin]
    have hxnorm : ‖x‖ = 1 := by simp [x]
    have hle := ContinuousLinearMap.le_opNorm T x
    rw [hTx, hxnorm, mul_one] at hle
    change 1 ≤ ‖T‖
    exact hle

/-- Every matrix entry of a complex matrix is bounded by its 2-operator norm. -/
lemma entry_norm_le_opNorm2C {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ opNorm2C A := by
  classical
  exact norm_entry_le_opNorm2C A i j

/-- Every matrix entry of a real matrix is bounded by its 2-operator norm. -/
lemma entry_norm_le_opNorm2R {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : ‖A i j‖ ≤ opNorm2R A := by
  classical
  exact norm_entry_le_opNorm2R A i j

/-- Complexification preserves the 2-operator norm of a real matrix. -/
lemma opNorm2C_ofReal_eq_opNorm2R {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm2C (A.map Complex.ofReal) = opNorm2R A := by
  rw [show A.map Complex.ofReal = realToComplex A from rfl]
  exact opNorm2_realToComplex A

end SiegelGeomP1
