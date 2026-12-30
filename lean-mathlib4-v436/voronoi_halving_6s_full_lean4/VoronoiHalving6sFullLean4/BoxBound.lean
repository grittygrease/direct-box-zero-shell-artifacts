import VoronoiHalving6sFullLean4.VoronoiDefs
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-!
# Explicit box bound with coefficient `16`

For any positive-definite Gram matrix `G : Matrix (Fin s) (Fin s) ℝ`, we define

* `matAbsSum G = ∑ i, ∑ j, |G i j|`,
* `invDiagSum G = ∑ i, (G⁻¹) i i`,
* `boxRadius G = ⌈16 * (matAbsSum G * invDiagSum G + 1)⌉`.

We prove the ellipsoid coordinate bound `(x i)^2 ≤ (G⁻¹ i i) * qZ G x` and deduce that
every `m`-coset minimum of `qZ G` for `m ≤ 8` lies inside the explicit finite box
`[-boxRadius G, boxRadius G]^s` (with the constant `16` of the specification).
-/

namespace VoronoiHalving6sFullLean4

open scoped BigOperators
open Matrix

noncomputable section

/-- Sum of absolute values of all matrix entries. -/
def matAbsSum {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, |G i j|

/-- Sum of diagonal entries of the inverse matrix. -/
def invDiagSum {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  ∑ i : Fin s, G⁻¹ i i

/-- Explicit box radius with coefficient `16`. -/
def boxRadius {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : ℕ :=
  Nat.ceil (16 * (matAbsSum G * invDiagSum G + 1))

lemma matAbsSum_nonneg {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    0 ≤ matAbsSum G :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (G i j)

lemma invDiagSum_pos {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (i0 : Fin s) :
    0 < invDiagSum G := by
  refine Finset.sum_pos' (fun i _ => le_of_lt (hG.inv.diag_pos)) ?_
  exact ⟨i0, Finset.mem_univ i0, hG.inv.diag_pos⟩

lemma invDiagSum_nonneg {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) :
    0 ≤ invDiagSum G := by
  exact Finset.sum_nonneg fun i _ => le_of_lt (hG.inv.diag_pos)

/-- **Ellipsoid coordinate bound** (exact `PosDef` Cauchy–Schwarz on `G⁻¹`):
for any positive-definite `G`, vector `v`, and coordinate `i`,
`(v i)^2 ≤ (vᵀ G v) * (G⁻¹ i i)`. -/
theorem ellipsoid_coord_bound {s : ℕ}
    {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (R : ℝ) (v : Fin s → ℝ)
    (hle : v ⬝ᵥ (G.mulVec v) ≤ R) (i : Fin s) :
    (v i) ^ 2 ≤ R * G⁻¹ i i := by
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hG.det_pos)
  have hGinv_pos : 0 < G⁻¹ i i := hG.inv.diag_pos
  set e : Fin s → ℝ := Pi.single i 1
  set w : Fin s → ℝ := G⁻¹.mulVec e
  set t : ℝ := v i / G⁻¹ i i
  have hnn : 0 ≤ (v - t • w) ⬝ᵥ (G.mulVec (v - t • w)) := by
    simpa [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (v - t • w)
  have hGw : G.mulVec w = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
  have hG_sym : Gᵀ = G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hve : v ⬝ᵥ e = v i := by
    simp [e, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hev : w ⬝ᵥ (G.mulVec v) = v i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_sym, dotProduct_comm, hGw]
    exact hve
  have hwe : w ⬝ᵥ e = G⁻¹ i i := by
    simp [w, e, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hexp : (v - t • w) ⬝ᵥ (G.mulVec (v - t • w))
      = v ⬝ᵥ (G.mulVec v) - 2 * t * v i + t ^ 2 * G⁻¹ i i := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hGw, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      hve, hev, hwe]
    simp only [smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hsimp : -2 * t * v i + t ^ 2 * G⁻¹ i i = -(v i) ^ 2 / G⁻¹ i i := by
    dsimp [t]
    field_simp [ne_of_gt hGinv_pos]
    ring
  have hbound : (v i) ^ 2 / G⁻¹ i i ≤ v ⬝ᵥ (G.mulVec v) := by
    rw [neg_div] at hsimp; linarith
  have := mul_le_mul_of_nonneg_right (le_trans hbound hle) (le_of_lt hGinv_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt hGinv_pos)] at this

/-- Coordinate bound on integer vectors in terms of `invDiagSum G`. -/
lemma coord_sq_le_invDiagSum {s : ℕ}
    {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (x : ZVec s) (i : Fin s) :
    ((x i : ℝ)) ^ 2 ≤ invDiagSum G * qZ G x := by
  have hq0 : 0 ≤ qZ G x := by
    simpa [qZ, qfR] using
      hG.posSemidef.dotProduct_mulVec_nonneg (castR x)
  have h1 : ((x i : ℝ)) ^ 2 ≤ qZ G x * (G⁻¹ i i) := by
    exact ellipsoid_coord_bound hG (qZ G x) (castR x) le_rfl i
  have hdiag_le : G⁻¹ i i ≤ invDiagSum G := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin s)), 0 ≤ G⁻¹ j j :=
      fun j _ => le_of_lt (hG.inv.diag_pos)
    have h := Finset.single_le_sum (f := fun j : Fin s => G⁻¹ j j) hnonneg
      (Finset.mem_univ i)
    unfold invDiagSum
    exact h
  calc ((x i : ℝ)) ^ 2 ≤ qZ G x * (G⁻¹ i i) := h1
    _ ≤ qZ G x * invDiagSum G := mul_le_mul_of_nonneg_left hdiag_le hq0
    _ = invDiagSum G * qZ G x := by ring

/-- Entrywise absolute-sum upper bound for `qZ`. -/
lemma qZ_le_matAbsSum {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (x : ZVec s) (σ : ℝ)
    (hσ0 : 0 ≤ σ) (hx : ∀ i : Fin s, |(x i : ℝ)| ≤ σ) :
    qZ G x ≤ matAbsSum G * σ ^ 2 := by
  rw [qZ_def]
  have hterm : ∀ i j : Fin s, (x i : ℝ) * G i j * (x j : ℝ) ≤ |G i j| * σ ^ 2 := by
    intro i j
    calc (x i : ℝ) * G i j * (x j : ℝ)
        ≤ |(x i : ℝ) * G i j * (x j : ℝ)| := le_abs_self _
      _ = |(x i : ℝ)| * |G i j| * |(x j : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ σ * |G i j| * σ := by
            have hGij : 0 ≤ |G i j| := abs_nonneg _
            have h1 : |(x i : ℝ)| * |G i j| ≤ σ * |G i j| :=
              mul_le_mul_of_nonneg_right (hx i) hGij
            exact mul_le_mul h1 (hx j) (abs_nonneg _) (mul_nonneg hσ0 hGij)
      _ = |G i j| * σ ^ 2 := by ring
  calc ∑ i : Fin s, ∑ j : Fin s, (x i : ℝ) * G i j * (x j : ℝ)
      ≤ ∑ i : Fin s, ∑ j : Fin s, |G i j| * σ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = matAbsSum G * σ ^ 2 := by
        unfold matAbsSum
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

/-- Rounding an integer vector modulo `m > 0` to a nonnegative remainder vector. -/
lemma exists_round_mod {s : ℕ} {m : ℕ} (hm : 0 < m) (x : ZVec s) :
    ∃ y z : ZVec s, (∀ i, 0 ≤ y i ∧ y i < (m : ℤ)) ∧ x = y + smulZ m z := by
  let y : ZVec s := fun i => x i % (m : ℤ)
  let z : ZVec s := fun i => x i / (m : ℤ)
  refine ⟨y, z, ?_, ?_⟩
  · intro i
    exact ⟨Int.emod_nonneg (x i) (by exact_mod_cast hm.ne'), Int.emod_lt_of_pos (x i) (by exact_mod_cast hm)⟩
  · ext i
    have h := Int.emod_add_ediv_mul (x i) (m : ℤ)
    simp only [y, z, Pi.add_apply, smulZ]
    linarith

/-- **Explicit box bound**: every `m`-coset minimum of `qZ G` for `0 < m ≤ 8` lies in
`[-boxRadius G, boxRadius G]^s`. -/
theorem isMinMod_box_le {s : ℕ}
    {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) {m : ℕ} (hm : 0 < m) (hm8 : m ≤ 8)
    {x : ZVec s} (hx : IsMinMod G m x) :
    x ∈ box (boxRadius G) := by
  rw [mem_box]
  intro i
  obtain ⟨y, z, hyrange, hxz⟩ := exists_round_mod hm x
  have hy8 : ∀ j : Fin s, |(y j : ℝ)| ≤ 8 := by
    intro j
    have h0 := (hyrange j).1
    have hlt := (hyrange j).2
    have hlt' : y j ≤ (8 : ℤ) := by
      have : y j ≤ (m : ℤ) - 1 := by linarith
      have : (m : ℤ) ≤ 8 := by exact_mod_cast hm8
      linarith
    have h0' : 0 ≤ y j := h0
    rw [abs_of_nonneg (by exact_mod_cast h0' : (0 : ℝ) ≤ (y j : ℝ))]
    exact_mod_cast hlt'
  have hqy : qZ G y ≤ matAbsSum G * 8 ^ 2 :=
    qZ_le_matAbsSum G y 8 (by norm_num) hy8
  have hqxy : qZ G x ≤ qZ G y := by
    have hcomp : qZ G x ≤ qZ G (x + smulZ m (-z)) := hx (-z)
    have harg : x + smulZ m (-z) = y := by
      ext j
      have hxzj : x j = y j + (m : ℤ) * z j := by
        simpa [smulZ] using congr_fun hxz j
      have h1 : (x + smulZ m (-z)) j = x j + (m : ℤ) * (-z j) := rfl
      have h2 : (m : ℤ) * (-z j) = -((m : ℤ) * z j) := by ring
      rw [h1, h2]
      linarith [hxzj]
    rwa [harg] at hcomp
  have hq64 : qZ G x ≤ matAbsSum G * 64 := by
    have : matAbsSum G * 8 ^ 2 = matAbsSum G * 64 := by norm_num
    linarith [hqy, hqxy, this]
  have hcoord := coord_sq_le_invDiagSum hG x i
  have hDnonneg : 0 ≤ invDiagSum G := invDiagSum_nonneg hG
  have hSnonneg : 0 ≤ matAbsSum G := matAbsSum_nonneg G
  have hsq : ((x i : ℝ)) ^ 2 ≤ 64 * (matAbsSum G * invDiagSum G) := by
    calc ((x i : ℝ)) ^ 2 ≤ invDiagSum G * qZ G x := hcoord
      _ ≤ invDiagSum G * (matAbsSum G * 64) :=
          mul_le_mul_of_nonneg_left hq64 hDnonneg
      _ = 64 * (matAbsSum G * invDiagSum G) := by ring
  have hceil : 16 * (matAbsSum G * invDiagSum G + 1) ≤ ((boxRadius G : ℕ) : ℝ) := by
    simpa [boxRadius] using Nat.le_ceil (16 * (matAbsSum G * invDiagSum G + 1))
  have hA : 0 ≤ matAbsSum G * invDiagSum G := mul_nonneg hSnonneg hDnonneg
  have hR16 : (16 : ℝ) ≤ (boxRadius G : ℕ) := by
    have : 16 ≤ 16 * (matAbsSum G * invDiagSum G + 1) := by nlinarith
    linarith
  have hMsq : 64 * (matAbsSum G * invDiagSum G) ≤ ((boxRadius G : ℕ) : ℝ) ^ 2 := by
    have hprod : matAbsSum G * invDiagSum G ≤ ((boxRadius G : ℕ) : ℝ) / 16 := by linarith
    nlinarith [hprod, hA, hR16]
  have hsqR : ((x i : ℝ)) ^ 2 ≤ ((boxRadius G : ℕ) : ℝ) ^ 2 := hsq.trans hMsq
  have hRnonneg : 0 ≤ ((boxRadius G : ℕ) : ℝ) := by positivity
  have habsR : |(x i : ℝ)| ≤ ((boxRadius G : ℕ) : ℝ) := by
    have h := sq_le_sq.mp hsqR
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((boxRadius G : ℕ) : ℝ))] at h
  have hbound := abs_le.mp habsR
  have hl : -(boxRadius G : ℤ) ≤ x i := by exact_mod_cast hbound.1
  have hr : x i ≤ (boxRadius G : ℤ) := by exact_mod_cast hbound.2
  exact abs_le.mpr ⟨hl, hr⟩

/-! ## Monotonicity of the box and perturbative box bounds for `G + ε • D` -/

lemma box_mono {s M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {x : ZVec s}
    (hx : x ∈ box (s := s) M₁) : x ∈ box (s := s) M₂ := by
  rw [mem_box] at hx ⊢
  intro i
  exact le_trans (hx i) (by exact_mod_cast h)

lemma qZ_add_smul {s : ℕ} (G D : Matrix (Fin s) (Fin s) ℝ) (ε : ℝ) (x : ZVec s) :
    qZ (G + ε • D) x = qZ G x + ε * qZ D x := by
  rw [qZ_def, qZ_def, qZ_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma inv_diag_le_of_posDef_add {s : ℕ}
    {G D : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (hD : D.PosDef)
    {ε : ℝ} (hε : 0 < ε) (i : Fin s) :
    (G + ε • D)⁻¹ i i ≤ G⁻¹ i i := by
  have hHerm : (G + ε • D).IsHermitian :=
    hG.isHermitian.add (hD.isHermitian.smul (by simp [IsSelfAdjoint]))
  have hH : (G + ε • D).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
    intro v hv
    have hstar : star v = v := by funext j; simp
    rw [hstar, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hGv : 0 < v ⬝ᵥ (G.mulVec v) := by
      simpa [hstar] using hG.dotProduct_mulVec_pos hv
    have hDv : 0 < v ⬝ᵥ (D.mulVec v) := by
      simpa [hstar] using hD.dotProduct_mulVec_pos hv
    have hprod : 0 < ε * (v ⬝ᵥ (D.mulVec v)) := mul_pos hε hDv
    linarith
  have hH_unit : IsUnit (G + ε • D).det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  set e : Fin s → ℝ := Pi.single i 1
  set w : Fin s → ℝ := (G + ε • D)⁻¹.mulVec e
  have hwi : w i = (G + ε • D)⁻¹ i i := by
    simp [w, e]
  have hHw : (G + ε • D).mulVec w = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G + ε • D) hH_unit,
      Matrix.one_mulVec]
  have hwHw : w ⬝ᵥ ((G + ε • D).mulVec w) = (G + ε • D)⁻¹ i i := by
    rw [hHw]
    simp [e, dotProduct, Pi.single_apply, Finset.sum_ite_eq', hwi]
  have hwGw_le : w ⬝ᵥ (G.mulVec w) ≤ (G + ε • D)⁻¹ i i := by
    have hDnn : 0 ≤ w ⬝ᵥ (D.mulVec w) := by
      simpa [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg w
    have hεDnn : 0 ≤ ε * (w ⬝ᵥ (D.mulVec w)) := mul_nonneg (le_of_lt hε) hDnn
    have hexp : w ⬝ᵥ ((G + ε • D).mulVec w) =
        w ⬝ᵥ (G.mulVec w) + ε * (w ⬝ᵥ (D.mulVec w)) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [hwHw, hexp, hεDnn]
  have hcb := ellipsoid_coord_bound hG ((G + ε • D)⁻¹ i i) w hwGw_le i
  rw [hwi] at hcb
  have hpos : 0 < (G + ε • D)⁻¹ i i := hH.inv.diag_pos
  nlinarith [hcb, hpos]

lemma invDiagSum_add_le {s : ℕ} {G D : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) (hD : D.PosDef) {ε : ℝ} (hε : 0 < ε) :
    invDiagSum (G + ε • D) ≤ invDiagSum G :=
  Finset.sum_le_sum fun i _ => inv_diag_le_of_posDef_add hG hD hε i

lemma matAbsSum_add_le {s : ℕ} (G D : Matrix (Fin s) (Fin s) ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    matAbsSum (G + ε • D) ≤ matAbsSum G + ε * matAbsSum D := by
  unfold matAbsSum
  calc ∑ i : Fin s, ∑ j : Fin s, |(G + ε • D) i j|
      ≤ ∑ i : Fin s, ∑ j : Fin s, (|G i j| + ε * |D i j|) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc |G i j + ε * D i j|
            ≤ |G i j| + |ε * D i j| := abs_add_le _ _
          _ = |G i j| + ε * |D i j| := by rw [abs_mul, abs_of_nonneg hε]
    _ = (∑ i : Fin s, ∑ j : Fin s, |G i j|) +
        ε * (∑ i : Fin s, ∑ j : Fin s, |D i j|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

noncomputable def epsBoxOf {s : ℕ} (G D : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  1 / (16 * (matAbsSum D * invDiagSum G + 1))

theorem boxRadius_add_le {s : ℕ} {G D : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) (hD : D.PosDef) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsBoxOf G D) :
    boxRadius (G + ε • D) ≤ boxRadius G + 1 := by
  unfold boxRadius
  refine Nat.ceil_le.mpr ?_
  have hHerm : (G + ε • D).IsHermitian :=
    hG.isHermitian.add (hD.isHermitian.smul (by simp [IsSelfAdjoint]))
  have hH : (G + ε • D).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
    intro v hv
    have hstar : star v = v := by funext j; simp
    rw [hstar, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hGv : 0 < v ⬝ᵥ (G.mulVec v) := by
      simpa [hstar] using hG.dotProduct_mulVec_pos hv
    have hDv : 0 < v ⬝ᵥ (D.mulVec v) := by
      simpa [hstar] using hD.dotProduct_mulVec_pos hv
    linarith [mul_pos hε0 hDv]
  have hDG_nn : 0 ≤ invDiagSum G := invDiagSum_nonneg hG
  have hSD_nn : 0 ≤ matAbsSum D := matAbsSum_nonneg D
  have hSH_nn : 0 ≤ matAbsSum (G + ε • D) := matAbsSum_nonneg (G + ε • D)
  have hDle : invDiagSum (G + ε • D) ≤ invDiagSum G := invDiagSum_add_le hG hD hε0
  have hSle : matAbsSum (G + ε • D) ≤ matAbsSum G + ε * matAbsSum D :=
    matAbsSum_add_le G D (le_of_lt hε0)
  have hprod : matAbsSum (G + ε • D) * invDiagSum (G + ε • D) ≤
      matAbsSum G * invDiagSum G + ε * (matAbsSum D * invDiagSum G) := by
    calc matAbsSum (G + ε • D) * invDiagSum (G + ε • D)
        ≤ matAbsSum (G + ε • D) * invDiagSum G := mul_le_mul_of_nonneg_left hDle hSH_nn
      _ ≤ (matAbsSum G + ε * matAbsSum D) * invDiagSum G :=
          mul_le_mul_of_nonneg_right hSle hDG_nn
      _ = matAbsSum G * invDiagSum G + ε * (matAbsSum D * invDiagSum G) := by ring
  have hden_pos : 0 < 16 * (matAbsSum D * invDiagSum G + 1) := by positivity
  have hmul : 16 * ε * (matAbsSum D * invDiagSum G + 1) < 1 := by
    unfold epsBoxOf at hε
    have := (lt_div_iff₀ hden_pos).mp hε
    linarith
  have hterm : 16 * ε * (matAbsSum D * invDiagSum G) ≤ 1 := by nlinarith [hε0, hmul]
  have hceil : 16 * (matAbsSum G * invDiagSum G + 1) ≤
      (Nat.ceil (16 * (matAbsSum G * invDiagSum G + 1)) : ℝ) :=
    Nat.le_ceil _
  push_cast
  linarith [hprod, hterm, hceil]

/-! ## Tight box-membership for `G + ε • D` with `boxRadius G ≤ M` -/

noncomputable def epsBoxTightOf {s : ℕ} (G D : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  1 / (1 + matAbsSum D * invDiagSum G)

theorem isMinMod_add_mem_box_of_boxRadius_le {s : ℕ}
    {G D : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (hD : D.PosDef)
    {M : ℕ} (hM : boxRadius G ≤ M) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < epsBoxTightOf G D)
    {m : ℕ} (hm : 0 < m) (hm8 : m ≤ 8)
    {x : ZVec s} (hx : IsMinMod (G + ε • D) m x) :
    x ∈ box (s := s) M := by
  refine box_mono (x := x) hM ?_
  rw [mem_box]
  intro i
  obtain ⟨y, z, hyrange, hxz⟩ := exists_round_mod hm x
  have hy8 : ∀ j : Fin s, |(y j : ℝ)| ≤ 8 := by
    intro j
    have h0 := (hyrange j).1
    have hlt := (hyrange j).2
    have hlt' : y j ≤ (8 : ℤ) := by
      have : y j ≤ (m : ℤ) - 1 := by linarith
      have : (m : ℤ) ≤ 8 := by exact_mod_cast hm8
      linarith
    rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ (y j : ℝ))]
    exact_mod_cast hlt'
  have hqyG : qZ G y ≤ matAbsSum G * 64 := by
    have h := qZ_le_matAbsSum G y 8 (by norm_num) hy8
    have : matAbsSum G * 8 ^ 2 = matAbsSum G * 64 := by norm_num
    linarith
  have hqyD : qZ D y ≤ matAbsSum D * 64 := by
    have h := qZ_le_matAbsSum D y 8 (by norm_num) hy8
    have : matAbsSum D * 8 ^ 2 = matAbsSum D * 64 := by norm_num
    linarith
  have hqxy : qZ (G + ε • D) x ≤ qZ (G + ε • D) y := by
    have hcomp := hx (-z)
    have harg : x + smulZ m (-z) = y := by
      ext j
      have hxzj : x j = y j + (m : ℤ) * z j := by simpa [smulZ] using congr_fun hxz j
      change x j + (m : ℤ) * (-z j) = y j; linarith
    rwa [harg] at hcomp
  have hqadd : ∀ v : ZVec s, qZ (G + ε • D) v = qZ G v + ε * qZ D v :=
    fun v => qZ_add_smul G D ε v
  have hqDx_nn : 0 ≤ qZ D x := by
    simpa [qZ, qfR] using hD.posSemidef.dotProduct_mulVec_nonneg (castR x)
  have hqGx_le : qZ G x ≤ 64 * (matAbsSum G + ε * matAbsSum D) := by
    rw [hqadd x, hqadd y] at hqxy
    have hεDx : 0 ≤ ε * qZ D x := mul_nonneg (le_of_lt hε0) hqDx_nn
    have hεDy : ε * qZ D y ≤ ε * (matAbsSum D * 64) :=
      mul_le_mul_of_nonneg_left hqyD (le_of_lt hε0)
    linarith
  have hDnn : 0 ≤ invDiagSum G := invDiagSum_nonneg hG
  have hSnn : 0 ≤ matAbsSum G := matAbsSum_nonneg G
  have hSDnn : 0 ≤ matAbsSum D := matAbsSum_nonneg D
  have hden_pos : 0 < 1 + matAbsSum D * invDiagSum G := by positivity
  have hεbound : ε * (matAbsSum D * invDiagSum G) ≤ 1 := by
    unfold epsBoxTightOf at hε
    have h1 := (lt_div_iff₀ hden_pos).mp hε
    nlinarith [hε0, h1]
  have hsq : ((x i : ℝ)) ^ 2 ≤ 64 * (matAbsSum G * invDiagSum G + 1) := by
    calc ((x i : ℝ)) ^ 2 ≤ invDiagSum G * qZ G x := coord_sq_le_invDiagSum hG x i
      _ ≤ invDiagSum G * (64 * (matAbsSum G + ε * matAbsSum D)) :=
          mul_le_mul_of_nonneg_left hqGx_le hDnn
      _ = 64 * (matAbsSum G * invDiagSum G + ε * (matAbsSum D * invDiagSum G)) := by ring
      _ ≤ 64 * (matAbsSum G * invDiagSum G + 1) := by linarith
  have hceil : 16 * (matAbsSum G * invDiagSum G + 1) ≤ ((boxRadius G : ℕ) : ℝ) := by
    simpa [boxRadius] using Nat.le_ceil (16 * (matAbsSum G * invDiagSum G + 1))
  have hA : 0 ≤ matAbsSum G * invDiagSum G := mul_nonneg hSnn hDnn
  have hR16 : (16 : ℝ) ≤ (boxRadius G : ℕ) := by linarith
  have hMsq : 64 * (matAbsSum G * invDiagSum G + 1) ≤ ((boxRadius G : ℕ) : ℝ) ^ 2 := by
    nlinarith [hceil, hR16, hA]
  have hsqR : ((x i : ℝ)) ^ 2 ≤ ((boxRadius G : ℕ) : ℝ) ^ 2 := hsq.trans hMsq
  have habsR : |(x i : ℝ)| ≤ ((boxRadius G : ℕ) : ℝ) := by
    have h := sq_le_sq.mp hsqR
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((boxRadius G : ℕ) : ℝ))] at h
  have hbound := abs_le.mp habsR
  exact abs_le.mpr ⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2⟩

end

end VoronoiHalving6sFullLean4
