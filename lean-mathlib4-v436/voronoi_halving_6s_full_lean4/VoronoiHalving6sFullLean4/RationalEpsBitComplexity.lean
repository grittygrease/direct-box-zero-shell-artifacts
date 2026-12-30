import VoronoiHalving6sFullLean4.ShiftCVP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Rational epsilon discretization and bit-level Dijkstra complexity

This file formalizes the rational perturbation `ε = 1 / denEps` and the
bit-level complexity bounds for flat mod-`3^s` Dijkstra on `Λ / 4Λ`.
-/

namespace VoronoiHalving6sFullLean4

open scoped BigOperators
open Matrix
open ShiftCVP

noncomputable section

/-! ## Rational Gram-matrix quantities and explicit epsilon -/

/-- Cast an integer matrix to `ℚ`. -/
def matZtoQ {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) : Matrix (Fin s) (Fin s) ℚ :=
  A.map (Int.castRingHom ℚ)

/-- Sum of diagonal entries of the inverse of `matZtoQ GZ`. -/
def invDiagSumQ {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) : ℚ :=
  ∑ i : Fin s, (matZtoQ GZ)⁻¹ i i

/-- Entrywise integer absolute-value sum of `GZ`. -/
def matAbsSumNat {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) : ℕ :=
  ∑ i : Fin s, ∑ j : Fin s, (GZ i j).natAbs

/-- Explicit rational box radius. -/
def boxRadiusQ {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) : ℕ :=
  Nat.ceil (16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1))

/-- Rational shift `q * boxRadiusQ GZ`. -/
def shiftMQ {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  q * boxRadiusQ GZ

/-- Entrywise integer absolute-value sum of `D2 s M`. -/
def matAbsSumD2 (s M : ℕ) : ℕ :=
  ∑ i : Fin s, ∑ j : Fin s, (D2 s M i j).natAbs

/-- Explicit denominator of the rational perturbation. -/
def denEps {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  let M := shiftMQ GZ q
  let A := matAbsSumD2 s M
  let I := Nat.ceil (invDiagSumQ GZ)
  4 * (A * M ^ 2 + A * I + 2)

/-- Explicit rational perturbation `ε = 1 / denEps`. -/
def epsRat {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℚ :=
  1 / (denEps GZ q : ℚ)

/-- Exact cast of `matZtoQ` to `ℝ` agrees with `matZtoR`. -/
lemma matZtoQ_cast {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) :
    (matZtoQ GZ).map (Rat.castHom ℝ) = matZtoR GZ := by
  ext i j
  simp [matZtoQ, matZtoR]

/-- Inversion commutes with casting an invertible rational matrix to `ℝ`. -/
lemma matZtoQ_inv_cast {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) :
    ((matZtoQ GZ)⁻¹).map (Rat.castHom ℝ) = (matZtoR GZ)⁻¹ := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  let Q := matZtoQ GZ
  let R := matZtoR GZ
  have hRQ : Q.map f = R := matZtoQ_cast GZ
  have hdetQ : Q.det ≠ 0 := by
    intro h0
    have hmap : f Q.det = (Q.map f).det := RingHom.map_det f Q
    rw [h0, map_zero, hRQ] at hmap
    have hpos : 0 < R.det := hG.det_pos
    linarith
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdetQ
  have hmul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hunit
  have hmapmul : Q.map f * Q⁻¹.map f = 1 := by
    have h := (RingHom.mapMatrix f).map_mul Q Q⁻¹
    rw [hmul, map_one] at h
    simpa using h.symm
  rw [hRQ] at hmapmul
  exact (Matrix.inv_eq_right_inv hmapmul).symm

/-- Cast equality for `invDiagSumQ`. -/
lemma invDiagSumQ_cast {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) :
    ((invDiagSumQ GZ : ℚ) : ℝ) = invDiagSum (matZtoR GZ) := by
  have hinv := matZtoQ_inv_cast GZ hG
  have hEnt : ∀ i : Fin s, ((((matZtoQ GZ)⁻¹ i i : ℚ)) : ℝ) = (matZtoR GZ)⁻¹ i i := by
    intro i
    have h := congr_fun (congr_fun hinv i) i
    simpa using h
  unfold invDiagSumQ invDiagSum
  push_cast
  exact Finset.sum_congr rfl fun i _ => hEnt i

/-- Cast equality for the integer absolute-value sum. -/
lemma matAbsSumNat_cast {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) :
    ((matAbsSumNat GZ : ℕ) : ℝ) = matAbsSum (matZtoR GZ) := by
  unfold matAbsSumNat matAbsSum
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_natAbs, Int.cast_abs]
  rfl

/-- Cast equality for `boxRadiusQ`. -/
lemma boxRadiusQ_arg_cast {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) :
    ((16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) : ℚ) : ℝ)
      = 16 * (matAbsSum (matZtoR GZ) * invDiagSum (matZtoR GZ) + 1) := by
  have hS' : ((matAbsSumNat GZ : ℚ) : ℝ) = matAbsSum (matZtoR GZ) := by
    have hcast : ((matAbsSumNat GZ : ℚ) : ℝ) = ((matAbsSumNat GZ : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    exact matAbsSumNat_cast GZ
  calc ((16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) : ℚ) : ℝ)
      = 16 * (((matAbsSumNat GZ : ℚ) : ℝ) * ((invDiagSumQ GZ : ℚ) : ℝ) + 1) := by
        push_cast
        ring
    _ = 16 * (matAbsSum (matZtoR GZ) * invDiagSum (matZtoR GZ) + 1) := by
        rw [hS', invDiagSumQ_cast GZ hG]

lemma boxRadiusQ_eq {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) :
    boxRadiusQ GZ = boxRadius (matZtoR GZ) := by
  have harg := boxRadiusQ_arg_cast GZ hG
  unfold boxRadiusQ boxRadius
  apply le_antisymm
  · refine Nat.ceil_le.mpr ?_
    apply (Rat.cast_le_natCast (K := ℝ)).mp
    have hpoint :
        16 * (((matAbsSumNat GZ : ℚ) : ℝ) * ((invDiagSumQ GZ : ℚ) : ℝ) + 1)
          ≤ ((Nat.ceil
              (16 * (matAbsSum (matZtoR GZ) * invDiagSum (matZtoR GZ) + 1)) : ℕ) : ℝ) := by
      rw [show ((matAbsSumNat GZ : ℚ) : ℝ) = matAbsSum (matZtoR GZ) from by
            have hcast : ((matAbsSumNat GZ : ℚ) : ℝ) = ((matAbsSumNat GZ : ℕ) : ℝ) := by
              push_cast
              rfl
            rw [hcast]
            exact matAbsSumNat_cast GZ]
      rw [invDiagSumQ_cast GZ hG]
      exact Nat.le_ceil _
    calc ((16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) : ℚ) : ℝ)
        = 16 * (((matAbsSumNat GZ : ℚ) : ℝ) * ((invDiagSumQ GZ : ℚ) : ℝ) + 1) := by
            push_cast
            ring
      _ ≤ ((Nat.ceil
              (16 * (matAbsSum (matZtoR GZ) * invDiagSum (matZtoR GZ) + 1)) : ℕ) : ℝ) := hpoint
  · refine Nat.ceil_le.mpr ?_
    have hleQ : (16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) : ℚ)
        ≤ ((Nat.ceil
            (16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1)) : ℕ) : ℚ) :=
      Nat.le_ceil _
    have hleR : ((16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) : ℚ) : ℝ)
        ≤ ((Nat.ceil
            (16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1)) : ℕ) : ℝ) :=
      (Rat.cast_le_natCast).mpr hleQ
    calc (16 * (matAbsSum (matZtoR GZ) * invDiagSum (matZtoR GZ) + 1) : ℝ)
        = ((16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) : ℚ) : ℝ) := harg.symm
      _ ≤ ((Nat.ceil
              (16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1)) : ℕ) : ℝ) := hleR

/-- Cast equality for `shiftMQ`. -/
lemma shiftMQ_eq {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) :
    shiftMQ GZ q = shiftM (matZtoR GZ) q := by
  unfold shiftMQ shiftM
  rw [boxRadiusQ_eq GZ hG]

/-- Cast equality for `matAbsSumD2`. -/
lemma matAbsSumD2_cast (s M : ℕ) :
    (matAbsSumD2 s M : ℝ) = matAbsSum (D2R s M) := by
  unfold matAbsSumD2 matAbsSum
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_natAbs, Int.cast_abs]
  rfl

/-! ## Positivity and numerator/denominator facts -/

lemma denEps_ge_eight {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    8 ≤ denEps GZ q := by
  unfold denEps
  dsimp only
  have h1 : 0 ≤ matAbsSumD2 s (shiftMQ GZ q) * (shiftMQ GZ q) ^ 2 := Nat.zero_le _
  have h2 : 0 ≤ matAbsSumD2 s (shiftMQ GZ q) * Nat.ceil (invDiagSumQ GZ) := Nat.zero_le _
  omega

lemma denEps_pos {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    0 < denEps GZ q :=
  lt_of_lt_of_le (by norm_num) (denEps_ge_eight GZ q)

lemma epsRat_pos {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    0 < epsRat GZ q := by
  unfold epsRat
  exact div_pos one_pos (by exact_mod_cast denEps_pos GZ q)

lemma epsRat_cast_eq {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    ((epsRat GZ q : ℚ) : ℝ) = 1 / (denEps GZ q : ℝ) := by
  unfold epsRat
  push_cast
  ring

lemma epsRat_num_eq_one {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    (epsRat GZ q).num = 1 := by
  set d := denEps GZ q with hddef
  have hd : 0 < d := denEps_pos GZ q
  have hdiv : epsRat GZ q = Rat.divInt 1 (d : ℤ) := by
    unfold epsRat
    rw [← hddef]
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [hdiv, Rat.num_divInt]
  have hsign : (d : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hd)
  have hgcd : Int.gcd (d : ℤ) 1 = 1 := by
    rw [Int.gcd_eq_natAbs_right (one_dvd (d : ℤ))]
    norm_num
  rw [hsign, hgcd]
  norm_num

lemma epsRat_num_natAbs_eq_one {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    (epsRat GZ q).num.natAbs = 1 := by
  rw [epsRat_num_eq_one]
  rfl

lemma epsRat_den_eq {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    (epsRat GZ q).den = denEps GZ q := by
  set d := denEps GZ q with hddef
  have hd : 0 < d := denEps_pos GZ q
  have hne : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdiv : epsRat GZ q = Rat.divInt 1 (d : ℤ) := by
    unfold epsRat
    rw [← hddef]
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [hdiv, Rat.den_divInt]
  simp only [hne, ↓reduceIte]
  have hgcd : Int.gcd (d : ℤ) 1 = 1 := by
    rw [Int.gcd_eq_natAbs_right (one_dvd (d : ℤ))]
    norm_num
  rw [hgcd, Int.natAbs_natCast, Nat.div_one]

/-! ## Integer gaps and the rational epsilon bound -/

lemma one_le_minGap_int {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (M : ℕ) :
    1 ≤ minGap (matZtoR GZ) M := by
  classical
  unfold minGap
  split_ifs with hS
  · set vals := (GgapSet (matZtoR GZ) M).image
      (fun p => |qZ (matZtoR GZ) p.1 - qZ (matZtoR GZ) p.2|)
    have hmem : vals.min' (Finset.image_nonempty.mpr hS) ∈ vals := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hpval⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hne⟩
    have hdiff : qZ (matZtoR GZ) p.1 - qZ (matZtoR GZ) p.2
        = ((qZi GZ p.1 - qZi GZ p.2 : ℤ) : ℝ) := by
      rw [qZ_matZtoR_eq_intCast, qZ_matZtoR_eq_intCast, Int.cast_sub]
    have hneInt : qZi GZ p.1 - qZi GZ p.2 ≠ 0 := by
      intro h0
      apply hne
      have hzero : qZ (matZtoR GZ) p.1 - qZ (matZtoR GZ) p.2 = 0 := by
        rw [hdiff, h0]
        norm_num
      exact sub_eq_zero.mp hzero
    have h1 : (1 : ℝ) ≤ |qZ (matZtoR GZ) p.1 - qZ (matZtoR GZ) p.2| := by
      rw [hdiff, ← Int.cast_abs]
      have habs : (1 : ℤ) ≤ |qZi GZ p.1 - qZi GZ p.2| := Int.one_le_abs hneInt
      exact_mod_cast habs
    rw [← hpval]
    exact h1
  · norm_num

lemma Dmax_le_matAbsSum_mul_sq (s M : ℕ) :
    Dmax s M ≤ matAbsSum (D2R s M) * (M : ℝ) ^ 2 := by
  classical
  unfold Dmax
  rw [Finset.sup'_le_iff]
  intro p hp
  rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
  have hDpos : (D2R s M).PosDef := D2R_posDef s M
  have hBnonneg : 0 ≤ matAbsSum (D2R s M) * (M : ℝ) ^ 2 :=
    mul_nonneg (matAbsSum_nonneg (D2R s M)) (sq_nonneg _)
  have hqle : ∀ z : ZVec s, z ∈ box (s := s) M →
      qZ (D2R s M) z ≤ matAbsSum (D2R s M) * (M : ℝ) ^ 2 := by
    intro z hz
    have hzabs : ∀ i : Fin s, |(z i : ℝ)| ≤ (M : ℝ) := by
      intro i
      have h := (mem_box.mp hz) i
      have hcast : ((|z i| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
      rwa [Int.cast_abs] at hcast
    exact qZ_le_matAbsSum (D2R s M) z (M : ℝ) (by positivity) hzabs
  have hqxNonneg : 0 ≤ qZ (D2R s M) p.1 := qZ_nonneg hDpos p.1
  have hqyNonneg : 0 ≤ qZ (D2R s M) p.2 := qZ_nonneg hDpos p.2
  have hqx : qZ (D2R s M) p.1 ≤ matAbsSum (D2R s M) * (M : ℝ) ^ 2 := hqle p.1 hx
  have hqy : qZ (D2R s M) p.2 ≤ matAbsSum (D2R s M) * (M : ℝ) ^ 2 := hqle p.2 hy
  rw [Dgap]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma matAbsSum_matZtoR_ge_one {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) :
    (1 : ℝ) ≤ matAbsSum (matZtoR GZ) := by
  let i0 : Fin s := ⟨0, by omega⟩
  have hpos : 0 < (matZtoR GZ) i0 i0 := hG.diag_pos
  have hge1Z : (1 : ℤ) ≤ GZ i0 i0 := by
    have hposZ : (0 : ℤ) < GZ i0 i0 := by
      have h : (0 : ℝ) < (GZ i0 i0 : ℝ) := by simpa [matZtoR_apply] using hpos
      exact_mod_cast h
    omega
  have hge1 : (1 : ℝ) ≤ (matZtoR GZ) i0 i0 := by
    rw [matZtoR_apply]
    exact_mod_cast hge1Z
  have habs : (1 : ℝ) ≤ |(matZtoR GZ) i0 i0| := by
    rw [abs_of_pos hpos]
    exact hge1
  have hle : |(matZtoR GZ) i0 i0| ≤ matAbsSum (matZtoR GZ) := by
    unfold matAbsSum
    have hinner : |(matZtoR GZ) i0 i0| ≤ ∑ j : Fin s, |(matZtoR GZ) i0 j| :=
      Finset.single_le_sum (f := fun j => |(matZtoR GZ) i0 j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i0)
    have houter : (∑ j : Fin s, |(matZtoR GZ) i0 j|) ≤
        ∑ i : Fin s, ∑ j : Fin s, |(matZtoR GZ) i j| :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin s, |(matZtoR GZ) i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i0)
    exact le_trans hinner houter
  linarith

lemma invDiagSum_le_condG_of_matAbsSum_ge_one {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) (hA : 1 ≤ matAbsSum G) :
    invDiagSum G ≤ condG G := by
  have hinv_nonneg : 0 ≤ invDiagSum G := invDiagSum_nonneg hG
  have hle : invDiagSum G ≤ matAbsSum G * invDiagSum G := by
    have h := mul_le_mul_of_nonneg_right hA hinv_nonneg
    simpa using h
  exact le_trans hle (prod_le_condG hG)

lemma ceil_invDiagSumQ_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {Lκ : ℕ}
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    Nat.ceil (invDiagSumQ GZ) ≤ 2 ^ Lκ := by
  have hA : (1 : ℝ) ≤ matAbsSum (matZtoR GZ) :=
    matAbsSum_matZtoR_ge_one GZ hG hs
  have hI : invDiagSum (matZtoR GZ) ≤ condG (matZtoR GZ) :=
    invDiagSum_le_condG_of_matAbsSum_ge_one hG hA
  have hIR : ((invDiagSumQ GZ : ℚ) : ℝ) ≤ ((2 ^ Lκ : ℕ) : ℝ) := by
    rw [invDiagSumQ_cast GZ hG]
    calc invDiagSum (matZtoR GZ) ≤ condG (matZtoR GZ) := hI
      _ ≤ (2 : ℝ) ^ Lκ := hκ
      _ = ((2 ^ Lκ : ℕ) : ℝ) := by push_cast; ring
  refine Nat.ceil_le.mpr ?_
  exact (Rat.cast_le_natCast).mp hIR

lemma le_min_div_two {a b e : ℝ} (ha : e ≤ a / 2) (hb : e ≤ b / 2) :
    e ≤ min a b / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    exact hb

lemma le_min_div_four {a b e : ℝ} (ha : e ≤ a / 4) (hb : e ≤ b / 4) :
    e ≤ min a b / 4 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    exact hb

theorem epsRat_le_epsFinal {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) :
    ((epsRat GZ q : ℚ) : ℝ) ≤ epsFinal (matZtoR GZ) q := by
  let G := matZtoR GZ
  let M := shiftM G q
  let A : ℝ := (matAbsSumD2 s M : ℝ)
  let I : ℝ := (Nat.ceil (invDiagSumQ GZ) : ℝ)
  have hM : M = shiftMQ GZ q := (shiftMQ_eq GZ hG q).symm
  have hAeq : A = matAbsSum (D2R s M) := matAbsSumD2_cast s M
  have hA_nonneg : 0 ≤ A := by
    rw [hAeq]
    exact matAbsSum_nonneg _
  have hI_nonneg : 0 ≤ I := by positivity
  have hI_ge : invDiagSum G ≤ I := by
    have hc : ((invDiagSumQ GZ : ℚ) : ℝ) ≤ I := by
      change ((invDiagSumQ GZ : ℚ) : ℝ) ≤ ((Nat.ceil (invDiagSumQ GZ) : ℕ) : ℝ)
      exact_mod_cast Nat.le_ceil (invDiagSumQ GZ)
    rwa [invDiagSumQ_cast GZ hG] at hc
  have hden_eq : (denEps GZ q : ℝ) =
      4 * (A * (M : ℝ) ^ 2 + A * I + 2) := by
    calc (denEps GZ q : ℝ)
        = ((4 * (matAbsSumD2 s M * M ^ 2 +
            matAbsSumD2 s M * Nat.ceil (invDiagSumQ GZ) + 2) : ℕ) : ℝ) := by
            unfold denEps
            rw [hM]
      _ = 4 * (A * (M : ℝ) ^ 2 + A * I + 2) := by
            unfold A I
            push_cast
            ring
  have hden_pos : 0 < (denEps GZ q : ℝ) := by exact_mod_cast denEps_pos GZ q
  have hden_ge_inner : 4 * (A * (M : ℝ) ^ 2 + 1) ≤ (denEps GZ q : ℝ) := by
    rw [hden_eq]
    have hAI : 0 ≤ A * I := mul_nonneg hA_nonneg hI_nonneg
    nlinarith
  have hden_ge_box : 4 * (A * invDiagSum G + 1) ≤ (denEps GZ q : ℝ) := by
    rw [hden_eq]
    have hAI : A * invDiagSum G ≤ A * I :=
      mul_le_mul_of_nonneg_left hI_ge hA_nonneg
    have hM2 : 0 ≤ A * (M : ℝ) ^ 2 := mul_nonneg hA_nonneg (sq_nonneg _)
    nlinarith
  have hInner_eq : epsInner G q = 1 / (A * (M : ℝ) ^ 2 + 1) := by
    unfold epsInner
    change 1 / (matAbsSum (D2R s M) * (M : ℝ) ^ 2 + 1) = 1 / (A * (M : ℝ) ^ 2 + 1)
    rw [← hAeq]
  have hBox_eq : epsBox (s := s) G M = 1 / (A * invDiagSum G + 1) := by
    unfold epsBox
    rw [← hAeq]
  have hinner4 : ((epsRat GZ q : ℚ) : ℝ) ≤ epsInner G q / 4 := by
    have h4pos : 0 < 4 * (A * (M : ℝ) ^ 2 + 1) := by
      have hnn : 0 ≤ A * (M : ℝ) ^ 2 := mul_nonneg hA_nonneg (sq_nonneg _)
      nlinarith
    have hinv := one_div_le_one_div_of_le h4pos hden_ge_inner
    rw [epsRat_cast_eq, hInner_eq]
    calc 1 / (denEps GZ q : ℝ) ≤ 1 / (4 * (A * (M : ℝ) ^ 2 + 1)) := hinv
      _ = (1 / (A * (M : ℝ) ^ 2 + 1)) / 4 := by
            rw [div_div, mul_comm]
  have hbox4 : ((epsRat GZ q : ℚ) : ℝ) ≤ epsBox (s := s) G M / 4 := by
    have h4pos : 0 < 4 * (A * invDiagSum G + 1) := by
      have hnn : 0 ≤ A * invDiagSum G := mul_nonneg hA_nonneg (invDiagSum_nonneg hG)
      nlinarith
    have hinv := one_div_le_one_div_of_le h4pos hden_ge_box
    rw [epsRat_cast_eq, hBox_eq]
    calc 1 / (denEps GZ q : ℝ) ≤ 1 / (4 * (A * invDiagSum G + 1)) := hinv
      _ = (1 / (A * invDiagSum G + 1)) / 4 := by
            rw [div_div, mul_comm]
  have hDmax : Dmax s M ≤ A * (M : ℝ) ^ 2 := by
    have h := Dmax_le_matAbsSum_mul_sq s M
    rwa [← hAeq] at h
  have hden0 : 0 < 1 + Dmax s M := by
    have h := Dmax_nonneg s M
    linarith
  have hden0le : 1 + Dmax s M ≤ A * (M : ℝ) ^ 2 + 1 := by
    linarith
  have hepsInner_le_eps0 : epsInner G q ≤ eps0 G M := by
    have h1 : 1 / (A * (M : ℝ) ^ 2 + 1) ≤ 1 / (1 + Dmax s M) :=
      one_div_le_one_div_of_le hden0 hden0le
    have h2 : 1 / (1 + Dmax s M) ≤ minGap G M / (1 + Dmax s M) :=
      div_le_div_of_nonneg_right (one_le_minGap_int GZ M) (le_of_lt hden0)
    unfold eps0
    rw [hInner_eq]
    linarith
  have hle_eps0 : ((epsRat GZ q : ℚ) : ℝ) ≤ eps0 G M / 4 := by
    have hdiff : epsInner G q / 4 ≤ eps0 G M / 4 :=
      div_le_div_of_nonneg_right hepsInner_le_eps0 (by norm_num)
    linarith
  have hle_shift2 : ((epsRat GZ q : ℚ) : ℝ) ≤ epsShift G q / 2 := by
    unfold epsShift
    change ((epsRat GZ q : ℚ) : ℝ) ≤
      (min (eps0 G M) (epsBox (s := s) G M) / 2) / 2
    have hEq : (min (eps0 G M) (epsBox (s := s) G M) / 2) / 2 =
        min (eps0 G M) (epsBox (s := s) G M) / 4 := by ring
    rw [hEq]
    exact le_min_div_four (a := eps0 G M) (b := epsBox (s := s) G M)
      (e := ((epsRat GZ q : ℚ) : ℝ)) hle_eps0 hbox4
  have hle_inner2 : ((epsRat GZ q : ℚ) : ℝ) ≤ epsInner G q / 2 := by
    have hpos : 0 < epsInner G q := epsInner_pos (s := s) (G := G) q
    have h2 : epsInner G q / 4 ≤ epsInner G q / 2 := by linarith
    linarith
  unfold epsFinal
  exact le_min_div_two (a := epsShift G q) (b := epsInner G q)
    (e := ((epsRat GZ q : ℚ) : ℝ)) hle_shift2 hle_inner2

/-! ## Explicit bit-length bounds -/

lemma nat_log2_le_of_le_two_pow {n B : ℕ} (h : n ≤ 2 ^ B) : Nat.log2 n ≤ B := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hlt : n < 2 ^ (B + 1) :=
      lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B))
    have hlog : Nat.log2 n < B + 1 := (Nat.log2_lt hn.ne').mpr hlt
    omega

lemma nat_log2_mono {m n : ℕ} (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    simp
  · by_contra hnot
    have hlt : Nat.log2 n < Nat.log2 m := Nat.lt_of_not_ge hnot
    have h1 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ Nat.log2 m :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have h3 : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm.ne'
    omega

/-- Number of bits allocated to one coordinate. -/
def coordBits (Lq Lκ : ℕ) : ℕ :=
  Lq + Lκ + 9

/-- Bit bound for one entry of `D₂` at shift `M = shiftM G q`. -/
def d2EntryBits (s Lq Lκ : ℕ) : ℕ :=
  (Npairs s + 1) * (2 * (Lq + Lκ + 6) + 3) + s + 2

/-- Bit bound for the absolute-value sum of `D₂`. -/
def matAbsSumD2Bits (s Lq Lκ : ℕ) : ℕ :=
  2 * s + d2EntryBits s Lq Lκ

/-- Bit bound for the denominator `denEps`. -/
def denBitBound (s Lq Lκ : ℕ) : ℕ :=
  matAbsSumD2Bits s Lq Lκ + 2 * (Lq + Lκ + 6) + 4

/-- Bit bound for the secondary tie-break key. -/
def secKeyBits (s Lq Lκ : ℕ) : ℕ :=
  2 * s + d2EntryBits s Lq Lκ + 2 * (Lq + Lκ + 6) + 2

/-- Bit bound for the primary key `qZi GZ x`. -/
def primKeyBits (s Lq Lκ LG : ℕ) : ℕ :=
  2 * s + 2 * (Lq + Lκ + 6) + 2 + LG

/-- Bit bound for the combined integer key. -/
def combKeyBits (s Lq Lκ LG : ℕ) : ℕ :=
  max (denBitBound s Lq Lκ + primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) + 1

lemma shiftM_le_two_pow {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q Lq Lκ : ℕ} (hq : q ≤ 2 ^ Lq) (hκ : condG G ≤ (2 : ℝ) ^ Lκ) :
    shiftM G q ≤ 2 ^ (Lq + Lκ + 6) := by
  have hR : boxRadius G ≤ 2 ^ (Lκ + 6) := boxRadius_le_two_pow hG hκ
  change q * boxRadius G ≤ 2 ^ (Lq + Lκ + 6)
  calc q * boxRadius G ≤ 2 ^ Lq * 2 ^ (Lκ + 6) := Nat.mul_le_mul hq hR
    _ = 2 ^ (Lq + (Lκ + 6)) := (pow_add 2 Lq (Lκ + 6)).symm
    _ = 2 ^ (Lq + Lκ + 6) := by
        congr 1

lemma D2_natAbs_entry_le {s M E : ℕ}
    (h : ∀ i j : Fin s, D2R s M i j ≤ (2 : ℝ) ^ E) (i j : Fin s) :
    (D2 s M i j).natAbs ≤ 2 ^ E := by
  have hnonneg : 0 ≤ D2R s M i j := D2R_entry_nonneg s M i j
  have hcast : ((D2 s M i j).natAbs : ℝ) = D2R s M i j := by
    have hval : ((D2 s M i j : ℤ) : ℝ) = D2R s M i j := by
      simp [D2R, matZtoR]
    rw [Nat.cast_natAbs, Int.cast_abs, hval, abs_of_nonneg hnonneg]
  have hle : ((D2 s M i j).natAbs : ℝ) ≤ (2 : ℝ) ^ E := by
    rw [hcast]
    exact h i j
  have hle' : ((D2 s M i j).natAbs : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := by
    rw [show ((2 ^ E : ℕ) : ℝ) = (2 : ℝ) ^ E by push_cast; ring]
    exact hle
  exact_mod_cast hle'

lemma matAbsSumD2_le_two_pow {s M E : ℕ}
    (h : ∀ i j : Fin s, D2R s M i j ≤ (2 : ℝ) ^ E) :
    matAbsSumD2 s M ≤ s ^ 2 * 2 ^ E := by
  unfold matAbsSumD2
  calc ∑ i : Fin s, ∑ j : Fin s, (D2 s M i j).natAbs
      ≤ ∑ _i : Fin s, ∑ _j : Fin s, 2 ^ E := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact D2_natAbs_entry_le h i j
    _ = s ^ 2 * 2 ^ E := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

lemma matAbsSumD2_le_pow_of_cond {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hq : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    matAbsSumD2 s (shiftMQ GZ q) ≤ 2 ^ (matAbsSumD2Bits s Lq Lκ) := by
  have hD := D2_shift_entry_bit_bound (G := matZtoR GZ) hG hs hq hκ
  have hM : shiftM (matZtoR GZ) q = shiftMQ GZ q := (shiftMQ_eq GZ hG q).symm
  have harg : 2 * (Lq + (Lκ + 6)) + 3 = 2 * (Lq + Lκ + 6) + 3 := by ring
  have hentry : ∀ i j : Fin s,
      D2R s (shiftMQ GZ q) i j ≤ (2 : ℝ) ^ (d2EntryBits s Lq Lκ) := by
    intro i j
    have h := hD.2.2 i j
    rw [hM, harg] at h
    exact h
  have hsum := matAbsSumD2_le_two_pow (s := s) (M := shiftMQ GZ q)
    (E := d2EntryBits s Lq Lκ) hentry
  have hs2 : s ^ 2 ≤ 2 ^ (2 * s) := by
    calc s ^ 2 ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left (nat_le_two_pow s) 2
      _ = 2 ^ (2 * s) := by
          rw [← pow_mul]
          congr 1
          omega
  calc matAbsSumD2 s (shiftMQ GZ q)
      ≤ s ^ 2 * 2 ^ (d2EntryBits s Lq Lκ) := hsum
    _ ≤ 2 ^ (2 * s) * 2 ^ (d2EntryBits s Lq Lκ) :=
        Nat.mul_le_mul hs2 (le_refl _)
    _ = 2 ^ (matAbsSumD2Bits s Lq Lκ) := by
        unfold matAbsSumD2Bits
        rw [← pow_add]

theorem epsRat_den_bit_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hq : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    (epsRat GZ q).den ≤ 2 ^ (denBitBound s Lq Lκ) := by
  rw [epsRat_den_eq]
  let M := shiftMQ GZ q
  let A := matAbsSumD2 s M
  let I := Nat.ceil (invDiagSumQ GZ)
  let a := Lq + Lκ + 6
  let Asum := matAbsSumD2Bits s Lq Lκ
  have hM : M ≤ 2 ^ a := by
    change shiftMQ GZ q ≤ 2 ^ a
    rw [shiftMQ_eq GZ hG q]
    exact shiftM_le_two_pow hG hq hκ
  have hM2 : M ^ 2 ≤ 2 ^ (2 * a) := by
    calc M ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left hM 2
      _ = 2 ^ (2 * a) := by
          rw [← pow_mul]
          congr 1
          omega
  have hA : A ≤ 2 ^ Asum := by
    change matAbsSumD2 s (shiftMQ GZ q) ≤ 2 ^ Asum
    exact matAbsSumD2_le_pow_of_cond hG hs hq hκ
  have hI : I ≤ 2 ^ Lκ := by
    change Nat.ceil (invDiagSumQ GZ) ≤ 2 ^ Lκ
    exact ceil_invDiagSumQ_le hG hs hκ
  have hAM2 : A * M ^ 2 ≤ 2 ^ (Asum + 2 * a) := by
    calc A * M ^ 2 ≤ 2 ^ Asum * 2 ^ (2 * a) := Nat.mul_le_mul hA hM2
      _ = 2 ^ (Asum + 2 * a) := (pow_add 2 Asum (2 * a)).symm
  have hAI : A * I ≤ 2 ^ (Asum + 2 * a) := by
    calc A * I ≤ 2 ^ Asum * 2 ^ Lκ := Nat.mul_le_mul hA hI
      _ = 2 ^ (Asum + Lκ) := (pow_add 2 Asum Lκ).symm
      _ ≤ 2 ^ (Asum + 2 * a) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          unfold a
          omega
  have hKpos : 1 ≤ Asum + 2 * a := by
    unfold Asum a matAbsSumD2Bits d2EntryBits
    omega
  have h2K : 2 ≤ 2 ^ (Asum + 2 * a) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Asum + 2 * a) := Nat.pow_le_pow_right (by norm_num) hKpos
  have hsum : A * M ^ 2 + A * I + 2 ≤ 3 * 2 ^ (Asum + 2 * a) := by
    omega
  have hEq : denEps GZ q = 4 * (A * M ^ 2 + A * I + 2) := by
    unfold denEps
    dsimp only
  calc denEps GZ q
      ≤ 4 * (3 * 2 ^ (Asum + 2 * a)) := by
        rw [hEq]
        exact Nat.mul_le_mul_left 4 hsum
    _ = 12 * 2 ^ (Asum + 2 * a) := by ring
    _ ≤ 16 * 2 ^ (Asum + 2 * a) :=
        Nat.mul_le_mul (by norm_num : 12 ≤ 16) (le_refl _)
    _ = 2 ^ (Asum + 2 * a + 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
        congr 1
        omega
    _ = 2 ^ (denBitBound s Lq Lκ) := by
        congr 1

lemma epsRat_den_log2_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hq : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    Nat.log2 (epsRat GZ q).den + 1 ≤ denBitBound s Lq Lκ + 1 := by
  exact Nat.add_le_add_right (nat_log2_le_of_le_two_pow
    (epsRat_den_bit_bound hG hs hq hκ)) 1

/-! ## Rational-epsilon matrix and flat mod-`3^s` Dijkstra -/

/-- Rational-epsilon Gram matrix `H_rat = G + ε_rat • D₂`. -/
def Hrat {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Geps (matZtoR GZ) (shiftM (matZtoR GZ) q) (epsRat GZ q : ℝ)

lemma epsRat_cast_pos {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    (0 : ℝ) < (epsRat GZ q : ℝ) := by
  exact_mod_cast epsRat_pos GZ q

lemma epsRat_lt_eps0 {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) :
    ((epsRat GZ q : ℚ) : ℝ) < eps0 (matZtoR GZ) (shiftM (matZtoR GZ) q) :=
  lt_of_le_of_lt (epsRat_le_epsFinal GZ hG q) (epsFinal_lt_eps0 hG q)

lemma epsRat_lt_epsBox {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) :
    ((epsRat GZ q : ℚ) : ℝ) <
      epsBox (s := s) (matZtoR GZ) (shiftM (matZtoR GZ) q) :=
  lt_of_le_of_lt (epsRat_le_epsFinal GZ hG q) (epsFinal_lt_epsBox hG q)

lemma epsRat_noTies {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) :
    NoTiesOnBox (Hrat GZ q) (shiftM (matZtoR GZ) q) := by
  unfold Hrat
  exact geps_noTiesOnBox (epsRat_cast_pos GZ q) (epsRat_lt_eps0 GZ hG q)

lemma epsRat_box_bound {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) {m : ℕ}
    (hm : 0 < m) (hm8 : m ≤ 8) {x : ZVec s}
    (hx : IsMinMod (Hrat GZ q) m x) :
    x ∈ box (s := s) (shiftM (matZtoR GZ) q) := by
  have hε0 : (0 : ℝ) < (epsRat GZ q : ℝ) := epsRat_cast_pos GZ q
  have hε : (epsRat GZ q : ℝ) <
      epsBox (s := s) (matZtoR GZ) (shiftM (matZtoR GZ) q) :=
    epsRat_lt_epsBox GZ hG q
  have hH : (Hrat GZ q).PosDef := Geps_posDef hG hε0
  have hprod : matAbsSum (Hrat GZ q) * invDiagSum (Hrat GZ q)
      ≤ matAbsSum (matZtoR GZ) * invDiagSum (matZtoR GZ) + 1 := by
    unfold Hrat
    exact prod_Geps_le hG hε0 hε
  exact isMinMod_mem_box_of_prod_le hG hH hm (by omega : m ≤ 8 * q) hx hprod

/-- Flat mod-`3^s` Dijkstra for the rational perturbation `Hrat`. -/
theorem flat_dijkstra_mod3_rat {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) :
    ∃ R : U3Rep (Hrat GZ q),
      (∀ c, IsMinMod (Hrat GZ q) 3 (R.toVec c) ∧ toV (R.toVec c) = c) ∧
      (∀ c u, IsMinMod (Hrat GZ q) 3 u → toV u = c → u = R.toVec c) ∧
      (∀ st : DState s,
          Reachable (Hrat GZ q)
              (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st →
          st.settled.card ≤ 3 ^ s ∧
          DijkstraInv R
            (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st ∧
          (∃ st' : DState s,
              Reachable (Hrat GZ q)
                (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st' ∧
              st'.settled = Finset.univ ∧
              st'.settled.card = 3 ^ s ∧
              ∀ c, st'.tab c = some (R.toVec c))) ∧
      (3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card < 2 * 6 ^ s) ∧
      (Fintype.card (V3 s) = 3 ^ s ∧ Fintype.card (Fin s) = s) := by
  have hε0 : (0 : ℝ) < (epsRat GZ q : ℝ) := epsRat_cast_pos GZ q
  have hε : (epsRat GZ q : ℝ) < eps0 (matZtoR GZ) (shiftM (matZtoR GZ) q) :=
    epsRat_lt_eps0 GZ hG q
  have hbox : ∀ m : ℕ, 0 < m → m ≤ 8 → ∀ x : ZVec s,
      IsMinMod (Geps (matZtoR GZ) (shiftM (matZtoR GZ) q) (epsRat GZ q : ℝ)) m x →
      x ∈ box (s := s) (shiftM (matZtoR GZ) q) := by
    intro m hm hm8 x hx
    exact epsRat_box_bound GZ hG hq hm hm8 hx
  simpa [Hrat] using flat_dijkstra_mod3 (G := matZtoR GZ)
    (M := shiftM (matZtoR GZ) q) (ε := (epsRat GZ q : ℝ)) hG hε0 hε hbox

/-! ## Coordinate invariant for reachable table entries -/

lemma box_add_mem_box_two_mul {s M : ℕ} {x r : ZVec s}
    (hx : x ∈ box (s := s) M) (hr : r ∈ box (s := s) M) :
    x + r ∈ box (s := s) (2 * M) := by
  rw [mem_box] at hx hr ⊢
  intro i
  calc |(x + r) i| = |x i + r i| := rfl
    _ ≤ |x i| + |r i| := abs_add_le _ _
    _ ≤ (M : ℤ) + (M : ℤ) := add_le_add (hx i) (hr i)
    _ = ((2 * M : ℕ) : ℤ) := by push_cast; ring

lemma relaxOne_tab_mem {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c' : V3 s}
    {x' : ZVec s} {tab : V3 s → Option (ZVec s)} {M : ℕ}
    (hx' : x' ∈ box (s := s) (2 * M))
    (htab : ∀ d y, tab d = some y → y ∈ box (s := s) (2 * M)) :
    ∀ d y, relaxOne H c' x' tab d = some y → y ∈ box (s := s) (2 * M) := by
  intro d y hy
  unfold relaxOne at hy
  by_cases h : d = c'
  · rw [ite_eq_left h] at hy
    cases htd : tab d with
    | none =>
        rw [htd] at hy
        simp only [Option.some.injEq] at hy
        subst hy
        simpa [h] using hx'
    | some old =>
        rw [htd] at hy
        dsimp only at hy
        split_ifs at hy with hlt
        · simp only [Option.some.injEq] at hy
          subst hy
          simpa [h] using hx'
        · simp only [Option.some.injEq] at hy
          subst hy
          exact htab d old htd
  · rw [ite_eq_right h] at hy
    exact htab d y hy

lemma relaxSeq_tab_mem {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c : V3 s}
    {x : ZVec s} {tab : V3 s → Option (ZVec s)} {M : ℕ} :
    ∀ (L : List (ZVec s)), (∀ r ∈ L, r ∈ box (s := s) M) →
      x ∈ box (s := s) M →
      (∀ d y, tab d = some y → y ∈ box (s := s) (2 * M)) →
      ∀ d y, relaxSeq H c x L tab d = some y → y ∈ box (s := s) (2 * M)
  | [], _, _, htab, d, y, hy => htab d y hy
  | r :: rs, hL, hx, htab, d, y, hy => by
      have hr : r ∈ box (s := s) M := hL r (List.mem_cons_self ..)
      have hLrs : ∀ r' ∈ rs, r' ∈ box (s := s) M :=
        fun r' hr' => hL r' (List.mem_cons_of_mem r hr')
      have hxr : x + r ∈ box (s := s) (2 * M) := box_add_mem_box_two_mul hx hr
      have htab1 : ∀ d y, relaxOne H (c + toV r) (x + r) tab d = some y →
          y ∈ box (s := s) (2 * M) :=
        relaxOne_tab_mem hxr htab
      exact relaxSeq_tab_mem (H := H) (c := c) (x := x) (M := M)
        (tab := relaxOne H (c + toV r) (x + r) tab) rs hLrs hx htab1 d y
        (by simpa [relaxSeq] using hy)

lemma natAbs_le_of_mem_box {s M : ℕ} {x : ZVec s}
    (hx : x ∈ box (s := s) M) (i : Fin s) : (x i).natAbs ≤ M := by
  have h := (mem_box.mp hx) i
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

lemma mem_box_of_natAbs_le {s M : ℕ} {x : ZVec s}
    (h : ∀ i : Fin s, (x i).natAbs ≤ M) : x ∈ box (s := s) M := by
  rw [mem_box]
  intro i
  have hi : ((x i).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast h i
  rwa [Int.abs_eq_natAbs]

theorem reachable_tab_coord_bound {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (R : U3Rep H) (L : List (ZVec s))
    (hLmem : ∀ r ∈ Rfinset H M, r ∈ L)
    (hLbox : ∀ r ∈ L, r ∈ box (s := s) M)
    (hRbox : ∀ c : V3 s, R.toVec c ∈ box (s := s) M)
    {st : DState s} (hreach : Reachable H L st) :
    ∀ c x, st.tab c = some x → ∀ i : Fin s, (x i).natAbs ≤ 2 * M := by
  let P : DState s → Prop := fun st =>
    ∀ c x, st.tab c = some x → ∀ i : Fin s, (x i).natAbs ≤ 2 * M
  change P st
  refine Reachable.rec (motive := fun st _ => P st) ?_ ?_ hreach
  · intro c x hx i
    unfold initDState at hx
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte, Option.some.injEq] at hx
      subst hx
      simp
    · simp [hc] at hx
  · intro st st' hprev hstep ih c x hx i
    obtain ⟨c0, x0, hc0, htab0, hmin0, _, htab'⟩ := hstep
    have hinv : DijkstraInv R L st :=
      reachable_invariant hH hbox2 R L hLmem hprev
    have hx0eq : x0 = R.toVec c0 :=
      DStep_exact_of_inv hH hbox2 R L hLmem hinv hc0 htab0 hmin0
    have hx0box : x0 ∈ box (s := s) M := by
      rw [hx0eq]
      exact hRbox c0
    have htabbound : ∀ d y, st.tab d = some y → y ∈ box (s := s) (2 * M) := by
      intro d y hy
      exact mem_box_of_natAbs_le (ih d y hy)
    have hrelax : relaxSeq H c0 x0 L st.tab c = some x := by
      rw [htab'] at hx
      exact hx
    have hxbox : x ∈ box (s := s) (2 * M) :=
      relaxSeq_tab_mem (H := H) (c := c0) (x := x0) (M := M) (tab := st.tab)
        L hLbox hx0box htabbound c x hrelax
    exact natAbs_le_of_mem_box hxbox i

theorem reachable_tab_coord_bound_final {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) :
    ∀ st : DState s,
      Reachable (Hfinal (matZtoR GZ) q)
        (Rfinset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).toList st →
      ∀ (c : V3 s) (x : ZVec s), st.tab c = some x →
        ∀ i : Fin s, (x i).natAbs ≤ 2 * shiftM (matZtoR GZ) q := by
  let H := Hfinal (matZtoR GZ) q
  let M := shiftM (matZtoR GZ) q
  have hH : H.PosDef := Geps_posDef hG (epsFinal_pos hG q)
  have hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M := by
    intro x hx
    exact epsFinal_box_bound hG (by norm_num : 0 < 2) (by omega : 2 ≤ 8 * q) hx
  have hbox3 : ∀ x : ZVec s, IsMinMod H 3 x → x ∈ box (s := s) M := by
    intro x hx
    exact epsFinal_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hx
  have hnotie : NoTiesOnBox H M := epsFinal_noTies hG q
  obtain ⟨R⟩ := exists_u3Rep (H := H) hH hbox3 hnotie
  have hLmem : ∀ r ∈ Rfinset H M, r ∈ (Rfinset H M).toList :=
    fun r hr => Finset.mem_toList.mpr hr
  have hLbox : ∀ r ∈ (Rfinset H M).toList, r ∈ box (s := s) M := by
    intro r hr
    exact (mem_Rfinset.mp (Finset.mem_toList.mp hr)).1
  have hRbox : ∀ c : V3 s, R.toVec c ∈ box (s := s) M :=
    fun c => hbox3 (R.toVec c) (R.isMinMod c)
  intro st hreach c x hx i
  exact reachable_tab_coord_bound hH hbox2 R (Rfinset H M).toList hLmem hLbox hRbox
    hreach c x hx i

theorem reachable_tab_coord_bound_rat {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) :
    ∀ st : DState s,
      Reachable (Hrat GZ q)
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st →
      ∀ (c : V3 s) (x : ZVec s), st.tab c = some x →
        ∀ i : Fin s, (x i).natAbs ≤ 2 * shiftM (matZtoR GZ) q := by
  let H := Hrat GZ q
  let M := shiftM (matZtoR GZ) q
  have hε0 : (0 : ℝ) < (epsRat GZ q : ℝ) := epsRat_cast_pos GZ q
  have hH : H.PosDef := Geps_posDef hG hε0
  have hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M := by
    intro x hx
    exact epsRat_box_bound GZ hG hq (by norm_num : 0 < 2) (by norm_num : 2 ≤ 8) hx
  have hbox3 : ∀ x : ZVec s, IsMinMod H 3 x → x ∈ box (s := s) M := by
    intro x hx
    exact epsRat_box_bound GZ hG hq (by norm_num : 0 < 3) (by norm_num : 3 ≤ 8) hx
  have hnotie : NoTiesOnBox H M := epsRat_noTies GZ hG q
  obtain ⟨R⟩ := exists_u3Rep (H := H) hH hbox3 hnotie
  have hLmem : ∀ r ∈ Rfinset H M, r ∈ (Rfinset H M).toList :=
    fun r hr => Finset.mem_toList.mpr hr
  have hLbox : ∀ r ∈ (Rfinset H M).toList, r ∈ box (s := s) M := by
    intro r hr
    exact (mem_Rfinset.mp (Finset.mem_toList.mp hr)).1
  have hRbox : ∀ c : V3 s, R.toVec c ∈ box (s := s) M :=
    fun c => hbox3 (R.toVec c) (R.isMinMod c)
  intro st hreach c x hx i
  exact reachable_tab_coord_bound hH hbox2 R (Rfinset H M).toList hLmem hLbox hRbox
    hreach c x hx i

theorem reachable_tab_coord_bit_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q Lq Lκ : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) (i : Fin s) :
    (x i).natAbs ≤ 2 ^ (Lq + Lκ + 7) := by
  have hcoord : (x i).natAbs ≤ 2 * shiftM (matZtoR GZ) q :=
    reachable_tab_coord_bound_rat hG hq st hreach c x htab i
  have hM : shiftM (matZtoR GZ) q ≤ 2 ^ (Lq + Lκ + 6) :=
    shiftM_le_two_pow hG hqpow hκ
  have h2M : 2 * shiftM (matZtoR GZ) q ≤ 2 ^ (Lq + Lκ + 7) := by
    calc 2 * shiftM (matZtoR GZ) q ≤ 2 * 2 ^ (Lq + Lκ + 6) :=
          Nat.mul_le_mul_left 2 hM
      _ = 2 ^ (Lq + Lκ + 7) := by
          rw [show Lq + Lκ + 7 = (Lq + Lκ + 6) + 1 by omega, pow_succ]
          ring
  exact le_trans hcoord h2M

theorem reachable_tab_coord_bit_bound_final {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q Lq Lκ : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    {st : DState s}
    (hreach : Reachable (Hfinal (matZtoR GZ) q)
      (Rfinset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) (i : Fin s) :
    (x i).natAbs ≤ 2 ^ (Lq + Lκ + 7) := by
  have hcoord : (x i).natAbs ≤ 2 * shiftM (matZtoR GZ) q :=
    reachable_tab_coord_bound_final hG hq st hreach c x htab i
  have hM : shiftM (matZtoR GZ) q ≤ 2 ^ (Lq + Lκ + 6) :=
    shiftM_le_two_pow hG hqpow hκ
  have h2M : 2 * shiftM (matZtoR GZ) q ≤ 2 ^ (Lq + Lκ + 7) := by
    calc 2 * shiftM (matZtoR GZ) q ≤ 2 * 2 ^ (Lq + Lκ + 6) :=
          Nat.mul_le_mul_left 2 hM
      _ = 2 ^ (Lq + Lκ + 7) := by
          rw [show Lq + Lκ + 7 = (Lq + Lκ + 6) + 1 by omega, pow_succ]
          ring
  exact le_trans hcoord h2M

/-! ## Exact integer keys and bit-width bounds -/

/-- Exact integer key representing `qZ (Hrat GZ q) x` up to positive scaling. -/
def combinedIntKey {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) (x : ZVec s) : ℤ :=
  (denEps GZ q : ℤ) * qZi GZ x + qZi (D2 s (shiftMQ GZ q)) x

lemma qZ_Hrat_eq_combined {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) (x : ZVec s) :
    qZ (Hrat GZ q) x =
      (combinedIntKey GZ q x : ℝ) / (denEps GZ q : ℝ) := by
  have hM : shiftM (matZtoR GZ) q = shiftMQ GZ q := (shiftMQ_eq GZ hG q).symm
  have hden_ne : (denEps GZ q : ℝ) ≠ 0 := by
    exact_mod_cast (denEps_pos GZ q).ne'
  unfold Hrat
  rw [hM, qZ_Geps, qZ_matZtoR_eq_intCast]
  have hD : qZ (D2R s (shiftMQ GZ q)) x =
      (qZi (D2 s (shiftMQ GZ q)) x : ℝ) := by
    unfold D2R
    exact qZ_matZtoR_eq_intCast (D2 s (shiftMQ GZ q)) x
  rw [hD, epsRat_cast_eq]
  unfold combinedIntKey
  push_cast
  field_simp [hden_ne]

lemma qZ_Hrat_lt_iff_combinedIntKey {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) (x y : ZVec s) :
    qZ (Hrat GZ q) x < qZ (Hrat GZ q) y ↔
      combinedIntKey GZ q x < combinedIntKey GZ q y := by
  rw [qZ_Hrat_eq_combined GZ hG q x, qZ_Hrat_eq_combined GZ hG q y]
  have hpos : (0 : ℝ) < (denEps GZ q : ℝ) := by exact_mod_cast denEps_pos GZ q
  rw [div_lt_div_iff_of_pos_right hpos]
  exact Int.cast_lt

lemma qZ_Hrat_eq_iff_combinedIntKey {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) (x y : ZVec s) :
    qZ (Hrat GZ q) x = qZ (Hrat GZ q) y ↔
      combinedIntKey GZ q x = combinedIntKey GZ q y := by
  rw [qZ_Hrat_eq_combined GZ hG q x, qZ_Hrat_eq_combined GZ hG q y]
  have hpos : (0 : ℝ) < (denEps GZ q : ℝ) := by exact_mod_cast denEps_pos GZ q
  have hne : (denEps GZ q : ℝ) ≠ 0 := hpos.ne'
  have hdiv : ((combinedIntKey GZ q x : ℝ) / (denEps GZ q : ℝ) =
      (combinedIntKey GZ q y : ℝ) / (denEps GZ q : ℝ)) ↔
      (combinedIntKey GZ q x : ℝ) = (combinedIntKey GZ q y : ℝ) := by
    constructor
    · intro h
      have h2 := congrArg (fun t : ℝ => t * (denEps GZ q : ℝ)) h
      rwa [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at h2
    · intro h
      rw [h]
  rw [hdiv, Int.cast_inj]

lemma qZi_natAbs_le_of_bounds {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ) (x : ZVec s)
    {B C : ℕ} (hx : ∀ i : Fin s, (x i).natAbs ≤ B)
    (hH : ∀ i j : Fin s, (H i j).natAbs ≤ C) :
    (qZi H x).natAbs ≤ s ^ 2 * (B ^ 2 * C) := by
  classical
  unfold qZi
  calc (∑ i : Fin s, ∑ j : Fin s, x i * H i j * x j).natAbs
      ≤ ∑ i : Fin s, (∑ j : Fin s, x i * H i j * x j).natAbs :=
        Int.natAbs_sum_le Finset.univ
          (fun i : Fin s => ∑ j : Fin s, x i * H i j * x j)
    _ ≤ ∑ i : Fin s, ∑ j : Fin s, (x i * H i j * x j).natAbs := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Int.natAbs_sum_le Finset.univ
          (fun j : Fin s => x i * H i j * x j)
    _ ≤ ∑ _i : Fin s, ∑ _j : Fin s, (B * C * B) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul (hx i) (hH i j)) (hx j)
    _ = s ^ 2 * (B ^ 2 * C) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

lemma qZi_natAbs_le_matAbsSumNat_mul_sq {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ)
    (x : ZVec s) {B : ℕ} (hx : ∀ i : Fin s, (x i).natAbs ≤ B) :
    (qZi H x).natAbs ≤ matAbsSumNat H * B ^ 2 := by
  classical
  unfold qZi matAbsSumNat
  calc (∑ i : Fin s, ∑ j : Fin s, x i * H i j * x j).natAbs
      ≤ ∑ i : Fin s, (∑ j : Fin s, x i * H i j * x j).natAbs :=
        Int.natAbs_sum_le Finset.univ
          (fun i : Fin s => ∑ j : Fin s, x i * H i j * x j)
    _ ≤ ∑ i : Fin s, ∑ j : Fin s, (x i * H i j * x j).natAbs := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Int.natAbs_sum_le Finset.univ
          (fun j : Fin s => x i * H i j * x j)
    _ ≤ ∑ i : Fin s, ∑ j : Fin s, ((H i j).natAbs * B ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Int.natAbs_mul, Int.natAbs_mul]
        calc (x i).natAbs * (H i j).natAbs * (x j).natAbs
            ≤ B * (H i j).natAbs * B :=
              Nat.mul_le_mul (Nat.mul_le_mul (hx i) (le_refl (H i j).natAbs)) (hx j)
          _ = (H i j).natAbs * B ^ 2 := by ring
    _ = (∑ i : Fin s, ∑ j : Fin s, (H i j).natAbs) * B ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

lemma sq_le_two_pow_two_mul (s : ℕ) : s ^ 2 ≤ 2 ^ (2 * s) := by
  calc s ^ 2 ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left (nat_le_two_pow s) 2
    _ = 2 ^ (2 * s) := by
        rw [← pow_mul]
        congr 1
        omega

lemma natAbs_le_two_pow_of_mem_box_two_shiftM {s : ℕ}
    {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) {q Lq Lκ : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG G ≤ (2 : ℝ) ^ Lκ)
    {x : ZVec s} (hx : x ∈ box (s := s) (2 * shiftM G q)) (i : Fin s) :
    (x i).natAbs ≤ 2 ^ (Lq + Lκ + 7) := by
  have hM : shiftM G q ≤ 2 ^ (Lq + Lκ + 6) := shiftM_le_two_pow hG hqpow hκ
  have h1 : (x i).natAbs ≤ 2 * shiftM G q := natAbs_le_of_mem_box hx i
  have h2 : 2 * shiftM G q ≤ 2 ^ (Lq + Lκ + 7) := by
    calc 2 * shiftM G q ≤ 2 * 2 ^ (Lq + Lκ + 6) := Nat.mul_le_mul_left 2 hM
      _ = 2 ^ (Lq + Lκ + 7) := by
          rw [show Lq + Lκ + 7 = (Lq + Lκ + 6) + 1 by omega, pow_succ]
          ring
  exact le_trans h1 h2

theorem secKey_bit_bound {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG G ≤ (2 : ℝ) ^ Lκ)
    {x : ZVec s} (hx : x ∈ box (s := s) (2 * shiftM G q)) :
    (qZi (D2 s (shiftM G q)) x).natAbs ≤ 2 ^ (secKeyBits s Lq Lκ) := by
  let M := shiftM G q
  let a := Lq + Lκ + 6
  have hMle : M ≤ 2 ^ a := shiftM_le_two_pow hG hqpow hκ
  have hxcoord : ∀ i : Fin s, (x i).natAbs ≤ 2 ^ (a + 1) := by
    intro i
    have h1 : (x i).natAbs ≤ 2 * M := natAbs_le_of_mem_box hx i
    have h2 : 2 * M ≤ 2 ^ (a + 1) := by
      calc 2 * M ≤ 2 * 2 ^ a := Nat.mul_le_mul_left 2 hMle
        _ = 2 ^ (a + 1) := by rw [pow_succ]; ring
    exact le_trans h1 h2
  have hD := D2_shift_entry_bit_bound hG hs hqpow hκ
  have harg : 2 * (Lq + (Lκ + 6)) + 3 = 2 * (Lq + Lκ + 6) + 3 := by ring
  have hentry : ∀ i j : Fin s,
      D2R s M i j ≤ (2 : ℝ) ^ (d2EntryBits s Lq Lκ) := by
    intro i j
    have h := hD.2.2 i j
    rw [harg] at h
    exact h
  have hDnat : ∀ i j : Fin s,
      (D2 s M i j).natAbs ≤ 2 ^ (d2EntryBits s Lq Lκ) :=
    fun i j => D2_natAbs_entry_le hentry i j
  have hmain := qZi_natAbs_le_of_bounds (D2 s M) x hxcoord hDnat
  have hpow1 : (2 ^ (a + 1)) ^ 2 = 2 ^ (2 * a + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hpow2 : (2 ^ (a + 1)) ^ 2 * 2 ^ (d2EntryBits s Lq Lκ)
      = 2 ^ (2 * a + 2 + d2EntryBits s Lq Lκ) := by
    rw [hpow1, ← pow_add]
  calc (qZi (D2 s M) x).natAbs
      ≤ s ^ 2 * ((2 ^ (a + 1)) ^ 2 * 2 ^ (d2EntryBits s Lq Lκ)) := hmain
    _ = s ^ 2 * 2 ^ (2 * a + 2 + d2EntryBits s Lq Lκ) := by rw [hpow2]
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * a + 2 + d2EntryBits s Lq Lκ) :=
        Nat.mul_le_mul (sq_le_two_pow_two_mul s) (le_refl _)
    _ = 2 ^ (secKeyBits s Lq Lκ) := by
        rw [← pow_add]
        congr 1
        unfold secKeyBits a
        omega

lemma secKey_log2_bound {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG G ≤ (2 : ℝ) ^ Lκ)
    {x : ZVec s} (hx : x ∈ box (s := s) (2 * shiftM G q)) :
    Nat.log2 (qZi (D2 s (shiftM G q)) x).natAbs + 1 ≤ secKeyBits s Lq Lκ + 1 := by
  exact Nat.add_le_add_right (nat_log2_le_of_le_two_pow
    (secKey_bit_bound hG hs hqpow hκ hx)) 1

theorem primKey_bit_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG)
    {x : ZVec s} (hx : x ∈ box (s := s) (2 * shiftMQ GZ q)) :
    (qZi GZ x).natAbs ≤ 2 ^ (primKeyBits s Lq Lκ LG) := by
  let a := Lq + Lκ + 6
  have hx' : x ∈ box (s := s) (2 * shiftM (matZtoR GZ) q) := by
    rwa [← shiftMQ_eq GZ hG q]
  have hxcoord : ∀ i : Fin s, (x i).natAbs ≤ 2 ^ (a + 1) := by
    intro i
    have h1 : (x i).natAbs ≤ 2 ^ (Lq + Lκ + 7) :=
      natAbs_le_two_pow_of_mem_box_two_shiftM hG hqpow hκ hx' i
    change (x i).natAbs ≤ 2 ^ (a + 1)
    exact h1
  have hmain := qZi_natAbs_le_of_bounds GZ x hxcoord hLG
  have hpow1 : (2 ^ (a + 1)) ^ 2 = 2 ^ (2 * a + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hpow2 : (2 ^ (a + 1)) ^ 2 * 2 ^ LG = 2 ^ (2 * a + 2 + LG) := by
    rw [hpow1, ← pow_add]
  calc (qZi GZ x).natAbs
      ≤ s ^ 2 * ((2 ^ (a + 1)) ^ 2 * 2 ^ LG) := hmain
    _ = s ^ 2 * 2 ^ (2 * a + 2 + LG) := by rw [hpow2]
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * a + 2 + LG) :=
        Nat.mul_le_mul (sq_le_two_pow_two_mul s) (le_refl _)
    _ = 2 ^ (primKeyBits s Lq Lκ LG) := by
        rw [← pow_add]
        congr 1
        unfold primKeyBits a
        omega

lemma primKey_log2_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG)
    {x : ZVec s} (hx : x ∈ box (s := s) (2 * shiftMQ GZ q)) :
    Nat.log2 (qZi GZ x).natAbs + 1 ≤ primKeyBits s Lq Lκ LG + 1 := by
  exact Nat.add_le_add_right (nat_log2_le_of_le_two_pow
    (primKey_bit_bound hG hqpow hκ hLG hx)) 1

theorem combinedIntKey_bit_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG)
    {x : ZVec s} (hx : x ∈ box (s := s) (2 * shiftMQ GZ q)) :
    (combinedIntKey GZ q x).natAbs ≤ 2 ^ (combKeyBits s Lq Lκ LG) := by
  have hP : (qZi GZ x).natAbs ≤ 2 ^ (primKeyBits s Lq Lκ LG) :=
    primKey_bit_bound hG hqpow hκ hLG hx
  have hx' : x ∈ box (s := s) (2 * shiftM (matZtoR GZ) q) := by
    rwa [← shiftMQ_eq GZ hG q]
  have hS : (qZi (D2 s (shiftMQ GZ q)) x).natAbs ≤ 2 ^ (secKeyBits s Lq Lκ) := by
    have h := secKey_bit_bound hG hs hqpow hκ hx'
    rwa [← shiftMQ_eq GZ hG q] at h
  have hD : denEps GZ q ≤ 2 ^ (denBitBound s Lq Lκ) := by
    rw [← epsRat_den_eq]
    exact epsRat_den_bit_bound hG hs hqpow hκ
  have hDnat : ((denEps GZ q : ℤ)).natAbs ≤ 2 ^ (denBitBound s Lq Lκ) := by
    rw [Int.natAbs_natCast]
    exact hD
  have hterm1 : ((denEps GZ q : ℤ) * qZi GZ x).natAbs
      ≤ 2 ^ (denBitBound s Lq Lκ + primKeyBits s Lq Lκ LG) := by
    rw [Int.natAbs_mul]
    calc ((denEps GZ q : ℤ)).natAbs * (qZi GZ x).natAbs
        ≤ 2 ^ (denBitBound s Lq Lκ) * 2 ^ (primKeyBits s Lq Lκ LG) :=
          Nat.mul_le_mul hDnat hP
      _ = 2 ^ (denBitBound s Lq Lκ + primKeyBits s Lq Lκ LG) :=
          (pow_add 2 _ _).symm
  let K := max (denBitBound s Lq Lκ + primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ)
  have hterm1K : ((denEps GZ q : ℤ) * qZi GZ x).natAbs ≤ 2 ^ K := by
    refine le_trans hterm1 ?_
    exact Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hterm2K : (qZi (D2 s (shiftMQ GZ q)) x).natAbs ≤ 2 ^ K := by
    refine le_trans hS ?_
    exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  unfold combinedIntKey
  calc (((denEps GZ q : ℤ) * qZi GZ x +
        qZi (D2 s (shiftMQ GZ q)) x).natAbs)
      ≤ ((denEps GZ q : ℤ) * qZi GZ x).natAbs
          + (qZi (D2 s (shiftMQ GZ q)) x).natAbs :=
        Int.natAbs_add_le _ _
    _ ≤ 2 ^ K + 2 ^ K := add_le_add hterm1K hterm2K
    _ = 2 ^ (K + 1) := by
        rw [pow_succ]
        ring
    _ = 2 ^ (combKeyBits s Lq Lκ LG) := by
        congr 1

lemma combinedIntKey_log2_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG)
    {x : ZVec s} (hx : x ∈ box (s := s) (2 * shiftMQ GZ q)) :
    Nat.log2 (combinedIntKey GZ q x).natAbs + 1 ≤ combKeyBits s Lq Lκ LG + 1 := by
  exact Nat.add_le_add_right (nat_log2_le_of_le_two_pow
    (combinedIntKey_bit_bound hG hs hqpow hκ hLG hx)) 1

/-! ## Unavoidability of `L_G`: scale invariance of `condG` -/

def scaledIdentity (s c : ℕ) : Matrix (Fin s) (Fin s) ℤ :=
  (c : ℤ) • (1 : Matrix (Fin s) (Fin s) ℤ)

lemma matZtoR_scaledIdentity (s c : ℕ) :
    matZtoR (scaledIdentity s c) = (c : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ) := by
  ext i j
  rw [matZtoR_apply]
  change (((c : ℤ) • (1 : Matrix (Fin s) (Fin s) ℤ)) i j : ℝ) =
      ((c : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ)) i j
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply, ↓reduceIte, mul_one]
    push_cast
    rfl
  · simp [h]

lemma matAbsSum_smul_one {s : ℕ} (c : ℝ) (hc : 0 ≤ c) :
    matAbsSum (c • (1 : Matrix (Fin s) (Fin s) ℝ)) = c * s := by
  unfold matAbsSum
  have hterm : ∀ i j : Fin s,
      |(c • (1 : Matrix (Fin s) (Fin s) ℝ)) i j| = if i = j then c else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [Matrix.smul_apply, abs_of_nonneg hc]
    · simp [Matrix.smul_apply, h]
  simp only [hterm]
  have hinner : ∀ i : Fin s, (∑ j : Fin s, (if i = j then c else 0)) = c := by
    intro i
    simp [Finset.sum_ite_eq]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma inv_smul_one {s : ℕ} (c : ℝ) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ) := by
  apply Matrix.inv_eq_right_inv
  calc (c • (1 : Matrix (Fin s) (Fin s) ℝ)) * (c⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ))
      = c • ((1 : Matrix (Fin s) (Fin s) ℝ) * (c⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ))) := by
          rw [Matrix.smul_mul]
    _ = c • (c⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ)) := by simp
    _ = (c * c⁻¹) • (1 : Matrix (Fin s) (Fin s) ℝ) := by rw [smul_smul]
    _ = 1 := by rw [mul_inv_cancel₀ hc, one_smul]

lemma qZi_scaledIdentity_single {s c : ℕ} (hs : 1 ≤ s) :
    qZi (scaledIdentity s c) (Pi.single ⟨0, by omega⟩ (1 : ℤ)) = (c : ℤ) := by
  let i0 : Fin s := ⟨0, by omega⟩
  unfold qZi scaledIdentity
  have hH : ∀ i j : Fin s,
      ((c : ℤ) • (1 : Matrix (Fin s) (Fin s) ℤ)) i j = if i = j then (c : ℤ) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, h]
  simp only [hH, Pi.single_apply]
  simp [Finset.sum_ite_eq']

theorem condG_scale_invariance_key_unbounded {s c : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) :
    (matZtoR (scaledIdentity s c)).PosDef ∧
    condG (matZtoR (scaledIdentity s c)) = (s : ℝ) ^ 2 ∧
    qZi (scaledIdentity s c) (Pi.single ⟨0, by omega⟩ (1 : ℤ)) = (c : ℤ) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hc : 0 < c)
  have hPosOne : (1 : Matrix (Fin s) (Fin s) ℝ).PosDef := Matrix.PosDef.one
  have hPos : ((c : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ)).PosDef :=
    hPosOne.smul (a := (c : ℝ)) hcpos
  have hmat : matZtoR (scaledIdentity s c) =
      (c : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ) := matZtoR_scaledIdentity s c
  have hcne : (c : ℝ) ≠ 0 := hcpos.ne'
  have hAbs : matAbsSum (matZtoR (scaledIdentity s c)) = (c : ℝ) * s := by
    rw [hmat]
    exact matAbsSum_smul_one (s := s) (c : ℝ) (le_of_lt hcpos)
  have hInv : (matZtoR (scaledIdentity s c))⁻¹ =
      (c : ℝ)⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ) := by
    rw [hmat]
    exact inv_smul_one (s := s) (c : ℝ) hcne
  have hAbsInv : matAbsSum (matZtoR (scaledIdentity s c))⁻¹ = (c : ℝ)⁻¹ * s := by
    rw [hInv]
    exact matAbsSum_smul_one (s := s) (c : ℝ)⁻¹ (inv_nonneg.mpr (le_of_lt hcpos))
  have hcond : condG (matZtoR (scaledIdentity s c)) = (s : ℝ) ^ 2 := by
    unfold condG
    rw [hAbs, hAbsInv]
    field_simp [hcne]
  refine ⟨?_, hcond, qZi_scaledIdentity_single (s := s) (c := c) hs⟩
  rw [hmat]
  exact hPos

/-! ## Instance-level actual bit-widths -/

/-- Actual signed coordinate bit-width for the instance `(GZ, q)`. -/
def actualCoordWidth {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  Nat.log2 (2 * shiftMQ GZ q) + 2

/-- Actual bit-width for entries of `G`. -/
def actualGWidth {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) : ℕ :=
  Nat.log2 (Finset.univ.sup (fun i : Fin s =>
    Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs))) + 1

/-- Actual bit-width for entries of `D₂` at shift `shiftMQ GZ q`. -/
def actualD2Width {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  Nat.log2 (Finset.univ.sup (fun i : Fin s =>
    Finset.univ.sup (fun j : Fin s => (D2 s (shiftMQ GZ q) i j).natAbs))) + 1

/-- Actual bit-width for the denominator of `ε`. -/
def actualEpsWidth {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  Nat.log2 (epsRat GZ q).den + 1

/-- Actual bit-width for the primary integer key `qZi GZ x`. -/
def actualPrimKeyWidth {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  Nat.log2 (s ^ 2 * (Finset.univ.sup (fun i : Fin s =>
    Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs))) *
    (2 * shiftMQ GZ q) ^ 2) + 1

/-- Actual bit-width for the secondary integer key `qZi (D2 s M) x`. -/
def actualSecKeyWidth {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  Nat.log2 (matAbsSumD2 s (shiftMQ GZ q) * (2 * shiftMQ GZ q) ^ 2) + 1

lemma sup_abs_entry_GZ_le_two_pow {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {LG : ℕ}
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs)) ≤ 2 ^ LG := by
  refine Finset.sup_le fun i _ => ?_
  exact Finset.sup_le fun j _ => hLG i j

lemma actualGWidth_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {LG : ℕ}
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualGWidth GZ ≤ LG + 1 := by
  unfold actualGWidth
  have hlog := nat_log2_le_of_le_two_pow (sup_abs_entry_GZ_le_two_pow hLG)
  omega

lemma actualCoordWidth_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    actualCoordWidth GZ q ≤ coordBits Lq Lκ := by
  unfold actualCoordWidth
  have hbox : boxRadius (matZtoR GZ) ≤ 2 ^ (Lκ + 6) :=
    (D2_shift_entry_bit_bound hG hs hqpow hκ).1
  have hM : shiftMQ GZ q ≤ 2 ^ (Lq + Lκ + 6) := by
    rw [shiftMQ_eq GZ hG q]
    change q * boxRadius (matZtoR GZ) ≤ 2 ^ (Lq + Lκ + 6)
    calc q * boxRadius (matZtoR GZ) ≤ 2 ^ Lq * 2 ^ (Lκ + 6) :=
          Nat.mul_le_mul hqpow hbox
      _ = 2 ^ (Lq + Lκ + 6) := by
          rw [← pow_add]
          congr 1
  have h2M : 2 * shiftMQ GZ q ≤ 2 ^ (Lq + Lκ + 7) := by
    calc 2 * shiftMQ GZ q ≤ 2 * 2 ^ (Lq + Lκ + 6) :=
          Nat.mul_le_mul_left 2 hM
      _ = 2 ^ (Lq + Lκ + 7) := by
          rw [show Lq + Lκ + 7 = (Lq + Lκ + 6) + 1 by omega, pow_succ]
          ring
  have hlog := nat_log2_le_of_le_two_pow h2M
  unfold coordBits
  omega

lemma actualD2Width_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    actualD2Width GZ q ≤ d2EntryBits s Lq Lκ + 1 := by
  unfold actualD2Width
  have hD := D2_shift_entry_bit_bound (G := matZtoR GZ) hG hs hqpow hκ
  have hM : shiftM (matZtoR GZ) q = shiftMQ GZ q := (shiftMQ_eq GZ hG q).symm
  have harg : 2 * (Lq + (Lκ + 6)) + 3 = 2 * (Lq + Lκ + 6) + 3 := by ring
  have hentry : ∀ i j : Fin s,
      D2R s (shiftMQ GZ q) i j ≤ (2 : ℝ) ^ (d2EntryBits s Lq Lκ) := by
    intro i j
    have h := hD.2.2 i j
    rw [hM, harg] at h
    exact h
  have hnat : ∀ i j : Fin s,
      (D2 s (shiftMQ GZ q) i j).natAbs ≤ 2 ^ (d2EntryBits s Lq Lκ) :=
    fun i j => D2_natAbs_entry_le hentry i j
  have hsup : Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (D2 s (shiftMQ GZ q) i j).natAbs))
      ≤ 2 ^ (d2EntryBits s Lq Lκ) := by
    refine Finset.sup_le fun i _ => ?_
    exact Finset.sup_le fun j _ => hnat i j
  have hlog := nat_log2_le_of_le_two_pow hsup
  omega

lemma actualEpsWidth_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    actualEpsWidth GZ q ≤ denBitBound s Lq Lκ + 1 := by
  unfold actualEpsWidth
  have h := epsRat_den_bit_bound hG hs hqpow hκ
  have hlog := nat_log2_le_of_le_two_pow h
  omega

lemma actualPrimKeyWidth_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualPrimKeyWidth GZ q ≤ primKeyBits s Lq Lκ LG + 1 := by
  unfold actualPrimKeyWidth
  let C := Finset.univ.sup (fun i : Fin s =>
    Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs))
  have hC : C ≤ 2 ^ LG := sup_abs_entry_GZ_le_two_pow hLG
  have hbox : boxRadius (matZtoR GZ) ≤ 2 ^ (Lκ + 6) :=
    (D2_shift_entry_bit_bound hG hs hqpow hκ).1
  have hM : shiftMQ GZ q ≤ 2 ^ (Lq + Lκ + 6) := by
    rw [shiftMQ_eq GZ hG q]
    change q * boxRadius (matZtoR GZ) ≤ 2 ^ (Lq + Lκ + 6)
    calc q * boxRadius (matZtoR GZ) ≤ 2 ^ Lq * 2 ^ (Lκ + 6) :=
          Nat.mul_le_mul hqpow hbox
      _ = 2 ^ (Lq + Lκ + 6) := by
          rw [← pow_add]
          congr 1
  have hB : 2 * shiftMQ GZ q ≤ 2 ^ (Lq + Lκ + 7) := by
    calc 2 * shiftMQ GZ q ≤ 2 * 2 ^ (Lq + Lκ + 6) := Nat.mul_le_mul_left 2 hM
      _ = 2 ^ (Lq + Lκ + 7) := by
          rw [show Lq + Lκ + 7 = (Lq + Lκ + 6) + 1 by omega, pow_succ]
          ring
  have hBsq : (2 * shiftMQ GZ q) ^ 2 ≤ 2 ^ (2 * (Lq + Lκ + 7)) := by
    calc (2 * shiftMQ GZ q) ^ 2 ≤ (2 ^ (Lq + Lκ + 7)) ^ 2 :=
          Nat.pow_le_pow_left hB 2
      _ = 2 ^ (2 * (Lq + Lκ + 7)) := by
          rw [← pow_mul]
          congr 1
          omega
  have hsq : s ^ 2 ≤ 2 ^ (2 * s) := sq_le_two_pow_two_mul s
  have hprod : s ^ 2 * C * (2 * shiftMQ GZ q) ^ 2
      ≤ 2 ^ (2 * s) * 2 ^ LG * 2 ^ (2 * (Lq + Lκ + 7)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hsq hC) hBsq
  have hpow : 2 ^ (2 * s) * 2 ^ LG * 2 ^ (2 * (Lq + Lκ + 7))
      = 2 ^ (primKeyBits s Lq Lκ LG) := by
    rw [← pow_add, ← pow_add]
    congr 1
    unfold primKeyBits
    omega
  have hprod' : s ^ 2 * C * (2 * shiftMQ GZ q) ^ 2
      ≤ 2 ^ (primKeyBits s Lq Lκ LG) := by
    rwa [hpow] at hprod
  have hlog := nat_log2_le_of_le_two_pow hprod'
  change Nat.log2 (s ^ 2 * C * (2 * shiftMQ GZ q) ^ 2) + 1
      ≤ primKeyBits s Lq Lκ LG + 1
  omega

lemma actualSecKeyWidth_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ) :
    actualSecKeyWidth GZ q ≤ secKeyBits s Lq Lκ + 1 := by
  unfold actualSecKeyWidth
  have hM : shiftMQ GZ q ≤ 2 ^ (Lq + Lκ + 6) := by
    rw [shiftMQ_eq GZ hG q]
    exact shiftM_le_two_pow hG hqpow hκ
  have hB : 2 * shiftMQ GZ q ≤ 2 ^ (Lq + Lκ + 7) := by
    calc 2 * shiftMQ GZ q ≤ 2 * 2 ^ (Lq + Lκ + 6) := Nat.mul_le_mul_left 2 hM
      _ = 2 ^ (Lq + Lκ + 7) := by
          rw [show Lq + Lκ + 7 = (Lq + Lκ + 6) + 1 by omega, pow_succ]
          ring
  have hBsq : (2 * shiftMQ GZ q) ^ 2 ≤ 2 ^ (2 * (Lq + Lκ + 7)) := by
    calc (2 * shiftMQ GZ q) ^ 2 ≤ (2 ^ (Lq + Lκ + 7)) ^ 2 :=
          Nat.pow_le_pow_left hB 2
      _ = 2 ^ (2 * (Lq + Lκ + 7)) := by
          rw [← pow_mul]
          congr 1
          omega
  have hsum : matAbsSumD2 s (shiftMQ GZ q) ≤ 2 ^ (matAbsSumD2Bits s Lq Lκ) :=
    matAbsSumD2_le_pow_of_cond hG hs hqpow hκ
  have hprod : matAbsSumD2 s (shiftMQ GZ q) * (2 * shiftMQ GZ q) ^ 2
      ≤ 2 ^ (matAbsSumD2Bits s Lq Lκ) * 2 ^ (2 * (Lq + Lκ + 7)) :=
    Nat.mul_le_mul hsum hBsq
  have hpow : 2 ^ (matAbsSumD2Bits s Lq Lκ) * 2 ^ (2 * (Lq + Lκ + 7))
      = 2 ^ (secKeyBits s Lq Lκ) := by
    rw [← pow_add]
    congr 1
  have hprod' : matAbsSumD2 s (shiftMQ GZ q) * (2 * shiftMQ GZ q) ^ 2
      ≤ 2 ^ (secKeyBits s Lq Lκ) := by
    rwa [hpow] at hprod
  have hlog := nat_log2_le_of_le_two_pow hprod'
  omega

lemma actualWidths_le_nominal {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualCoordWidth GZ q ≤ coordBits Lq Lκ ∧
    actualGWidth GZ ≤ LG + 1 ∧
    actualD2Width GZ q ≤ d2EntryBits s Lq Lκ + 1 ∧
    actualEpsWidth GZ q ≤ denBitBound s Lq Lκ + 1 ∧
    actualPrimKeyWidth GZ q ≤ primKeyBits s Lq Lκ LG + 1 ∧
    actualSecKeyWidth GZ q ≤ secKeyBits s Lq Lκ + 1 := by
  refine ⟨actualCoordWidth_le hG hs hqpow hκ, actualGWidth_le hLG,
    actualD2Width_le hG hs hqpow hκ, actualEpsWidth_le hG hs hqpow hκ,
    actualPrimKeyWidth_le hG hs hqpow hκ hLG, actualSecKeyWidth_le hG hs hqpow hκ⟩

lemma reachable_tab_coord_log2_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) (i : Fin s) :
    Nat.log2 (x i).natAbs + 2 ≤ actualCoordWidth GZ q := by
  have hcoord : (x i).natAbs ≤ 2 * shiftM (matZtoR GZ) q :=
    reachable_tab_coord_bound_rat hG hq st hreach c x htab i
  have hcoordQ : (x i).natAbs ≤ 2 * shiftMQ GZ q := by
    rwa [shiftMQ_eq GZ hG q]
  have hlog : Nat.log2 (x i).natAbs ≤ Nat.log2 (2 * shiftMQ GZ q) :=
    nat_log2_mono hcoordQ
  unfold actualCoordWidth
  omega

lemma reachable_tab_coord_lt_two_pow {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q Lq Lκ : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) (i : Fin s) :
    (x i).natAbs < 2 ^ (coordBits Lq Lκ - 1) := by
  have hle : (x i).natAbs ≤ 2 ^ (Lq + Lκ + 7) :=
    reachable_tab_coord_bit_bound hG hq hqpow hκ hreach htab i
  have hsub : coordBits Lq Lκ - 1 = Lq + Lκ + 8 := rfl
  rw [hsub]
  exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (by omega))

lemma reachable_tab_coord_actual_bits {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q Lq Lκ : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) (i : Fin s) :
    (x i).natAbs < 2 ^ (coordBits Lq Lκ - 1) ∧
    Nat.log2 (x i).natAbs + 2 ≤ actualCoordWidth GZ q :=
  ⟨reachable_tab_coord_lt_two_pow hG hq hqpow hκ hreach htab i,
   reachable_tab_coord_log2_bound hG hq hreach htab i⟩

lemma reachable_tab_coord_log2_coordBits {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q Lq Lκ : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) (i : Fin s) :
    Nat.log2 (x i).natAbs + 2 ≤ coordBits Lq Lκ := by
  have hle : (x i).natAbs ≤ 2 ^ (Lq + Lκ + 7) :=
    reachable_tab_coord_bit_bound hG hq hqpow hκ hreach htab i
  have hlog := nat_log2_le_of_le_two_pow hle
  unfold coordBits
  omega

lemma qZi_GZ_log2_le_actualPrimKeyWidth {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    {x : ZVec s} {q : ℕ}
    (hx : ∀ i : Fin s, (x i).natAbs ≤ 2 * shiftMQ GZ q) :
    Nat.log2 (qZi GZ x).natAbs + 1 ≤ actualPrimKeyWidth GZ q := by
  let B := 2 * shiftMQ GZ q
  let C := Finset.univ.sup (fun i : Fin s =>
    Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs))
  have hC : ∀ i j : Fin s, (GZ i j).natAbs ≤ C := by
    intro i j
    have h1 : (GZ i j).natAbs ≤ Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs) :=
      Finset.le_sup (f := fun j : Fin s => (GZ i j).natAbs) (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs) ≤ C :=
      Finset.le_sup (f := fun i : Fin s =>
        Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs)) (Finset.mem_univ i)
    exact le_trans h1 h2
  have hmain := qZi_natAbs_le_of_bounds GZ x hx hC
  have hEq : s ^ 2 * (B ^ 2 * C) = s ^ 2 * C * B ^ 2 := by ring
  have hle : (qZi GZ x).natAbs ≤ s ^ 2 * C * B ^ 2 := by
    have h := hmain
    rwa [hEq] at h
  have hlog := nat_log2_mono hle
  unfold actualPrimKeyWidth
  change Nat.log2 (qZi GZ x).natAbs + 1
      ≤ Nat.log2 (s ^ 2 * C * B ^ 2) + 1
  omega

lemma qZi_D2_log2_le_actualSecKeyWidth {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    {x : ZVec s} {q : ℕ}
    (hx : ∀ i : Fin s, (x i).natAbs ≤ 2 * shiftMQ GZ q) :
    Nat.log2 (qZi (D2 s (shiftMQ GZ q)) x).natAbs + 1 ≤ actualSecKeyWidth GZ q := by
  let B := 2 * shiftMQ GZ q
  have hmain := qZi_natAbs_le_matAbsSumNat_mul_sq (D2 s (shiftMQ GZ q)) x (B := B) hx
  have hle : (qZi (D2 s (shiftMQ GZ q)) x).natAbs
      ≤ matAbsSumD2 s (shiftMQ GZ q) * B ^ 2 := by
    simpa [matAbsSumNat, matAbsSumD2] using hmain
  have hlog := nat_log2_mono hle
  unfold actualSecKeyWidth
  change Nat.log2 (qZi (D2 s (shiftMQ GZ q)) x).natAbs + 1
      ≤ Nat.log2 (matAbsSumD2 s (shiftMQ GZ q) * B ^ 2) + 1
  omega

lemma reachable_qZi_GZ_log2_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) :
    Nat.log2 (qZi GZ x).natAbs + 1 ≤ actualPrimKeyWidth GZ q := by
  have hx : ∀ i : Fin s, (x i).natAbs ≤ 2 * shiftMQ GZ q := by
    intro i
    have h : (x i).natAbs ≤ 2 * shiftM (matZtoR GZ) q :=
      reachable_tab_coord_bound_rat hG hq st hreach c x htab i
    rwa [shiftMQ_eq GZ hG q]
  exact qZi_GZ_log2_le_actualPrimKeyWidth hx

lemma reachable_qZi_D2_log2_le {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) :
    Nat.log2 (qZi (D2 s (shiftMQ GZ q)) x).natAbs + 1 ≤ actualSecKeyWidth GZ q := by
  have hx : ∀ i : Fin s, (x i).natAbs ≤ 2 * shiftMQ GZ q := by
    intro i
    have h : (x i).natAbs ≤ 2 * shiftM (matZtoR GZ) q :=
      reachable_tab_coord_bound_rat hG hq st hreach c x htab i
    rwa [shiftMQ_eq GZ hG q]
  exact qZi_D2_log2_le_actualSecKeyWidth hx

theorem reachable_stored_actual_widths {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st)
    {c : V3 s} {x : ZVec s} (htab : st.tab c = some x) (i : Fin s) :
    (Nat.log2 (x i).natAbs + 2 ≤ actualCoordWidth GZ q ∧
      actualCoordWidth GZ q ≤ coordBits Lq Lκ) ∧
    actualGWidth GZ ≤ LG + 1 ∧
    actualD2Width GZ q ≤ d2EntryBits s Lq Lκ + 1 ∧
    actualEpsWidth GZ q ≤ denBitBound s Lq Lκ + 1 ∧
    actualPrimKeyWidth GZ q ≤ primKeyBits s Lq Lκ LG + 1 ∧
    actualSecKeyWidth GZ q ≤ secKeyBits s Lq Lκ + 1 ∧
    Nat.log2 (qZi GZ x).natAbs + 1 ≤ actualPrimKeyWidth GZ q ∧
    Nat.log2 (qZi (D2 s (shiftMQ GZ q)) x).natAbs + 1 ≤ actualSecKeyWidth GZ q := by
  refine ⟨⟨reachable_tab_coord_log2_bound hG hq hreach htab i,
    actualCoordWidth_le hG hs hqpow hκ⟩, actualGWidth_le hLG,
    actualD2Width_le hG hs hqpow hκ, actualEpsWidth_le hG hs hqpow hκ,
    actualPrimKeyWidth_le hG hs hqpow hκ hLG, actualSecKeyWidth_le hG hs hqpow hκ,
    reachable_qZi_GZ_log2_le hG hq hreach htab,
    reachable_qZi_D2_log2_le hG hq hreach htab⟩

/-! ## Schoolbook bit-operation cost model -/

/-- Transparent schoolbook bit-cost model for one edge relaxation, taking all
operand widths explicitly (coordinates, `G` entries, `D₂` entries, primary and
secondary keys, and the rational denominator). -/
def relaxBitOps (s w_coord w_G w_D2 w_prim w_sec w_eps : ℕ) : ℕ :=
  s * w_coord +
  s * (w_coord + 2) +
  s ^ 2 * (w_coord * w_G + (w_coord + w_G) * w_coord + w_prim) +
  s ^ 2 * (w_coord * w_D2 + (w_coord + w_D2) * w_coord + w_sec) +
  (w_eps * w_prim + w_sec) +
  2 * (w_eps + w_prim + w_sec) +
  s * w_coord

/-- Explicit polynomial upper bound for the per-relaxation bit cost. -/
def relaxBitOpsPoly (s Lq Lκ LG : ℕ) : ℕ :=
  let W := coordBits Lq Lκ + LG + d2EntryBits s Lq Lκ +
    primKeyBits s Lq Lκ LG + secKeyBits s Lq Lκ + denBitBound s Lq Lκ + 1
  64 * ((s + 1) ^ 2 * W ^ 2)

lemma relaxBitOps_le_poly_of_le {s wc wG wD wp ws we C G D P S E : ℕ}
    (hc : wc ≤ C + 1) (hg : wG ≤ G + 1) (hd : wD ≤ D + 1)
    (hp : wp ≤ P + 1) (hs : ws ≤ S + 1) (he : we ≤ E + 1) :
    relaxBitOps s wc wG wD wp ws we ≤
      64 * ((s + 1) ^ 2 * (C + G + D + P + S + E + 1) ^ 2) := by
  let W := C + G + D + P + S + E + 1
  let T := (s + 1) ^ 2 * W ^ 2
  have hW1 : 1 ≤ W := by unfold W; omega
  have hWsq : W ≤ W ^ 2 := by
    calc W = W * 1 := by rw [mul_one]
      _ ≤ W * W := Nat.mul_le_mul_left W hW1
      _ = W ^ 2 := by rw [pow_two]
  have hwcW : wc ≤ W := by unfold W; omega
  have hgW : wG ≤ W := by unfold W; omega
  have hdW : wD ≤ W := by unfold W; omega
  have hpW : wp ≤ W := by unfold W; omega
  have hsW : ws ≤ W := by unfold W; omega
  have heW : we ≤ W := by unfold W; omega
  have hs_le : s ≤ (s + 1) ^ 2 := by
    have h1 : s ≤ s + 1 := Nat.le_succ s
    have h2 : s + 1 ≤ (s + 1) ^ 2 := by
      calc s + 1 = (s + 1) * 1 := by rw [mul_one]
        _ ≤ (s + 1) * (s + 1) := Nat.mul_le_mul_left (s + 1) (by omega : 1 ≤ s + 1)
        _ = (s + 1) ^ 2 := by rw [pow_two]
    exact le_trans h1 h2
  have hs2_le : s ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ s) 2
  have hsq1 : 1 ≤ (s + 1) ^ 2 := by
    have h : 1 ≤ s + 1 := by omega
    calc 1 = 1 * 1 := by rw [one_mul]
      _ ≤ (s + 1) * (s + 1) := Nat.mul_le_mul h h
      _ = (s + 1) ^ 2 := by rw [pow_two]
  have hW2T : W ^ 2 ≤ T := by
    calc W ^ 2 = 1 * W ^ 2 := by rw [one_mul]
      _ ≤ (s + 1) ^ 2 * W ^ 2 := Nat.mul_le_mul hsq1 (le_refl (W ^ 2))
      _ = T := rfl
  have hWT : W ≤ T := le_trans hWsq hW2T
  have h1 : s * wc ≤ T := by
    calc s * wc ≤ (s + 1) ^ 2 * W ^ 2 :=
          Nat.mul_le_mul hs_le (le_trans hwcW hWsq)
      _ = T := rfl
  have h2 : s * (wc + 2) ≤ 3 * T := by
    have hwc2 : wc + 2 ≤ 3 * W := by omega
    have h2a : s * (wc + 2) ≤ (s + 1) ^ 2 * (3 * W) :=
      Nat.mul_le_mul hs_le hwc2
    have h2b : (s + 1) ^ 2 * (3 * W) ≤ 3 * T := by
      calc (s + 1) ^ 2 * (3 * W) = 3 * ((s + 1) ^ 2 * W) := by ring
        _ ≤ 3 * ((s + 1) ^ 2 * W ^ 2) := by
            exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left ((s + 1) ^ 2) hWsq)
        _ = 3 * T := rfl
    exact le_trans h2a h2b
  have h3 : s ^ 2 * (wc * wG + (wc + wG) * wc + wp) ≤ 4 * T := by
    have hwcG : wc * wG ≤ W ^ 2 := by
      calc wc * wG ≤ W * W := Nat.mul_le_mul hwcW hgW
        _ = W ^ 2 := by rw [pow_two]
    have hsumG : wc + wG ≤ 2 * W := by omega
    have hwcG2 : (wc + wG) * wc ≤ 2 * W ^ 2 := by
      calc (wc + wG) * wc ≤ (2 * W) * W := Nat.mul_le_mul hsumG hwcW
        _ = 2 * W ^ 2 := by rw [pow_two]; ring
    have hpW2 : wp ≤ W ^ 2 := le_trans hpW hWsq
    have hinner : wc * wG + (wc + wG) * wc + wp ≤ 4 * W ^ 2 := by omega
    calc s ^ 2 * (wc * wG + (wc + wG) * wc + wp)
        ≤ (s + 1) ^ 2 * (4 * W ^ 2) := Nat.mul_le_mul hs2_le hinner
      _ = 4 * T := by ring
  have h4 : s ^ 2 * (wc * wD + (wc + wD) * wc + ws) ≤ 4 * T := by
    have hwcD : wc * wD ≤ W ^ 2 := by
      calc wc * wD ≤ W * W := Nat.mul_le_mul hwcW hdW
        _ = W ^ 2 := by rw [pow_two]
    have hsumD : wc + wD ≤ 2 * W := by omega
    have hwcD2 : (wc + wD) * wc ≤ 2 * W ^ 2 := by
      calc (wc + wD) * wc ≤ (2 * W) * W := Nat.mul_le_mul hsumD hwcW
        _ = 2 * W ^ 2 := by rw [pow_two]; ring
    have hsW2 : ws ≤ W ^ 2 := le_trans hsW hWsq
    have hinner : wc * wD + (wc + wD) * wc + ws ≤ 4 * W ^ 2 := by omega
    calc s ^ 2 * (wc * wD + (wc + wD) * wc + ws)
        ≤ (s + 1) ^ 2 * (4 * W ^ 2) := Nat.mul_le_mul hs2_le hinner
      _ = 4 * T := by ring
  have h5 : we * wp + ws ≤ 2 * T := by
    have hweWp : we * wp ≤ W ^ 2 := by
      calc we * wp ≤ W * W := Nat.mul_le_mul heW hpW
        _ = W ^ 2 := by rw [pow_two]
    have hwsW2 : ws ≤ W ^ 2 := le_trans hsW hWsq
    have hinner : we * wp + ws ≤ 2 * W ^ 2 := by omega
    calc we * wp + ws ≤ 2 * W ^ 2 := hinner
      _ ≤ 2 * T := Nat.mul_le_mul (le_refl 2) hW2T
  have h6 : 2 * (we + wp + ws) ≤ 6 * T := by
    have hT1 : we ≤ T := le_trans heW hWT
    have hT2 : wp ≤ T := le_trans hpW hWT
    have hT3 : ws ≤ T := le_trans hsW hWT
    omega
  have h7 : s * wc ≤ T := h1
  unfold relaxBitOps
  change s * wc + s * (wc + 2) +
      s ^ 2 * (wc * wG + (wc + wG) * wc + wp) +
      s ^ 2 * (wc * wD + (wc + wD) * wc + ws) +
      (we * wp + ws) + 2 * (we + wp + ws) + s * wc ≤ 64 * T
  omega

theorem relaxBitOps_poly_bound (s Lq Lκ LG : ℕ) :
    relaxBitOps s (coordBits Lq Lκ) LG (d2EntryBits s Lq Lκ)
      (primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) (denBitBound s Lq Lκ)
    ≤ relaxBitOpsPoly s Lq Lκ LG := by
  simpa [relaxBitOpsPoly] using
    relaxBitOps_le_poly_of_le (s := s) (wc := coordBits Lq Lκ) (wG := LG)
      (wD := d2EntryBits s Lq Lκ) (wp := primKeyBits s Lq Lκ LG)
      (ws := secKeyBits s Lq Lκ) (we := denBitBound s Lq Lκ)
      (C := coordBits Lq Lκ) (G := LG) (D := d2EntryBits s Lq Lκ)
      (P := primKeyBits s Lq Lκ LG) (S := secKeyBits s Lq Lκ)
      (E := denBitBound s Lq Lκ)
      (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _)
      (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _)

lemma relaxBitOpsPoly_pos (s Lq Lκ LG : ℕ) :
    0 < relaxBitOpsPoly s Lq Lκ LG := by
  unfold relaxBitOpsPoly
  dsimp only
  let W := coordBits Lq Lκ + LG + d2EntryBits s Lq Lκ +
    primKeyBits s Lq Lκ LG + secKeyBits s Lq Lκ + denBitBound s Lq Lκ + 1
  change 0 < 64 * ((s + 1) ^ 2 * W ^ 2)
  have hW : 0 < W := by unfold W; omega
  have hsq : 0 < (s + 1) ^ 2 := by positivity
  have hWs : 0 < W ^ 2 := pow_pos hW 2
  exact mul_pos (by norm_num : (0 : ℕ) < 64) (mul_pos hsq hWs)

/-- Actual per-relaxation bit cost for the instance `(GZ, q)`. -/
def actualStepCost {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : ℕ :=
  relaxBitOps s (actualCoordWidth GZ q) (actualGWidth GZ) (actualD2Width GZ q)
    (actualPrimKeyWidth GZ q) (actualSecKeyWidth GZ q) (actualEpsWidth GZ q)

lemma actualStepCost_le_poly {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualStepCost GZ q ≤ relaxBitOpsPoly s Lq Lκ LG := by
  obtain ⟨hc, hg, hd, he, hp, hsec⟩ :=
    actualWidths_le_nominal hG hs hqpow hκ hLG
  unfold actualStepCost
  simpa [relaxBitOpsPoly] using
    relaxBitOps_le_poly_of_le (s := s) (wc := actualCoordWidth GZ q)
      (wG := actualGWidth GZ) (wD := actualD2Width GZ q)
      (wp := actualPrimKeyWidth GZ q) (ws := actualSecKeyWidth GZ q)
      (we := actualEpsWidth GZ q) (C := coordBits Lq Lκ) (G := LG)
      (D := d2EntryBits s Lq Lκ) (P := primKeyBits s Lq Lκ LG)
      (S := secKeyBits s Lq Lκ) (E := denBitBound s Lq Lκ)
      (le_trans hc (Nat.le_succ _)) hg hd hp hsec he

theorem dijkstra_total_bit_ops_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualStepCost GZ q ≤ relaxBitOpsPoly s Lq Lκ LG ∧
    (3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card) * actualStepCost GZ q
      < 2 * 6 ^ s * relaxBitOpsPoly s Lq Lκ LG := by
  have hstep : actualStepCost GZ q ≤ relaxBitOpsPoly s Lq Lκ LG :=
    actualStepCost_le_poly hG hs hqpow hκ hLG
  obtain ⟨R, hR⟩ := flat_dijkstra_mod3_rat hG hq
  have hrel : 3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card
      < 2 * 6 ^ s := hR.2.2.2.1
  have hpos : 0 < relaxBitOpsPoly s Lq Lκ LG := relaxBitOpsPoly_pos s Lq Lκ LG
  have hmono : (3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card)
        * actualStepCost GZ q
      ≤ (3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card)
        * relaxBitOpsPoly s Lq Lκ LG :=
    Nat.mul_le_mul (le_refl _) hstep
  have hstrict : (3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card)
        * relaxBitOpsPoly s Lq Lκ LG
      < (2 * 6 ^ s) * relaxBitOpsPoly s Lq Lκ LG :=
    Nat.mul_lt_mul_of_pos_right hrel hpos
  exact ⟨hstep, lt_of_le_of_lt hmono hstrict⟩

theorem dijkstra_working_table_bit_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hq : 1 ≤ q) (hqpow : q ≤ 2 ^ Lq)
    (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st) :
    (∀ c x, st.tab c = some x → ∀ i : Fin s,
      (x i).natAbs < 2 ^ (coordBits Lq Lκ - 1) ∧
      Nat.log2 (x i).natAbs + 2 ≤ actualCoordWidth GZ q) ∧
    (Fintype.card (V3 s) * Fintype.card (Fin s)) * actualCoordWidth GZ q
      ≤ (s * 3 ^ s) * coordBits Lq Lκ := by
  have hcoord : actualCoordWidth GZ q ≤ coordBits Lq Lκ :=
    actualCoordWidth_le hG hs hqpow hκ
  have hstored : ∀ c x, st.tab c = some x → ∀ i : Fin s,
      (x i).natAbs < 2 ^ (coordBits Lq Lκ - 1) ∧
      Nat.log2 (x i).natAbs + 2 ≤ actualCoordWidth GZ q :=
    fun c x htab i => reachable_tab_coord_actual_bits hG hq hqpow hκ hreach htab i
  have hcard : Fintype.card (V3 s) * Fintype.card (Fin s) = s * 3 ^ s :=
    (dijkstra_working_table_bound s).2.2
  have htable : (Fintype.card (V3 s) * Fintype.card (Fin s)) * actualCoordWidth GZ q
      ≤ (s * 3 ^ s) * coordBits Lq Lκ := by
    rw [hcard]
    exact Nat.mul_le_mul (le_refl (s * 3 ^ s)) hcoord
  exact ⟨hstored, htable⟩

end

end VoronoiHalving6sFullLean4

#print axioms VoronoiHalving6sFullLean4.denEps_pos
#print axioms VoronoiHalving6sFullLean4.epsRat_pos
#print axioms VoronoiHalving6sFullLean4.epsRat_num_eq_one
#print axioms VoronoiHalving6sFullLean4.epsRat_num_natAbs_eq_one
#print axioms VoronoiHalving6sFullLean4.epsRat_den_eq
#print axioms VoronoiHalving6sFullLean4.one_le_minGap_int
#print axioms VoronoiHalving6sFullLean4.Dmax_le_matAbsSum_mul_sq
#print axioms VoronoiHalving6sFullLean4.epsRat_le_epsFinal
#print axioms VoronoiHalving6sFullLean4.ceil_invDiagSumQ_le
#print axioms VoronoiHalving6sFullLean4.epsRat_den_bit_bound
#print axioms VoronoiHalving6sFullLean4.flat_dijkstra_mod3_rat
#print axioms VoronoiHalving6sFullLean4.reachable_tab_coord_bound
#print axioms VoronoiHalving6sFullLean4.reachable_tab_coord_bound_final
#print axioms VoronoiHalving6sFullLean4.reachable_tab_coord_bound_rat
#print axioms VoronoiHalving6sFullLean4.reachable_tab_coord_bit_bound
#print axioms VoronoiHalving6sFullLean4.reachable_tab_coord_bit_bound_final
#print axioms VoronoiHalving6sFullLean4.qZ_Hrat_lt_iff_combinedIntKey
#print axioms VoronoiHalving6sFullLean4.qZ_Hrat_eq_iff_combinedIntKey
#print axioms VoronoiHalving6sFullLean4.secKey_bit_bound
#print axioms VoronoiHalving6sFullLean4.primKey_bit_bound
#print axioms VoronoiHalving6sFullLean4.combinedIntKey_bit_bound
#print axioms VoronoiHalving6sFullLean4.condG_scale_invariance_key_unbounded
#print axioms VoronoiHalving6sFullLean4.epsRat_den_log2_bound
#print axioms VoronoiHalving6sFullLean4.secKey_log2_bound
#print axioms VoronoiHalving6sFullLean4.primKey_log2_bound
#print axioms VoronoiHalving6sFullLean4.combinedIntKey_log2_bound
#print axioms VoronoiHalving6sFullLean4.actualWidths_le_nominal
#print axioms VoronoiHalving6sFullLean4.reachable_stored_actual_widths
#print axioms VoronoiHalving6sFullLean4.actualStepCost_le_poly
#print axioms VoronoiHalving6sFullLean4.relaxBitOps_poly_bound
#print axioms VoronoiHalving6sFullLean4.dijkstra_total_bit_ops_bound
#print axioms VoronoiHalving6sFullLean4.dijkstra_working_table_bit_bound
