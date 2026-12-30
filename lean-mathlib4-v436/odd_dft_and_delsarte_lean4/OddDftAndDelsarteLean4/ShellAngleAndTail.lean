import OddDftAndDelsarteLean4.GegenbauerPositivity
import OddDftAndDelsarteLean4.BanaszczykPoisson
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic

namespace OddDftAndDelsarteLean4

open scoped BigOperators

noncomputable section

/-! ### Shell angle inequalities -/

lemma shell_core_ineq {a u r₁ r₂ : ℝ} (ha : 0 < a) (h1a : a ≤ r₁) (h1u : r₁ ≤ u)
    (h2a : a ≤ r₂) (h2u : r₂ ≤ u) (hud : u * (u - a) ≤ 1) :
    u ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1) ≤ (2 * u ^ 2 - 1) * (r₁ * r₂) := by
  have hu : 0 < u := lt_of_lt_of_le ha (le_trans h1a h1u)
  have hD : 0 ≤ (2 * u ^ 2 - 1) * (r₁ * r₂) - u ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1) := by
    have hgoal : (2 * u ^ 2 - 1) * (r₁ * r₂) - u ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1)
        = u ^ 2 - r₁ * r₂ - u ^ 2 * (r₁ - r₂) ^ 2 := by ring
    rw [hgoal]
    rcases le_total r₁ r₂ with hle | hle
    · let v : ℝ := r₂ - r₁
      let m : ℝ := u - r₂
      have hv0 : 0 ≤ v := by dsimp [v]; linarith
      have hm0 : 0 ≤ m := by dsimp [m]; linarith
      have hv_le : v ≤ u - a := by dsimp [v]; linarith
      have huv : u * v ≤ 1 := by
        calc u * v ≤ u * (u - a) := mul_le_mul_of_nonneg_left hv_le hu.le
          _ ≤ 1 := hud
      have hterm1 : 0 ≤ u * v * (1 - u * v) :=
        mul_nonneg (mul_nonneg hu.le hv0) (sub_nonneg.mpr huv)
      have hterm2 : 0 ≤ m * (2 * u - v - m) := by
        apply mul_nonneg hm0
        dsimp [v, m]
        linarith
      have hid : u ^ 2 - r₁ * r₂ - u ^ 2 * (r₁ - r₂) ^ 2
          = u * v * (1 - u * v) + m * (2 * u - v - m) := by
        dsimp [v, m]
        ring
      rw [hid]
      linarith
    · let v : ℝ := r₁ - r₂
      let m : ℝ := u - r₁
      have hv0 : 0 ≤ v := by dsimp [v]; linarith
      have hm0 : 0 ≤ m := by dsimp [m]; linarith
      have hv_le : v ≤ u - a := by dsimp [v]; linarith
      have huv : u * v ≤ 1 := by
        calc u * v ≤ u * (u - a) := mul_le_mul_of_nonneg_left hv_le hu.le
          _ ≤ 1 := hud
      have hterm1 : 0 ≤ u * v * (1 - u * v) :=
        mul_nonneg (mul_nonneg hu.le hv0) (sub_nonneg.mpr huv)
      have hterm2 : 0 ≤ m * (2 * u - v - m) := by
        apply mul_nonneg hm0
        dsimp [v, m]
        linarith
      have hid : u ^ 2 - r₁ * r₂ - u ^ 2 * (r₁ - r₂) ^ 2
          = u * v * (1 - u * v) + m * (2 * u - v - m) := by
        dsimp [v, m]
        ring
      rw [hid]
      linarith
  linarith

lemma le_of_sq_le_sq_of_nonneg {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  by_contra hlt
  have hlt' : y < x := not_le.mp hlt
  have hpos : 0 < x - y := sub_pos.mpr hlt'
  have hsum : 0 < x + y := by linarith
  nlinarith [mul_pos hpos hsum]

theorem shell_inner_le_true_gamma (s : ℕ) (u_k u_k1 : ℝ) (v₁ v₂ : Fin s → ℝ)
    (hu_pos : 0 < u_k) (hu_le : u_k ≤ u_k1)
    (hu_prod : u_k1 * (u_k1 - u_k) ≤ 1)
    (h1_lo : u_k ^ 2 ≤ ∑ i : Fin s, (v₁ i) ^ 2)
    (h1_hi : ∑ i : Fin s, (v₁ i) ^ 2 ≤ u_k1 ^ 2)
    (h2_lo : u_k ^ 2 ≤ ∑ i : Fin s, (v₂ i) ^ 2)
    (h2_hi : ∑ i : Fin s, (v₂ i) ^ 2 ≤ u_k1 ^ 2)
    (hsep : 1 ≤ ∑ i : Fin s, (v₁ i - v₂ i) ^ 2) :
    (∑ i : Fin s, v₁ i * v₂ i) /
        (Real.sqrt (∑ i : Fin s, (v₁ i) ^ 2) *
          Real.sqrt (∑ i : Fin s, (v₂ i) ^ 2))
      ≤ 1 - 1 / (2 * u_k1 ^ 2) := by
  have hu1_pos : 0 < u_k1 := lt_of_lt_of_le hu_pos hu_le
  let sq1 : ℝ := ∑ i : Fin s, (v₁ i) ^ 2
  let sq2 : ℝ := ∑ i : Fin s, (v₂ i) ^ 2
  let ip : ℝ := ∑ i : Fin s, v₁ i * v₂ i
  have hsq1_pos : 0 < sq1 := lt_of_lt_of_le (sq_pos_of_pos hu_pos) h1_lo
  have hsq2_pos : 0 < sq2 := lt_of_lt_of_le (sq_pos_of_pos hu_pos) h2_lo
  let r₁ : ℝ := Real.sqrt sq1
  let r₂ : ℝ := Real.sqrt sq2
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hsq1_pos
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hsq2_pos
  have hr₁_sq : r₁ ^ 2 = sq1 := Real.sq_sqrt hsq1_pos.le
  have hr₂_sq : r₂ ^ 2 = sq2 := Real.sq_sqrt hsq2_pos.le
  have h1a : u_k ≤ r₁ := le_of_sq_le_sq_of_nonneg hu_pos.le hr₁_pos.le (by rw [hr₁_sq]; exact h1_lo)
  have h1u : r₁ ≤ u_k1 := le_of_sq_le_sq_of_nonneg hr₁_pos.le hu1_pos.le (by rw [hr₁_sq]; exact h1_hi)
  have h2a : u_k ≤ r₂ := le_of_sq_le_sq_of_nonneg hu_pos.le hr₂_pos.le (by rw [hr₂_sq]; exact h2_lo)
  have h2u : r₂ ≤ u_k1 := le_of_sq_le_sq_of_nonneg hr₂_pos.le hu1_pos.le (by rw [hr₂_sq]; exact h2_hi)
  have hsep' : 2 * ip ≤ sq1 + sq2 - 1 := by
    have hsub : ∑ i : Fin s, (v₁ i - v₂ i) ^ 2 = sq1 + sq2 - 2 * ip := by
      dsimp [sq1, sq2, ip]
      have hterm : ∀ i : Fin s,
          (v₁ i - v₂ i) ^ 2 = (v₁ i) ^ 2 - 2 * v₁ i * v₂ i + (v₂ i) ^ 2 := by
        intro i
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : ∑ i : Fin s, 2 * v₁ i * v₂ i = 2 * ∑ i : Fin s, v₁ i * v₂ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      rw [h2]
      ring
    linarith [hsep, hsub]
  have hcore : u_k1 ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1) ≤ (2 * u_k1 ^ 2 - 1) * (r₁ * r₂) :=
    shell_core_ineq hu_pos h1a h1u h2a h2u hu_prod
  have hmul : u_k1 ^ 2 * (sq1 + sq2 - 1) ≤ (2 * u_k1 ^ 2 - 1) * (r₁ * r₂) := by
    rwa [hr₁_sq, hr₂_sq] at hcore
  have hu2_pos : 0 < u_k1 ^ 2 := sq_pos_of_pos hu1_pos
  have hbound : sq1 + sq2 - 1 ≤ ((2 * u_k1 ^ 2 - 1) / u_k1 ^ 2) * (r₁ * r₂) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu2_pos]
    nlinarith [hmul]
  have hhalf : ip ≤ ((2 * u_k1 ^ 2 - 1) / (2 * u_k1 ^ 2)) * (r₁ * r₂) := by
    have hbound2 : (1 / 2 : ℝ) * (sq1 + sq2 - 1)
        ≤ (1 / 2 : ℝ) * (((2 * u_k1 ^ 2 - 1) / u_k1 ^ 2) * (r₁ * r₂)) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    have hcoef2 : (1 / 2 : ℝ) * (((2 * u_k1 ^ 2 - 1) / u_k1 ^ 2) * (r₁ * r₂))
        = ((2 * u_k1 ^ 2 - 1) / (2 * u_k1 ^ 2)) * (r₁ * r₂) := by
      field_simp
    nlinarith [hsep', hbound2, hcoef2]
  have hcoef : (2 * u_k1 ^ 2 - 1) / (2 * u_k1 ^ 2) = 1 - 1 / (2 * u_k1 ^ 2) := by
    field_simp
  have hpos : 0 < r₁ * r₂ := mul_pos hr₁_pos hr₂_pos
  change ip / (r₁ * r₂) ≤ 1 - 1 / (2 * u_k1 ^ 2)
  rw [div_le_iff₀ hpos, ← hcoef]
  exact hhalf

theorem naive_shell_gamma_lt_true {u_k u_k1 : ℝ} (hu_pos : 0 < u_k) (hu_lt : u_k < u_k1)
    (hu_prod : u_k1 * (u_k1 - u_k) < 1) :
    (u_k1 ^ 2 + u_k ^ 2 - 1) / (2 * u_k * u_k1) < 1 - 1 / (2 * u_k1 ^ 2) := by
  have hu1_pos : 0 < u_k1 := lt_trans hu_pos hu_lt
  have hdiff : 0 < (1 - 1 / (2 * u_k1 ^ 2)) - (u_k1 ^ 2 + u_k ^ 2 - 1) / (2 * u_k * u_k1) := by
    have hid : (1 - 1 / (2 * u_k1 ^ 2)) - (u_k1 ^ 2 + u_k ^ 2 - 1) / (2 * u_k * u_k1)
        = (u_k1 - u_k) * (1 - u_k1 * (u_k1 - u_k)) / (2 * u_k * u_k1 ^ 2) := by
      field_simp [hu_pos.ne', hu1_pos.ne']
      ring
    rw [hid]
    apply div_pos
    · exact mul_pos (sub_pos.mpr hu_lt) (sub_pos.mpr hu_prod)
    · positivity
  linarith

lemma sum_fin_eq_zero_one {s : ℕ} (hs : 2 ≤ s) (f : Fin s → ℝ)
    (h : ∀ i : Fin s, i.val ≠ 0 → i.val ≠ 1 → f i = 0) :
    ∑ i : Fin s, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h01
    have := congrArg Fin.val h01
    simp [i0, i1] at this
  have hsum : ∑ i : Fin s, f i = ∑ i ∈ ({i0, i1} : Finset (Fin s)), f i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    have hx' : x ≠ i0 ∧ x ≠ i1 := by
      simpa [i0, i1] using hx
    apply h
    · intro h0
      exact hx'.1 (Fin.ext (by simp [i0, h0]))
    · intro h1
      exact hx'.2 (Fin.ext (by simp [i1, h1]))
  rw [hsum, Finset.sum_pair hne]

noncomputable def naiveVec₁ (s : ℕ) (u : ℝ) : Fin s → ℝ :=
  fun i => if i.val = 0 then Real.sqrt (u ^ 2 - 1 / 4)
    else if i.val = 1 then (1 / 2 : ℝ) else 0

noncomputable def naiveVec₂ (s : ℕ) (u : ℝ) : Fin s → ℝ :=
  fun i => if i.val = 0 then Real.sqrt (u ^ 2 - 1 / 4)
    else if i.val = 1 then (-1 / 2 : ℝ) else 0

theorem naive_shell_gamma_refuted {s : ℕ} (hs : 2 ≤ s) {u : ℝ} (hu : 1 / 2 ≤ u) :
    ∃ v₁ v₂ : Fin s → ℝ,
      Real.sqrt (∑ i : Fin s, (v₁ i) ^ 2) = u ∧
      Real.sqrt (∑ i : Fin s, (v₂ i) ^ 2) = u ∧
      Real.sqrt (∑ i : Fin s, (v₁ i - v₂ i) ^ 2) = 1 ∧
      (∑ i : Fin s, v₁ i * v₂ i) /
        (Real.sqrt (∑ i : Fin s, (v₁ i) ^ 2) *
          Real.sqrt (∑ i : Fin s, (v₂ i) ^ 2))
        = 1 - 1 / (2 * u ^ 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hrad : 0 ≤ u ^ 2 - 1 / 4 := by nlinarith
  have hsqrt_sq : (Real.sqrt (u ^ 2 - 1 / 4)) ^ 2 = u ^ 2 - 1 / 4 := Real.sq_sqrt hrad
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let v₁ : Fin s → ℝ := naiveVec₁ s u
  let v₂ : Fin s → ℝ := naiveVec₂ s u
  have hv1_i0 : v₁ i0 = Real.sqrt (u ^ 2 - 1 / 4) := by
    simp [v₁, naiveVec₁, i0]
  have hv1_i1 : v₁ i1 = (1 / 2 : ℝ) := by
    simp [v₁, naiveVec₁, i1]
  have hv2_i0 : v₂ i0 = Real.sqrt (u ^ 2 - 1 / 4) := by
    simp [v₂, naiveVec₂, i0]
  have hv2_i1 : v₂ i1 = (-1 / 2 : ℝ) := by
    simp [v₂, naiveVec₂, i1]
  have h1zero : ∀ i : Fin s, i.val ≠ 0 → i.val ≠ 1 → (v₁ i) ^ 2 = 0 := by
    intro i h0 h1
    simp [v₁, naiveVec₁, h0, h1]
  have h2zero : ∀ i : Fin s, i.val ≠ 0 → i.val ≠ 1 → (v₂ i) ^ 2 = 0 := by
    intro i h0 h1
    simp [v₂, naiveVec₂, h0, h1]
  have hdzero : ∀ i : Fin s, i.val ≠ 0 → i.val ≠ 1 → (v₁ i - v₂ i) ^ 2 = 0 := by
    intro i h0 h1
    simp [v₁, v₂, naiveVec₁, naiveVec₂, h0, h1]
  have hipzero : ∀ i : Fin s, i.val ≠ 0 → i.val ≠ 1 → v₁ i * v₂ i = 0 := by
    intro i h0 h1
    simp [v₁, v₂, naiveVec₁, naiveVec₂, h0, h1]
  have hsq1 : ∑ i : Fin s, (v₁ i) ^ 2 = u ^ 2 := by
    rw [sum_fin_eq_zero_one hs (fun i => (v₁ i) ^ 2) h1zero]
    change (v₁ i0) ^ 2 + (v₁ i1) ^ 2 = u ^ 2
    rw [hv1_i0, hv1_i1, hsqrt_sq]
    ring
  have hsq2 : ∑ i : Fin s, (v₂ i) ^ 2 = u ^ 2 := by
    rw [sum_fin_eq_zero_one hs (fun i => (v₂ i) ^ 2) h2zero]
    change (v₂ i0) ^ 2 + (v₂ i1) ^ 2 = u ^ 2
    rw [hv2_i0, hv2_i1, hsqrt_sq]
    ring
  have hdiff : ∑ i : Fin s, (v₁ i - v₂ i) ^ 2 = 1 := by
    rw [sum_fin_eq_zero_one hs (fun i => (v₁ i - v₂ i) ^ 2) hdzero]
    change (v₁ i0 - v₂ i0) ^ 2 + (v₁ i1 - v₂ i1) ^ 2 = 1
    rw [hv1_i0, hv1_i1, hv2_i0, hv2_i1]
    norm_num
  have hip : ∑ i : Fin s, v₁ i * v₂ i = u ^ 2 - 1 / 2 := by
    rw [sum_fin_eq_zero_one hs (fun i => v₁ i * v₂ i) hipzero]
    change v₁ i0 * v₂ i0 + v₁ i1 * v₂ i1 = u ^ 2 - 1 / 2
    rw [hv1_i0, hv1_i1, hv2_i0, hv2_i1]
    have hprod : Real.sqrt (u ^ 2 - 1 / 4) * Real.sqrt (u ^ 2 - 1 / 4) = u ^ 2 - 1 / 4 := by
      rw [← sq]
      exact hsqrt_sq
    rw [hprod]
    ring
  refine ⟨v₁, v₂, ?_, ?_, ?_, ?_⟩
  · rw [hsq1, Real.sqrt_sq hu_pos.le]
  · rw [hsq2, Real.sqrt_sq hu_pos.le]
  · rw [hdiff, Real.sqrt_one]
  · rw [hsq1, hsq2, hip, Real.sqrt_sq hu_pos.le]
    field_simp [hu_pos.ne']

/-! ### Scaling and unit vectors -/

lemma sum_sq_div_sq {s : ℕ} (v : Fin s → ℝ) (c : ℝ) :
    ∑ i : Fin s, (v i / c) ^ 2 = (∑ i : Fin s, (v i) ^ 2) / c ^ 2 := by
  simp_rw [div_pow]
  rw [Finset.sum_div]

lemma sum_sq_div_sqrt {s : ℕ} (v : Fin s → ℝ) {c : ℝ} (hc : 0 < c) :
    ∑ i : Fin s, (v i / Real.sqrt c) ^ 2 = (∑ i : Fin s, (v i) ^ 2) / c := by
  rw [sum_sq_div_sq v (Real.sqrt c), Real.sq_sqrt hc.le]

def unitVec {s : ℕ} (v : Fin s → ℝ) : Fin s → ℝ :=
  fun i => v i / Real.sqrt (∑ j : Fin s, (v j) ^ 2)

lemma unitVec_sq_sum {s : ℕ} (v : Fin s → ℝ) (hS : 0 < ∑ j : Fin s, (v j) ^ 2) :
    ∑ i : Fin s, (unitVec v i) ^ 2 = 1 := by
  have hSne : (∑ j : Fin s, (v j) ^ 2) ≠ 0 := hS.ne'
  dsimp [unitVec]
  rw [sum_sq_div_sq v (Real.sqrt (∑ j : Fin s, (v j) ^ 2)), Real.sq_sqrt hS.le]
  field_simp [hSne]

lemma unitVec_inner_eq {s : ℕ} (v₁ v₂ : Fin s → ℝ)
    (_h1 : 0 < ∑ j : Fin s, (v₁ j) ^ 2) (_h2 : 0 < ∑ j : Fin s, (v₂ j) ^ 2) :
    ∑ i : Fin s, unitVec v₁ i * unitVec v₂ i
      = (∑ i : Fin s, v₁ i * v₂ i) /
        (Real.sqrt (∑ j : Fin s, (v₁ j) ^ 2) * Real.sqrt (∑ j : Fin s, (v₂ j) ^ 2)) := by
  dsimp [unitVec]
  simp_rw [div_mul_div_comm]
  rw [Finset.sum_div]

lemma unitVec_div_sqrt {s : ℕ} (v : Fin s → ℝ) {c : ℝ} (hc : 0 < c)
    (hS : 0 < ∑ j : Fin s, (v j) ^ 2) :
    unitVec (fun i => v i / Real.sqrt c) = unitVec v := by
  funext i
  dsimp [unitVec]
  rw [sum_sq_div_sqrt v hc, Real.sqrt_div hS.le]
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hs : Real.sqrt (∑ j : Fin s, (v j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  field_simp [hsc, hs]

/-! ### Full-rank lattices and theta tails -/

structure FullRankLattice (s : ℕ) where
  B : Matrix (Fin s) (Fin s) ℝ
  det_ne_zero : B.det ≠ 0

namespace FullRankLattice

def vec {s : ℕ} (Λ : FullRankLattice s) (n : Fin s → ℤ) : Fin s → ℝ :=
  Λ.B.mulVec (fun i => (n i : ℝ))

def sqNorm {s : ℕ} (Λ : FullRankLattice s) (n : Fin s → ℤ) : ℝ :=
  ∑ i : Fin s, (Λ.vec n i) ^ 2

@[simp] lemma vec_zero {s : ℕ} (Λ : FullRankLattice s) : Λ.vec 0 = 0 := by
  have harg : (fun i : Fin s => ((0 : Fin s → ℤ) i : ℝ)) = 0 := by
    funext i
    simp
  rw [vec, harg]
  exact Matrix.mulVec_zero Λ.B

@[simp] lemma sqNorm_zero {s : ℕ} (Λ : FullRankLattice s) : Λ.sqNorm 0 = 0 := by
  simp [sqNorm, vec_zero]

lemma sqNorm_nonneg {s : ℕ} (Λ : FullRankLattice s) (n : Fin s → ℤ) :
    0 ≤ Λ.sqNorm n := by
  apply Finset.sum_nonneg
  intro i _
  exact sq_nonneg _

lemma vec_sub {s : ℕ} (Λ : FullRankLattice s) (n₁ n₂ : Fin s → ℤ) :
    Λ.vec (n₁ - n₂) = Λ.vec n₁ - Λ.vec n₂ := by
  simp only [vec]
  have hx : (fun i : Fin s => ((n₁ - n₂) i : ℝ))
      = (fun i : Fin s => (n₁ i : ℝ)) - (fun i : Fin s => (n₂ i : ℝ)) := by
    funext i
    simp [Int.cast_sub]
  rw [hx, Matrix.mulVec_sub]

lemma sqNorm_sub_eq {s : ℕ} (Λ : FullRankLattice s) (n₁ n₂ : Fin s → ℤ) :
    Λ.sqNorm (n₁ - n₂) = ∑ i : Fin s, (Λ.vec n₁ i - Λ.vec n₂ i) ^ 2 := by
  simp [sqNorm, vec_sub, Pi.sub_apply]

end FullRankLattice

def HasMinSqNorm {s : ℕ} (Λ : FullRankLattice s) (c₀ : ℝ) : Prop :=
  ∀ n : Fin s → ℤ, n ≠ 0 → c₀ ≤ Λ.sqNorm n

namespace FullRankLattice

lemma sqNorm_sub_ge {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ}
    (hmin : HasMinSqNorm Λ c₀) {n₁ n₂ : Fin s → ℤ} (hne : n₁ ≠ n₂) :
    c₀ ≤ ∑ i : Fin s, (Λ.vec n₁ i - Λ.vec n₂ i) ^ 2 := by
  have hsub_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
  have h := hmin (n₁ - n₂) hsub_ne
  rwa [sqNorm_sub_eq] at h

end FullRankLattice

/-! ### Invertible matrix lower bound and finite level sets -/

lemma exists_sqNorm_lower_bound {s : ℕ} (hs : 1 ≤ s) (Λ : FullRankLattice s) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ n : Fin s → ℤ,
      μ * ∑ i : Fin s, (n i : ℝ) ^ 2 ≤ Λ.sqNorm n := by
  let C : Matrix (Fin s) (Fin s) ℝ := Λ.B⁻¹
  have hBunit : IsUnit Λ.B.det := isUnit_iff_ne_zero.mpr Λ.det_ne_zero
  have hCB : C * Λ.B = 1 := Matrix.nonsing_inv_mul Λ.B hBunit
  let M : ℝ := ∑ j : Fin s, ∑ i : Fin s, (C j i) ^ 2
  have hrow_nonneg : ∀ j : Fin s, 0 ≤ ∑ i : Fin s, (C j i) ^ 2 := by
    intro j
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (C j i))
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact Finset.sum_nonneg (fun j _ => hrow_nonneg j)
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hrows0 : ∀ j : Fin s, ∑ i : Fin s, (C j i) ^ 2 = 0 := by
      intro j
      have hle : ∑ i : Fin s, (C j i) ^ 2 ≤ M := by
        dsimp [M]
        exact Finset.single_le_sum (fun k _ => hrow_nonneg k) (Finset.mem_univ j)
      have hj := hrow_nonneg j
      linarith
    have hCzero : ∀ j i, C j i = 0 := by
      intro j i
      have hrow := hrows0 j
      have hle : (C j i) ^ 2 ≤ ∑ k : Fin s, (C j k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (C j k)) (Finset.mem_univ i)
      have hsq : (C j i) ^ 2 = 0 := by
        have := sq_nonneg (C j i)
        linarith
      exact sq_eq_zero_iff.mp hsq
    have hCmat0 : C = 0 := by
      ext j i
      exact hCzero j i
    have h10 : (1 : Matrix (Fin s) (Fin s) ℝ) = 0 := by
      rw [← hCB, hCmat0]
      simp
    let i0 : Fin s := ⟨0, by omega⟩
    have hone : (1 : ℝ) = 0 := by
      simpa using congrFun (congrFun h10 i0) i0
    exact one_ne_zero hone
  have hMpos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM_ne)
  refine ⟨M⁻¹, inv_pos.mpr hMpos, ?_⟩
  intro n
  let x : Fin s → ℝ := fun i => (n i : ℝ)
  let y : Fin s → ℝ := Λ.vec n
  have hy : y = Λ.B.mulVec x := rfl
  have hx_eq : x = C.mulVec y := by
    rw [hy, Matrix.mulVec_mulVec x C Λ.B, hCB, Matrix.one_mulVec]
  have hrow_bound : ∀ j : Fin s, (x j) ^ 2 ≤ (∑ i : Fin s, (C j i) ^ 2) * (∑ i : Fin s, (y i) ^ 2) := by
    intro j
    have hxj : x j = ∑ i : Fin s, C j i * y i := by
      have h := congrFun hx_eq j
      rw [Matrix.mulVec_apply] at h
      simpa [dotProduct, Matrix.row] using h
    rw [hxj]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => C j i) y
  have hsum_bound : ∑ j : Fin s, (x j) ^ 2 ≤ M * ∑ i : Fin s, (y i) ^ 2 := by
    have h1 : ∑ j : Fin s, (x j) ^ 2
        ≤ ∑ j : Fin s, (∑ i : Fin s, (C j i) ^ 2) * (∑ i : Fin s, (y i) ^ 2) :=
      Finset.sum_le_sum (fun j _ => hrow_bound j)
    have h2 : ∑ j : Fin s, (∑ i : Fin s, (C j i) ^ 2) * (∑ i : Fin s, (y i) ^ 2)
        = M * ∑ i : Fin s, (y i) ^ 2 := by
      dsimp [M]
      rw [← Finset.sum_mul]
    linarith
  have hsq : Λ.sqNorm n = ∑ i : Fin s, (y i) ^ 2 := rfl
  rw [hsq]
  calc M⁻¹ * ∑ i : Fin s, (n i : ℝ) ^ 2
      = M⁻¹ * ∑ j : Fin s, (x j) ^ 2 := rfl
    _ ≤ M⁻¹ * (M * ∑ i : Fin s, (y i) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_bound (inv_pos.mpr hMpos).le
    _ = ∑ i : Fin s, (y i) ^ 2 := by
        field_simp [hMpos.ne']

lemma finite_set_sqNorm_le {s : ℕ} (Λ : FullRankLattice s) (B : ℝ) :
    Set.Finite {n : Fin s → ℤ | Λ.sqNorm n ≤ B} := by
  by_cases hs : s = 0
  · subst s
    refine Set.Finite.subset (Set.finite_singleton (0 : Fin 0 → ℤ)) ?_
    intro n _
    funext i
    exact i.elim0
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
    obtain ⟨μ, hμpos, hμ⟩ := exists_sqNorm_lower_bound hs1 Λ
    let Cb : ℝ := max 0 (B / μ)
    obtain ⟨K, hK⟩ := exists_nat_gt (max 1 Cb)
    have hK1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    have hKC : Cb < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
    have hKsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    let T : Finset (Fin s → ℤ) :=
      Fintype.piFinset (fun _ : Fin s => Finset.Icc (-(K : ℤ)) (K : ℤ))
    refine Set.Finite.subset (Finset.finite_toSet T) ?_
    intro n hn
    have hcoord : ∀ i : Fin s, (n i : ℝ) ^ 2 ≤ Cb := by
      intro i
      have hle_sum : (n i : ℝ) ^ 2 ≤ ∑ j : Fin s, (n j : ℝ) ^ 2 := by
        exact Finset.single_le_sum (fun j _ => sq_nonneg ((n j : ℝ))) (Finset.mem_univ i)
      have h1 := hμ n
      have h2 : μ * (n i : ℝ) ^ 2 ≤ μ * ∑ j : Fin s, (n j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hle_sum hμpos.le
      have hchain : μ * (n i : ℝ) ^ 2 ≤ B := le_trans (le_trans h2 h1) hn
      have h3 : (n i : ℝ) ^ 2 ≤ B / μ := by
        rw [le_div_iff₀ hμpos]
        simpa [mul_comm] using hchain
      exact le_trans h3 (le_max_right _ _)
    have hmem : ∀ i : Fin s, n i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro i
      have hsq_lt : (n i : ℝ) ^ 2 < (K : ℝ) ^ 2 := by
        have hle := hcoord i
        linarith
      have hbound := abs_lt_of_sq_lt_sq' hsq_lt hKpos.le
      rw [Finset.mem_Icc]
      constructor
      · have hlow : (-(K : ℝ)) < (n i : ℝ) := by simpa using hbound.1
        exact_mod_cast hlow.le
      · have hhigh : (n i : ℝ) < (K : ℝ) := hbound.2
        exact_mod_cast hhigh.le
    change n ∈ T
    rw [show T = Fintype.piFinset (fun _ : Fin s => Finset.Icc (-(K : ℤ)) (K : ℤ)) from rfl]
    rw [Fintype.mem_piFinset]
    exact hmem

/-! ### Theta tails and total theta sums -/

def thetaTail {s : ℕ} (Λ : FullRankLattice s) (α : ℝ) : ℝ :=
  ∑' n : {n : Fin s → ℤ // n ≠ 0}, Real.exp (-α * Λ.sqNorm n.1)

def thetaTotal {s : ℕ} (Λ : FullRankLattice s) (α : ℝ) : ℝ :=
  ∑' n : Fin s → ℤ, Real.exp (-α * Λ.sqNorm n)

lemma summable_int_exp_sq {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℤ => Real.exp (-δ * (k : ℝ) ^ 2)) := by
  have hf1 : Summable (fun n : ℕ => Real.exp (-δ * ((n : ℝ) ^ 2))) := by
    apply Real.summable_exp_nat_mul_of_ge (c := -δ) (by linarith)
    intro i
    cases i with
    | zero => simp
    | succ n =>
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      nlinarith
  have hf2 : Summable (fun n : ℕ => Real.exp (-δ * ((-(n + 1) : ℤ) : ℝ) ^ 2)) := by
    have hEq : (fun n : ℕ => Real.exp (-δ * ((-(n + 1) : ℤ) : ℝ) ^ 2))
        = fun n : ℕ => Real.exp (-δ * (((n : ℝ) + 1) ^ 2)) := by
      funext n
      congr 2
      push_cast
      ring
    rw [hEq]
    apply Real.summable_exp_nat_mul_of_ge (c := -δ) (by linarith)
    intro i
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith
  exact Summable.of_nat_of_neg_add_one hf1 hf2

lemma summable_pi_exp_sq {s : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : Fin s → ℤ => Real.exp (-δ * ∑ i : Fin s, (n i : ℝ) ^ 2)) := by
  let g : ℤ → ℝ := fun k => Real.exp (-δ * (k : ℝ) ^ 2)
  have hg0 : ∀ k, 0 ≤ g k := fun k => Real.exp_nonneg _
  have hg : Summable g := summable_int_exp_sq hδ
  have hpi : Summable (fun n : Fin s → ℤ => ∏ i : Fin s, g (n i)) := by
    apply summable_of_sum_le (f := fun n : Fin s → ℤ => ∏ i : Fin s, g (n i))
      (c := (∑' k : ℤ, g k) ^ s)
    · intro n
      exact Finset.prod_nonneg (fun i _ => hg0 (n i))
    · intro u
      let T : Finset ℤ := u.biUnion (fun n => Finset.univ.image (fun i : Fin s => n i))
      have hsub : u ⊆ Fintype.piFinset (fun _ : Fin s => T) := by
        intro n hn
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      have hsum_le : ∑ n ∈ u, ∏ i : Fin s, g (n i)
          ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin s => T), ∏ i : Fin s, g (n i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun n : Fin s → ℤ => ∏ i : Fin s, g (n i)) hsub
          (fun n _ _ => Finset.prod_nonneg (s := Finset.univ) (fun i _ => hg0 (n i)))
      have hprod_sum : ∑ n ∈ Fintype.piFinset (fun _ : Fin s => T), ∏ i : Fin s, g (n i)
          = (∑ k ∈ T, g k) ^ s := by
        rw [Finset.sum_prod_piFinset T (fun (_ : Fin s) k => g k)]
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hT_le : ∑ k ∈ T, g k ≤ ∑' k : ℤ, g k :=
        Summable.sum_le_tsum (f := g) T (fun k _ => hg0 k) hg
      calc ∑ n ∈ u, ∏ i : Fin s, g (n i)
          ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin s => T), ∏ i : Fin s, g (n i) := hsum_le
        _ = (∑ k ∈ T, g k) ^ s := hprod_sum
        _ ≤ (∑' k : ℤ, g k) ^ s :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun k _ => hg0 k)) hT_le s
  have hEq : (fun n : Fin s → ℤ => ∏ i : Fin s, g (n i))
      = fun n : Fin s → ℤ => Real.exp (-δ * ∑ i : Fin s, (n i : ℝ) ^ 2) := by
    funext n
    dsimp [g]
    rw [← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum]
  rwa [hEq] at hpi

theorem summable_thetaTotal {s : ℕ} (Λ : FullRankLattice s) {α c₀ : ℝ}
    (hα : 0 < α) (_hc₀ : 0 < c₀) (_hmin : HasMinSqNorm Λ c₀) :
    Summable (fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n)) := by
  by_cases hs : s = 0
  · subst s
    have hF : ∀ n : Fin 0 → ℤ, Real.exp (-α * Λ.sqNorm n) = 1 := by
      intro n
      have hzero : n = 0 := funext fun i => i.elim0
      rw [hzero, FullRankLattice.sqNorm_zero, mul_zero, Real.exp_zero]
    apply summable_of_sum_le (f := fun n : Fin 0 → ℤ => Real.exp (-α * Λ.sqNorm n)) (c := 1)
    · intro n
      exact Real.exp_nonneg _
    · intro u
      have hsub : u ⊆ ({0} : Finset (Fin 0 → ℤ)) := by
        intro n _
        have hzero : n = 0 := funext fun i => i.elim0
        simp [hzero]
      have hcard : u.card ≤ 1 := by
        calc u.card ≤ ({0} : Finset (Fin 0 → ℤ)).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton 0
      have hsum : ∑ x ∈ u, Real.exp (-α * Λ.sqNorm x) = (u.card : ℝ) := by
        rw [Finset.sum_congr rfl (fun x _ => hF x)]
        simp
      rw [hsum]
      exact_mod_cast hcard
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
    obtain ⟨μ, hμpos, hμ⟩ := exists_sqNorm_lower_bound hs1 Λ
    let δ : ℝ := α * μ
    have hδ : 0 < δ := mul_pos hα hμpos
    have hdom : Summable (fun n : Fin s → ℤ => Real.exp (-δ * ∑ i : Fin s, (n i : ℝ) ^ 2)) :=
      summable_pi_exp_sq hδ
    have hbound : ∀ n : Fin s → ℤ,
        Real.exp (-α * Λ.sqNorm n) ≤ Real.exp (-δ * ∑ i : Fin s, (n i : ℝ) ^ 2) := by
      intro n
      apply Real.exp_le_exp.mpr
      have h1 := hμ n
      have h2 : α * (μ * ∑ i : Fin s, (n i : ℝ) ^ 2) ≤ α * Λ.sqNorm n :=
        mul_le_mul_of_nonneg_left h1 hα.le
      dsimp [δ]
      nlinarith
    exact Summable.of_nonneg_of_le
      (f := fun n : Fin s → ℤ => Real.exp (-δ * ∑ i : Fin s, (n i : ℝ) ^ 2))
      (g := fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n))
      (fun n => Real.exp_nonneg _) hbound hdom

theorem thetaTotal_eq_one_add_thetaTail {s : ℕ} (Λ : FullRankLattice s) {α c₀ : ℝ}
    (hα : 0 < α) (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) :
    thetaTotal Λ α = 1 + thetaTail Λ α := by
  let f : (Fin s → ℤ) → ℝ := fun n => Real.exp (-α * Λ.sqNorm n)
  have hf : Summable f := summable_thetaTotal Λ hα hc₀ hmin
  have hsplit := Summable.sum_add_tsum_compl (f := f)
    (s := ({0} : Finset (Fin s → ℤ))) hf
  have hcompl : ∑' x : ↑((({0} : Finset (Fin s → ℤ)) : Set (Fin s → ℤ))ᶜ), f x
      = thetaTail Λ α := by
    let e : ↑((({0} : Finset (Fin s → ℤ)) : Set (Fin s → ℤ))ᶜ) ≃ {n : Fin s → ℤ // n ≠ 0} :=
      { toFun := fun x => ⟨x.1, by simpa using x.2⟩
        invFun := fun x => ⟨x.1, by simpa using x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := Equiv.tsum_eq e (fun y : {n : Fin s → ℤ // n ≠ 0} => f y.1)
    simpa [thetaTail, f, e] using h
  have hf0 : ∑ x ∈ ({0} : Finset (Fin s → ℤ)), f x = 1 := by
    simp [f]
  rw [hcompl, hf0] at hsplit
  have hres : 1 + thetaTail Λ α = thetaTotal Λ α := by
    simpa [thetaTotal, f] using hsplit
  exact hres.symm

def BanaszczykTailBound : Prop :=
  ∀ {s : ℕ} (_hs : 1 ≤ s) (Λ : FullRankLattice s) (α R : ℝ),
    0 < α → 0 < R →
    let β := α * R ^ 2 / (s : ℝ)
    (1 : ℝ) / 2 < β →
    (∑' n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n},
        Real.exp (-α * Λ.sqNorm n.1)) ≤
      (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2) * thetaTotal Λ α

lemma mulVec_apply_sum {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    M.mulVec v i = ∑ j : n, M i j * v j := rfl

lemma int_cast_sq_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have hpos : (0 : ℤ) < z ^ 2 := sq_pos_of_ne_zero hz
  have h1 : (1 : ℤ) ≤ z ^ 2 := by omega
  have h2 : (1 : ℝ) ≤ ((z ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_pow] using h2

theorem thetaTail_le_embed_dim {s S : ℕ} (_hs : 1 ≤ s) (hsS : s ≤ S) (Λ : FullRankLattice s)
    {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α) (hmin : HasMinSqNorm Λ c₀) :
    ∃ Λ' : FullRankLattice S, HasMinSqNorm Λ' c₀ ∧ thetaTail Λ α ≤ thetaTail Λ' α := by
  classical
  let e : (Fin s ⊕ Fin (S - s)) ≃ Fin S :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsS))
  let D : Matrix (Fin (S - s)) (Fin (S - s)) ℝ :=
    Real.sqrt c₀ • (1 : Matrix (Fin (S - s)) (Fin (S - s)) ℝ)
  let B₁ : Matrix (Fin s ⊕ Fin (S - s)) (Fin s ⊕ Fin (S - s)) ℝ :=
    Matrix.fromBlocks Λ.B 0 0 D
  let B' : Matrix (Fin S) (Fin S) ℝ := fun i j => B₁ (e.symm i) (e.symm j)
  have hB'_eq : B' = Matrix.reindex e e B₁ := by
    ext i j
    simp [B', Matrix.reindex, Matrix.submatrix]
  have hDdet : D.det = (Real.sqrt c₀) ^ (S - s) := by
    dsimp [D]
    rw [Matrix.det_smul]
    simp
  have hDne : D.det ≠ 0 := by
    rw [hDdet]
    exact pow_ne_zero _ (Real.sqrt_pos.mpr hc₀).ne'
  have hdet_B₁ : B₁.det = Λ.B.det * D.det := by
    dsimp [B₁]
    exact Matrix.det_fromBlocks_zero₂₁ Λ.B 0 D
  have hdet : B'.det ≠ 0 := by
    rw [hB'_eq, Matrix.det_reindex_self e B₁, hdet_B₁]
    exact mul_ne_zero Λ.det_ne_zero hDne
  let Λ' : FullRankLattice S := ⟨B', hdet⟩
  have hB'_ll : ∀ i j : Fin s, B' (e (Sum.inl i)) (e (Sum.inl j)) = Λ.B i j := by
    intro i j
    simp [B', B₁, Matrix.fromBlocks_apply₁₁]
  have hB'_lr : ∀ i : Fin s, ∀ k : Fin (S - s), B' (e (Sum.inl i)) (e (Sum.inr k)) = 0 := by
    intro i k
    simp [B', B₁, Matrix.fromBlocks_apply₁₂]
  have hB'_rl : ∀ k : Fin (S - s), ∀ i : Fin s, B' (e (Sum.inr k)) (e (Sum.inl i)) = 0 := by
    intro k i
    simp [B', B₁, Matrix.fromBlocks_apply₂₁]
  have hB'_rr : ∀ k l : Fin (S - s), B' (e (Sum.inr k)) (e (Sum.inr l)) = D k l := by
    intro k l
    simp [B', B₁, Matrix.fromBlocks_apply₂₂]
  have hsum_equiv : ∀ (F : Fin S → ℝ), ∑ j : Fin S, F j = ∑ x : Fin s ⊕ Fin (S - s), F (e x) := by
    intro F
    exact (Equiv.sum_comp e F).symm
  have hvec_l : ∀ (m : Fin S → ℤ) (a : Fin s),
      Λ'.vec m (e (Sum.inl a)) = Λ.vec (fun i : Fin s => m (e (Sum.inl i))) a := by
    intro m a
    dsimp [Λ', FullRankLattice.vec]
    rw [mulVec_apply_sum, hsum_equiv, Fintype.sum_sum_type]
    have hright : ∑ k : Fin (S - s), B' (e (Sum.inl a)) (e (Sum.inr k)) *
        (m (e (Sum.inr k)) : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hB'_lr a k, zero_mul]
    rw [hright, add_zero, mulVec_apply_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hB'_ll a i]
  have hvec_r : ∀ (m : Fin S → ℤ) (k : Fin (S - s)),
      Λ'.vec m (e (Sum.inr k)) = Real.sqrt c₀ * (m (e (Sum.inr k)) : ℝ) := by
    intro m k
    dsimp [Λ', FullRankLattice.vec]
    rw [mulVec_apply_sum, hsum_equiv, Fintype.sum_sum_type]
    have hleft : ∑ i : Fin s, B' (e (Sum.inr k)) (e (Sum.inl i)) *
        (m (e (Sum.inl i)) : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hB'_rl k i, zero_mul]
    rw [hleft, zero_add]
    calc ∑ l : Fin (S - s), B' (e (Sum.inr k)) (e (Sum.inr l)) * (m (e (Sum.inr l)) : ℝ)
        = ∑ l : Fin (S - s), D k l * (m (e (Sum.inr l)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [hB'_rr k l]
      _ = ∑ l : Fin (S - s), (if l = k then Real.sqrt c₀ else 0) * (m (e (Sum.inr l)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro l _
          simp [D, Matrix.smul_apply, Matrix.one_apply, eq_comm]
      _ = Real.sqrt c₀ * (m (e (Sum.inr k)) : ℝ) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk
            simp [hlk]
          · intro hk
            exact False.elim (hk (Finset.mem_univ k))
  have hsq_formula : ∀ m : Fin S → ℤ,
      Λ'.sqNorm m = Λ.sqNorm (fun i : Fin s => m (e (Sum.inl i)))
        + c₀ * ∑ k : Fin (S - s), (m (e (Sum.inr k)) : ℝ) ^ 2 := by
    intro m
    dsimp [FullRankLattice.sqNorm]
    calc ∑ j : Fin S, (Λ'.vec m j) ^ 2
        = ∑ x : Fin s ⊕ Fin (S - s), (Λ'.vec m (e x)) ^ 2 := hsum_equiv _
      _ = ∑ a : Fin s, (Λ'.vec m (e (Sum.inl a))) ^ 2
            + ∑ k : Fin (S - s), (Λ'.vec m (e (Sum.inr k))) ^ 2 := Fintype.sum_sum_type _
      _ = ∑ a : Fin s, (Λ.vec (fun i : Fin s => m (e (Sum.inl i))) a) ^ 2
            + ∑ k : Fin (S - s), (Real.sqrt c₀ * (m (e (Sum.inr k)) : ℝ)) ^ 2 := by
          have h1 : ∑ a : Fin s, (Λ'.vec m (e (Sum.inl a))) ^ 2
              = ∑ a : Fin s, (Λ.vec (fun i : Fin s => m (e (Sum.inl i))) a) ^ 2 :=
            Finset.sum_congr rfl (fun a _ => by rw [hvec_l m a])
          have h2 : ∑ k : Fin (S - s), (Λ'.vec m (e (Sum.inr k))) ^ 2
              = ∑ k : Fin (S - s), (Real.sqrt c₀ * (m (e (Sum.inr k)) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl (fun k _ => by rw [hvec_r m k])
          rw [h1, h2]
      _ = Λ.sqNorm (fun i : Fin s => m (e (Sum.inl i)))
            + c₀ * ∑ k : Fin (S - s), (m (e (Sum.inr k)) : ℝ) ^ 2 := by
          have h2' : ∑ k : Fin (S - s), (Real.sqrt c₀ * (m (e (Sum.inr k)) : ℝ)) ^ 2
              = c₀ * ∑ k : Fin (S - s), (m (e (Sum.inr k)) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [mul_pow, Real.sq_sqrt hc₀.le]
          rw [h2']
          rfl
  have hmin' : HasMinSqNorm Λ' c₀ := by
    intro m hm
    rw [hsq_formula m]
    let m₁ : Fin s → ℤ := fun i => m (e (Sum.inl i))
    let m₂ : Fin (S - s) → ℤ := fun k => m (e (Sum.inr k))
    by_cases hm1 : m₁ = 0
    · have hm1sq : Λ.sqNorm m₁ = 0 := by rw [hm1]; exact FullRankLattice.sqNorm_zero Λ
      have hm2 : m₂ ≠ 0 := by
        intro hm2eq
        apply hm
        funext j
        rw [← e.apply_symm_apply j]
        rcases hstep : e.symm j with i | k
        · have : m₁ i = 0 := by rw [hm1]; rfl
          simpa [m₁, hstep] using this
        · have : m₂ k = 0 := by rw [hm2eq]; rfl
          simpa [m₂, hstep] using this
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hm2
      have hk1 : (1 : ℝ) ≤ (m₂ k : ℝ) ^ 2 := int_cast_sq_ge_one hk
      have hsum_ge : (m₂ k : ℝ) ^ 2 ≤ ∑ l : Fin (S - s), (m₂ l : ℝ) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin (S - s) => (m₂ l : ℝ) ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ k)
      have hmul : c₀ ≤ c₀ * ∑ l : Fin (S - s), (m₂ l : ℝ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (le_trans hk1 hsum_ge) hc₀.le
        simpa using h
      rw [hm1sq]
      linarith
    · have hm1_ge : c₀ ≤ Λ.sqNorm m₁ := hmin m₁ hm1
      have hsum_nonneg : 0 ≤ ∑ k : Fin (S - s), (m₂ k : ℝ) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
      have : 0 ≤ c₀ * ∑ k : Fin (S - s), (m₂ k : ℝ) ^ 2 := mul_nonneg hc₀.le hsum_nonneg
      linarith
  let lift : (Fin s → ℤ) → (Fin S → ℤ) := fun n j =>
    match e.symm j with
    | Sum.inl i => n i
    | Sum.inr _ => 0
  have hlift_left : ∀ (n : Fin s → ℤ) (i : Fin s), lift n (e (Sum.inl i)) = n i := by
    intro n i
    dsimp [lift]
    simp
  have hlift_right : ∀ (n : Fin s → ℤ) (k : Fin (S - s)), lift n (e (Sum.inr k)) = 0 := by
    intro n k
    dsimp [lift]
    simp
  have hlift_ne : ∀ {n : Fin s → ℤ}, n ≠ 0 → lift n ≠ 0 := by
    intro n hn hzero
    apply hn
    funext i
    have := congrFun hzero (e (Sum.inl i))
    simpa [hlift_left n i] using this
  let φ : {n : Fin s → ℤ // n ≠ 0} → {m : Fin S → ℤ // m ≠ 0} :=
    fun n => ⟨lift n.1, hlift_ne n.2⟩
  have hφ_inj : Function.Injective φ := by
    intro n₁ n₂ h
    apply Subtype.ext
    funext i
    have := congrFun (congrArg Subtype.val h) (e (Sum.inl i))
    simpa [φ, hlift_left] using this
  have hsq_lift : ∀ n : Fin s → ℤ, Λ'.sqNorm (lift n) = Λ.sqNorm n := by
    intro n
    rw [hsq_formula (lift n)]
    have hleft_eq : (fun i : Fin s => lift n (e (Sum.inl i))) = n := by
      funext i
      exact hlift_left n i
    have hsum0 : ∑ k : Fin (S - s), (lift n (e (Sum.inr k)) : ℝ) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hlift_right n k]
      norm_num
    rw [hleft_eq, hsum0, mul_zero, add_zero]
  have hsum_sub : Summable (fun m : {m : Fin S → ℤ // m ≠ 0} =>
      Real.exp (-α * Λ'.sqNorm m.1)) := by
    have htot : Summable (fun n : Fin S → ℤ => Real.exp (-α * Λ'.sqNorm n)) :=
      summable_thetaTotal Λ' hα hc₀ hmin'
    have hFnonneg : ∀ n : Fin S → ℤ, 0 ≤ Real.exp (-α * Λ'.sqNorm n) :=
      fun _ => Real.exp_nonneg _
    apply summable_of_sum_le
      (f := fun m : {m : Fin S → ℤ // m ≠ 0} => Real.exp (-α * Λ'.sqNorm m.1))
      (c := ∑' n : Fin S → ℤ, Real.exp (-α * Λ'.sqNorm n))
    · intro m
      exact Real.exp_nonneg _
    · intro u
      have hInj : Set.InjOn (Subtype.val : {m : Fin S → ℤ // m ≠ 0} → Fin S → ℤ) ↑u :=
        fun _ _ _ _ h => Subtype.val_injective h
      have hsum_eq : ∑ m ∈ u, Real.exp (-α * Λ'.sqNorm m.1)
          = ∑ n ∈ u.image Subtype.val, Real.exp (-α * Λ'.sqNorm n) :=
        (Finset.sum_image
          (f := fun n : Fin S → ℤ => Real.exp (-α * Λ'.sqNorm n)) hInj).symm
      rw [hsum_eq]
      exact Summable.sum_le_tsum
        (f := fun n : Fin S → ℤ => Real.exp (-α * Λ'.sqNorm n))
        (u.image Subtype.val) (fun n _ => hFnonneg n) htot
  have hnonneg : ∀ m : {m : Fin S → ℤ // m ≠ 0}, 0 ≤ Real.exp (-α * Λ'.sqNorm m.1) :=
    fun _ => Real.exp_nonneg _
  have hle_comp := tsum_comp_le_tsum_of_inj hsum_sub hnonneg hφ_inj
  have hterm : ∀ n : {n : Fin s → ℤ // n ≠ 0},
      Real.exp (-α * Λ'.sqNorm (φ n).1) = Real.exp (-α * Λ.sqNorm n.1) := by
    intro n
    have h : Λ'.sqNorm (φ n).1 = Λ.sqNorm n.1 := by
      simpa [φ] using hsq_lift n.1
    rw [h]
  have hfun : (fun n : {n : Fin s → ℤ // n ≠ 0} =>
      Real.exp (-α * Λ'.sqNorm (φ n).1))
      = fun n : {n : Fin s → ℤ // n ≠ 0} => Real.exp (-α * Λ.sqNorm n.1) := by
    funext n
    exact hterm n
  have hle_comp' : (∑' n : {n : Fin s → ℤ // n ≠ 0},
      Real.exp (-α * Λ'.sqNorm (φ n).1)) ≤
      ∑' m : {m : Fin S → ℤ // m ≠ 0}, Real.exp (-α * Λ'.sqNorm m.1) := by
    simpa [Function.comp_def] using hle_comp
  rw [hfun] at hle_comp'
  refine ⟨Λ', hmin', ?_⟩
  simpa [thetaTail] using hle_comp'

theorem shell_finset_card_le_of_delsarte {s : ℕ} (_hs : 2 ≤ s) (Λ : FullRankLattice s)
    {c₀ a b M : ℝ} (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀)
    (ha : 0 < a) (hab : a < b) (hprod : b * (b - a) ≤ 1)
    (F : Finset (Fin s → ℤ))
    (hlo : ∀ n ∈ F, a ^ 2 * c₀ ≤ Λ.sqNorm n)
    (hhi : ∀ n ∈ F, Λ.sqNorm n < b ^ 2 * c₀)
    (hM : ∀ C : Finset (Fin s → ℝ),
      (∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∑ i : Fin s, x i * y i ≤ 1 - 1 / (2 * b ^ 2)) →
      (C.card : ℝ) ≤ M) :
    (F.card : ℝ) ≤ M := by
  have hpair : ∀ n₁ ∈ F, ∀ n₂ ∈ F, n₁ ≠ n₂ →
      ∑ i : Fin s, unitVec (Λ.vec n₁) i * unitVec (Λ.vec n₂) i
        ≤ 1 - 1 / (2 * b ^ 2) := by
    intro n₁ hn₁ n₂ hn₂ hne
    have hS1pos : 0 < Λ.sqNorm n₁ :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) hc₀) (hlo n₁ hn₁)
    have hS2pos : 0 < Λ.sqNorm n₂ :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) hc₀) (hlo n₂ hn₂)
    let w₁ : Fin s → ℝ := fun i => Λ.vec n₁ i / Real.sqrt c₀
    let w₂ : Fin s → ℝ := fun i => Λ.vec n₂ i / Real.sqrt c₀
    have hw1_sq : ∑ i : Fin s, (w₁ i) ^ 2 = Λ.sqNorm n₁ / c₀ := by
      dsimp [w₁, FullRankLattice.sqNorm]
      exact sum_sq_div_sqrt (Λ.vec n₁) hc₀
    have hw2_sq : ∑ i : Fin s, (w₂ i) ^ 2 = Λ.sqNorm n₂ / c₀ := by
      dsimp [w₂, FullRankLattice.sqNorm]
      exact sum_sq_div_sqrt (Λ.vec n₂) hc₀
    have hw1_lo : a ^ 2 ≤ ∑ i : Fin s, (w₁ i) ^ 2 := by
      rw [hw1_sq]
      exact (le_div_iff₀ hc₀).mpr (hlo n₁ hn₁)
    have hw1_hi : ∑ i : Fin s, (w₁ i) ^ 2 ≤ b ^ 2 := by
      rw [hw1_sq]
      exact (div_le_iff₀ hc₀).mpr (le_of_lt (hhi n₁ hn₁))
    have hw2_lo : a ^ 2 ≤ ∑ i : Fin s, (w₂ i) ^ 2 := by
      rw [hw2_sq]
      exact (le_div_iff₀ hc₀).mpr (hlo n₂ hn₂)
    have hw2_hi : ∑ i : Fin s, (w₂ i) ^ 2 ≤ b ^ 2 := by
      rw [hw2_sq]
      exact (div_le_iff₀ hc₀).mpr (le_of_lt (hhi n₂ hn₂))
    have hsep : 1 ≤ ∑ i : Fin s, (w₁ i - w₂ i) ^ 2 := by
      have hsep_raw := FullRankLattice.sqNorm_sub_ge Λ hmin hne
      have hdiff_eq : ∑ i : Fin s, (w₁ i - w₂ i) ^ 2
          = (∑ i : Fin s, (Λ.vec n₁ i - Λ.vec n₂ i) ^ 2) / c₀ := by
        have hterm : ∀ i : Fin s, (w₁ i - w₂ i) ^ 2
            = ((Λ.vec n₁ i - Λ.vec n₂ i) / Real.sqrt c₀) ^ 2 := by
          intro i
          dsimp [w₁, w₂]
          ring
        simp_rw [hterm]
        exact sum_sq_div_sqrt (fun i : Fin s => Λ.vec n₁ i - Λ.vec n₂ i) hc₀
      rw [hdiff_eq, le_div_iff₀ hc₀]
      simpa using hsep_raw
    have hgamma := shell_inner_le_true_gamma s a b w₁ w₂ ha (le_of_lt hab) hprod
      hw1_lo hw1_hi hw2_lo hw2_hi hsep
    have hw1pos : 0 < ∑ i : Fin s, (w₁ i) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos ha) hw1_lo
    have hw2pos : 0 < ∑ i : Fin s, (w₂ i) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos ha) hw2_lo
    have hunit1 : unitVec w₁ = unitVec (Λ.vec n₁) := unitVec_div_sqrt (Λ.vec n₁) hc₀ hS1pos
    have hunit2 : unitVec w₂ = unitVec (Λ.vec n₂) := unitVec_div_sqrt (Λ.vec n₂) hc₀ hS2pos
    have hinner_w := unitVec_inner_eq w₁ w₂ hw1pos hw2pos
    rw [hunit1, hunit2] at hinner_w
    rw [hinner_w]
    exact hgamma
  have hInj : Set.InjOn (fun n : Fin s → ℤ => unitVec (Λ.vec n)) ↑F := by
    intro n₁ hn₁ n₂ hn₂ hEq
    change unitVec (Λ.vec n₁) = unitVec (Λ.vec n₂) at hEq
    by_contra hne
    have hle := hpair n₁ hn₁ n₂ hn₂ hne
    have hS1pos : 0 < Λ.sqNorm n₁ :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) hc₀) (hlo n₁ hn₁)
    have hsum1 : ∑ i : Fin s, unitVec (Λ.vec n₁) i * unitVec (Λ.vec n₂) i = 1 := by
      rw [← hEq]
      have h := unitVec_sq_sum (Λ.vec n₁) hS1pos
      simpa [sq] using h
    have hbpos : 0 < b := lt_trans ha hab
    have hpos : 0 < 1 / (2 * b ^ 2) := by positivity
    linarith
  let C : Finset (Fin s → ℝ) := F.image (fun n : Fin s → ℤ => unitVec (Λ.vec n))
  have hCcard : C.card = F.card := Finset.card_image_of_injOn hInj
  have hunitC : ∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    exact unitVec_sq_sum (Λ.vec n)
      (lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) hc₀) (hlo n hn))
  have hsepC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ∑ i : Fin s, x i * y i ≤ 1 - 1 / (2 * b ^ 2) := by
    intro x hx y hy hxy
    rw [Finset.mem_image] at hx hy
    obtain ⟨n₁, hn₁, rfl⟩ := hx
    obtain ⟨n₂, hn₂, rfl⟩ := hy
    have hne : n₁ ≠ n₂ := by
      intro h
      apply hxy
      rw [h]
    exact hpair n₁ hn₁ n₂ hn₂ hne
  have hbound := hM C hunitC hsepC
  rwa [hCcard] at hbound

noncomputable def ballFinset {s : ℕ} (Λ : FullRankLattice s) (r : ℝ) : Finset (Fin s → ℤ) :=
  (finite_set_sqNorm_le Λ (r ^ 2)).toFinset

lemma mem_ballFinset {s : ℕ} (Λ : FullRankLattice s) (r : ℝ) (n : Fin s → ℤ) :
    n ∈ ballFinset Λ r ↔ Λ.sqNorm n ≤ r ^ 2 := by
  rw [ballFinset, Set.Finite.mem_toFinset]
  simp

lemma summable_subtype_of_summable_nonneg {α : Type*} {f : α → ℝ}
    (hnonneg : ∀ x, 0 ≤ f x) (hf : Summable f) {p : α → Prop} :
    Summable (fun x : {x // p x} => f x.1) := by
  classical
  apply summable_of_sum_le (c := ∑' x : α, f x)
  · intro x
    exact hnonneg x.1
  · intro u
    have hInj : Set.InjOn (Subtype.val : {x // p x} → α) ↑u :=
      fun _ _ _ _ h => Subtype.val_injective h
    have hsum_eq : ∑ x ∈ u, f x.1 = ∑ y ∈ u.image Subtype.val, f y :=
      (Finset.sum_image (f := f) hInj).symm
    rw [hsum_eq]
    exact Summable.sum_le_tsum (f := f) (u.image Subtype.val)
      (fun y _ => hnonneg y) hf

lemma summable_of_injective_comp {α β : Type*} {F : α → ℝ} {i : β → α}
    (hF0 : ∀ x, 0 ≤ F x) (hF : Summable F) (hi : Function.Injective i) :
    Summable (fun b => F (i b)) := by
  classical
  apply summable_of_sum_le (c := ∑' x : α, F x)
  · intro b
    exact hF0 (i b)
  · intro u
    have hInj : Set.InjOn i ↑u := fun _ _ _ _ h => hi h
    have hsum_eq : ∑ b ∈ u, F (i b) = ∑ x ∈ u.image i, F x :=
      (Finset.sum_image (f := F) hInj).symm
    rw [hsum_eq]
    exact Summable.sum_le_tsum (f := F) (u.image i) (fun x _ => hF0 x) hF

lemma exists_fin_shell_of_lt {K : ℕ} {u : Fin (K + 1) → ℝ} (hu0 : u 0 = 1) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t < u (Fin.last K)) :
    ∃ k : Fin K, u k.castSucc ≤ t ∧ t < u k.succ := by
  classical
  let S : Finset (Fin (K + 1)) := Finset.univ.filter (fun j : Fin (K + 1) => u j ≤ t)
  have h0 : (0 : Fin (K + 1)) ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hu0]; exact ht1⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  let j : Fin (K + 1) := S.max' hne
  have hjmem : j ∈ S := Finset.max'_mem S hne
  have hjle : u j ≤ t := by
    have h := (Finset.mem_filter.mp hjmem).2
    simpa [j] using h
  have hjne : j ≠ Fin.last K := by
    intro h
    have : u (Fin.last K) ≤ t := by rw [← h]; exact hjle
    linarith
  have hjlt : j.val < K := by
    have h1 : j.val < K + 1 := j.isLt
    have h2 : j.val ≠ K := fun hv => hjne (Fin.ext hv)
    omega
  let k : Fin K := ⟨j.val, hjlt⟩
  have hkcast : k.castSucc = j := by ext; rfl
  have hjltks : t < u k.succ := by
    by_contra hnot
    have hle : u k.succ ≤ t := le_of_not_gt hnot
    have hmem : k.succ ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hle⟩
    have hksle : k.succ ≤ j := by
      have h := Finset.le_max' S k.succ hmem
      simpa [j] using h
    have hlt : j < k.succ := by
      rw [← hkcast]
      exact Fin.castSucc_lt_succ
    exact (not_le.mpr hlt) hksle
  exact ⟨k, by rw [hkcast]; exact hjle, hjltks⟩

abbrev NonzeroIntVec (s : ℕ) := {n : Fin s → ℤ // n ≠ 0}

noncomputable def latticeShell {s : ℕ} (Λ : FullRankLattice s) (c₀ a b : ℝ) :
    Finset (Fin s → ℤ) :=
  (ballFinset Λ (b * Real.sqrt c₀)).filter
    (fun n => a ^ 2 * c₀ ≤ Λ.sqNorm n ∧ Λ.sqNorm n < b ^ 2 * c₀)

lemma mem_latticeShell {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {a b : ℝ} (_hb : 0 < b) (n : Fin s → ℤ) :
    n ∈ latticeShell Λ c₀ a b ↔ a ^ 2 * c₀ ≤ Λ.sqNorm n ∧ Λ.sqNorm n < b ^ 2 * c₀ := by
  rw [latticeShell, Finset.mem_filter, mem_ballFinset]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    have hsq : (b * Real.sqrt c₀) ^ 2 = b ^ 2 * c₀ := by
      rw [mul_pow, Real.sq_sqrt hc₀.le]
    rw [hsq]
    exact le_of_lt h.2

noncomputable def latticeShellNz {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Finset (NonzeroIntVec s) :=
  (latticeShell Λ c₀ a b).attach.image
    (fun x : {n : Fin s → ℤ // n ∈ latticeShell Λ c₀ a b} =>
      ⟨x.1, by
        intro hzero
        have hsq0 : Λ.sqNorm x.1 = 0 := by
          rw [hzero]
          exact FullRankLattice.sqNorm_zero Λ
        have hlo : a ^ 2 * c₀ ≤ Λ.sqNorm x.1 :=
          ((mem_latticeShell Λ hc₀ hb x.1).mp x.2).1
        have hpos : 0 < a ^ 2 * c₀ := mul_pos (sq_pos_of_pos ha) hc₀
        linarith⟩)

lemma mem_latticeShellNz {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : NonzeroIntVec s) :
    n ∈ latticeShellNz Λ hc₀ ha hb ↔ n.1 ∈ latticeShell Λ c₀ a b := by
  rw [latticeShellNz, Finset.mem_image]
  constructor
  · rintro ⟨x, _hx, hxn⟩
    have hval : x.1 = n.1 := congrArg Subtype.val hxn
    rw [← hval]
    exact x.2
  · intro hn
    refine ⟨⟨n.1, hn⟩, ?_, ?_⟩
    · simp
    · ext
      rfl

lemma mem_latticeShell_of_sqNorm_lt {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) {K : ℕ} {u : Fin (K + 1) → ℝ}
    (hu0 : u 0 = 1) (hu_pos : ∀ j : Fin (K + 1), 0 < u j)
    {n : NonzeroIntVec s}
    (hnlt : Λ.sqNorm n.1 < (Real.sqrt c₀ * u (Fin.last K)) ^ 2) :
    ∃ k : Fin K, n.1 ∈ latticeShell Λ c₀ (u k.castSucc) (u k.succ) := by
  let R : ℝ := Real.sqrt c₀ * u (Fin.last K)
  have hR_sq : R ^ 2 = u (Fin.last K) ^ 2 * c₀ := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt hc₀.le]
    ring
  have hnlt' : Λ.sqNorm n.1 < R ^ 2 := by simpa [R] using hnlt
  let t : ℝ := Real.sqrt (Λ.sqNorm n.1 / c₀)
  have ht_sq : t ^ 2 = Λ.sqNorm n.1 / c₀ := by
    dsimp [t]
    exact Real.sq_sqrt (div_nonneg (FullRankLattice.sqNorm_nonneg Λ n.1) hc₀.le)
  have ht_ge_one : 1 ≤ t := by
    have hmin_sq : c₀ ≤ Λ.sqNorm n.1 := hmin n.1 n.2
    have hdiv : (1 : ℝ) ≤ Λ.sqNorm n.1 / c₀ := by
      rw [le_div_iff₀ hc₀]
      simpa using hmin_sq
    have hsq : (1 : ℝ) ^ 2 ≤ t ^ 2 := by
      rw [ht_sq]
      simpa using hdiv
    exact le_of_sq_le_sq_of_nonneg (by norm_num) (Real.sqrt_nonneg _) hsq
  have ht_lt_last : t < u (Fin.last K) := by
    have hlt_div : Λ.sqNorm n.1 / c₀ < u (Fin.last K) ^ 2 := by
      rw [div_lt_iff₀ hc₀]
      rw [hR_sq] at hnlt'
      nlinarith [hnlt']
    have hsq : t ^ 2 < (u (Fin.last K)) ^ 2 := by
      rw [ht_sq]
      exact hlt_div
    have hlast_nonneg : 0 ≤ u (Fin.last K) := (hu_pos (Fin.last K)).le
    exact (abs_lt_of_sq_lt_sq' hsq hlast_nonneg).2
  obtain ⟨k, hklo, hkhi⟩ := exists_fin_shell_of_lt (K := K) hu0 ht_ge_one ht_lt_last
  have hlo_k : u k.castSucc ^ 2 * c₀ ≤ Λ.sqNorm n.1 := by
    have hsq_le : (u k.castSucc) ^ 2 ≤ Λ.sqNorm n.1 / c₀ := by
      rw [← ht_sq]
      exact pow_le_pow_left₀ (hu_pos k.castSucc).le hklo 2
    have := (le_div_iff₀ hc₀).mp hsq_le
    simpa [mul_comm] using this
  have hhi_k : Λ.sqNorm n.1 < u k.succ ^ 2 * c₀ := by
    have htsq : t ^ 2 < (u k.succ) ^ 2 := by
      have h1 : 0 < u k.succ - t := sub_pos.mpr hkhi
      have h2 : 0 < u k.succ + t := by
        linarith [hu_pos k.succ, ht_ge_one]
      nlinarith [mul_pos h1 h2]
    rw [ht_sq] at htsq
    have := (div_lt_iff₀ hc₀).mp htsq
    simpa [mul_comm] using this
  exact ⟨k, (mem_latticeShell Λ hc₀ (hu_pos k.succ) n.1).mpr ⟨hlo_k, hhi_k⟩⟩

lemma latticeShellNz_disjoint {s K : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {u : Fin (K + 1) → ℝ} (hu_strict : StrictMono u)
    (hu_pos : ∀ j : Fin (K + 1), 0 < u j) {k l : Fin K} (hkl : k ≠ l) :
    Disjoint
      (latticeShellNz Λ hc₀ (a := u k.castSucc) (b := u k.succ)
        (hu_pos k.castSucc) (hu_pos k.succ))
      (latticeShellNz Λ hc₀ (a := u l.castSucc) (b := u l.succ)
        (hu_pos l.castSucc) (hu_pos l.succ)) := by
  rw [Finset.disjoint_left]
  intro n hnk hnl
  have hk : n.1 ∈ latticeShell Λ c₀ (u k.castSucc) (u k.succ) :=
    (mem_latticeShellNz Λ hc₀ (hu_pos k.castSucc) (hu_pos k.succ) n).mp hnk
  have hl : n.1 ∈ latticeShell Λ c₀ (u l.castSucc) (u l.succ) :=
    (mem_latticeShellNz Λ hc₀ (hu_pos l.castSucc) (hu_pos l.succ) n).mp hnl
  have hhi_k := ((mem_latticeShell Λ hc₀ (hu_pos k.succ) n.1).mp hk).2
  have hlo_l := ((mem_latticeShell Λ hc₀ (hu_pos l.succ) n.1).mp hl).1
  have hhi_l := ((mem_latticeShell Λ hc₀ (hu_pos l.succ) n.1).mp hl).2
  have hlo_k := ((mem_latticeShell Λ hc₀ (hu_pos k.succ) n.1).mp hk).1
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hle : k.succ ≤ l.castSucc := by
      change k.val + 1 ≤ l.val
      have : k.val < l.val := hlt
      omega
    have hule := hu_strict.monotone hle
    have husq : (u k.succ) ^ 2 ≤ (u l.castSucc) ^ 2 :=
      pow_le_pow_left₀ (hu_pos k.succ).le hule 2
    have hmul := mul_le_mul_of_nonneg_right husq hc₀.le
    linarith
  · have hle : l.succ ≤ k.castSucc := by
      change l.val + 1 ≤ k.val
      have : l.val < k.val := hgt
      omega
    have hule := hu_strict.monotone hle
    have husq : (u l.succ) ^ 2 ≤ (u k.castSucc) ^ 2 :=
      pow_le_pow_left₀ (hu_pos l.succ).le hule 2
    have hmul := mul_le_mul_of_nonneg_right husq hc₀.le
    linarith

lemma sum_latticeShellNz_le {s K : ℕ} (hs : 2 ≤ s) (Λ : FullRankLattice s)
    {c₀ α : ℝ} (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) (hα : 0 < α)
    {u : Fin (K + 1) → ℝ} (hu_strict : StrictMono u) (_hu0 : u 0 = 1)
    (hu_prod : ∀ k : Fin K, u k.succ * (u k.succ - u k.castSucc) ≤ 1)
    {M : Fin K → ℝ}
    (hM : ∀ (k : Fin K) (C : Finset (Fin s → ℝ)),
      (∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∑ i : Fin s, x i * y i ≤ 1 - 1 / (2 * (u k.succ) ^ 2)) →
      (C.card : ℝ) ≤ M k)
    (hu_pos : ∀ j : Fin (K + 1), 0 < u j) (k : Fin K) :
    (∑ n ∈ latticeShellNz Λ hc₀ (a := u k.castSucc) (b := u k.succ)
        (hu_pos k.castSucc) (hu_pos k.succ),
        Real.exp (-α * Λ.sqNorm n.1))
      ≤ M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) := by
  have hcard : ((latticeShell Λ c₀ (u k.castSucc) (u k.succ)).card : ℝ) ≤ M k :=
    shell_finset_card_le_of_delsarte (s := s) hs (Λ := Λ)
      (c₀ := c₀) (a := u k.castSucc) (b := u k.succ) (M := M k)
      hc₀ hmin (hu_pos k.castSucc) (hu_strict Fin.castSucc_lt_succ) (hu_prod k)
      (latticeShell Λ c₀ (u k.castSucc) (u k.succ))
      (fun n hn => ((mem_latticeShell Λ hc₀ (hu_pos k.succ) n).mp hn).1)
      (fun n hn => ((mem_latticeShell Λ hc₀ (hu_pos k.succ) n).mp hn).2)
      (fun C hunit hsep => hM k C hunit hsep)
  have hsum_sub : ∑ n ∈ latticeShellNz Λ hc₀ (a := u k.castSucc) (b := u k.succ)
        (hu_pos k.castSucc) (hu_pos k.succ),
        Real.exp (-α * Λ.sqNorm n.1)
      = ∑ n ∈ latticeShell Λ c₀ (u k.castSucc) (u k.succ),
          Real.exp (-α * Λ.sqNorm n) := by
    rw [latticeShellNz, Finset.sum_image]
    · have hattach := Finset.sum_attach (latticeShell Λ c₀ (u k.castSucc) (u k.succ))
          (fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n))
      simpa using hattach
    · intro x _ y _ hxy
      have hval : x.1 = y.1 := congrArg (fun z : NonzeroIntVec s => z.1) hxy
      exact Subtype.ext hval
  calc ∑ n ∈ latticeShellNz Λ hc₀ (a := u k.castSucc) (b := u k.succ)
        (hu_pos k.castSucc) (hu_pos k.succ),
        Real.exp (-α * Λ.sqNorm n.1)
      = ∑ n ∈ latticeShell Λ c₀ (u k.castSucc) (u k.succ),
          Real.exp (-α * Λ.sqNorm n) := hsum_sub
    _ ≤ ∑ n ∈ latticeShell Λ c₀ (u k.castSucc) (u k.succ),
          Real.exp (-α * c₀ * (u k.castSucc) ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        apply Real.exp_le_exp.mpr
        have hlo := ((mem_latticeShell Λ hc₀ (hu_pos k.succ) n).mp hn).1
        have hprod := mul_le_mul_of_nonneg_left hlo hα.le
        have hneg : -α * Λ.sqNorm n ≤ -α * (u k.castSucc ^ 2 * c₀) := by
          nlinarith [hprod]
        have heq : -α * (u k.castSucc ^ 2 * c₀) = -α * c₀ * (u k.castSucc) ^ 2 := by
          ring
        rwa [heq] at hneg
    _ = ((latticeShell Λ c₀ (u k.castSucc) (u k.succ)).card : ℝ)
          * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)

lemma thetaTail_eq_finset_sum_add_compl {s : ℕ} (Λ : FullRankLattice s) {α c₀ : ℝ}
    (hα : 0 < α) (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀)
    (mid : Finset (NonzeroIntVec s)) :
    thetaTail Λ α = (∑ x ∈ mid, Real.exp (-α * Λ.sqNorm x.1))
      + ∑' x : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ,
          Real.exp (-α * Λ.sqNorm x.1.1) := by
  classical
  let f : NonzeroIntVec s → ℝ := fun n => Real.exp (-α * Λ.sqNorm n.1)
  have htot : Summable (fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n)) :=
    summable_thetaTotal Λ hα hc₀ hmin
  have hf : Summable f :=
    summable_subtype_of_summable_nonneg
      (f := fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n))
      (fun _ => Real.exp_nonneg _) htot
  have hsplit := Summable.sum_add_tsum_compl (f := f) (s := mid) hf
  have hsplit2 : (∑ x ∈ mid, Real.exp (-α * Λ.sqNorm x.1))
      + ∑' x : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ,
          Real.exp (-α * Λ.sqNorm x.1.1) = thetaTail Λ α := by
    simpa [thetaTail, f] using hsplit
  exact hsplit2.symm

noncomputable def complToTail {s : ℕ} (Λ : FullRankLattice s) (R : ℝ)
    (mid : Finset (NonzeroIntVec s))
    (hmid : ∀ n : NonzeroIntVec s, n ∈ mid ↔ Λ.sqNorm n.1 < R ^ 2) :
    ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ →
      {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n} :=
  fun x => ⟨x.1.1, by
    have hx : x.1 ∉ mid := by
      have hx' : x.1 ∈ ((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ := x.2
      rw [Set.mem_compl_iff, Finset.mem_coe] at hx'
      exact hx'
    have hnot : ¬ Λ.sqNorm x.1.1 < R ^ 2 :=
      fun hlt => hx ((hmid x.1).mpr hlt)
    exact le_of_not_gt hnot⟩

@[simp] lemma complToTail_val {s : ℕ} (Λ : FullRankLattice s) (R : ℝ)
    (mid : Finset (NonzeroIntVec s))
    (hmid : ∀ n : NonzeroIntVec s, n ∈ mid ↔ Λ.sqNorm n.1 < R ^ 2)
    (x : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ) :
    (complToTail Λ R mid hmid x).1 = x.1.1 := rfl

lemma complToTail_injective {s : ℕ} (Λ : FullRankLattice s) (R : ℝ)
    (mid : Finset (NonzeroIntVec s))
    (hmid : ∀ n : NonzeroIntVec s, n ∈ mid ↔ Λ.sqNorm n.1 < R ^ 2) :
    Function.Injective (complToTail Λ R mid hmid) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n} => t.1) h))

noncomputable def tailToCompl {s : ℕ} (Λ : FullRankLattice s) (R : ℝ)
    (mid : Finset (NonzeroIntVec s))
    (hmid : ∀ n : NonzeroIntVec s, n ∈ mid ↔ Λ.sqNorm n.1 < R ^ 2)
    (hR2pos : 0 < R ^ 2) :
    {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n} →
      ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ :=
  fun n =>
    let nz : NonzeroIntVec s := ⟨n.1, by
      intro hzero
      have hsq0 : Λ.sqNorm n.1 = 0 := by
        rw [hzero]
        exact FullRankLattice.sqNorm_zero Λ
      have hle0 : R ^ 2 ≤ 0 := by simpa [hsq0] using n.2
      exact (not_le_of_gt hR2pos) hle0⟩
    ⟨nz, by
      intro hmem
      have hlt : Λ.sqNorm nz.1 < R ^ 2 := (hmid nz).mp hmem
      exact (not_lt_of_ge n.2) hlt⟩

@[simp] lemma tailToCompl_val {s : ℕ} (Λ : FullRankLattice s) (R : ℝ)
    (mid : Finset (NonzeroIntVec s))
    (hmid : ∀ n : NonzeroIntVec s, n ∈ mid ↔ Λ.sqNorm n.1 < R ^ 2)
    (hR2pos : 0 < R ^ 2) (n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n}) :
    (tailToCompl Λ R mid hmid hR2pos n).1.1 = n.1 := rfl

lemma tailToCompl_injective {s : ℕ} (Λ : FullRankLattice s) (R : ℝ)
    (mid : Finset (NonzeroIntVec s))
    (hmid : ∀ n : NonzeroIntVec s, n ∈ mid ↔ Λ.sqNorm n.1 < R ^ 2)
    (hR2pos : 0 < R ^ 2) :
    Function.Injective (tailToCompl Λ R mid hmid hR2pos) := by
  intro x y h
  exact Subtype.ext (congrArg
    (fun t : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ => t.1.1) h)

lemma tsum_compl_eq_tail {s : ℕ} (Λ : FullRankLattice s) {α R : ℝ}
    (hα : 0 < α) (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀)
    (hRpos : 0 < R) (mid : Finset (NonzeroIntVec s))
    (hmid : ∀ n : NonzeroIntVec s, n ∈ mid ↔ Λ.sqNorm n.1 < R ^ 2) :
    (∑' x : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ,
        Real.exp (-α * Λ.sqNorm x.1.1))
      = ∑' n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n},
          Real.exp (-α * Λ.sqNorm n.1) := by
  classical
  have hF0 : ∀ n : Fin s → ℤ, 0 ≤ Real.exp (-α * Λ.sqNorm n) :=
    fun _ => Real.exp_nonneg _
  have hF : Summable (fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n)) :=
    summable_thetaTotal Λ hα hc₀ hmin
  have hsumComp : Summable (fun x : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ =>
      Real.exp (-α * Λ.sqNorm x.1.1)) :=
    summable_of_injective_comp
      (F := fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n))
      (i := fun x : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ => x.1.1)
      hF0 hF (by intro x y h; exact Subtype.ext (Subtype.ext h))
  have hsumT : Summable (fun n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n} =>
      Real.exp (-α * Λ.sqNorm n.1)) :=
    summable_of_injective_comp
      (F := fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n))
      (i := fun n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n} => n.1)
      hF0 hF (by intro x y h; exact Subtype.ext h)
  have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hRpos
  have hle1 := tsum_comp_le_tsum_of_inj
    (f := fun n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n} => Real.exp (-α * Λ.sqNorm n.1))
    hsumT (fun _ => Real.exp_nonneg _) (complToTail_injective Λ R mid hmid)
  have hle2 := tsum_comp_le_tsum_of_inj
    (f := fun x : ↑((mid : Finset (NonzeroIntVec s)) : Set (NonzeroIntVec s))ᶜ =>
      Real.exp (-α * Λ.sqNorm x.1.1))
    hsumComp (fun _ => Real.exp_nonneg _) (tailToCompl_injective Λ R mid hmid hR2pos)
  simpa [Function.comp_def, complToTail_val, tailToCompl_val] using le_antisymm hle1 hle2

lemma thetaTail_le_shell_sum_add_tail {s K : ℕ} (hs : 2 ≤ s) (Λ : FullRankLattice s)
    {c₀ α : ℝ} (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) (hα : 0 < α)
    (u : Fin (K + 1) → ℝ) (hu_strict : StrictMono u) (hu0 : u 0 = 1)
    (hu_prod : ∀ k : Fin K, u k.succ * (u k.succ - u k.castSucc) ≤ 1)
    (M : Fin K → ℝ)
    (hM : ∀ (k : Fin K) (C : Finset (Fin s → ℝ)),
      (∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∑ i : Fin s, x i * y i ≤ 1 - 1 / (2 * (u k.succ) ^ 2)) →
      (C.card : ℝ) ≤ M k) :
    thetaTail Λ α ≤
      (∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2))
      + ∑' n : {n : Fin s → ℤ // (Real.sqrt c₀ * u (Fin.last K)) ^ 2 ≤ Λ.sqNorm n},
          Real.exp (-α * Λ.sqNorm n.1) := by
  classical
  have hu_ge_one : ∀ j : Fin (K + 1), 1 ≤ u j := by
    intro j
    have h := hu_strict.monotone (Fin.zero_le j)
    simpa [hu0] using h
  have hu_pos : ∀ j : Fin (K + 1), 0 < u j := fun j =>
    lt_of_lt_of_le zero_lt_one (hu_ge_one j)
  let shellSub : Fin K → Finset (NonzeroIntVec s) := fun k =>
    latticeShellNz Λ hc₀ (a := u k.castSucc) (b := u k.succ)
      (hu_pos k.castSucc) (hu_pos k.succ)
  have hmem_shellSub : ∀ (k : Fin K) (n : NonzeroIntVec s),
      n ∈ shellSub k ↔ n.1 ∈ latticeShell Λ c₀ (u k.castSucc) (u k.succ) := by
    intro k n
    dsimp [shellSub]
    exact mem_latticeShellNz Λ hc₀ (hu_pos k.castSucc) (hu_pos k.succ) n
  let mid : Finset (NonzeroIntVec s) := Finset.univ.biUnion shellSub
  have hmid_mem : ∀ n : NonzeroIntVec s,
      n ∈ mid ↔ ∃ k : Fin K, n.1 ∈ latticeShell Λ c₀ (u k.castSucc) (u k.succ) := by
    intro n
    dsimp [mid]
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, _, hk⟩
      exact ⟨k, (hmem_shellSub k n).mp hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Finset.mem_univ k, (hmem_shellSub k n).mpr hk⟩
  have hmid_iff : ∀ n : NonzeroIntVec s,
      n ∈ mid ↔ Λ.sqNorm n.1 < (Real.sqrt c₀ * u (Fin.last K)) ^ 2 := by
    intro n
    rw [hmid_mem n]
    constructor
    · rintro ⟨k, hk⟩
      have hhi := ((mem_latticeShell Λ hc₀ (hu_pos k.succ) n.1).mp hk).2
      have hule : u k.succ ≤ u (Fin.last K) :=
        hu_strict.monotone (Fin.le_last k.succ)
      have husq : (u k.succ) ^ 2 ≤ (u (Fin.last K)) ^ 2 :=
        pow_le_pow_left₀ (hu_pos k.succ).le hule 2
      have hmul := mul_le_mul_of_nonneg_right husq hc₀.le
      have hR_sq : (Real.sqrt c₀ * u (Fin.last K)) ^ 2 = u (Fin.last K) ^ 2 * c₀ := by
        rw [mul_pow, Real.sq_sqrt hc₀.le]
        ring
      rw [hR_sq]
      linarith
    · intro hlt
      exact mem_latticeShell_of_sqNorm_lt Λ hc₀ hmin hu0 hu_pos hlt
  have hdisj : (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint shellSub := by
    intro k _ l _ hkl
    change Disjoint (shellSub k) (shellSub l)
    exact latticeShellNz_disjoint Λ hc₀ hu_strict hu_pos hkl
  have hmidBound : (∑ x ∈ mid, Real.exp (-α * Λ.sqNorm x.1))
      ≤ ∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) := by
    have hsum_bi := Finset.sum_biUnion
      (f := fun n : NonzeroIntVec s => Real.exp (-α * Λ.sqNorm n.1)) hdisj
    have hmid_eq : (∑ x ∈ mid, Real.exp (-α * Λ.sqNorm x.1))
        = ∑ k ∈ (Finset.univ : Finset (Fin K)),
            ∑ x ∈ shellSub k, Real.exp (-α * Λ.sqNorm x.1) := by
      simpa [mid] using hsum_bi
    rw [hmid_eq]
    exact Finset.sum_le_sum (fun k _ =>
      sum_latticeShellNz_le (s := s) (K := K) hs Λ hc₀ hmin hα hu_strict hu0 hu_prod hM hu_pos k)
  have hRpos : 0 < Real.sqrt c₀ * u (Fin.last K) :=
    mul_pos (Real.sqrt_pos.mpr hc₀) (hu_pos (Fin.last K))
  have hsplit_eq := thetaTail_eq_finset_sum_add_compl (s := s) Λ hα hc₀ hmin mid
  rw [hsplit_eq]
  have hcompl_eq := tsum_compl_eq_tail (s := s) Λ (α := α)
    (R := Real.sqrt c₀ * u (Fin.last K)) hα hc₀ hmin hRpos mid hmid_iff
  rw [hcompl_eq]
  linarith [hmidBound]

theorem thetaTail_le_of_shell_bounds {s : ℕ} (hs : 2 ≤ s) (Λ : FullRankLattice s) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) {α : ℝ} (hα : 0 < α)
    (K : ℕ) (u : Fin (K + 1) → ℝ)
    (hu_strict : StrictMono u) (hu0 : u 0 = 1)
    (hu_prod : ∀ k : Fin K, u k.succ * (u k.succ - u k.castSucc) ≤ 1)
    (M : Fin K → ℝ)
    (hM : ∀ (k : Fin K) (C : Finset (Fin s → ℝ)),
      (∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∑ i : Fin s, x i * y i ≤ 1 - 1 / (2 * (u k.succ) ^ 2)) →
      (C.card : ℝ) ≤ M k)
    (hB : BanaszczykTailBound) :
    let R := Real.sqrt c₀ * u (Fin.last K)
    let β := α * R ^ 2 / (s : ℝ)
    let ε := (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2)
    (1 : ℝ) / 2 < β → ε < 1 →
    thetaTail Λ α ≤
      ((∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2)) + ε) / (1 - ε) := by
  dsimp only
  intro hβ hε
  let R : ℝ := Real.sqrt c₀ * u (Fin.last K)
  let β : ℝ := α * R ^ 2 / (s : ℝ)
  let ε : ℝ := (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2)
  have hβ' : (1 : ℝ) / 2 < β := by
    dsimp [β, R]
    exact hβ
  have hε' : ε < 1 := by
    dsimp [ε, β, R]
    exact hε
  have hu_ge_one : ∀ j : Fin (K + 1), 1 ≤ u j := by
    intro j
    have h := hu_strict.monotone (Fin.zero_le j)
    simpa [hu0] using h
  have hRpos : 0 < R := by
    dsimp [R]
    exact mul_pos (Real.sqrt_pos.mpr hc₀)
      (lt_of_lt_of_le zero_lt_one (hu_ge_one (Fin.last K)))
  have hsplit := thetaTail_le_shell_sum_add_tail (s := s) (K := K)
    hs Λ hc₀ hmin hα u hu_strict hu0 hu_prod M hM
  have htail_bound : (∑' n : {n : Fin s → ℤ // (Real.sqrt c₀ * u (Fin.last K)) ^ 2 ≤ Λ.sqNorm n},
      Real.exp (-α * Λ.sqNorm n.1)) ≤ ε * thetaTotal Λ α := by
    have hBapp := hB (s := s) (by omega : 1 ≤ s) Λ α R hα hRpos
    dsimp only at hBapp
    have hβ'' : (1 : ℝ) / 2 < α * R ^ 2 / (s : ℝ) := by
      dsimp [β] at hβ'
      exact hβ'
    have hres := hBapp hβ''
    simpa [R, ε, β] using hres
  let Ssum : ℝ := ∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2)
  have hmain : thetaTail Λ α ≤ Ssum + ε * thetaTotal Λ α := by
    have hle := hsplit
    change thetaTail Λ α ≤ Ssum
      + ∑' n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n}, Real.exp (-α * Λ.sqNorm n.1) at hle
    have htb : (∑' n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n},
        Real.exp (-α * Λ.sqNorm n.1)) ≤ ε * thetaTotal Λ α := by
      simpa [R] using htail_bound
    linarith [hle, htb]
  have htotal_eq := thetaTotal_eq_one_add_thetaTail Λ hα hc₀ hmin
  have h1sub : 0 < 1 - ε := by linarith
  have hmain2 : thetaTail Λ α ≤ Ssum + ε * (1 + thetaTail Λ α) := by
    have hmul : ε * thetaTotal Λ α = ε * (1 + thetaTail Λ α) := by rw [htotal_eq]
    linarith
  have hfinal : thetaTail Λ α * (1 - ε) ≤ Ssum + ε := by
    nlinarith [hmain2]
  change thetaTail Λ α ≤ (Ssum + ε) / (1 - ε)
  exact (le_div_iff₀ h1sub).mpr hfinal



/-! ### Unconditional instantiation of `BanaszczykTailBound` via `BanaszczykPoisson` -/

lemma lattice_gram_posDef {s : ℕ} (Λ : FullRankLattice s) :
    (Λ.B.transpose * Λ.B).PosDef := by
  have hsymm : (Λ.B.transpose * Λ.B).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm ?_
  intro x hx
  have hBx_ne : Λ.B.mulVec x ≠ 0 := by
    intro h0
    apply hx
    have hunit : IsUnit Λ.B.det := isUnit_iff_ne_zero.mpr Λ.det_ne_zero
    have := congrArg (Λ.B⁻¹.mulVec) h0
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.mulVec_zero] using this
  have hdot : dotProduct x ((Λ.B.transpose * Λ.B).mulVec x) =
      dotProduct (Λ.B.mulVec x) (Λ.B.mulVec x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [show star x = x by simp, hdot]
  have hsum : dotProduct (Λ.B.mulVec x) (Λ.B.mulVec x) =
      ∑ i : Fin s, (Λ.B.mulVec x i) ^ 2 := by
    simp [dotProduct, sq]
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, Λ.B.mulVec x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hBx_ne (funext h)
  have hterm : 0 < (Λ.B.mulVec x i₀) ^ 2 := sq_pos_of_ne_zero hi₀
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))

lemma lattice_sqNorm_eq_quadForm_gram {s : ℕ} (Λ : FullRankLattice s) (n : Fin s → ℤ) :
    Λ.sqNorm n = quadForm (Λ.B.transpose * Λ.B) (fun i => (n i : ℝ)) := by
  simp only [FullRankLattice.sqNorm, FullRankLattice.vec, quadForm]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- **Unconditional Banaszczyk Lemma 1.5** for every `FullRankLattice s` (`s ≥ 1`),
derived directly from multidimensional Gaussian Poisson summation (`BanaszczykPoisson.banaszczyk_lemma_1_5`). -/
theorem banaszczykTailBound_unconditional : BanaszczykTailBound := by
  intro s hs Λ α R hα hR β hβ
  dsimp [β] at hβ ⊢
  have hpd := lattice_gram_posDef Λ
  have hres := banaszczyk_lemma_1_5 hs hpd hα hR hβ
  dsimp only at hres ⊢
  let e : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n} ≃
      {n : Fin s → ℤ // R ^ 2 ≤ quadForm (Λ.B.transpose * Λ.B) (fun i => (n i : ℝ))} :=
    { toFun := fun ⟨n, hn⟩ => ⟨n, by rwa [← lattice_sqNorm_eq_quadForm_gram Λ n]⟩
      invFun := fun ⟨n, hn⟩ => ⟨n, by rwa [lattice_sqNorm_eq_quadForm_gram Λ n]⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hlhs :
      (∑' n : {n : Fin s → ℤ // R ^ 2 ≤ Λ.sqNorm n}, Real.exp (-α * Λ.sqNorm n.1)) =
      ∑' n : {n : Fin s → ℤ // R ^ 2 ≤ quadForm (Λ.B.transpose * Λ.B) (fun i => (n i : ℝ))},
        Real.exp (-α * quadForm (Λ.B.transpose * Λ.B) (fun i => (n.1 i : ℝ))) := by
    rw [← Equiv.tsum_eq e]
    refine tsum_congr (fun n => by dsimp [e]; rw [lattice_sqNorm_eq_quadForm_gram])
  have hrhs : thetaTotal Λ α =
      ∑' n : Fin s → ℤ, Real.exp (-α * quadForm (Λ.B.transpose * Λ.B) (fun i => (n i : ℝ))) := by
    unfold thetaTotal
    refine tsum_congr (fun n => by rw [lattice_sqNorm_eq_quadForm_gram])
  rw [hlhs, hrhs]
  exact hres

/-- Equal-length shell angle bound for general minimum squared norm `a > 0`:
if `u_k ≤ ‖v₁‖, ‖v₂‖ ≤ u_{k+1}`, `‖v₁ - v₂‖² ≥ a`, and `u_{k+1}^2 - u_k^2 ≤ a`,
then `⟨v̂₁, v̂₂⟩ ≤ 1 - a / (2 u_{k+1}^2)`. -/
theorem shell_inner_le_gamma_scaled {s : ℕ} {a u_k u_k1 : ℝ} (v₁ v₂ : Fin s → ℝ)
    (ha : 0 < a) (hu_pos : 0 < u_k) (hu_le : u_k ≤ u_k1)
    (hspacing : u_k1 ^ 2 - u_k ^ 2 ≤ a)
    (h1_lo : u_k ^ 2 ≤ ∑ i : Fin s, (v₁ i) ^ 2)
    (h1_hi : ∑ i : Fin s, (v₁ i) ^ 2 ≤ u_k1 ^ 2)
    (h2_lo : u_k ^ 2 ≤ ∑ i : Fin s, (v₂ i) ^ 2)
    (h2_hi : ∑ i : Fin s, (v₂ i) ^ 2 ≤ u_k1 ^ 2)
    (hsep : a ≤ ∑ i : Fin s, (v₁ i - v₂ i) ^ 2) :
    (∑ i : Fin s, v₁ i * v₂ i) /
        (Real.sqrt (∑ i : Fin s, (v₁ i) ^ 2) *
          Real.sqrt (∑ i : Fin s, (v₂ i) ^ 2))
      ≤ 1 - a / (2 * u_k1 ^ 2) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsa_sq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  let uk' : ℝ := u_k / Real.sqrt a
  let uk1' : ℝ := u_k1 / Real.sqrt a
  let w₁ : Fin s → ℝ := fun i => v₁ i / Real.sqrt a
  let w₂ : Fin s → ℝ := fun i => v₂ i / Real.sqrt a
  have hprod : uk1' * (uk1' - uk') ≤ 1 := by
    have h1 : uk1' * (uk1' - uk') ≤ (uk1' + uk') * (uk1' - uk') :=
      mul_le_mul_of_nonneg_right (by linarith [div_pos hu_pos hsa])
        (sub_nonneg.mpr (div_le_div_of_nonneg_right hu_le hsa.le))
    have h2 : (uk1' + uk') * (uk1' - uk') = (u_k1 ^ 2 - u_k ^ 2) / a := by
      dsimp [uk1', uk']; field_simp [hsa.ne']; rw [hsa_sq]; ring
    exact le_trans h1 (by rw [h2]; exact (div_le_one ha).mpr hspacing)
  have hres := shell_inner_le_true_gamma s uk' uk1' w₁ w₂
    (div_pos hu_pos hsa) (div_le_div_of_nonneg_right hu_le hsa.le) hprod
    (by
      have : ∑ i : Fin s, (w₁ i) ^ 2 = (∑ i : Fin s, (v₁ i) ^ 2) / a := by
        dsimp [w₁]; simp_rw [div_pow, hsa_sq]; rw [← Finset.sum_div]
      rw [this, show uk' ^ 2 = u_k ^ 2 / a by dsimp [uk']; rw [div_pow, hsa_sq]]
      exact div_le_div_of_nonneg_right h1_lo ha.le)
    (by
      have : ∑ i : Fin s, (w₁ i) ^ 2 = (∑ i : Fin s, (v₁ i) ^ 2) / a := by
        dsimp [w₁]; simp_rw [div_pow, hsa_sq]; rw [← Finset.sum_div]
      rw [this, show uk1' ^ 2 = u_k1 ^ 2 / a by dsimp [uk1']; rw [div_pow, hsa_sq]]
      exact div_le_div_of_nonneg_right h1_hi ha.le)
    (by
      have : ∑ i : Fin s, (w₂ i) ^ 2 = (∑ i : Fin s, (v₂ i) ^ 2) / a := by
        dsimp [w₂]; simp_rw [div_pow, hsa_sq]; rw [← Finset.sum_div]
      rw [this, show uk' ^ 2 = u_k ^ 2 / a by dsimp [uk']; rw [div_pow, hsa_sq]]
      exact div_le_div_of_nonneg_right h2_lo ha.le)
    (by
      have : ∑ i : Fin s, (w₂ i) ^ 2 = (∑ i : Fin s, (v₂ i) ^ 2) / a := by
        dsimp [w₂]; simp_rw [div_pow, hsa_sq]; rw [← Finset.sum_div]
      rw [this, show uk1' ^ 2 = u_k1 ^ 2 / a by dsimp [uk1']; rw [div_pow, hsa_sq]]
      exact div_le_div_of_nonneg_right h2_hi ha.le)
    (by
      have : ∑ i : Fin s, (w₁ i - w₂ i) ^ 2 = (∑ i : Fin s, (v₁ i - v₂ i) ^ 2) / a := by
        dsimp [w₁, w₂]; simp_rw [← sub_div, div_pow, hsa_sq]; rw [← Finset.sum_div]
      rw [this]
      exact (one_le_div ha).mpr hsep)
  have hlhs_eq :
      (∑ i : Fin s, w₁ i * w₂ i) /
          (Real.sqrt (∑ i : Fin s, (w₁ i) ^ 2) * Real.sqrt (∑ i : Fin s, (w₂ i) ^ 2)) =
      (∑ i : Fin s, v₁ i * v₂ i) /
          (Real.sqrt (∑ i : Fin s, (v₁ i) ^ 2) * Real.sqrt (∑ i : Fin s, (v₂ i) ^ 2)) := by
    have hnum : ∑ i : Fin s, w₁ i * w₂ i = (∑ i : Fin s, v₁ i * v₂ i) / a := by
      dsimp [w₁, w₂]
      calc ∑ i : Fin s, v₁ i / Real.sqrt a * (v₂ i / Real.sqrt a)
          = ∑ i : Fin s, v₁ i * v₂ i / (Real.sqrt a) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = (∑ i : Fin s, v₁ i * v₂ i) / a := by rw [hsa_sq, ← Finset.sum_div]
    have hsq1 : ∑ i : Fin s, (w₁ i) ^ 2 = (∑ i : Fin s, (v₁ i) ^ 2) / a := by
      dsimp [w₁]; simp_rw [div_pow, hsa_sq]; rw [← Finset.sum_div]
    have hsq2 : ∑ i : Fin s, (w₂ i) ^ 2 = (∑ i : Fin s, (v₂ i) ^ 2) / a := by
      dsimp [w₂]; simp_rw [div_pow, hsa_sq]; rw [← Finset.sum_div]
    rw [hnum, hsq1, hsq2, Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    have hmul : Real.sqrt (∑ i : Fin s, (v₁ i) ^ 2) / Real.sqrt a *
        (Real.sqrt (∑ i : Fin s, (v₂ i) ^ 2) / Real.sqrt a) =
        Real.sqrt (∑ i : Fin s, (v₁ i) ^ 2) * Real.sqrt (∑ i : Fin s, (v₂ i) ^ 2) / a := by
      rw [div_mul_div_comm, ← sq, hsa_sq]
    rw [hmul, div_div_div_cancel_right₀ ha.ne']
  have hrhs_eq : 1 - 1 / (2 * uk1' ^ 2) = 1 - a / (2 * u_k1 ^ 2) := by
    dsimp [uk1']; rw [div_pow, hsa_sq]; field_simp [ha.ne', (lt_of_lt_of_le hu_pos hu_le).ne']
  rwa [hlhs_eq, hrhs_eq] at hres

/-- **Unconditional Delsarte shell-tail bound** (eliminating the `BanaszczykTailBound` hypothesis). -/
theorem thetaTail_le_of_shell_bounds_unconditional {s : ℕ} (hs : 2 ≤ s) (Λ : FullRankLattice s)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) {α : ℝ} (hα : 0 < α)
    (K : ℕ) (u : Fin (K + 1) → ℝ)
    (hu_strict : StrictMono u) (hu0 : u 0 = 1)
    (hu_prod : ∀ k : Fin K, u k.succ * (u k.succ - u k.castSucc) ≤ 1)
    (M : Fin K → ℝ)
    (hM : ∀ (k : Fin K) (C : Finset (Fin s → ℝ)),
      (∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∑ i : Fin s, x i * y i ≤ 1 - 1 / (2 * (u k.succ) ^ 2)) →
      (C.card : ℝ) ≤ M k) :
    let R := Real.sqrt c₀ * u (Fin.last K)
    let β := α * R ^ 2 / (s : ℝ)
    let ε := (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2)
    (1 : ℝ) / 2 < β → ε < 1 →
    thetaTail Λ α ≤
      ((∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2)) + ε) / (1 - ε) :=
  thetaTail_le_of_shell_bounds hs Λ hc₀ hmin hα K u hu_strict hu0 hu_prod M hM
    banaszczykTailBound_unconditional

end

end OddDftAndDelsarteLean4
