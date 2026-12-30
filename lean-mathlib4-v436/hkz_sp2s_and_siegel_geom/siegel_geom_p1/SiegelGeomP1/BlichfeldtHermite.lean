import SiegelGeomP1.Defs
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Blichfeldt's bound and the Hermite constant

This file defines full-rank lattices in `EuclideanSpace ℝ (Fin d)` together with their
covolume and shortest nonzero vector length, proves Blichfeldt's point-density inequality
and the Blichfeldt–Hermite upper bound on the Hermite constant, and establishes the
standard properties of `hermiteConstant` and `blichfeldtBound`.
-/

namespace SiegelGeomP1

open MeasureTheory Matrix
open scoped BigOperators RealInnerProductSpace Pointwise

noncomputable section

/-- A full-rank lattice in `ℝ^d`, represented by a real basis of `EuclideanSpace ℝ (Fin d)`.
The lattice is the `ℤ`-span of the basis vectors. -/
structure FullRankLattice (d : ℕ) where
  basis : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))

namespace FullRankLattice

variable {d : ℕ} (Λ : FullRankLattice d)

/-- The lattice as a `ℤ`-submodule of `ℝ^d`. -/
def carrier : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range Λ.basis)

/-- The matrix whose columns are the basis vectors, in the standard coordinates of `ℝ^d`. -/
def basisMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Λ.basis j i

/-- The covolume of the lattice, defined as the Lebesgue measure of the fundamental domain. -/
def latticeDet : ℝ :=
  (MeasureTheory.volume (ZSpan.fundamentalDomain Λ.basis)).toReal

/-- The length of a shortest nonzero vector of the lattice. -/
def shortestVecLen : ℝ :=
  sInf {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d),
    v ∈ Λ.carrier ∧ v ≠ 0 ∧ r = ‖v‖}

/-- The standard basis of `EuclideanSpace ℝ (Fin d)`, as a `Module.Basis`. -/
abbrev standardBasis (d : ℕ) : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

lemma volume_standardBasis_fundamentalDomain (d : ℕ) :
    MeasureTheory.volume (ZSpan.fundamentalDomain (standardBasis d)) = 1 := by
  have h := ZSpan.fundamentalDomain_ae_parallelepiped (standardBasis d) MeasureTheory.volume
  rw [MeasureTheory.measure_congr h]
  exact OrthonormalBasis.volume_parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ)

lemma standardBasis_toMatrix (d : ℕ) (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (standardBasis d).toMatrix b = Matrix.of fun i j => b j i := by
  ext i j
  simp [standardBasis, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]

lemma volume_fundamentalDomain_eq_ofReal_abs_det :
    MeasureTheory.volume (ZSpan.fundamentalDomain Λ.basis) =
      ENNReal.ofReal |Λ.basisMatrix.det| := by
  have h0 : MeasureTheory.volume (ZSpan.fundamentalDomain (standardBasis d)) = 1 :=
    volume_standardBasis_fundamentalDomain d
  have h := ZSpan.measure_fundamentalDomain Λ.basis MeasureTheory.volume (standardBasis d)
  rw [h0, mul_one] at h
  rw [h, Module.Basis.det_apply, standardBasis_toMatrix]
  rfl

lemma basisMatrix_det_ne_zero : Λ.basisMatrix.det ≠ 0 := by
  have h : (standardBasis d).det Λ.basis ≠ 0 :=
    isUnit_iff_ne_zero.mp (Module.Basis.isUnit_det (standardBasis d) Λ.basis)
  rw [Module.Basis.det_apply, standardBasis_toMatrix] at h
  exact h

lemma latticeDet_eq_abs_det : Λ.latticeDet = |Λ.basisMatrix.det| := by
  rw [latticeDet, volume_fundamentalDomain_eq_ofReal_abs_det,
    ENNReal.toReal_ofReal (abs_nonneg _)]

lemma latticeDet_pos : 0 < Λ.latticeDet := by
  rw [latticeDet_eq_abs_det]
  exact abs_pos.mpr Λ.basisMatrix_det_ne_zero

lemma latticeDet_ne_zero : Λ.latticeDet ≠ 0 := Λ.latticeDet_pos.ne'

lemma shortestVecLen_le_norm {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Λ.carrier) (hne : v ≠ 0) : Λ.shortestVecLen ≤ ‖v‖ := by
  have hbdd : BddBelow {r : ℝ | ∃ w : EuclideanSpace ℝ (Fin d),
      w ∈ Λ.carrier ∧ w ≠ 0 ∧ r = ‖w‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨w, -, -, rfl⟩
    exact norm_nonneg w
  exact csInf_le hbdd ⟨v, hv, hne, rfl⟩

lemma shortestVecLen_nonneg : 0 ≤ Λ.shortestVecLen := by
  by_cases h : ∃ v : EuclideanSpace ℝ (Fin d), v ∈ Λ.carrier ∧ v ≠ 0
  · obtain ⟨v, hv, hne⟩ := h
    exact le_csInf ⟨‖v‖, v, hv, hne, rfl⟩ (by
      rintro r ⟨w, -, -, rfl⟩
      exact norm_nonneg w)
  · have hempty : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d),
        v ∈ Λ.carrier ∧ v ≠ 0 ∧ r = ‖v‖} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hne, -⟩
      exact h ⟨v, hv, hne⟩
    rw [shortestVecLen, hempty]
    simp

lemma exists_shortestVec (hd : 1 ≤ d) :
    ∃ v ∈ Λ.carrier, v ≠ 0 ∧ ‖v‖ = Λ.shortestVecLen := by
  let i0 : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  let M : ℝ := ‖Λ.basis i0‖
  have hM : 0 < M := by
    rw [norm_pos_iff]
    exact Λ.basis.ne_zero i0
  have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M ∩
      (Λ.carrier : Set (EuclideanSpace ℝ (Fin d)))).Finite :=
    ZSpan.setFinite_inter Λ.basis Metric.isBounded_closedBall
  let T : Finset (EuclideanSpace ℝ (Fin d)) :=
    (hfin.toFinset).filter (fun v => v ≠ 0)
  have hTne : T.Nonempty := by
    refine ⟨Λ.basis i0, ?_⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨?_, ?_⟩, Λ.basis.ne_zero i0⟩
    · simp [Metric.mem_closedBall, dist_eq_norm, M]
    · exact Submodule.subset_span (Set.mem_range_self i0)
  obtain ⟨v0, hv0T, hmin⟩ := T.exists_min_image (fun v => ‖v‖) hTne
  have hv0mem : v0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M ∩
      (Λ.carrier : Set (EuclideanSpace ℝ (Fin d))) := by
    have h := (Finset.mem_filter.mp hv0T).1
    exact (Set.Finite.mem_toFinset hfin).mp h
  have hv0carrier : v0 ∈ Λ.carrier := hv0mem.2
  have hv0ne : v0 ≠ 0 := (Finset.mem_filter.mp hv0T).2
  have hle : Λ.shortestVecLen ≤ ‖v0‖ := Λ.shortestVecLen_le_norm hv0carrier hv0ne
  have hge : ‖v0‖ ≤ Λ.shortestVecLen := by
    refine le_csInf ⟨‖v0‖, v0, hv0carrier, hv0ne, rfl⟩ ?_
    rintro r ⟨v, hv, hne, rfl⟩
    by_cases hvM : ‖v‖ ≤ M
    · have hvT : v ∈ T := by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨⟨?_, hv⟩, hne⟩
        simpa [Metric.mem_closedBall, dist_eq_norm] using hvM
      exact hmin v hvT
    · have h0le : ‖v0‖ ≤ M := by
        have hv0ball := hv0mem.1
        simpa [Metric.mem_closedBall, dist_eq_norm] using hv0ball
      exact le_of_lt (lt_of_le_of_lt h0le (lt_of_not_ge hvM))
  have heq : ‖v0‖ = Λ.shortestVecLen := le_antisymm hge hle
  exact ⟨v0, hv0carrier, hv0ne, heq⟩

lemma shortestVecLen_pos (hd : 1 ≤ d) : 0 < Λ.shortestVecLen := by
  obtain ⟨v, -, hne, hv⟩ := Λ.exists_shortestVec hd
  rw [← hv]
  exact norm_pos_iff.mpr hne

/-- The standard lattice `ℤ^d` inside `ℝ^d`. -/
def standardLattice (d : ℕ) : FullRankLattice d :=
  ⟨standardBasis d⟩

lemma standardLattice_basisMatrix (d : ℕ) :
    (standardLattice d).basisMatrix = 1 := by
  ext i j
  simp [standardLattice, basisMatrix, standardBasis, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.one_apply]

lemma standardLattice_latticeDet (d : ℕ) : (standardLattice d).latticeDet = 1 := by
  rw [latticeDet_eq_abs_det, standardLattice_basisMatrix, Matrix.det_one, abs_one]

lemma standardLattice_mem_carrier_iff (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ (standardLattice d).carrier ↔ ∀ i : Fin d, ∃ z : ℤ, v i = (z : ℝ) := by
  change v ∈ Submodule.span ℤ (Set.range (standardBasis d)) ↔ _
  rw [Module.Basis.mem_span_iff_repr_mem]
  constructor
  · intro h i
    obtain ⟨z, hz⟩ := h i
    exact ⟨z, by simpa [standardBasis] using hz.symm⟩
  · intro h i
    obtain ⟨z, hz⟩ := h i
    exact ⟨z, by simpa [standardBasis] using hz.symm⟩

lemma standardLattice_shortestVecLen (d : ℕ) (hd : 1 ≤ d) :
    (standardLattice d).shortestVecLen = 1 := by
  apply le_antisymm
  · let i0 : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
    have hmem : standardBasis d i0 ∈ (standardLattice d).carrier := by
      exact Submodule.subset_span (Set.mem_range_self i0)
    have hne : standardBasis d i0 ≠ 0 := by
      exact (Module.Basis.ne_zero (standardBasis d) i0)
    have hle := (standardLattice d).shortestVecLen_le_norm hmem hne
    have hnorm : ‖standardBasis d i0‖ = 1 := by
      simp [standardBasis, EuclideanSpace.basisFun_apply]
    rwa [hnorm] at hle
  · refine le_csInf ?_ ?_
    · obtain ⟨v, hv, hne, -⟩ := (standardLattice d).exists_shortestVec hd
      exact ⟨‖v‖, v, hv, hne, rfl⟩
    · rintro r ⟨v, hv, hne, rfl⟩
      rw [standardLattice_mem_carrier_iff] at hv
      obtain ⟨i0, hi0⟩ : ∃ i : Fin d, v i ≠ 0 := by
        by_contra h
        apply hne
        ext i
        exact not_not.mp (fun hi => h ⟨i, hi⟩)
      obtain ⟨z0, hz0⟩ := hv i0
      have hz0' : z0 ≠ 0 := by
        intro hz
        apply hi0
        rw [hz0, hz]
        simp
      have hzabs : (1 : ℝ) ≤ |(z0 : ℝ)| := by
        exact_mod_cast Int.one_le_abs hz0'
      have hterm : (1 : ℝ) ≤ (v i0) ^ 2 := by
        rw [hz0]
        have hsq := sq_abs (z0 : ℝ)
        nlinarith [sq_nonneg (z0 : ℝ), hzabs]
      have hsum : (1 : ℝ) ≤ ∑ i, (v i) ^ 2 := by
        exact hterm.trans (Finset.single_le_sum (f := fun i : Fin d => (v i) ^ 2)
          (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i0))
      have hnsq : (1 : ℝ) ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact hsum
      have hnsq' : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by simpa using hnsq
      exact le_of_sq_le_sq hnsq' (norm_nonneg v)

end FullRankLattice

/-! ### Blichfeldt's point-density inequality -/

private lemma sum_pair_norm_sub_sq {d : ℕ}
    (T : Finset (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∑ u ∈ T, ∑ v ∈ T, ‖f u - f v‖ ^ 2 =
      2 * (T.card : ℝ) * (∑ u ∈ T, ‖f u‖ ^ 2) - 2 * ‖∑ u ∈ T, f u‖ ^ 2 := by
  let S : EuclideanSpace ℝ (Fin d) := ∑ u ∈ T, f u
  have hA : ∑ u ∈ T, ∑ v ∈ T, ‖f u‖ ^ 2 =
      (T.card : ℝ) * (∑ u ∈ T, ‖f u‖ ^ 2) := by
    calc
      ∑ u ∈ T, ∑ v ∈ T, ‖f u‖ ^ 2
          = ∑ u ∈ T, (T.card : ℝ) * ‖f u‖ ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (T.card : ℝ) * (∑ u ∈ T, ‖f u‖ ^ 2) := by
            rw [Finset.mul_sum]
  have hC : ∑ u ∈ T, ∑ v ∈ T, ‖f v‖ ^ 2 =
      (T.card : ℝ) * (∑ v ∈ T, ‖f v‖ ^ 2) := by
    calc
      ∑ u ∈ T, ∑ v ∈ T, ‖f v‖ ^ 2
          = ∑ _u ∈ T, (∑ v ∈ T, ‖f v‖ ^ 2) := rfl
      _ = (T.card : ℝ) * (∑ v ∈ T, ‖f v‖ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ u ∈ T, ∑ v ∈ T, 2 * ⟪f u, f v⟫ =
      2 * ‖∑ u ∈ T, f u‖ ^ 2 := by
    calc
      ∑ u ∈ T, ∑ v ∈ T, 2 * ⟪f u, f v⟫
          = ∑ u ∈ T, 2 * ⟪f u, S⟫ := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [inner_sum, Finset.mul_sum]
      _ = 2 * ⟪S, S⟫ := by
            rw [sum_inner, Finset.mul_sum]
      _ = 2 * ‖S‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq]
  calc
    ∑ u ∈ T, ∑ v ∈ T, ‖f u - f v‖ ^ 2
        = ∑ u ∈ T, ∑ v ∈ T, (‖f u‖ ^ 2 - 2 * ⟪f u, f v⟫ + ‖f v‖ ^ 2) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [norm_sub_sq_real]
    _ = (∑ u ∈ T, ∑ v ∈ T, ‖f u‖ ^ 2) -
          (∑ u ∈ T, ∑ v ∈ T, 2 * ⟪f u, f v⟫) +
          (∑ u ∈ T, ∑ v ∈ T, ‖f v‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 2 * (T.card : ℝ) * (∑ u ∈ T, ‖f u‖ ^ 2) - 2 * ‖∑ u ∈ T, f u‖ ^ 2 := by
          rw [hA, hB, hC]
          ring

/-- Blichfeldt's point-density inequality: their `max 0 (1 - 2‖x-u‖²/λ²)` weights over
`λ`-separated points sum to at most `1`. -/
theorem blichfeldt_point_density {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 < lam)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → lam ≤ ‖u - v‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ u ∈ S, max 0 (1 - 2 * ‖x - u‖ ^ 2 / lam ^ 2) ≤ 1 := by
  classical
  let T : Finset (EuclideanSpace ℝ (Fin d)) :=
    S.filter (fun u => ‖x - u‖ ^ 2 < lam ^ 2 / 2)
  have hsum_eq :
      ∑ u ∈ S, max 0 (1 - 2 * ‖x - u‖ ^ 2 / lam ^ 2) =
        ∑ u ∈ T, (1 - 2 * ‖x - u‖ ^ 2 / lam ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun u => ‖x - u‖ ^ 2 < lam ^ 2 / 2)
      (fun u => max 0 (1 - 2 * ‖x - u‖ ^ 2 / lam ^ 2))]
    have hzero : ∑ u ∈ S.filter (fun u => ¬ ‖x - u‖ ^ 2 < lam ^ 2 / 2),
        max 0 (1 - 2 * ‖x - u‖ ^ 2 / lam ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.mem_filter] at hu
      have hge : lam ^ 2 / 2 ≤ ‖x - u‖ ^ 2 := le_of_not_gt hu.2
      have hlam2 : 0 < lam ^ 2 := by positivity
      have hfrac : 1 ≤ 2 * ‖x - u‖ ^ 2 / lam ^ 2 := by
        rw [le_div_iff₀ hlam2]
        nlinarith
      rw [max_eq_left]
      linarith
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_filter] at hu
    have hlt : ‖x - u‖ ^ 2 < lam ^ 2 / 2 := hu.2
    have hlam2 : 0 < lam ^ 2 := by positivity
    have hpos : 0 < 1 - 2 * ‖x - u‖ ^ 2 / lam ^ 2 := by
      rw [sub_pos, div_lt_iff₀ hlam2]
      nlinarith
    exact max_eq_right hpos.le
  rw [hsum_eq]
  by_cases hk : T.card = 0
  · have hTempty : T = ∅ := Finset.card_eq_zero.mp hk
    rw [hTempty]
    simp
  · have hkpos : 0 < T.card := Nat.pos_of_ne_zero hk
    let k : ℕ := T.card
    let A : ℝ := ∑ u ∈ T, ‖x - u‖ ^ 2
    have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hpair := sum_pair_norm_sub_sq T (fun u => x - u)
    have hnorm_diff : ∀ u v : EuclideanSpace ℝ (Fin d),
        ‖(x - u) - (x - v)‖ = ‖u - v‖ := by
      intro u v
      have h : (x - u) - (x - v) = -(u - v) := by abel
      rw [h, norm_neg]
    simp_rw [hnorm_diff] at hpair
    have hupper :
        ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 ≤ 2 * (k : ℝ) * A := by
      rw [hpair]
      have hsq : 0 ≤ ‖∑ u ∈ T, (x - u)‖ ^ 2 := sq_nonneg _
      change 2 * (k : ℝ) * A - 2 * ‖∑ u ∈ T, (x - u)‖ ^ 2 ≤ 2 * (k : ℝ) * A
      linarith
    have hlower :
        (k : ℝ) * ((k : ℝ) - 1) * lam ^ 2 ≤
          ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 := by
      have hprod :
          ∑ p ∈ T.product T, ‖p.1 - p.2‖ ^ 2 = ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 := by
        simpa using (Finset.sum_product' T T (fun u v => ‖u - v‖ ^ 2))
      have hsplit :
          ∑ p ∈ T.product T, ‖p.1 - p.2‖ ^ 2 =
            ∑ p ∈ T.diag, ‖p.1 - p.2‖ ^ 2 + ∑ p ∈ T.offDiag, ‖p.1 - p.2‖ ^ 2 := by
        have hprodT : T.diag ∪ T.offDiag = T.product T := by
          ext p
          simp [Finset.mem_product]
        rw [← hprodT, Finset.sum_union (Finset.disjoint_diag_offDiag T)]
      have hdiag : ∑ p ∈ T.diag, ‖p.1 - p.2‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_diag] at hp
        simp [hp.2]
      have hoff_lower :
          ∑ p ∈ T.offDiag, ‖p.1 - p.2‖ ^ 2 ≥
            (T.offDiag.card : ℝ) * lam ^ 2 := by
        calc
          (T.offDiag.card : ℝ) * lam ^ 2
              = ∑ _p ∈ T.offDiag, lam ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ T.offDiag, ‖p.1 - p.2‖ ^ 2 := by
                refine Finset.sum_le_sum fun p hp => ?_
                rw [Finset.mem_offDiag] at hp
                have h1 : p.1 ∈ S := (Finset.mem_filter.mp hp.1).1
                have h2 : p.2 ∈ S := (Finset.mem_filter.mp hp.2.1).1
                exact pow_le_pow_left₀ hlam.le (hsep p.1 h1 p.2 h2 hp.2.2) 2
      have hcard : (T.offDiag.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        rw [Finset.offDiag_card]
        have hk_le : k ≤ k * k := Nat.le_mul_of_pos_left k hkpos
        change ((k * k - k : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1)
        rw [Nat.cast_sub hk_le]
        push_cast
        ring
      calc
        (k : ℝ) * ((k : ℝ) - 1) * lam ^ 2
            = (T.offDiag.card : ℝ) * lam ^ 2 := by rw [hcard]
        _ ≤ ∑ p ∈ T.offDiag, ‖p.1 - p.2‖ ^ 2 := hoff_lower
        _ = ∑ p ∈ T.product T, ‖p.1 - p.2‖ ^ 2 := by
              rw [hsplit, hdiag, zero_add]
        _ = ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 := hprod
    have hineq :
        (k : ℝ) * (((k : ℝ) - 1) * lam ^ 2) ≤ (k : ℝ) * (2 * A) := by
      nlinarith [hlower, hupper]
    have hmain : ((k : ℝ) - 1) * lam ^ 2 ≤ 2 * A :=
      le_of_mul_le_mul_left hineq hkposR
    have hsum : ∑ u ∈ T, (1 - 2 * ‖x - u‖ ^ 2 / lam ^ 2) =
        (k : ℝ) - 2 * A / lam ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsum2 : ∑ u ∈ T, 2 * ‖x - u‖ ^ 2 / lam ^ 2 =
          2 * A / lam ^ 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      rw [hsum2]
      simp [k]
    rw [hsum]
    have hlam2 : 0 < lam ^ 2 := by positivity
    have h2 : (k : ℝ) - 1 ≤ 2 * A / lam ^ 2 := by
      rw [le_div_iff₀ hlam2]
      exact hmain
    linarith

/-! ### The integral of the Blichfeldt profile -/

private lemma lintegral_one_sub_rpow (d : ℕ) (hd : 1 ≤ d) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ ((d : ℝ) / 2)) =
      ENNReal.ofReal (1 / ((d : ℝ) / 2 + 1)) := by
  let q : ℝ := (d : ℝ) / 2
  let h : ℝ → ℝ := fun t => (1 - t) ^ q
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_gt : -1 < q := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hcont : ContinuousOn h (Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.rpow_const ?_ ?_
    · exact continuousOn_const.sub continuousOn_id
    · intro t _
      right
      exact hq_nonneg
  have hIntIoc : IntervalIntegrable h volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable
  have hIntOn : IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume := by
    have hIntOn' : IntegrableOn h (Set.uIoc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff.mp hIntIoc)
    have hset : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.uIoc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact MeasureTheory.Ioo_ae_eq_Ioc
    exact hIntOn'.congr_set_ae hset
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg (by linarith [ht.2]) q
  have hlin := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (f := h) hIntOn hnn
  rw [← hlin]
  congr 1
  have hint_eq : ∫ t in Set.Ioo (0 : ℝ) 1, h t = ∫ t in (0 : ℝ)..1, h t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
  rw [hint_eq]
  have hsub : ∫ t in (0 : ℝ)..1, h t = ∫ u in (0 : ℝ)..1, u ^ q := by
    have := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ q) (d := 1)
      (a := (0 : ℝ)) (b := 1)
    simpa using this
  rw [hsub]
  have hrpow : ∫ u in (0 : ℝ)..1, u ^ q = 1 / (q + 1) := by
    rw [integral_rpow (Or.inl hq_gt)]
    rw [Real.one_rpow, Real.zero_rpow (by linarith : q + 1 ≠ 0)]
    field_simp [show q + 1 ≠ 0 by linarith]
    ring
  rw [hrpow]

/-- Evaluation of the `L¹` integral of the Blichfeldt profile `(1 - ‖x‖²/R²)_+`. -/
theorem blichfeldt_integral_eq {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (max 0 (1 - ‖x‖ ^ 2 / R ^ 2)) =
      ENNReal.ofReal (R ^ d * Real.pi ^ ((d : ℝ) / 2) /
        Real.Gamma (2 + (d : ℝ) / 2)) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
  let q : ℝ := (d : ℝ) / 2
  have hq_nonneg : 0 ≤ q := by positivity
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max 0 (1 - ‖x‖ ^ 2 / R ^ 2)
  let g : ℝ → ENNReal := fun t => volume {x : EuclideanSpace ℝ (Fin d) | t < f x}
  have hf_nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun x => le_max_left _ _
  have hf_mble : AEMeasurable f volume := by
    have hcont : Continuous f := by
      unfold f
      fun_prop
    exact hcont.aemeasurable
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt volume hf_nn hf_mble]
  have hg0 : ∀ t ∈ Set.Ici (1 : ℝ), g t = 0 := by
    intro t ht
    have ht1 : 1 ≤ t := ht
    have hempty : {x : EuclideanSpace ℝ (Fin d) | t < f x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hfx : f x ≤ 1 := by
        unfold f
        refine max_le zero_le_one ?_
        have : 0 ≤ ‖x‖ ^ 2 / R ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg R)
        linarith
      linarith
    simp [g, hempty]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici (1 : ℝ)) := by
    refine Set.disjoint_left.mpr fun t h1 h2 => ?_
    rw [Set.mem_Ioo] at h1
    rw [Set.mem_Ici] at h2
    linarith [h1.2, h2]
  have hIoi_eq : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext t
    constructor
    · intro ht
      rcases lt_or_ge t 1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · rw [Set.mem_Ici] at h
        exact lt_of_lt_of_le zero_lt_one h
  have hsplit :
      ∫⁻ t in Set.Ioi (0 : ℝ), g t =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, g t := by
    calc
      ∫⁻ t in Set.Ioi (0 : ℝ), g t
          = ∫⁻ t in Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ), g t := by rw [hIoi_eq]
      _ = (∫⁻ t in Set.Ioo (0 : ℝ) 1, g t) +
            (∫⁻ t in Set.Ici (1 : ℝ), g t) :=
            MeasureTheory.lintegral_union (μ := volume) (f := g) measurableSet_Ici hdisj
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, g t := by
            have hzero : ∫⁻ t in Set.Ici (1 : ℝ), g t = 0 :=
              MeasureTheory.setLIntegral_eq_zero measurableSet_Ici (fun t ht => hg0 t ht)
            rw [hzero]
            simp
  rw [hsplit]
  have hball : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      g t = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (R * Real.sqrt (1 - t))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hR2 : 0 < R ^ 2 := by positivity
    have hset : {x : EuclideanSpace ℝ (Fin d) | t < f x} =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R * Real.sqrt (1 - t)) := by
      ext x
      rw [Metric.mem_ball, dist_zero_right]
      have hmax_iff : t < f x ↔ t < 1 - ‖x‖ ^ 2 / R ^ 2 := by
        constructor
        · intro hlt
          by_contra hle
          have hfx_le : f x ≤ t := by
            unfold f
            exact max_le ht0.le (le_of_not_gt hle)
          linarith
        · intro hlt
          exact lt_of_lt_of_le hlt (le_max_right _ _)
      have hlt_mul : t < 1 - ‖x‖ ^ 2 / R ^ 2 ↔
          ‖x‖ ^ 2 < (1 - t) * R ^ 2 := by
        rw [show t < 1 - ‖x‖ ^ 2 / R ^ 2 ↔ ‖x‖ ^ 2 / R ^ 2 < 1 - t by
          constructor <;> intro h <;> linarith]
        rw [div_lt_iff₀ hR2]
      have hsq_ball : ‖x‖ ^ 2 < (1 - t) * R ^ 2 ↔
          ‖x‖ < R * Real.sqrt (1 - t) := by
        have hnonneg : 0 ≤ R * Real.sqrt (1 - t) := by positivity
        have hsq : (R * Real.sqrt (1 - t)) ^ 2 = (1 - t) * R ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1t.le]
          ring
        rw [← hsq]
        exact sq_lt_sq₀ (norm_nonneg x) hnonneg
      rw [Set.mem_ofPred_eq, hmax_iff, hlt_mul, hsq_ball]
    exact congrArg volume hset
  have hIoo_ball :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, g t =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
          (R * Real.sqrt (1 - t))) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    exact hball t ht
  rw [hIoo_ball]
  have hsqrtpow : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (Real.sqrt (1 - t)) ^ d = (1 - t) ^ q := by
    intro t ht
    have h1t : 0 ≤ 1 - t := le_of_lt (sub_pos.mpr ht.2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - t) ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul h1t]
    congr 1
    simp only [q]
    ring
  have hvol_ball : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R * Real.sqrt (1 - t))) =
        ENNReal.ofReal (R ^ d * (1 - t) ^ q *
          (Real.sqrt Real.pi ^ d / Real.Gamma (q + 1))) := by
    intro t ht
    have hvb := @EuclideanSpace.volume_ball (Fin d) hne inferInstance
      (0 : EuclideanSpace ℝ (Fin d)) (R * Real.sqrt (1 - t))
    rw [hvb]
    simp only [Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ R * Real.sqrt (1 - t))]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (R * Real.sqrt (1 - t)) ^ d)]
    congr 1
    have hpow : (R * Real.sqrt (1 - t)) ^ d = R ^ d * (1 - t) ^ q := by
      rw [mul_pow, hsqrtpow t ht]
    rw [hpow]
  have hIoo_vol :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R * Real.sqrt (1 - t))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal
          (R ^ d * (1 - t) ^ q * (Real.sqrt Real.pi ^ d / Real.Gamma (q + 1))) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    exact hvol_ball t ht
  rw [hIoo_vol]
  let C : ℝ := R ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (q + 1))
  have hCnonneg : 0 ≤ C := by
    have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hCeq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      R ^ d * (1 - t) ^ q * (Real.sqrt Real.pi ^ d / Real.Gamma (q + 1)) =
        C * (1 - t) ^ q := by
    intro t _
    simp only [C]
    ring
  have hIoo_C :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal
          (R ^ d * (1 - t) ^ q * (Real.sqrt Real.pi ^ d / Real.Gamma (q + 1))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (C * (1 - t) ^ q) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    exact congrArg ENNReal.ofReal (hCeq t ht)
  rw [hIoo_C]
  have hfactor :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (C * (1 - t) ^ q) =
        ENNReal.ofReal C * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ q) := by
    have hEq : ∀ t : ℝ, ENNReal.ofReal (C * (1 - t) ^ q) =
        ENNReal.ofReal C * ENNReal.ofReal ((1 - t) ^ q) := by
      intro t
      rw [ENNReal.ofReal_mul hCnonneg]
    rw [MeasureTheory.lintegral_congr fun t => hEq t]
    exact MeasureTheory.lintegral_const_mul' (ENNReal.ofReal C)
      (fun t => ENNReal.ofReal ((1 - t) ^ q)) ENNReal.ofReal_ne_top
  rw [hfactor]
  rw [lintegral_one_sub_rpow d hd]
  rw [← ENNReal.ofReal_mul hCnonneg]
  congr 1
  have hsqrtpi : Real.sqrt Real.pi ^ d = Real.pi ^ q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    simp only [q]
    ring
  have hGamma : Real.Gamma (2 + q) = (q + 1) * Real.Gamma (q + 1) := by
    have h := Real.Gamma_add_one (s := q + 1) (by positivity : q + 1 ≠ 0)
    have harg : q + 1 + 1 = 2 + q := by ring
    rw [harg] at h
    exact h
  have hG : Real.Gamma (q + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hq1 : q + 1 ≠ 0 := by positivity
  simp only [C, hsqrtpi]
  rw [hGamma]
  field_simp [hG, hq1]
  ring

/-! ### The Blichfeldt bound on the Hermite constant -/

/-- The Blichfeldt upper bound `(2 / π) * Γ(2 + d/2)^(2/d)` for the `d`-dimensional
Hermite constant. -/
noncomputable def blichfeldtBound (d : ℕ) : ℝ :=
  (2 / Real.pi) * (Real.Gamma (2 + (d : ℝ) / 2)) ^ ((2 : ℝ) / d)

/-- The `d`-dimensional Hermite constant: the supremum of the normalized shortest vector
ratio `λ₁(Λ)² / det(Λ)^(2/d)` over full-rank lattices `Λ` in `ℝ^d`. -/
noncomputable def hermiteConstant (d : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ Λ : FullRankLattice d,
    r = (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / d) }

lemma blichfeldt_hermite_bound {d : ℕ} (hd : 1 ≤ d) (Λ : FullRankLattice d) :
    (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / d) ≤ blichfeldtBound d := by
  classical
  have hcount : Countable Λ.carrier.toAddSubgroup := by
    have h : Countable (Submodule.span ℤ (Set.range Λ.basis)) := inferInstance
    exact h
  have hcount' : Countable ↥(Submodule.span ℤ (Set.range Λ.basis)).toAddSubgroup := hcount
  have hlam : 0 < Λ.shortestVecLen := Λ.shortestVecLen_pos hd
  have hD : 0 < Λ.latticeDet := Λ.latticeDet_pos
  set R : ℝ := Λ.shortestVecLen / Real.sqrt 2 with hR_def
  have hR : 0 < R := by positivity
  have hR2 : R ^ 2 = Λ.shortestVecLen ^ 2 / 2 := by
    rw [hR_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let f : EuclideanSpace ℝ (Fin d) → ENNReal := fun y =>
    ENNReal.ofReal (max 0 (1 - ‖y‖ ^ 2 / R ^ 2))
  have hf_meas : Measurable f := by
    have hsq : Measurable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2) :=
      (continuous_norm.pow 2).measurable
    have hdiv : Measurable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / R ^ 2) :=
      hsq.div_const _
    have hmax : Measurable (fun y : EuclideanSpace ℝ (Fin d) =>
        max 0 (1 - ‖y‖ ^ 2 / R ^ 2)) :=
      measurable_const.max (measurable_const.sub hdiv)
    exact ENNReal.measurable_ofReal.comp hmax
  have hdom : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑' g : Λ.carrier.toAddSubgroup, f (-g +ᵥ x) ≤ 1 := by
    intro x
    have hfin : (Metric.closedBall x R ∩
        (Λ.carrier : Set (EuclideanSpace ℝ (Fin d)))).Finite :=
      ZSpan.setFinite_inter Λ.basis Metric.isBounded_closedBall
    let T : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
    have hf_inj : Set.InjOn
        (fun g : Λ.carrier.toAddSubgroup => (g : EuclideanSpace ℝ (Fin d)))
        ((fun g : Λ.carrier.toAddSubgroup => (g : EuclideanSpace ℝ (Fin d))) ⁻¹' ↑T) := by
      intro a _ b _ h
      exact Subtype.ext h
    let S : Finset Λ.carrier.toAddSubgroup :=
      T.preimage (fun g : Λ.carrier.toAddSubgroup => (g : EuclideanSpace ℝ (Fin d)))
        hf_inj
    have hS_mem : ∀ g : Λ.carrier.toAddSubgroup,
        g ∈ S ↔ (g : EuclideanSpace ℝ (Fin d)) ∈ T := by
      intro g
      simp only [S]
      rw [Finset.mem_preimage]
    have hvadd_eq : ∀ g : Λ.carrier.toAddSubgroup,
        -g +ᵥ x = x - (g : EuclideanSpace ℝ (Fin d)) := by
      intro g
      show ((-g : Λ.carrier.toAddSubgroup) : EuclideanSpace ℝ (Fin d)) + x = _
      rw [show ((-g : Λ.carrier.toAddSubgroup) : EuclideanSpace ℝ (Fin d)) =
          -(g : EuclideanSpace ℝ (Fin d)) from rfl]
      abel
    have hzero : ∀ g ∉ S, f (-g +ᵥ x) = 0 := by
      intro g hg
      have hnotT : (g : EuclideanSpace ℝ (Fin d)) ∉ T := by
        intro hT
        exact hg ((hS_mem g).mpr hT)
      have hmem : (g : EuclideanSpace ℝ (Fin d)) ∈ (Λ.carrier : Set _) := g.2
      have hnotball : (g : EuclideanSpace ℝ (Fin d)) ∉ Metric.closedBall x R := by
        intro hb
        exact hnotT ((Set.Finite.mem_toFinset hfin).mpr ⟨hb, hmem⟩)
      have hgt : R < ‖x - (g : EuclideanSpace ℝ (Fin d))‖ := by
        have h := hnotball
        rw [Metric.mem_closedBall, dist_eq_norm] at h
        rw [norm_sub_rev] at h
        exact lt_of_not_ge h
      rw [hvadd_eq g]
      change ENNReal.ofReal (max 0 (1 - ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 / R ^ 2)) = 0
      have hR2pos : 0 < R ^ 2 := by positivity
      have hsq : R ^ 2 < ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
        nlinarith [norm_nonneg (x - (g : EuclideanSpace ℝ (Fin d)))]
      have hneg : 1 - ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 / R ^ 2 < 0 := by
        rw [sub_lt_zero, one_lt_div hR2pos]
        exact hsq
      rw [max_eq_left hneg.le]
      simp
    rw [tsum_eq_sum (s := S) hzero]
    have hsum_eq : ∑ g ∈ S, f (-g +ᵥ x) =
        ENNReal.ofReal (∑ g ∈ S, max 0 (1 - 2 * ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
          Λ.shortestVecLen ^ 2)) := by
      have h1 : ∀ g : Λ.carrier.toAddSubgroup, f (-g +ᵥ x) =
          ENNReal.ofReal (max 0 (1 - 2 * ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
            Λ.shortestVecLen ^ 2)) := by
        intro g
        rw [hvadd_eq g]
        change ENNReal.ofReal (max 0 (1 - ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 / R ^ 2)) =
          ENNReal.ofReal (max 0 (1 - 2 * ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
            Λ.shortestVecLen ^ 2))
        have hdiv : ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 / R ^ 2 =
            2 * ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 / Λ.shortestVecLen ^ 2 := by
          rw [hR2]
          field_simp
        rw [hdiv]
      rw [Finset.sum_congr rfl fun g _ => h1 g]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => le_max_left (0 : ℝ) _)]
    rw [hsum_eq, show (1 : ENNReal) = ENNReal.ofReal 1 by norm_num,
      ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)]
    let S' : Finset (EuclideanSpace ℝ (Fin d)) :=
      S.image (fun g : Λ.carrier.toAddSubgroup => (g : EuclideanSpace ℝ (Fin d)))
    have hsum_image : ∑ g ∈ S, max 0 (1 - 2 * ‖x - (g : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
        Λ.shortestVecLen ^ 2) =
        ∑ u ∈ S', max 0 (1 - 2 * ‖x - u‖ ^ 2 / Λ.shortestVecLen ^ 2) := by
      rw [Finset.sum_image]
      intro g₁ _ g₂ _ h
      exact Subtype.ext h
    rw [hsum_image]
    refine blichfeldt_point_density S' hlam ?_ x
    intro u hu v hv hne
    obtain ⟨g₁, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨g₂, -, rfl⟩ := Finset.mem_image.mp hv
    have hne' : g₁ ≠ g₂ := fun h => hne (by rw [h])
    have hsub : (g₁ - g₂ : Λ.carrier.toAddSubgroup) ≠ 0 := sub_ne_zero.mpr hne'
    have hn := Λ.shortestVecLen_le_norm (v := ((g₁ - g₂ : Λ.carrier.toAddSubgroup) :
        EuclideanSpace ℝ (Fin d))) (g₁ - g₂).2 (by
          intro h
          exact hsub (Subtype.ext h))
    rwa [show ((g₁ - g₂ : Λ.carrier.toAddSubgroup) : EuclideanSpace ℝ (Fin d)) =
      (g₁ : EuclideanSpace ℝ (Fin d)) - (g₂ : EuclideanSpace ℝ (Fin d)) from rfl] at hn
  have hvolF : volume (ZSpan.fundamentalDomain Λ.basis) = ENNReal.ofReal (Λ.latticeDet) := by
    rw [Λ.volume_fundamentalDomain_eq_ofReal_abs_det, Λ.latticeDet_eq_abs_det]
  have hmain : ∫⁻ y : EuclideanSpace ℝ (Fin d), f y ≤ ENNReal.ofReal (Λ.latticeDet) := by
    have hF := ZSpan.isAddFundamentalDomain' Λ.basis
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
    calc
      ∫⁻ y : EuclideanSpace ℝ (Fin d), f y
          = ∑' g : Λ.carrier.toAddSubgroup,
              ∫⁻ x in ZSpan.fundamentalDomain Λ.basis, f (-g +ᵥ x) :=
            hF.lintegral_eq_tsum' f
      _ = ∫⁻ x in ZSpan.fundamentalDomain Λ.basis,
            ∑' g : Λ.carrier.toAddSubgroup, f (-g +ᵥ x) := by
            rw [MeasureTheory.lintegral_tsum]
            intro g
            have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) => -g +ᵥ x) :=
              continuous_const.add continuous_id
            exact (hf_meas.comp hc.measurable).aemeasurable
      _ ≤ ∫⁻ _x in ZSpan.fundamentalDomain Λ.basis, (1 : ENNReal) := by
            exact MeasureTheory.lintegral_mono (fun x => hdom x)
      _ = volume (ZSpan.fundamentalDomain Λ.basis) := by simp
      _ = ENNReal.ofReal (Λ.latticeDet) := hvolF
  have hreal : R ^ d * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (2 + (d : ℝ) / 2) ≤
      Λ.latticeDet := by
    have hle : ENNReal.ofReal (R ^ d * Real.pi ^ ((d : ℝ) / 2) /
        Real.Gamma (2 + (d : ℝ) / 2)) ≤ ENNReal.ofReal (Λ.latticeDet) := by
      rw [← blichfeldt_integral_eq hd hR]
      exact hmain
    exact (ENNReal.ofReal_le_ofReal_iff hD.le).mp hle
  have hlam_pow : R ^ d = Λ.shortestVecLen ^ d / (2 : ℝ) ^ ((d : ℝ) / 2) := by
    have hsqrt2 : (Real.sqrt 2) ^ d = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) d,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hR_def, div_pow, hsqrt2]
  have hdne : (d : ℝ) ≠ 0 := by
    have hpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
    exact_mod_cast Nat.pos_iff_ne_zero.mp hpos
  have hpiq_pos : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h2q_pos : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hG_pos : 0 < Real.Gamma (2 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hstep : Λ.shortestVecLen ^ d / Λ.latticeDet ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma (2 + (d : ℝ) / 2) /
        Real.pi ^ ((d : ℝ) / 2) := by
    have h1 : Λ.shortestVecLen ^ d * Real.pi ^ ((d : ℝ) / 2) ≤
        Λ.latticeDet * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma (2 + (d : ℝ) / 2)) := by
      have h := hreal
      rw [hlam_pow] at h
      have h' : Λ.shortestVecLen ^ d / (2 : ℝ) ^ ((d : ℝ) / 2) *
          Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (2 + (d : ℝ) / 2) ≤ Λ.latticeDet := h
      rw [div_mul_eq_mul_div, div_div] at h'
      exact (div_le_iff₀ (mul_pos h2q_pos hG_pos)).mp h'
    rw [div_le_div_iff₀ hD hpiq_pos]
    calc
      Λ.shortestVecLen ^ d * Real.pi ^ ((d : ℝ) / 2)
          ≤ Λ.latticeDet * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma (2 + (d : ℝ) / 2)) := h1
      _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma (2 + (d : ℝ) / 2)) * Λ.latticeDet := by ring
  have hpow := Real.rpow_le_rpow (by positivity :
      0 ≤ Λ.shortestVecLen ^ d / Λ.latticeDet) hstep (by positivity : (0 : ℝ) ≤ (2 : ℝ) / d)
  have hL : (Λ.shortestVecLen ^ d / Λ.latticeDet) ^ ((2 : ℝ) / d) =
      Λ.shortestVecLen ^ 2 / Λ.latticeDet ^ ((2 : ℝ) / d) := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast Λ.shortestVecLen d, ← Real.rpow_mul hlam.le]
    rw [show (d : ℝ) * ((2 : ℝ) / d) = 2 by field_simp]
    exact Real.rpow_natCast _ 2
  have hR' : ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma (2 + (d : ℝ) / 2) /
        Real.pi ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) =
      2 * Real.Gamma (2 + (d : ℝ) / 2) ^ ((2 : ℝ) / d) / Real.pi := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have e2 : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (d : ℝ) / 2 * ((2 : ℝ) / d) = 1 by field_simp]
      rw [Real.rpow_one]
    have epi : (Real.pi ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) = Real.pi := by
      rw [← Real.rpow_mul Real.pi_pos.le]
      rw [show (d : ℝ) / 2 * ((2 : ℝ) / d) = 1 by field_simp]
      rw [Real.rpow_one]
    rw [e2, epi]
  have hB : blichfeldtBound d =
      2 * Real.Gamma (2 + (d : ℝ) / 2) ^ ((2 : ℝ) / d) / Real.pi := by
    rw [blichfeldtBound]
    ring
  rw [hB, ← hR', ← hL]
  exact hpow

lemma hermiteConstant_bddAbove {d : ℕ} (hd : 1 ≤ d) :
    BddAbove { r : ℝ | ∃ Λ : FullRankLattice d,
      r = (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / d) } :=
  ⟨blichfeldtBound d, by
    rintro r ⟨Λ, rfl⟩
    exact blichfeldt_hermite_bound hd Λ⟩

lemma hermiteConstant_le_blichfeldt {d : ℕ} (hd : 1 ≤ d) :
    hermiteConstant d ≤ blichfeldtBound d := by
  unfold hermiteConstant
  refine csSup_le ⟨(FullRankLattice.standardLattice d).shortestVecLen ^ 2 /
      (FullRankLattice.standardLattice d).latticeDet ^ ((2 : ℝ) / d), ⟨_, rfl⟩⟩ ?_
  rintro r ⟨Λ, rfl⟩
  exact blichfeldt_hermite_bound hd Λ

lemma one_le_hermiteConstant {d : ℕ} (hd : 1 ≤ d) : 1 ≤ hermiteConstant d := by
  unfold hermiteConstant
  refine le_csSup (hermiteConstant_bddAbove hd) ?_
  refine ⟨FullRankLattice.standardLattice d, ?_⟩
  rw [FullRankLattice.standardLattice_shortestVecLen d hd,
    FullRankLattice.standardLattice_latticeDet d]
  simp

private lemma gamma_five_halves : Real.Gamma (5 / 2) = 3 * Real.sqrt Real.pi / 4 := by
  have h1 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
    have h := Real.Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
    have harg : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
    rwa [harg] at h
  have h2 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
    have harg : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rwa [harg] at h
  rw [h1, h2, Real.Gamma_one_half_eq]
  ring

lemma blichfeldtBound_one : blichfeldtBound 1 = 9 / 8 := by
  unfold blichfeldtBound
  have hΓ : Real.Gamma (2 + ((1 : ℕ) : ℝ) / 2) = 3 * Real.sqrt Real.pi / 4 := by
    have harg : 2 + ((1 : ℕ) : ℝ) / 2 = 5 / 2 := by norm_num
    rw [harg]
    exact gamma_five_halves
  rw [hΓ, show (2 : ℝ) / (1 : ℕ) = 2 by norm_num,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq : (3 * Real.sqrt Real.pi / 4) ^ 2 = 9 * Real.pi / 16 := by
    rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hsq]
  field_simp
  ring

lemma blichfeldtBound_cancellation_bound {s : ℕ} (hs : 1 ≤ s) :
    (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
        (blichfeldtBound s) ^ ((s : ℝ) / 2) ≤
      (2 : ℝ) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1) := by
  set q : ℝ := (s : ℝ) / 2 with hq_def
  have h1s : (1 : ℝ) ≤ (s : ℝ) := by
    simpa using Nat.cast_le (α := ℝ).mpr hs
  have hq : 0 < q := by
    simp only [hq_def]
    linarith
  have hsne : (s : ℝ) ≠ 0 := by
    linarith
  have hG : 0 < Real.Gamma (2 + q) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hB : blichfeldtBound s = (2 / Real.pi) * Real.Gamma (2 + q) ^ (1 / q) := by
    unfold blichfeldtBound
    congr 2
    simp only [hq_def]
    field_simp [hq.ne', hsne]
  have hpow : (blichfeldtBound s) ^ q = (2 / Real.pi) ^ q * Real.Gamma (2 + q) := by
    rw [hB, Real.mul_rpow (by positivity) (Real.rpow_nonneg hG.le _)]
    congr 1
    rw [← Real.rpow_mul hG.le]
    have h1q : (1 / q) * q = 1 := by field_simp [hq.ne']
    rw [h1q, Real.rpow_one]
  have h2pi : (2 / Real.pi) ^ q = 2 ^ q / Real.pi ^ q := by
    rw [Real.div_rpow (by norm_num) hpi.le]
  have hGam : Real.Gamma (2 + q) = (q + 1) * Real.Gamma (q + 1) := by
    have h := Real.Gamma_add_one (s := q + 1) (by linarith : q + 1 ≠ 0)
    have harg : q + 1 + 1 = 2 + q := by ring
    rw [harg] at h
    exact h
  rw [hpow, h2pi, hGam]
  have hpiq : 0 < Real.pi ^ q := Real.rpow_pos_of_pos hpi _
  field_simp [hG1.ne', hpiq.ne']
  norm_num

lemma blichfeldt_cancellation_bound {s : ℕ} (hs : 1 ≤ s) :
    (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
        (hermiteConstant s) ^ ((s : ℝ) / 2) ≤
      (2 : ℝ) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1) := by
  have hH : hermiteConstant s ≤ blichfeldtBound s := hermiteConstant_le_blichfeldt hs
  have hH0 : 0 ≤ hermiteConstant s := by
    have := one_le_hermiteConstant hs
    linarith
  have hq : (0 : ℝ) ≤ (s : ℝ) / 2 := by positivity
  have hfac : 0 ≤ Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1) := by
    apply div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
    exact Real.Gamma_nonneg_of_nonneg (by positivity)
  have hpow : (hermiteConstant s) ^ ((s : ℝ) / 2) ≤
      (blichfeldtBound s) ^ ((s : ℝ) / 2) := Real.rpow_le_rpow hH0 hH hq
  calc
    (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
        (hermiteConstant s) ^ ((s : ℝ) / 2)
        ≤ (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
          (blichfeldtBound s) ^ ((s : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow hfac
    _ ≤ _ := blichfeldtBound_cancellation_bound hs

private lemma norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  calc
    ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ = Real.sqrt ((v 0) ^ 2) := by rw [hsq]
    _ = |v 0| := Real.sqrt_sq_eq_abs _

private lemma latticeDet_one (Λ : FullRankLattice 1) : Λ.latticeDet = ‖Λ.basis 0‖ := by
  rw [Λ.latticeDet_eq_abs_det, Matrix.det_fin_one]
  exact (norm_fin_one (Λ.basis 0)).symm

private lemma shortestVecLen_one (Λ : FullRankLattice 1) :
    Λ.shortestVecLen = ‖Λ.basis 0‖ := by
  have hb0carrier : Λ.basis 0 ∈ Λ.carrier :=
    Submodule.subset_span (Set.mem_range_self 0)
  have hb0ne : Λ.basis 0 ≠ 0 := Module.Basis.ne_zero Λ.basis 0
  apply le_antisymm
  · exact Λ.shortestVecLen_le_norm hb0carrier hb0ne
  · refine le_csInf ⟨‖Λ.basis 0‖, Λ.basis 0, hb0carrier, hb0ne, rfl⟩ ?_
    rintro r ⟨v, hv, hne, rfl⟩
    obtain ⟨z, hz⟩ := (Module.Basis.mem_span_iff_repr_mem ℤ Λ.basis v).mp hv 0
    have hvz : v = (z : ℝ) • Λ.basis 0 := by
      have hsum := Module.Basis.sum_repr Λ.basis v
      rw [Fin.sum_univ_one] at hsum
      rw [← hsum, ← hz]
      simp
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hne
      rw [hvz, hz0]
      simp
    have hzabs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    rw [hvz, norm_smul, Real.norm_eq_abs]
    calc
      ‖Λ.basis 0‖ = 1 * ‖Λ.basis 0‖ := (one_mul _).symm
      _ ≤ |(z : ℝ)| * ‖Λ.basis 0‖ :=
        mul_le_mul_of_nonneg_right hzabs (norm_nonneg _)

lemma hermiteConstant_one : hermiteConstant 1 = 1 := by
  apply le_antisymm
  · unfold hermiteConstant
    refine csSup_le ⟨1, ⟨FullRankLattice.standardLattice 1, ?_⟩⟩ ?_
    · rw [FullRankLattice.standardLattice_shortestVecLen 1 le_rfl,
        FullRankLattice.standardLattice_latticeDet 1]
      simp
    · rintro r ⟨Λ, rfl⟩
      rw [shortestVecLen_one, latticeDet_one,
        show (2 : ℝ) / (1 : ℕ) = 2 by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hpos : (0 : ℝ) < ‖Λ.basis 0‖ ^ 2 := by
        have h := Λ.latticeDet_pos
        rw [latticeDet_one] at h
        positivity
      rw [div_self hpos.ne']
  · exact one_le_hermiteConstant (le_refl 1)

private lemma blichfeldtBound_pos (d : ℕ) : 0 < blichfeldtBound d := by
  unfold blichfeldtBound
  have hG : 0 < Real.Gamma (2 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h := Real.rpow_pos_of_pos hG ((2 : ℝ) / d)
  positivity

lemma blichfeldtBound_supermultiplicative {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (blichfeldtBound a) ^ a * (blichfeldtBound b) ^ b ≤
      (blichfeldtBound (a + b)) ^ (a + b) := by
  let L : ℝ := Real.log (2 / Real.pi)
  let f : ℝ → ℝ := fun t => t * L + 2 * Real.log (Real.Gamma (2 + t / 2))
  have hf0 : f 0 = 0 := by simp [f]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) f := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy u v hu hv huv
    have hX : 2 + x / 2 ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi]
      linarith [Set.mem_Ici.mp hx]
    have hY : 2 + y / 2 ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi]
      linarith [Set.mem_Ici.mp hy]
    have hG := Real.convexOn_log_Gamma.2 hX hY hu hv huv
    simp only [Function.comp_apply, smul_eq_mul] at hG
    have hlin : u * (2 + x / 2) + v * (2 + y / 2) = 2 + (u * x + v * y) / 2 := by
      have h1 : u * (2 + x / 2) + v * (2 + y / 2) =
          2 * (u + v) + (u * x + v * y) / 2 := by ring
      rw [h1, huv]
      ring
    have h2 : 2 * Real.log (Real.Gamma (2 + (u * x + v * y) / 2)) ≤
        2 * (u * Real.log (Real.Gamma (2 + x / 2)) +
          v * Real.log (Real.Gamma (2 + y / 2))) := by
      rw [← hlin]
      exact mul_le_mul_of_nonneg_left hG (by norm_num)
    simp only [f, smul_eq_mul]
    nlinarith [h2]
  have hApos : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have hBpos : (0 : ℝ) ≤ (b : ℝ) := by positivity
  have hABpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := by simpa using Nat.cast_le (α := ℝ).mpr ha
    linarith
  have hchord : ∀ t : ℝ, 0 ≤ t → t ≤ (a : ℝ) + (b : ℝ) →
      f t ≤ (t / ((a : ℝ) + (b : ℝ))) * f ((a : ℝ) + (b : ℝ)) := by
    intro t ht0 htab
    have w1 : 0 ≤ 1 - t / ((a : ℝ) + (b : ℝ)) := by
      apply sub_nonneg.mpr
      rw [div_le_one hABpos]
      exact htab
    have w2 : 0 ≤ t / ((a : ℝ) + (b : ℝ)) := div_nonneg ht0 hABpos.le
    have hw : (1 - t / ((a : ℝ) + (b : ℝ))) + t / ((a : ℝ) + (b : ℝ)) = 1 := by ring
    have h := hconv.2 (x := 0) (y := (a : ℝ) + (b : ℝ))
      (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hABpos.le) w1 w2 hw
    have harg : (1 - t / ((a : ℝ) + (b : ℝ))) • (0 : ℝ) +
        (t / ((a : ℝ) + (b : ℝ))) • ((a : ℝ) + (b : ℝ)) = t := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [harg, hf0] at h
    simpa [smul_eq_mul] using h
  have hAa : f (a : ℝ) ≤ ((a : ℝ) / ((a : ℝ) + (b : ℝ))) * f ((a : ℝ) + (b : ℝ)) :=
    hchord (a : ℝ) hApos (by linarith)
  have hBb : f (b : ℝ) ≤ ((b : ℝ) / ((a : ℝ) + (b : ℝ))) * f ((a : ℝ) + (b : ℝ)) :=
    hchord (b : ℝ) hBpos (by linarith)
  have hsum : f (a : ℝ) + f (b : ℝ) ≤ f ((a : ℝ) + (b : ℝ)) := by
    have hcomb : (a : ℝ) / ((a : ℝ) + (b : ℝ)) * f ((a : ℝ) + (b : ℝ)) +
        (b : ℝ) / ((a : ℝ) + (b : ℝ)) * f ((a : ℝ) + (b : ℝ)) =
        f ((a : ℝ) + (b : ℝ)) := by
      rw [← add_mul]
      have h1 : (a : ℝ) / ((a : ℝ) + (b : ℝ)) + (b : ℝ) / ((a : ℝ) + (b : ℝ)) = 1 := by
        field_simp
      rw [h1, one_mul]
    linarith
  have hlog : ∀ n : ℕ, 1 ≤ n → f (n : ℝ) = Real.log ((blichfeldtBound n) ^ n) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by simpa using Nat.cast_le (α := ℝ).mpr hn
      linarith
    have hG : 0 < Real.Gamma (2 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h2pi : (0 : ℝ) < 2 / Real.pi := by positivity
    have hpow : (blichfeldtBound n) ^ n =
        (2 / Real.pi) ^ n * (Real.Gamma (2 + (n : ℝ) / 2)) ^ 2 := by
      unfold blichfeldtBound
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast (Real.Gamma (2 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ))) n,
        ← Real.rpow_mul hG.le]
      have h2n : ((2 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 := by field_simp
      rw [h2n, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    rw [Real.log_mul (ne_of_gt (pow_pos h2pi n)) (ne_of_gt (pow_pos hG 2))]
    rw [Real.log_pow, Real.log_pow]
    simp only [f, L]
    ring
  have hlogA := hlog a ha
  have hlogB := hlog b hb
  have hlogAB := hlog (a + b) (by omega)
  have hcast : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
  have hsum' : Real.log ((blichfeldtBound a) ^ a) + Real.log ((blichfeldtBound b) ^ b) ≤
      Real.log ((blichfeldtBound (a + b)) ^ (a + b)) := by
    calc
      Real.log ((blichfeldtBound a) ^ a) + Real.log ((blichfeldtBound b) ^ b)
          = f (a : ℝ) + f (b : ℝ) := by rw [hlogA, hlogB]
      _ ≤ f ((a : ℝ) + (b : ℝ)) := hsum
      _ = f ((a + b : ℕ) : ℝ) := by rw [hcast]
      _ = Real.log ((blichfeldtBound (a + b)) ^ (a + b)) := hlogAB
  have hX : 0 < (blichfeldtBound a) ^ a := pow_pos (blichfeldtBound_pos a) a
  have hY : 0 < (blichfeldtBound b) ^ b := pow_pos (blichfeldtBound_pos b) b
  have hZ : 0 < (blichfeldtBound (a + b)) ^ (a + b) :=
    pow_pos (blichfeldtBound_pos (a + b)) (a + b)
  have hlogmul : Real.log ((blichfeldtBound a) ^ a * (blichfeldtBound b) ^ b) ≤
      Real.log ((blichfeldtBound (a + b)) ^ (a + b)) := by
    rw [Real.log_mul hX.ne' hY.ne']
    exact hsum'
  have hexp := Real.exp_le_exp.mpr hlogmul
  rwa [Real.exp_log (mul_pos hX hY), Real.exp_log hZ] at hexp

lemma one_le_blichfeldtBound {d : ℕ} (hd : 1 ≤ d) : 1 ≤ blichfeldtBound d := by
  revert hd
  induction d with
  | zero => intro hd; omega
  | succ n ih =>
    intro hd
    rcases Nat.lt_or_ge n 1 with hn | hn
    · have h1 : n + 1 = 1 := by omega
      rw [h1, blichfeldtBound_one]
      norm_num
    · rw [show n + 1 = 1 + n by omega]
      have hsup := blichfeldtBound_supermultiplicative (a := 1) (b := n) le_rfl hn
      have hnle : 1 ≤ blichfeldtBound n := ih hn
      have hpow_ge : (1 : ℝ) ≤ (blichfeldtBound n) ^ n := one_le_pow₀ hnle
      have hB1pos : (0 : ℝ) < (blichfeldtBound 1) ^ 1 := by
        rw [pow_one]
        exact blichfeldtBound_pos 1
      have hge : (9 / 8 : ℝ) ≤ (blichfeldtBound (1 + n)) ^ (1 + n) := by
        calc
          (9 / 8 : ℝ) = (blichfeldtBound 1) ^ 1 * 1 := by
            rw [pow_one, blichfeldtBound_one]
            ring
          _ ≤ (blichfeldtBound 1) ^ 1 * (blichfeldtBound n) ^ n :=
            mul_le_mul_of_nonneg_left hpow_ge hB1pos.le
          _ ≤ (blichfeldtBound (1 + n)) ^ (1 + n) := hsup
      have hdpos : 0 ≤ blichfeldtBound (1 + n) := (blichfeldtBound_pos _).le
      by_contra hlt
      push Not at hlt
      have hle1 : blichfeldtBound (1 + n) ≤ 1 := hlt.le
      have hle : (blichfeldtBound (1 + n)) ^ (1 + n) ≤ 1 := by
        calc
          (blichfeldtBound (1 + n)) ^ (1 + n) ≤ 1 ^ (1 + n) :=
            pow_le_pow_left₀ hdpos hle1 (1 + n)
          _ = 1 := one_pow _
      linarith

/-! ### Supermultiplicativity of the Hermite constant -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev EucX (a b : ℕ) := EuclideanSpace ℝ (Fin a ⊕ Fin b)

private noncomputable def inlL (a b : ℕ) : Euc a →ₗ[ℝ] EucX a b where
  toFun x := WithLp.toLp 2 (fun p : Fin a ⊕ Fin b =>
    Sum.elim (fun i : Fin a => x i) (fun _ : Fin b => (0 : ℝ)) p)
  map_add' x y := by
    apply PiLp.ext
    intro p
    cases p <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro p
    cases p <;> simp

private noncomputable def inrR (a b : ℕ) : Euc b →ₗ[ℝ] EucX a b where
  toFun y := WithLp.toLp 2 (fun p : Fin a ⊕ Fin b =>
    Sum.elim (fun _ : Fin a => (0 : ℝ)) (fun j : Fin b => y j) p)
  map_add' x y := by
    apply PiLp.ext
    intro p
    cases p <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro p
    cases p <;> simp

private noncomputable def sndL (a b : ℕ) : EucX a b →ₗ[ℝ] Euc a where
  toFun v := WithLp.toLp 2 (fun i : Fin a => v.ofLp (Sum.inl i))
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp

private noncomputable def sndR (a b : ℕ) : EucX a b →ₗ[ℝ] Euc b where
  toFun v := WithLp.toLp 2 (fun j : Fin b => v.ofLp (Sum.inr j))
  map_add' x y := by
    apply PiLp.ext
    intro j
    simp
  map_smul' c x := by
    apply PiLp.ext
    intro j
    simp

private lemma sndL_inlL (a b : ℕ) (x : Euc a) : sndL a b (inlL a b x) = x := by
  apply PiLp.ext
  intro i
  simp [sndL, inlL]

private lemma sndL_inrR (a b : ℕ) (y : Euc b) : sndL a b (inrR a b y) = 0 := by
  apply PiLp.ext
  intro i
  simp [sndL, inrR]

private lemma sndR_inlL (a b : ℕ) (x : Euc a) : sndR a b (inlL a b x) = 0 := by
  apply PiLp.ext
  intro j
  simp [sndR, inlL]

private lemma sndR_inrR (a b : ℕ) (y : Euc b) : sndR a b (inrR a b y) = y := by
  apply PiLp.ext
  intro j
  simp [sndR, inrR]

private lemma split_decompX (a b : ℕ) (v : EucX a b) :
    v = inlL a b (sndL a b v) + inrR a b (sndR a b v) := by
  apply PiLp.ext
  intro p
  cases p <;> simp [inlL, inrR, sndL, sndR]

private lemma norm_snd (a b : ℕ) (v : EucX a b) :
    ‖v‖ ^ 2 = ‖sndL a b v‖ ^ 2 + ‖sndR a b v‖ ^ 2 := by
  have h1 : ‖sndL a b v‖ ^ 2 = ∑ i : Fin a, v.ofLp (Sum.inl i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by simp [sndL]
  have h2 : ‖sndR a b v‖ ^ 2 = ∑ j : Fin b, v.ofLp (Sum.inr j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by simp [sndR]
  calc ‖v‖ ^ 2
      = ∑ p : Fin a ⊕ Fin b, v.ofLp p ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ = (∑ i : Fin a, v.ofLp (Sum.inl i) ^ 2) +
          ∑ j : Fin b, v.ofLp (Sum.inr j) ^ 2 :=
          Fintype.sum_sum_type (fun p : Fin a ⊕ Fin b => v.ofLp p ^ 2)
    _ = ‖sndL a b v‖ ^ 2 + ‖sndR a b v‖ ^ 2 := by rw [h1, h2]

private noncomputable abbrev eucSplit (a b : ℕ) : EucX a b ≃ₗᵢ[ℝ] Euc (a + b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := a) (n := b))

private noncomputable def embL (a b : ℕ) : Euc a →ₗ[ℝ] Euc (a + b) :=
  (eucSplit a b).toLinearEquiv.toLinearMap.comp (inlL a b)

private noncomputable def embR (a b : ℕ) : Euc b →ₗ[ℝ] Euc (a + b) :=
  (eucSplit a b).toLinearEquiv.toLinearMap.comp (inrR a b)

private noncomputable def splitL (a b : ℕ) : Euc (a + b) →ₗ[ℝ] Euc a :=
  (sndL a b).comp (eucSplit a b).symm.toLinearMap

private noncomputable def splitR (a b : ℕ) : Euc (a + b) →ₗ[ℝ] Euc b :=
  (sndR a b).comp (eucSplit a b).symm.toLinearMap

private lemma splitL_embL (a b : ℕ) (x : Euc a) : splitL a b (embL a b x) = x := by
  show sndL a b ((eucSplit a b).symm (eucSplit a b (inlL a b x))) = x
  rw [LinearIsometryEquiv.symm_apply_apply, sndL_inlL]

private lemma splitR_embL (a b : ℕ) (x : Euc a) : splitR a b (embL a b x) = 0 := by
  show sndR a b ((eucSplit a b).symm (eucSplit a b (inlL a b x))) = 0
  rw [LinearIsometryEquiv.symm_apply_apply, sndR_inlL]

private lemma splitL_embR (a b : ℕ) (y : Euc b) : splitL a b (embR a b y) = 0 := by
  show sndL a b ((eucSplit a b).symm (eucSplit a b (inrR a b y))) = 0
  rw [LinearIsometryEquiv.symm_apply_apply, sndL_inrR]

private lemma splitR_embR (a b : ℕ) (y : Euc b) : splitR a b (embR a b y) = y := by
  show sndR a b ((eucSplit a b).symm (eucSplit a b (inrR a b y))) = y
  rw [LinearIsometryEquiv.symm_apply_apply, sndR_inrR]

private lemma split_decomp (a b : ℕ) (v : Euc (a + b)) :
    v = embL a b (splitL a b v) + embR a b (splitR a b v) := by
  have h := congrArg (eucSplit a b) (split_decompX a b ((eucSplit a b).symm v))
  rw [(eucSplit a b).apply_symm_apply v, map_add] at h
  exact h

private lemma norm_split (a b : ℕ) (v : Euc (a + b)) :
    ‖v‖ ^ 2 = ‖splitL a b v‖ ^ 2 + ‖splitR a b v‖ ^ 2 := by
  have h := norm_snd a b ((eucSplit a b).symm v)
  -- ‖eucSplit.symm v‖ = ‖v‖
  have hnorm : ‖(eucSplit a b).symm v‖ = ‖v‖ := (eucSplit a b).symm.norm_map v
  rw [hnorm] at h
  exact h

private lemma embL_ofLp_inl (a b : ℕ) (x : Euc a) (r : Fin a) :
    (embL a b x).ofLp (finSumFinEquiv (Sum.inl r)) = x.ofLp r := by
  simp [embL, inlL, eucSplit, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma embL_ofLp_inr (a b : ℕ) (x : Euc a) (r : Fin b) :
    (embL a b x).ofLp (finSumFinEquiv (Sum.inr r)) = 0 := by
  simp [embL, inlL, eucSplit, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma embR_ofLp_inr (a b : ℕ) (y : Euc b) (r : Fin b) :
    (embR a b y).ofLp (finSumFinEquiv (Sum.inr r)) = y.ofLp r := by
  simp [embR, inrR, eucSplit, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma embR_ofLp_inl (a b : ℕ) (y : Euc b) (r : Fin a) :
    (embR a b y).ofLp (finSumFinEquiv (Sum.inl r)) = 0 := by
  simp [embR, inrR, eucSplit, LinearIsometryEquiv.piLpCongrLeft_apply]

private noncomputable def scaledEquiv (a b : ℕ) (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (Euc a × Euc b) ≃ₗ[ℝ] Euc (a + b) :=
  let f : (Euc a × Euc b) →ₗ[ℝ] Euc (a + b) :=
    (c₁ • (embL a b).comp (LinearMap.fst ℝ (Euc a) (Euc b))) +
      (c₂ • (embR a b).comp (LinearMap.snd ℝ (Euc a) (Euc b)))
  let g : Euc (a + b) →ₗ[ℝ] (Euc a × Euc b) :=
    LinearMap.prod (c₁⁻¹ • splitL a b) (c₂⁻¹ • splitR a b)
  LinearEquiv.ofLinearMap f g
    (by
      apply LinearMap.ext
      intro v
      change c₁ • embL a b (c₁⁻¹ • splitL a b v) +
          c₂ • embR a b (c₂⁻¹ • splitR a b v) = v
      rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ hc₁, one_smul,
        smul_smul, mul_inv_cancel₀ hc₂, one_smul]
      exact (split_decomp a b v).symm)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨x₁, x₂⟩ := x
      apply Prod.ext
      · change c₁⁻¹ • splitL a b (c₁ • embL a b x₁ + c₂ • embR a b x₂) = x₁
        rw [map_add, map_smul, map_smul, splitL_embL, splitL_embR, smul_zero, add_zero,
          smul_smul, inv_mul_cancel₀ hc₁, one_smul]
      · change c₂⁻¹ • splitR a b (c₁ • embL a b x₁ + c₂ • embR a b x₂) = x₂
        rw [map_add, map_smul, map_smul, splitR_embL, splitR_embR, smul_zero, zero_add,
          smul_smul, inv_mul_cancel₀ hc₂, one_smul])

private lemma scaledEquiv_apply (a b : ℕ) (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (x : Euc a) (y : Euc b) :
    scaledEquiv a b c₁ c₂ hc₁ hc₂ (x, y) = c₁ • embL a b x + c₂ • embR a b y := rfl

/-- The direct sum of two rescaled lattices, with covolume multiplied, in dimension `a + b`. -/
private lemma exists_sum_lattice {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (Λ₁ : FullRankLattice a) (Λ₂ : FullRankLattice b) :
    ∃ Λ : FullRankLattice (a + b),
      Λ.latticeDet = (Λ₁.latticeDet / (Λ₁.shortestVecLen) ^ a) *
        (Λ₂.latticeDet / (Λ₂.shortestVecLen) ^ b) ∧
      1 ≤ Λ.shortestVecLen := by
  classical
  set l₁ : ℝ := Λ₁.shortestVecLen with hl₁def
  set l₂ : ℝ := Λ₂.shortestVecLen with hl₂def
  have hl₁ : 0 < l₁ := by rw [hl₁def]; exact Λ₁.shortestVecLen_pos ha
  have hl₂ : 0 < l₂ := by rw [hl₂def]; exact Λ₂.shortestVecLen_pos hb
  set D₁ : ℝ := Λ₁.latticeDet with hD₁def
  set D₂ : ℝ := Λ₂.latticeDet with hD₂def
  have hD₁ : 0 < D₁ := by rw [hD₁def]; exact Λ₁.latticeDet_pos
  have hD₂ : 0 < D₂ := by rw [hD₂def]; exact Λ₂.latticeDet_pos
  set c₁ : ℝ := 1 / l₁ with hc₁def
  set c₂ : ℝ := 1 / l₂ with hc₂def
  have hc₁ : 0 < c₁ := by rw [hc₁def]; exact div_pos one_pos hl₁
  have hc₂ : 0 < c₂ := by rw [hc₂def]; exact div_pos one_pos hl₂
  let Ψ : (Euc a × Euc b) ≃ₗ[ℝ] Euc (a + b) := scaledEquiv a b c₁ c₂ hc₁.ne' hc₂.ne'
  let B₀ : Module.Basis (Fin a ⊕ Fin b) ℝ (Euc (a + b)) :=
    (Λ₁.basis.prod Λ₂.basis).map Ψ
  let B : Module.Basis (Fin (a + b)) ℝ (Euc (a + b)) :=
    B₀.reindex (finSumFinEquiv (m := a) (n := b))
  let Λ : FullRankLattice (a + b) := ⟨B⟩
  have hB₀inl : ∀ i : Fin a, B₀ (Sum.inl i) = c₁ • embL a b (Λ₁.basis i) := by
    intro i
    simp [B₀, Ψ, Module.Basis.map_apply, Module.Basis.prod_apply, scaledEquiv_apply]
  have hB₀inr : ∀ j : Fin b, B₀ (Sum.inr j) = c₂ • embR a b (Λ₂.basis j) := by
    intro j
    simp [B₀, Ψ, Module.Basis.map_apply, Module.Basis.prod_apply, scaledEquiv_apply]
  have hB_inl : ∀ i : Fin a, B (finSumFinEquiv (Sum.inl i)) = c₁ • embL a b (Λ₁.basis i) := by
    intro i
    rw [show B (finSumFinEquiv (Sum.inl i)) =
        B₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) from
      Module.Basis.reindex_apply B₀ finSumFinEquiv (finSumFinEquiv (Sum.inl i))]
    rw [Equiv.symm_apply_apply]
    exact hB₀inl i
  have hB_inr : ∀ j : Fin b, B (finSumFinEquiv (Sum.inr j)) = c₂ • embR a b (Λ₂.basis j) := by
    intro j
    rw [show B (finSumFinEquiv (Sum.inr j)) =
        B₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) from
      Module.Basis.reindex_apply B₀ finSumFinEquiv (finSumFinEquiv (Sum.inr j))]
    rw [Equiv.symm_apply_apply]
    exact hB₀inr j
  have hmat : Λ.basisMatrix = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (c₁ • Λ₁.basisMatrix) 0 0 (c₂ • Λ₂.basisMatrix)) := by
    ext i k
    obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective k
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.symm_apply_apply, FullRankLattice.basisMatrix, Matrix.of_apply]
    cases p with
    | inl r =>
      cases q with
      | inl j =>
        rw [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, hB_inl j]
        rw [PiLp.smul_apply, smul_eq_mul, embL_ofLp_inl]
        rfl
      | inr j =>
        rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hB_inr j]
        rw [PiLp.smul_apply, smul_eq_mul, embR_ofLp_inl, mul_zero]
    | inr r =>
      cases q with
      | inl j =>
        rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hB_inl j]
        rw [PiLp.smul_apply, smul_eq_mul, embL_ofLp_inr, mul_zero]
      | inr j =>
        rw [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, hB_inr j]
        rw [PiLp.smul_apply, smul_eq_mul, embR_ofLp_inr]
        rfl
  have hdet : Λ.latticeDet = (D₁ / l₁ ^ a) * (D₂ / l₂ ^ b) := by
    rw [FullRankLattice.latticeDet_eq_abs_det, hmat, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul]
    have hdet₁ : |Λ₁.basisMatrix.det| = D₁ := by
      rw [hD₁def, FullRankLattice.latticeDet_eq_abs_det]
    have hdet₂ : |Λ₂.basisMatrix.det| = D₂ := by
      rw [hD₂def, FullRankLattice.latticeDet_eq_abs_det]
    simp only [Fintype.card_fin, abs_mul]
    rw [hdet₁, hdet₂, abs_of_pos (pow_pos hc₁ a), abs_of_pos (pow_pos hc₂ b),
      hc₁def, hc₂def, div_pow, div_pow]
    simp only [one_pow]
    field_simp [pow_ne_zero a hl₁.ne', pow_ne_zero b hl₂.ne']
  have hcarrier : ∀ v ∈ Λ.carrier, v ≠ 0 → (1 : ℝ) ≤ ‖v‖ := by
    intro v hv hne
    have hvB : v ∈ Submodule.span ℤ (Set.range B) := hv
    have hrange : Set.range B = Set.range B₀ := by
      have hBeq : B = B₀.reindex (finSumFinEquiv (m := a) (n := b)) := rfl
      rw [hBeq, Module.Basis.coe_reindex, Set.range_comp]
      simp
    have hv' : v ∈ Submodule.span ℤ (Set.range B₀) := by rwa [hrange] at hvB
    have hrepr := (Module.Basis.mem_span_iff_repr_mem ℤ B₀ v).mp hv'
    have hsum := B₀.sum_repr v
    rw [Fintype.sum_sum_type] at hsum
    let x₀ : Euc a := ∑ i : Fin a, (B₀.repr v (Sum.inl i)) • Λ₁.basis i
    let y₀ : Euc b := ∑ j : Fin b, (B₀.repr v (Sum.inr j)) • Λ₂.basis j
    have hx₀_mem : x₀ ∈ Λ₁.carrier := by
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨z, hz⟩ := hrepr (Sum.inl i)
      rw [← hz]
      change ((z : ℝ)) • Λ₁.basis i ∈ Submodule.span ℤ (Set.range Λ₁.basis)
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_range_self i))
    have hy₀_mem : y₀ ∈ Λ₂.carrier := by
      refine Submodule.sum_mem _ fun j _ => ?_
      obtain ⟨z, hz⟩ := hrepr (Sum.inr j)
      rw [← hz]
      change ((z : ℝ)) • Λ₂.basis j ∈ Submodule.span ℤ (Set.range Λ₂.basis)
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_range_self j))
    have hsplitL : splitL a b v = c₁ • x₀ := by
      have hcalc : splitL a b
          ((∑ i : Fin a, (B₀.repr v (Sum.inl i)) • B₀ (Sum.inl i)) +
           (∑ j : Fin b, (B₀.repr v (Sum.inr j)) • B₀ (Sum.inr j))) = c₁ • x₀ := by
        rw [map_add]
        simp only [map_sum, map_smul]
        have h1 : ∀ i : Fin a, splitL a b (B₀ (Sum.inl i)) = c₁ • Λ₁.basis i := by
          intro i
          rw [hB₀inl i, map_smul, splitL_embL]
        have h2 : ∀ j : Fin b, splitL a b (B₀ (Sum.inr j)) = 0 := by
          intro j
          rw [hB₀inr j, map_smul, splitL_embR, smul_zero]
        have hs1 : (∑ i : Fin a, (B₀.repr v (Sum.inl i)) • splitL a b (B₀ (Sum.inl i))) =
            ∑ i : Fin a, (B₀.repr v (Sum.inl i)) • (c₁ • Λ₁.basis i) :=
          Finset.sum_congr rfl fun i _ => by rw [h1 i]
        have hs2 : (∑ j : Fin b, (B₀.repr v (Sum.inr j)) • splitL a b (B₀ (Sum.inr j))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [h2 j, smul_zero]
        rw [hs1, hs2, add_zero, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring
      rwa [hsum] at hcalc
    have hsplitR : splitR a b v = c₂ • y₀ := by
      have hcalc : splitR a b
          ((∑ i : Fin a, (B₀.repr v (Sum.inl i)) • B₀ (Sum.inl i)) +
           (∑ j : Fin b, (B₀.repr v (Sum.inr j)) • B₀ (Sum.inr j))) = c₂ • y₀ := by
        rw [map_add]
        simp only [map_sum, map_smul]
        have h1 : ∀ i : Fin a, splitR a b (B₀ (Sum.inl i)) = 0 := by
          intro i
          rw [hB₀inl i, map_smul, splitR_embL, smul_zero]
        have h2 : ∀ j : Fin b, splitR a b (B₀ (Sum.inr j)) = c₂ • Λ₂.basis j := by
          intro j
          rw [hB₀inr j, map_smul, splitR_embR]
        have hs1 : (∑ i : Fin a, (B₀.repr v (Sum.inl i)) • splitR a b (B₀ (Sum.inl i))) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [h1 i, smul_zero]
        have hs2 : (∑ j : Fin b, (B₀.repr v (Sum.inr j)) • splitR a b (B₀ (Sum.inr j))) =
            ∑ j : Fin b, (B₀.repr v (Sum.inr j)) • (c₂ • Λ₂.basis j) :=
          Finset.sum_congr rfl fun j _ => by rw [h2 j]
        rw [hs1, hs2, zero_add, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring
      rwa [hsum] at hcalc
    have hnotboth : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨hx0, hy0⟩ := h
      apply hne
      rw [split_decomp a b v, hsplitL, hsplitR, hx0, hy0]
      simp
    have hsq : (1 : ℝ) ≤ ‖v‖ ^ 2 := by
      rw [norm_split a b v]
      rcases hnotboth with hx | hy
      · have hxnorm : l₁ ≤ ‖x₀‖ := by
          rw [hl₁def]
          exact Λ₁.shortestVecLen_le_norm hx₀_mem hx
        have h1 : (1 : ℝ) ≤ ‖splitL a b v‖ := by
          rw [hsplitL, norm_smul, Real.norm_eq_abs, abs_of_pos hc₁]
          calc
            (1 : ℝ) = c₁ * l₁ := by rw [hc₁def]; field_simp
            _ ≤ c₁ * ‖x₀‖ := mul_le_mul_of_nonneg_left hxnorm hc₁.le
        have h2 : (1 : ℝ) ≤ ‖splitL a b v‖ ^ 2 := by
          have := pow_le_pow_left₀ zero_le_one h1 2
          simpa using this
        nlinarith [sq_nonneg ‖splitR a b v‖]
      · have hynorm : l₂ ≤ ‖y₀‖ := by
          rw [hl₂def]
          exact Λ₂.shortestVecLen_le_norm hy₀_mem hy
        have h1 : (1 : ℝ) ≤ ‖splitR a b v‖ := by
          rw [hsplitR, norm_smul, Real.norm_eq_abs, abs_of_pos hc₂]
          calc
            (1 : ℝ) = c₂ * l₂ := by rw [hc₂def]; field_simp
            _ ≤ c₂ * ‖y₀‖ := mul_le_mul_of_nonneg_left hynorm hc₂.le
        have h2 : (1 : ℝ) ≤ ‖splitR a b v‖ ^ 2 := by
          have := pow_le_pow_left₀ zero_le_one h1 2
          simpa using this
        nlinarith [sq_nonneg ‖splitL a b v‖]
    have hnsq' : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by simpa using hsq
    exact le_of_sq_le_sq hnsq' (norm_nonneg v)
  refine ⟨Λ, hdet, ?_⟩
  refine le_csInf ?_ ?_
  · obtain ⟨v, hv, hne, -⟩ := Λ.exists_shortestVec (by omega : 1 ≤ a + b)
    exact ⟨‖v‖, v, hv, hne, rfl⟩
  · rintro r ⟨v, hv, hne, rfl⟩
    exact hcarrier v hv hne

private lemma ratio_pow_eq {l D : ℝ} {n : ℕ} (hD : 0 < D) (hn : 1 ≤ n) :
    ((l ^ 2 / D ^ ((2 : ℝ) / n)) ^ n) = l ^ (2 * n) / D ^ 2 := by
  have hDpow : (D ^ ((2 : ℝ) / n)) ^ n = D ^ 2 := by
    rw [← Real.rpow_natCast (D ^ ((2 : ℝ) / n)) n, ← Real.rpow_mul hD.le]
    have hnne : (n : ℝ) ≠ 0 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by simpa using Nat.cast_le (α := ℝ).mpr hn
      linarith
    rw [show ((2 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 by field_simp]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [div_pow, hDpow, pow_mul]

private lemma one_div_rpow_pow_eq {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n) :
    (1 / D ^ ((2 : ℝ) / n)) ^ ((n : ℕ) : ℝ) = 1 / D ^ 2 := by
  rw [Real.rpow_natCast, div_pow, one_pow]
  congr 1
  rw [← Real.rpow_natCast (D ^ ((2 : ℝ) / n)) n, ← Real.rpow_mul hD.le]
  have hnne : (n : ℝ) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by simpa using Nat.cast_le (α := ℝ).mpr hn
    linarith
  rw [show ((2 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 by field_simp]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma ratio_identity {l₁ D₁ l₂ D₂ : ℝ} {a b : ℕ}
    (hl₁ : 0 < l₁) (hD₁ : 0 < D₁) (hl₂ : 0 < l₂) (hD₂ : 0 < D₂)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / ((D₁ / l₁ ^ a) * (D₂ / l₂ ^ b)) ^ 2 =
      (l₁ ^ 2 / D₁ ^ ((2 : ℝ) / a)) ^ a * (l₂ ^ 2 / D₂ ^ ((2 : ℝ) / b)) ^ b := by
  rw [ratio_pow_eq hD₁ ha, ratio_pow_eq hD₂ hb]
  have hl₁ne : l₁ ^ a ≠ 0 := pow_ne_zero a hl₁.ne'
  have hl₂ne : l₂ ^ b ≠ 0 := pow_ne_zero b hl₂.ne'
  have hD₁ne : D₁ ≠ 0 := hD₁.ne'
  have hD₂ne : D₂ ≠ 0 := hD₂.ne'
  field_simp
  ring

private lemma ratio_le_hermiteConstant {d : ℕ} (hd : 1 ≤ d) (Λ : FullRankLattice d) :
    (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / d) ≤ hermiteConstant d := by
  unfold hermiteConstant
  refine le_csSup (hermiteConstant_bddAbove hd) ?_
  exact ⟨Λ, rfl⟩

private lemma one_div_det_rpow_le_hermiteConstant {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (Λ : FullRankLattice (a + b)) (hshort : 1 ≤ Λ.shortestVecLen) :
    1 / (Λ.latticeDet) ^ ((2 : ℝ) / ((a + b : ℕ) : ℝ)) ≤ hermiteConstant (a + b) := by
  have hDpos : 0 < Λ.latticeDet := Λ.latticeDet_pos
  have hN : 1 ≤ a + b := by omega
  have hγ : (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / ((a + b : ℕ) : ℝ)) ≤
      hermiteConstant (a + b) := ratio_le_hermiteConstant (d := a + b) hN Λ
  refine le_trans ?_ hγ
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hDpos.le _)
  have hsq1 : (1 : ℝ) ≤ (Λ.shortestVecLen) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Λ.shortestVecLen := hshort
    nlinarith
  exact hsq1

private lemma one_div_det_rpow_pow_eq_ratio {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (Λ₁ : FullRankLattice a) (Λ₂ : FullRankLattice b) (D : ℝ)
    (hD : D = (Λ₁.latticeDet / (Λ₁.shortestVecLen) ^ a) *
      (Λ₂.latticeDet / (Λ₂.shortestVecLen) ^ b)) :
    (1 / D ^ ((2 : ℝ) / ((a + b : ℕ) : ℝ))) ^ ((a + b : ℕ) : ℝ) =
      ((Λ₁.shortestVecLen) ^ 2 / (Λ₁.latticeDet) ^ ((2 : ℝ) / a)) ^ a *
        ((Λ₂.shortestVecLen) ^ 2 / (Λ₂.latticeDet) ^ ((2 : ℝ) / b)) ^ b := by
  have hN : 1 ≤ a + b := by omega
  have hl₁ : 0 < Λ₁.shortestVecLen := Λ₁.shortestVecLen_pos ha
  have hl₂ : 0 < Λ₂.shortestVecLen := Λ₂.shortestVecLen_pos hb
  have hD₁ : 0 < Λ₁.latticeDet := Λ₁.latticeDet_pos
  have hD₂ : 0 < Λ₂.latticeDet := Λ₂.latticeDet_pos
  rw [hD]
  have hD'pos : 0 < (Λ₁.latticeDet / (Λ₁.shortestVecLen) ^ a) *
      (Λ₂.latticeDet / (Λ₂.shortestVecLen) ^ b) := by positivity
  rw [one_div_rpow_pow_eq hD'pos hN]
  exact ratio_identity (Λ₁.shortestVecLen_pos ha) (Λ₁.latticeDet_pos)
    (Λ₂.shortestVecLen_pos hb) (Λ₂.latticeDet_pos) ha hb

private lemma hermiteConstant_ratio_bound {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (Λ₁ : FullRankLattice a) (Λ₂ : FullRankLattice b) :
    ((Λ₁.shortestVecLen) ^ 2 / (Λ₁.latticeDet) ^ ((2 : ℝ) / a)) ^ a *
      ((Λ₂.shortestVecLen) ^ 2 / (Λ₂.latticeDet) ^ ((2 : ℝ) / b)) ^ b ≤
      (hermiteConstant (a + b)) ^ (a + b) := by
  obtain ⟨Λ, hdet, hshort⟩ := exists_sum_lattice ha hb Λ₁ Λ₂
  have h1 := one_div_det_rpow_le_hermiteConstant ha hb Λ hshort
  have hEq := one_div_det_rpow_pow_eq_ratio ha hb Λ₁ Λ₂ Λ.latticeDet hdet
  have hDpos : 0 < Λ.latticeDet := Λ.latticeDet_pos
  have hpow := Real.rpow_le_rpow (by positivity :
      (0 : ℝ) ≤ 1 / (Λ.latticeDet) ^ ((2 : ℝ) / ((a + b : ℕ) : ℝ))) h1
    (Nat.cast_nonneg (a + b))
  rw [← hEq]
  rw [← Real.rpow_natCast (hermiteConstant (a + b)) (a + b)]
  exact hpow

private lemma mul_csSup_le {A : Set ℝ} {C y : ℝ}
    (hne : A.Nonempty) (hbdd : BddAbove A) (_hnn : ∀ x ∈ A, 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ x ∈ A, x * y ≤ C) : sSup A * y ≤ C := by
  have hmono : MonotoneOn (fun z : ℝ => z * y) A := by
    intro x _ z _ hxz
    exact mul_le_mul_of_nonneg_right hxz hy
  have hcont : ContinuousWithinAt (fun z : ℝ => z * y) A (sSup A) :=
    (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
  have hmap := MonotoneOn.map_csSup_of_continuousWithinAt hcont hmono hne hbdd
  rw [hmap]
  refine csSup_le (hne.image _) ?_
  rintro w ⟨x, hx, rfl⟩
  exact h x hx

private lemma hermiteConstant_pow_eq_sSup {n : ℕ} (hn : 1 ≤ n) :
    (hermiteConstant n) ^ n =
      sSup ((fun r : ℝ => r ^ n) '' { r : ℝ | ∃ Λ : FullRankLattice n,
        r = (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / n) }) := by
  let A : Set ℝ := { r : ℝ | ∃ Λ : FullRankLattice n,
    r = (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / n) }
  have hAne : A.Nonempty := ⟨_, ⟨FullRankLattice.standardLattice n, rfl⟩⟩
  have hAbdd : BddAbove A := hermiteConstant_bddAbove hn
  have hmono : MonotoneOn (fun r : ℝ => r ^ n) A := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := by
      obtain ⟨Λ, rfl⟩ := hx
      exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg Λ.latticeDet_pos.le _)
    exact pow_le_pow_left₀ hx0 hxy n
  have hcont : ContinuousWithinAt (fun r : ℝ => r ^ n) A (sSup A) :=
    (continuous_id.pow n).continuousAt.continuousWithinAt
  exact MonotoneOn.map_csSup_of_continuousWithinAt hcont hmono hAne hAbdd

lemma hermiteConstant_supermultiplicative {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (hermiteConstant a) ^ a * (hermiteConstant b) ^ b ≤
      (hermiteConstant (a + b)) ^ (a + b) := by
  classical
  let A : Set ℝ := { r : ℝ | ∃ Λ : FullRankLattice a,
    r = (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / a) }
  let Bset : Set ℝ := { r : ℝ | ∃ Λ : FullRankLattice b,
    r = (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / b) }
  let A' : Set ℝ := (fun r : ℝ => r ^ a) '' A
  let B' : Set ℝ := (fun r : ℝ => r ^ b) '' Bset
  let C : ℝ := (hermiteConstant (a + b)) ^ (a + b)
  have hA'ne : A'.Nonempty := ⟨_, ⟨_, ⟨FullRankLattice.standardLattice a, rfl⟩, rfl⟩⟩
  have hB'ne : B'.Nonempty := ⟨_, ⟨_, ⟨FullRankLattice.standardLattice b, rfl⟩, rfl⟩⟩
  have hA'nn : ∀ x ∈ A', 0 ≤ x := by
    rintro x ⟨r, ⟨Λ, rfl⟩, rfl⟩
    exact pow_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg Λ.latticeDet_pos.le _)) a
  have hB'nn : ∀ x ∈ B', 0 ≤ x := by
    rintro x ⟨r, ⟨Λ, rfl⟩, rfl⟩
    exact pow_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg Λ.latticeDet_pos.le _)) b
  have hA'bdd : BddAbove A' := by
    obtain ⟨M, hM⟩ := hermiteConstant_bddAbove ha
    refine ⟨(max M 0) ^ a, ?_⟩
    rintro x ⟨r, ⟨Λ, rfl⟩, rfl⟩
    have hr0 : 0 ≤ (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / a) :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg Λ.latticeDet_pos.le _)
    have hrM : (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / a) ≤ M := hM ⟨Λ, rfl⟩
    exact pow_le_pow_left₀ hr0 (le_trans hrM (le_max_left M 0)) a
  have hB'bdd : BddAbove B' := by
    obtain ⟨M, hM⟩ := hermiteConstant_bddAbove hb
    refine ⟨(max M 0) ^ b, ?_⟩
    rintro x ⟨r, ⟨Λ, rfl⟩, rfl⟩
    have hr0 : 0 ≤ (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / b) :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg Λ.latticeDet_pos.le _)
    have hrM : (Λ.shortestVecLen) ^ 2 / (Λ.latticeDet) ^ ((2 : ℝ) / b) ≤ M := hM ⟨Λ, rfl⟩
    exact pow_le_pow_left₀ hr0 (le_trans hrM (le_max_left M 0)) b
  have hxy : ∀ x ∈ A', ∀ y ∈ B', x * y ≤ C := by
    rintro x ⟨r₁, ⟨Λ₁, rfl⟩, rfl⟩ y ⟨r₂, ⟨Λ₂, rfl⟩, rfl⟩
    exact hermiteConstant_ratio_bound ha hb Λ₁ Λ₂
  have hsupA_nn : 0 ≤ sSup A' := by
    obtain ⟨x0, hx0⟩ := hA'ne
    exact le_trans (hA'nn x0 hx0) (le_csSup hA'bdd hx0)
  have hstep : ∀ y ∈ B', sSup A' * y ≤ C := by
    intro y hy
    exact mul_csSup_le hA'ne hA'bdd hA'nn (hB'nn y hy) (fun x hx => hxy x hx y hy)
  have hmul : sSup B' * sSup A' ≤ C :=
    mul_csSup_le hB'ne hB'bdd hB'nn hsupA_nn (fun y hy => by
      rw [mul_comm]
      exact hstep y hy)
  have h1 : sSup A' = (hermiteConstant a) ^ a := (hermiteConstant_pow_eq_sSup ha).symm
  have h2 : sSup B' = (hermiteConstant b) ^ b := (hermiteConstant_pow_eq_sSup hb).symm
  rw [← h1, ← h2]
  calc sSup A' * sSup B' = sSup B' * sSup A' := mul_comm _ _
    _ ≤ C := hmul

end

end SiegelGeomP1
