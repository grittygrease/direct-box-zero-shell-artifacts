import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Matrix.Basic
import HKZSp2s.SubThresholdDet

/-!
# Rescaled Orthogonal Brick Packing Bound (`U_pack`) with Arbitrary Real Shifts

Pure-mathematics formalization of Theorem 2.1:
1. Unit half-open hypercubes centered at `w_i(m) = m_i + ∑_{j > i} L_{ij} m_j + c_i`
   are pairwise disjoint for ANY real shift `c : Fin s → ℝ` and ANY matrix `L`.
2. Rescaling by `√(z_i)` (`0 < z_i ≤ y_i`) maps each hypercube to an orthogonal brick
   of volume `∏ i, √(z_i)` and circumradius `(1/2) √(∑ i, z_i)`.
3. Packing inside `Metric.closedBall 0 (R + (1/2) √(∑ i, z_i))` in `EuclideanSpace ℝ (Fin s)`
   yields `|E| ≤ U_pack(R, z)` via `MeasureTheory.volume` and `EuclideanSpace.volume_closedBall`.
4. Composing with Theorem 1.3 (`SubThresholdDet`) gives the unconditional HKZ-block and
   multi-block class bounds.
-/

namespace HKZSp2s

open scoped BigOperators
open MeasureTheory ENNReal

/-- Unit upper-triangular shear map with arbitrary real shift `c : Fin s → ℝ`:
`w_i(m) = m_i + ∑_{j > i} L_{ij} m_j + c_i`. -/
def upperTriShear {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (m : Fin s → ℤ) : Fin s → ℝ :=
  fun i => (m i : ℝ) + (∑ j ∈ Finset.univ.filter (i < ·), L i j * (m j : ℝ)) + c i

/-- When `L` is unit upper-triangular (`L i i = 1` and `L i j = 0` for `j < i`),
`upperTriShear L c m = L.mulVec (fun j => (m j : ℝ)) + c`. -/
theorem upperTriShear_eq_mulVec {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L i i = 1) (hzero : ∀ i j, j < i → L i j = 0)
    (c : Fin s → ℝ) (m : Fin s → ℤ) :
    upperTriShear L c m = fun i => L.mulVec (fun j => (m j : ℝ)) i + c i := by
  ext i
  simp only [upperTriShear, Matrix.mulVec, dotProduct]
  have hsplit :
      ∑ j : Fin s, L i j * (m j : ℝ) =
        L i i * (m i : ℝ) + ∑ j ∈ Finset.univ.filter (i < ·), L i j * (m j : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (i < ·))
      (s₂ := Finset.univ.erase i)]
    · intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne', Finset.mem_univ j⟩
    · intro j hj hnot
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hnotlt : ¬(i < j) := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hlt : j < i := lt_of_le_of_ne (not_lt.mp hnotlt) hne
      simp [hzero i j hlt]
  rw [hsplit, hdiag i, one_mul]

/-- The unit half-open hypercube centered at `w : Fin s → ℝ`. -/
def unitCube {s : ℕ} (w : Fin s → ℝ) : Set (Fin s → ℝ) :=
  { x | ∀ i, w i - (1 : ℝ) / 2 ≤ x i ∧ x i < w i + (1 : ℝ) / 2 }

/-- Disjointness of unit half-open hypercubes under unit upper-triangular shear
for ANY real shift `c : Fin s → ℝ`. -/
theorem unitCube_pairwise_disjoint_real_shift {s : ℕ}
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ) :
    Pairwise (fun m₁ m₂ : Fin s → ℤ =>
      Disjoint (unitCube (upperTriShear L c m₁)) (unitCube (upperTriShear L c m₂))) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hdiff_ne : (Finset.univ.filter (fun i : Fin s => m₁ i ≠ m₂ i)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i : Fin s => m₁ i ≠ m₂ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at this
    simp at this
  let k : Fin s := (Finset.univ.filter (fun i : Fin s => m₁ i ≠ m₂ i)).max' hdiff_ne
  have hk_ne : m₁ k ≠ m₂ k := (Finset.mem_filter.mp (Finset.max'_mem _ hdiff_ne)).2
  have htail_eq : ∀ j : Fin s, k < j → m₁ j = m₂ j := by
    intro j hkj
    by_contra hj
    have hmem : j ∈ Finset.univ.filter (fun i : Fin s => m₁ i ≠ m₂ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact not_lt_of_ge (Finset.le_max' _ _ hmem) hkj
  have hsum_eq :
      ∑ j ∈ Finset.univ.filter (k < ·), L k j * (m₁ j : ℝ) =
      ∑ j ∈ Finset.univ.filter (k < ·), L k j * (m₂ j : ℝ) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [htail_eq j (Finset.mem_filter.mp hj).2]
  have hw_diff : upperTriShear L c m₁ k - upperTriShear L c m₂ k = ((m₁ k - m₂ k : ℤ) : ℝ) := by
    simp only [upperTriShear, hsum_eq, Int.cast_sub]
    ring
  have habs_lt : |upperTriShear L c m₁ k - upperTriShear L c m₂ k| < 1 := by
    have h1 := hx₁ k
    have h2 := hx₂ k
    rw [abs_lt]
    constructor <;> linarith
  have habs_ge : (1 : ℝ) ≤ |((m₁ k - m₂ k : ℤ) : ℝ)| := by
    have hsub_ne : m₁ k - m₂ k ≠ 0 := sub_ne_zero.mpr hk_ne
    have h1 : (1 : ℤ) ≤ |m₁ k - m₂ k| := Int.one_le_abs hsub_ne
    exact_mod_cast h1
  rw [hw_diff] at habs_lt
  linarith

/-- Rescaled orthogonal brick in `EuclideanSpace ℝ (Fin s)`. -/
noncomputable def scaledBrick {s : ℕ} (z w : Fin s → ℝ) : Set (EuclideanSpace ℝ (Fin s)) :=
  (WithLp.equiv 2 (Fin s → ℝ)) ⁻¹'
    Set.univ.pi (fun i => Set.Ico (Real.sqrt (z i) * (w i - 1 / 2))
                                  (Real.sqrt (z i) * (w i + 1 / 2)))

theorem scaledBrick_measurableSet {s : ℕ} (z w : Fin s → ℝ) :
    MeasurableSet (scaledBrick z w) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin s => ℝ)).measurable

theorem scaledBrick_pairwise_disjoint_real_shift {s : ℕ}
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    {z : Fin s → ℝ} (hz : ∀ i, 0 < z i) :
    Pairwise (fun m₁ m₂ : Fin s → ℤ =>
      Disjoint (scaledBrick z (upperTriShear L c m₁))
               (scaledBrick z (upperTriShear L c m₂))) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  let x : Fin s → ℝ := fun i => u i / Real.sqrt (z i)
  have hsqrt_pos : ∀ i, 0 < Real.sqrt (z i) := fun i => Real.sqrt_pos.mpr (hz i)
  have hx₁ : x ∈ unitCube (upperTriShear L c m₁) := by
    intro i
    have hi : Real.sqrt (z i) * (upperTriShear L c m₁ i - 1 / 2) ≤ u i ∧
        u i < Real.sqrt (z i) * (upperTriShear L c m₁ i + 1 / 2) := hu₁ i (Set.mem_univ i)
    have hs := hsqrt_pos i
    change Real.sqrt (z i) * _ ≤ u i ∧ u i < Real.sqrt (z i) * _ at hi
    constructor
    · rw [le_div_iff₀ hs]; linarith
    · rw [div_lt_iff₀ hs]; linarith
  have hx₂ : x ∈ unitCube (upperTriShear L c m₂) := by
    intro i
    have hi : Real.sqrt (z i) * (upperTriShear L c m₂ i - 1 / 2) ≤ u i ∧
        u i < Real.sqrt (z i) * (upperTriShear L c m₂ i + 1 / 2) := hu₂ i (Set.mem_univ i)
    have hs := hsqrt_pos i
    change Real.sqrt (z i) * _ ≤ u i ∧ u i < Real.sqrt (z i) * _ at hi
    constructor
    · rw [le_div_iff₀ hs]; linarith
    · rw [div_lt_iff₀ hs]; linarith
  exact Set.disjoint_left.mp (unitCube_pairwise_disjoint_real_shift L c hne) hx₁ hx₂

theorem volume_scaledBrick {s : ℕ} {z : Fin s → ℝ} (hz : ∀ i, 0 < z i) (w : Fin s → ℝ) :
    volume (scaledBrick z w) = ENNReal.ofReal (∏ i : Fin s, Real.sqrt (z i)) := by
  have hmeas_pi : MeasurableSet (Set.univ.pi (fun i : Fin s =>
      Set.Ico (Real.sqrt (z i) * (w i - 1 / 2)) (Real.sqrt (z i) * (w i + 1 / 2)))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol_eq : volume (scaledBrick z w) =
      volume (Set.univ.pi (fun i : Fin s =>
        Set.Ico (Real.sqrt (z i) * (w i - 1 / 2)) (Real.sqrt (z i) * (w i + 1 / 2)))) := by
    have hpre :
        volume (WithLp.toLp 2 ⁻¹' scaledBrick z w) = volume (scaledBrick z w) :=
      (PiLp.volume_preserving_toLp (Fin s)).measure_preimage
        (scaledBrick_measurableSet z w).nullMeasurableSet
    have hset : WithLp.toLp 2 ⁻¹' scaledBrick z w =
        Set.univ.pi (fun i : Fin s =>
          Set.Ico (Real.sqrt (z i) * (w i - 1 / 2)) (Real.sqrt (z i) * (w i + 1 / 2))) := rfl
    rw [← hpre, hset]
  rw [hvol_eq, MeasureTheory.volume_pi_pi]
  have hlen : ∀ i : Fin s,
      volume (Set.Ico (Real.sqrt (z i) * (w i - 1 / 2)) (Real.sqrt (z i) * (w i + 1 / 2))) =
      ENNReal.ofReal (Real.sqrt (z i)) := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hlen]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.sqrt_nonneg (z i))]

theorem scaledBrick_subset_closedBall {s : ℕ} {z w : Fin s → ℝ} {R : ℝ}
    (hz : ∀ i, 0 < z i) (hR : 0 ≤ R) (hball : ∑ i : Fin s, z i * (w i) ^ 2 ≤ R ^ 2) :
    scaledBrick z w ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  let v : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (fun i => Real.sqrt (z i) * w i)
  have hnorm_v : ‖v‖ ≤ R := by
    have hsq : ‖v‖ ^ 2 = ∑ i : Fin s, z i * (w i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Real.norm_eq_abs, sq_abs]
      change (Real.sqrt (z i) * w i) ^ 2 = z i * (w i) ^ 2
      rw [mul_pow, Real.sq_sqrt (hz i).le]
    nlinarith [norm_nonneg v]
  have hnorm_sub : ‖u - v‖ ≤ (1 / 2) * Real.sqrt (∑ i : Fin s, z i) := by
    have hsum_nn : 0 ≤ ∑ i : Fin s, z i := Finset.sum_nonneg (fun i _ => (hz i).le)
    have hsq : ‖u - v‖ ^ 2 ≤ ((1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hsum_nn]
      have hterm : ∀ i : Fin s, ‖(u - v) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * z i := by
        intro i
        have hi : Real.sqrt (z i) * (w i - 1 / 2) ≤ u i ∧
            u i < Real.sqrt (z i) * (w i + 1 / 2) := hu i (Set.mem_univ i)
        have habs : |u i - Real.sqrt (z i) * w i| ≤ (1 / 2) * Real.sqrt (z i) := by
          rw [abs_le]
          constructor <;> linarith
        simp only [Real.norm_eq_abs, PiLp.sub_apply]
        have hvi : v.ofLp i = Real.sqrt (z i) * w i := rfl
        rw [sq_abs, hvi]
        have hsqi : (u i - Real.sqrt (z i) * w i) ^ 2 ≤ ((1 / 2) * Real.sqrt (z i)) ^ 2 := by
          nlinarith [abs_nonneg (u i - Real.sqrt (z i) * w i), sq_abs (u i - Real.sqrt (z i) * w i)]
        calc
          (u i - Real.sqrt (z i) * w i) ^ 2 ≤ ((1 / 2) * Real.sqrt (z i)) ^ 2 := hsqi
          _ = (1 / 2 : ℝ) ^ 2 * z i := by rw [mul_pow, Real.sq_sqrt (hz i).le]
      calc
        ∑ i : Fin s, ‖(u - v) i‖ ^ 2
            ≤ ∑ i : Fin s, (1 / 2 : ℝ) ^ 2 * z i := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (1 / 2 : ℝ) ^ 2 * ∑ i : Fin s, z i := (Finset.mul_sum _ _ _).symm
    have hrhs_nn : 0 ≤ (1 / 2) * Real.sqrt (∑ i : Fin s, z i) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (u - v)]
  calc
    ‖u‖ = ‖v + (u - v)‖ := by abel_nf
    _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le v (u - v)
    _ ≤ R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i) := add_le_add hnorm_v hnorm_sub

/-- Volume-packing inequality in `EuclideanSpace ℝ (Fin s)` using `MeasureTheory.volume`
and `EuclideanSpace.volume_closedBall`. Holds for ANY real shift `c : Fin s → ℝ`. -/
theorem u_pack_volume_ineq {s : ℕ} [NeZero s]
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y z : Fin s → ℝ) (hz : ∀ i, 0 < z i) (hzy : ∀ i, z i ≤ y i)
    {R : ℝ} (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) * ∏ i : Fin s, Real.sqrt (z i) ≤
      (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s *
        (Real.sqrt Real.pi ^ s / Real.Gamma ((s : ℝ) / 2 + 1)) := by
  let R' := R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)
  have hR' : 0 ≤ R' := add_nonneg hR (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hsub :
      (⋃ m ∈ E, scaledBrick z (upperTriShear L c m)) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) R' := by
    intro u hu
    obtain ⟨m, hm, hum⟩ := Set.mem_iUnion₂.mp hu
    have hzm : ∑ i : Fin s, z i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2 := by
      calc
        ∑ i : Fin s, z i * (upperTriShear L c m i) ^ 2
            ≤ ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hzy i) (sq_nonneg _))
        _ ≤ R ^ 2 := hE m hm
    exact scaledBrick_subset_closedBall hz hR hzm hum
  have hdisj : Set.PairwiseDisjoint (E : Set (Fin s → ℤ))
      (fun m => scaledBrick z (upperTriShear L c m)) :=
    fun _ _ _ _ hne => scaledBrick_pairwise_disjoint_real_shift L c hz hne
  have hvol_le :
      ∑ m ∈ E, volume (scaledBrick z (upperTriShear L c m)) ≤
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) R') := by
    rw [← measure_biUnion_finset hdisj (fun m _ => scaledBrick_measurableSet z _)]
    exact measure_mono hsub
  simp_rw [volume_scaledBrick hz] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul,
    EuclideanSpace.volume_closedBall (Fin s) 0 R', Fintype.card_fin] at hvol_le
  have hprod_nn : 0 ≤ ∏ i : Fin s, Real.sqrt (z i) :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hgamma_pos : 0 < Real.Gamma ((s : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hball_const_nn : 0 ≤ Real.sqrt Real.pi ^ s / Real.Gamma ((s : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hgamma_pos.le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_pow hR',
    ← ENNReal.ofReal_mul (pow_nonneg hR' _)] at hvol_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hR' _) hball_const_nn)).mp hvol_le

/-- Closed-form brick-packing upper bound `U_pack(s, R, z)`. -/
noncomputable def uPack (s : ℕ) (R : ℝ) (z : Fin s → ℝ) : ℝ :=
  (Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s) /
    (Real.Gamma ((s : ℝ) / 2 + 1) * ∏ i : Fin s, Real.sqrt (z i))

/-- Theorem 2.1 (`u_pack_real_shift`): for any `s ≥ 1`, any `L`, any real shift
`c : Fin s → ℝ`, any positive lower bounds `0 < z i ≤ y i`, and any finite set `E`
inside the ellipsoid `∑ i, y i * w_i(m)^2 ≤ R^2`, `|E| ≤ U_pack(s, R, z)`. -/
theorem u_pack_real_shift {s : ℕ} [NeZero s]
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y z : Fin s → ℝ) (hz : ∀ i, 0 < z i) (hzy : ∀ i, z i ≤ y i)
    {R : ℝ} (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤ uPack s R z := by
  have hvol := u_pack_volume_ineq L c y z hz hzy hR E hE
  have hprod_pos : 0 < ∏ i : Fin s, Real.sqrt (z i) :=
    Finset.prod_pos (fun i _ => Real.sqrt_pos.mpr (hz i))
  have hpi_eq : Real.sqrt Real.pi ^ s = Real.pi ^ ((s : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) s,
      ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [uPack, le_div_iff₀ (mul_pos (Real.Gamma_pos_of_pos (by positivity)) hprod_pos)]
  rw [hpi_eq] at hvol
  have hgamma_pos : 0 < Real.Gamma ((s : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hscaled := mul_le_mul_of_nonneg_right hvol hgamma_pos.le
  calc
    (E.card : ℝ) * (Real.Gamma ((s : ℝ) / 2 + 1) * ∏ i : Fin s, Real.sqrt (z i))
        = (E.card : ℝ) * (∏ i : Fin s, Real.sqrt (z i)) * Real.Gamma ((s : ℝ) / 2 + 1) := by ring
    _ ≤ (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s *
        (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
        Real.Gamma ((s : ℝ) / 2 + 1) := hscaled
    _ = Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s := by
        field_simp [hgamma_pos.ne']

/-- Theorem 2.1 HKZ-block corollary composing `u_pack_real_shift` with Theorem 1.3
(`sub_threshold_det_ineq`), removing any dependence on individual `y i`. -/
theorem u_pack_hkz_block {s : ℕ} [NeZero s] {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, NeZero.pos s⟩)
    (hH : IsPrefixDomHermite γ 1 y)
    {R : ℝ} (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      (Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s /
        Real.Gamma ((s : ℝ) / 2 + 1)) * (γ s / Y_under) ^ ((s : ℝ) / 2) := by
  let z : Fin s → ℝ := fun i => min (y i) Y_under
  have hz : ∀ i, 0 < z i := fun i => lt_min (hy i) hY
  have hzy : ∀ i, z i ≤ y i := fun i => min_le_left _ _
  have hpack := u_pack_real_shift L c y z hz hzy hR E hE
  have hsum_le : ∑ i : Fin s, z i ≤ (s : ℝ) * Y_under := by
    calc
      ∑ i : Fin s, z i ≤ ∑ _i : Fin s, Y_under :=
        Finset.sum_le_sum (fun i _ => min_le_right _ _)
      _ = (s : ℝ) * Y_under := by simp
  have hrad_le : R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i) ≤
      R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under) := by
    gcongr
  have hpow_le : (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s ≤
      (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s :=
    pow_le_pow_left₀ (add_nonneg hR (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hrad_le s
  have hinv_le := inv_prod_sqrt_min_le_hkz hγ (NeZero.pos s) y hy Y_under hY hY0 hH
  have hpref_nn : 0 ≤ Real.pi ^ ((s : ℝ) / 2) *
      (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s / Real.Gamma ((s : ℝ) / 2 + 1) := by
    have hgamma_pos : 0 < Real.Gamma ((s : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hpref_le : Real.pi ^ ((s : ℝ) / 2) *
      (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s / Real.Gamma ((s : ℝ) / 2 + 1) ≤
      Real.pi ^ ((s : ℝ) / 2) *
      (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s / Real.Gamma ((s : ℝ) / 2 + 1) := by
    have hgamma_pos : 0 < Real.Gamma ((s : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    gcongr
  have hinv_nn : 0 ≤ (∏ i : Fin s, Real.sqrt (z i))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
  calc
    (E.card : ℝ) ≤ uPack s R z := hpack
    _ = (Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s /
          Real.Gamma ((s : ℝ) / 2 + 1)) * (∏ i : Fin s, Real.sqrt (z i))⁻¹ := by
        simp only [uPack]; ring
    _ ≤ (Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s /
          Real.Gamma ((s : ℝ) / 2 + 1)) * (γ s / Y_under) ^ ((s : ℝ) / 2) :=
        mul_le_mul hpref_le hinv_le hinv_nn hpref_nn

/-- Blichfeldt cancellation identity (exact constant from the audit):
if `γ_s ≤ (2 / π) * Γ(2 + s / 2) ^ (2 / s)`, then
`(π^(s/2) / Γ(s/2 + 1)) * γ_s^(s/2) ≤ 2^(s/2) * (s/2 + 1)`. -/
theorem blichfeldt_volume_cancel {s : ℕ} (hs : 1 ≤ s) {γ_s : ℝ} (hγs : 0 < γ_s)
    (hB : γ_s ≤ (2 / Real.pi) * (Real.Gamma (2 + (s : ℝ) / 2)) ^ (2 / (s : ℝ))) :
    (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) * γ_s ^ ((s : ℝ) / 2) ≤
      (2 : ℝ) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hs2_pos : 0 < (s : ℝ) / 2 + 1 := by positivity
  have hgam_eq : Real.Gamma (2 + (s : ℝ) / 2) =
      ((s : ℝ) / 2 + 1) * Real.Gamma ((s : ℝ) / 2 + 1) := by
    rw [show 2 + (s : ℝ) / 2 = ((s : ℝ) / 2 + 1) + 1 by ring]
    exact Real.Gamma_add_one hs2_pos.ne'
  have hgam_pos : 0 < Real.Gamma ((s : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos hs2_pos
  have hpow_le :
      γ_s ^ ((s : ℝ) / 2) ≤
        ((2 / Real.pi) * (Real.Gamma (2 + (s : ℝ) / 2)) ^ (2 / (s : ℝ))) ^ ((s : ℝ) / 2) :=
    Real.rpow_le_rpow hγs.le hB (by positivity)
  have hgam2_pos : 0 < Real.Gamma (2 + (s : ℝ) / 2) := by rw [hgam_eq]; positivity
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hgam2_pos.le _),
    ← Real.rpow_mul hgam2_pos.le,
    show 2 / (s : ℝ) * ((s : ℝ) / 2) = 1 by field_simp [hs_pos.ne'],
    Real.rpow_one, Real.div_rpow (by norm_num) Real.pi_pos.le, hgam_eq] at hpow_le
  have hpref_nn : 0 ≤ Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1) := by positivity
  calc
    (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) * γ_s ^ ((s : ℝ) / 2)
        ≤ (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
          ((2 : ℝ) ^ ((s : ℝ) / 2) / Real.pi ^ ((s : ℝ) / 2) *
            (((s : ℝ) / 2 + 1) * Real.Gamma ((s : ℝ) / 2 + 1))) :=
          mul_le_mul_of_nonneg_left hpow_le hpref_nn
    _ = (2 : ℝ) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1) := by
          have hpi_ne : Real.pi ^ ((s : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
          field_simp [hgam_pos.ne', hpi_ne]

/-- Multi-block slide-reduction class bound for Theorem 2.1: given a partition of
`Fin s` into `p` contiguous blocks of lengths `len q ≥ 1` with `∑ q, len q = s` and
block thresholds `Y q > 0`, combining `u_pack_real_shift` with Theorem 1.3 per block
yields the exact multi-block volume-packing upper bound. -/
theorem u_pack_slide_blocks {s p : ℕ} [NeZero s] {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (off len : Fin p → ℕ) (hlen_pos : ∀ q, 1 ≤ len q)
    (hbound : ∀ q, off q + len q ≤ s)
    (e : (Σ q : Fin p, Fin (len q)) ≃ Fin s)
    (he : ∀ q k, (e ⟨q, k⟩).val = off q + k.val)
    (Y : Fin p → ℝ) (hY : ∀ q, 0 < Y q)
    (hY0 : ∀ q, Y q ≤ y ⟨off q, by have := hlen_pos q; have := hbound q; omega⟩)
    (hH : ∀ q, IsPrefixDomHermite γ 1 (fun k : Fin (len q) => y ⟨off q + k.val, by have := hbound q; omega⟩))
    {R : ℝ} (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      (Real.pi ^ ((s : ℝ) / 2) *
        (R + (1 / 2) * Real.sqrt (∑ q : Fin p, (len q : ℝ) * Y q)) ^ s /
        Real.Gamma ((s : ℝ) / 2 + 1)) *
      ∏ q : Fin p, (γ (len q) / Y q) ^ ((len q : ℝ) / 2) := by
  let z_blk : (q : Fin p) → Fin (len q) → ℝ :=
    fun q k => min (y ⟨off q + k.val, by have := hbound q; omega⟩) (Y q)
  let z : Fin s → ℝ := fun i => z_blk (e.symm i).1 (e.symm i).2
  have hz_e : ∀ q k, z (e ⟨q, k⟩) = z_blk q k := by
    intro q k; dsimp only [z]; rw [e.symm_apply_apply]
  have hy_e : ∀ q k, y (e ⟨q, k⟩) = y ⟨off q + k.val, by have := hbound q; omega⟩ := by
    intro q k; congr 1; exact Fin.ext (he q k)
  have hz : ∀ i, 0 < z i := fun i => by
    obtain ⟨⟨q, k⟩, rfl⟩ := e.surjective i
    rw [hz_e]
    exact lt_min (hy _) (hY q)
  have hzy : ∀ i, z i ≤ y i := fun i => by
    obtain ⟨⟨q, k⟩, rfl⟩ := e.surjective i
    rw [hz_e, hy_e]
    exact min_le_left _ _
  have hpack := u_pack_real_shift L c y z hz hzy hR E hE
  have hsum_eq : ∑ i : Fin s, z i = ∑ q : Fin p, ∑ k : Fin (len q), z_blk q k := by
    rw [← Equiv.sum_comp e z, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => hz_e q k
  have hsum_le : ∑ i : Fin s, z i ≤ ∑ q : Fin p, (len q : ℝ) * Y q := by
    rw [hsum_eq]
    refine Finset.sum_le_sum fun q _ => ?_
    calc
      ∑ k : Fin (len q), z_blk q k ≤ ∑ _k : Fin (len q), Y q :=
        Finset.sum_le_sum fun k _ => min_le_right _ _
      _ = (len q : ℝ) * Y q := by simp
  have hprod_eq :
      (∏ i : Fin s, Real.sqrt (z i))⁻¹ =
        ∏ q : Fin p, (∏ k : Fin (len q), Real.sqrt (z_blk q k))⁻¹ := by
    rw [← Equiv.prod_comp e (fun i => Real.sqrt (z i)), Fintype.prod_sigma,
      Finset.prod_inv_distrib]
    exact congrArg (·⁻¹) (Finset.prod_congr rfl fun q _ =>
      Finset.prod_congr rfl fun k _ => by rw [hz_e])
  have hprod_le :
      (∏ i : Fin s, Real.sqrt (z i))⁻¹ ≤
        ∏ q : Fin p, (γ (len q) / Y q) ^ ((len q : ℝ) / 2) := by
    rw [hprod_eq]
    refine real_prod_le_prod (fun q _ =>
      inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)) fun q _ => ?_
    exact inv_prod_sqrt_min_le_hkz hγ (hlen_pos q)
      (fun k => y ⟨off q + k.val, by have := hbound q; omega⟩)
      (fun k => hy _) (Y q) (hY q) (by simpa using hY0 q) (hH q)
  have hgamma_pos : 0 < Real.Gamma ((s : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpref_le :
      Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s /
        Real.Gamma ((s : ℝ) / 2 + 1) ≤
      Real.pi ^ ((s : ℝ) / 2) *
        (R + (1 / 2) * Real.sqrt (∑ q : Fin p, (len q : ℝ) * Y q)) ^ s /
        Real.Gamma ((s : ℝ) / 2 + 1) := by
    gcongr
  have hpref_nn : 0 ≤ Real.pi ^ ((s : ℝ) / 2) *
      (R + (1 / 2) * Real.sqrt (∑ q : Fin p, (len q : ℝ) * Y q)) ^ s /
      Real.Gamma ((s : ℝ) / 2 + 1) := by positivity
  have hinv_nn : 0 ≤ (∏ i : Fin s, Real.sqrt (z i))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  calc
    (E.card : ℝ) ≤ uPack s R z := hpack
    _ = (Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt (∑ i : Fin s, z i)) ^ s /
          Real.Gamma ((s : ℝ) / 2 + 1)) * (∏ i : Fin s, Real.sqrt (z i))⁻¹ := by
        simp only [uPack]; ring
    _ ≤ (Real.pi ^ ((s : ℝ) / 2) *
          (R + (1 / 2) * Real.sqrt (∑ q : Fin p, (len q : ℝ) * Y q)) ^ s /
          Real.Gamma ((s : ℝ) / 2 + 1)) *
        ∏ q : Fin p, (γ (len q) / Y q) ^ ((len q : ℝ) / 2) :=
        mul_le_mul hpref_le hprod_le hinv_nn hpref_nn

end HKZSp2s
