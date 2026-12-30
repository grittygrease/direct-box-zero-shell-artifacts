import DelsarteThetaTailLean4.ShellDelsarte
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

namespace DelsarteThetaTailLean4

open scoped BigOperators
open MeasureTheory

noncomputable section

/-! ### Elementary sphere-packing counting bound -/

private lemma euclidean_norm_sq_toLp {s : ℕ} (v : Fin s → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin s))‖ ^ 2 = ∑ i : Fin s, (v i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma euclidean_sub_toLp_apply {s : ℕ} (v w : Fin s → ℝ) (i : Fin s) :
    ((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin s)) - WithLp.toLp 2 w).ofLp i = v i - w i := by
  rfl

theorem lattice_ball_card_le {s : ℕ} (hs : 1 ≤ s) (Λ : FullRankLattice s) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) (r : ℝ) (hr : 0 ≤ r) :
    ((ballFinset Λ r).card : ℝ) ≤ (1 + 2 * r / Real.sqrt c₀) ^ s := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin s)) := inferInstance
  let p : (Fin s → ℤ) → EuclideanSpace ℝ (Fin s) := fun n => WithLp.toLp 2 (Λ.vec n)
  let ρ : ℝ := Real.sqrt c₀ / 2
  have hc0pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have hρpos : 0 < ρ := half_pos hc0pos
  let S : Finset (Fin s → ℤ) := ballFinset Λ r
  let U : Set (EuclideanSpace ℝ (Fin s)) := ⋃ n ∈ S, Metric.ball (p n) ρ
  have hdisj : (↑S : Set (Fin s → ℤ)).PairwiseDisjoint
      (fun n => Metric.ball (p n) ρ) := by
    intro n₁ hn₁ n₂ hn₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have hx1' : dist (p n₁) x < ρ := by
      have := Metric.mem_ball.mp hx₁
      rwa [dist_comm] at this
    have hx2' : dist x (p n₂) < ρ := Metric.mem_ball.mp hx₂
    have hlt : dist (p n₁) (p n₂) < Real.sqrt c₀ := by
      have htri := dist_triangle (p n₁) x (p n₂)
      have h2 : 2 * ρ = Real.sqrt c₀ := by dsimp [ρ]; ring
      linarith
    have hsq_lt : dist (p n₁) (p n₂) ^ 2 < c₀ := by
      have hnn : 0 ≤ dist (p n₁) (p n₂) := dist_nonneg
      have hsqrt : Real.sqrt c₀ ^ 2 = c₀ := Real.sq_sqrt hc₀.le
      nlinarith [hlt, hnn, Real.sqrt_nonneg c₀]
    have hsq_eq : dist (p n₁) (p n₂) ^ 2
        = ∑ i : Fin s, (Λ.vec n₁ i - Λ.vec n₂ i) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [euclidean_sub_toLp_apply]
    have hge := FullRankLattice.sqNorm_sub_ge Λ hmin hne
    linarith
  have hmeas : ∀ n ∈ S, MeasurableSet (Metric.ball (p n) ρ) :=
    fun _ _ => Metric.isOpen_ball.measurableSet
  have hsub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin s)) (r + ρ) := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨n, hnS, hxn⟩ := hx
    rw [Metric.mem_ball] at hxn ⊢
    have hsq_le : ‖p n‖ ^ 2 ≤ r ^ 2 := by
      rw [euclidean_norm_sq_toLp]
      exact (mem_ballFinset Λ r n).mp hnS
    have hnorm_le : ‖p n‖ ≤ r :=
      le_of_sq_le_sq_of_nonneg (norm_nonneg _) hr hsq_le
    have hdist0 : dist (p n) 0 = ‖p n‖ := by
      rw [dist_eq_norm, sub_zero]
    calc dist x 0 ≤ dist x (p n) + dist (p n) 0 := dist_triangle _ _ _
      _ < ρ + r := by linarith [hxn, hdist0, hnorm_le]
      _ = r + ρ := by ring
  let V : ENNReal := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1)
  have hball : ∀ (x : EuclideanSpace ℝ (Fin s)) {R : ℝ}, 0 ≤ R →
      volume (Metric.ball x R) = ENNReal.ofReal (R ^ s) * V := by
    intro x R hR
    rw [MeasureTheory.Measure.addHaar_ball volume x hR]
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) = s :=
      finrank_euclideanSpace_fin
    rw [hfr]
  have hVpos : V ≠ 0 := by
    have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    exact ne_of_gt hpos
  have hVtop : V ≠ ⊤ := by
    have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) 1) < ⊤ :=
      MeasureTheory.measure_ball_lt_top
        (μ := (volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin s))))
    exact ne_of_lt hfin
  have hmeasure_le : (S.card : ENNReal) * (ENNReal.ofReal (ρ ^ s) * V)
      ≤ ENNReal.ofReal ((r + ρ) ^ s) * V := by
    have h1 : (S.card : ENNReal) * (ENNReal.ofReal (ρ ^ s) * V)
        = ∑ n ∈ S, volume (Metric.ball (p n) ρ) := by
      rw [Finset.sum_congr rfl (fun n _ => hball (p n) hρpos.le)]
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : volume U = ∑ n ∈ S, volume (Metric.ball (p n) ρ) := by
      dsimp [U]
      exact MeasureTheory.measure_biUnion_finset hdisj hmeas
    have h3 : volume U ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) (r + ρ)) :=
      MeasureTheory.measure_mono hsub
    have h4 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin s)) (r + ρ))
        = ENNReal.ofReal ((r + ρ) ^ s) * V :=
      hball 0 (add_nonneg hr hρpos.le)
    rw [h1, ← h2]
    exact h4 ▸ h3
  have hcancel : ENNReal.ofReal (ρ ^ s) * (S.card : ENNReal)
      ≤ ENNReal.ofReal ((r + ρ) ^ s) := by
    have h' : V * (ENNReal.ofReal (ρ ^ s) * (S.card : ENNReal))
        ≤ V * ENNReal.ofReal ((r + ρ) ^ s) := by
      calc V * (ENNReal.ofReal (ρ ^ s) * (S.card : ENNReal))
          = (S.card : ENNReal) * (ENNReal.ofReal (ρ ^ s) * V) := by ring
        _ ≤ ENNReal.ofReal ((r + ρ) ^ s) * V := hmeasure_le
        _ = V * ENNReal.ofReal ((r + ρ) ^ s) := by ring
    exact (ENNReal.mul_le_mul_iff_right hVpos hVtop).mp h'
  have hreal : ρ ^ s * (S.card : ℝ) ≤ (r + ρ) ^ s := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcancel
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρpos.le s),
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg (add_nonneg hr hρpos.le) s)] at hmono
    exact hmono
  have hρpow : 0 < ρ ^ s := pow_pos hρpos s
  have hcard : (S.card : ℝ) ≤ (r + ρ) ^ s / ρ ^ s := by
    rw [le_div_iff₀ hρpow]
    simpa [mul_comm] using hreal
  have hratio : (r + ρ) ^ s / ρ ^ s = (1 + 2 * r / Real.sqrt c₀) ^ s := by
    rw [← div_pow]
    congr 1
    dsimp [ρ]
    field_simp [hc0pos.ne']
    ring
  rw [hratio] at hcard
  exact hcard

/-! ### Explicit uniform asymptotic tail bound -/

private noncomputable def shellIndex {s : ℕ} (Λ : FullRankLattice s) (c₀ : ℝ)
    (n : Fin s → ℤ) : ℕ :=
  ⌊Real.sqrt (Λ.sqNorm n) / Real.sqrt c₀⌋₊

private lemma shellIndex_ge_one {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmin : HasMinSqNorm Λ c₀) {n : Fin s → ℤ} (hn : n ≠ 0) :
    1 ≤ shellIndex Λ c₀ n := by
  change 1 ≤ ⌊Real.sqrt (Λ.sqNorm n) / Real.sqrt c₀⌋₊
  apply Nat.le_floor
  have hminn : c₀ ≤ Λ.sqNorm n := hmin n hn
  have hsqrt_le : Real.sqrt c₀ ≤ Real.sqrt (Λ.sqNorm n) := Real.sqrt_le_sqrt hminn
  have hcpos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  rw [le_div_iff₀ hcpos]
  simpa [one_mul] using hsqrt_le

private lemma shellIndex_sq_le {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (n : Fin s → ℤ) :
    ((shellIndex Λ c₀ n : ℕ) : ℝ) ^ 2 * c₀ ≤ Λ.sqNorm n := by
  have hcpos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have ha0 : 0 ≤ Real.sqrt (Λ.sqNorm n) / Real.sqrt c₀ :=
    div_nonneg (Real.sqrt_nonneg _) hcpos.le
  have hfloor : (shellIndex Λ c₀ n : ℝ) ≤
      Real.sqrt (Λ.sqNorm n) / Real.sqrt c₀ := by
    simpa [shellIndex] using Nat.floor_le ha0
  have hmul : (shellIndex Λ c₀ n : ℝ) * Real.sqrt c₀ ≤ Real.sqrt (Λ.sqNorm n) := by
    rwa [le_div_iff₀ hcpos] at hfloor
  have hleft_nonneg : 0 ≤ (shellIndex Λ c₀ n : ℝ) * Real.sqrt c₀ :=
    mul_nonneg (Nat.cast_nonneg _) hcpos.le
  have hsq : ((shellIndex Λ c₀ n : ℝ) * Real.sqrt c₀) ^ 2
      ≤ (Real.sqrt (Λ.sqNorm n)) ^ 2 :=
    pow_le_pow_left₀ hleft_nonneg hmul 2
  rw [mul_pow, Real.sq_sqrt hc₀.le, Real.sq_sqrt (FullRankLattice.sqNorm_nonneg Λ n)] at hsq
  nlinarith [hsq]

private lemma shellIndex_sqNorm_lt {s : ℕ} (Λ : FullRankLattice s) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (n : Fin s → ℤ) :
    Λ.sqNorm n < (((shellIndex Λ c₀ n + 1 : ℕ) : ℝ) * Real.sqrt c₀) ^ 2 := by
  have hcpos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have ha0 : 0 ≤ Real.sqrt (Λ.sqNorm n) / Real.sqrt c₀ :=
    div_nonneg (Real.sqrt_nonneg _) hcpos.le
  have hlt_floor : Real.sqrt (Λ.sqNorm n) / Real.sqrt c₀ <
      ((shellIndex Λ c₀ n + 1 : ℕ) : ℝ) := by
    have h := (Nat.floor_lt (R := ℝ) (a := Real.sqrt (Λ.sqNorm n) / Real.sqrt c₀)
      (n := shellIndex Λ c₀ n + 1) ha0).mp (Nat.lt_succ_self _)
    simpa [shellIndex] using h
  have hmul : Real.sqrt (Λ.sqNorm n) <
      ((shellIndex Λ c₀ n + 1 : ℕ) : ℝ) * Real.sqrt c₀ := by
    rwa [div_lt_iff₀ hcpos] at hlt_floor
  have hsq : (Real.sqrt (Λ.sqNorm n)) ^ 2
      < (((shellIndex Λ c₀ n + 1 : ℕ) : ℝ) * Real.sqrt c₀) ^ 2 := by
    have hright_nonneg : 0 ≤ ((shellIndex Λ c₀ n + 1 : ℕ) : ℝ) * Real.sqrt c₀ :=
      mul_nonneg (Nat.cast_nonneg _) hcpos.le
    nlinarith [hmul, Real.sqrt_nonneg (Λ.sqNorm n), hright_nonneg]
  rwa [Real.sq_sqrt (FullRankLattice.sqNorm_nonneg Λ n)] at hsq

private lemma exp_three_gt_twenty : (20 : ℝ) < Real.exp 3 := by
  have hsum : ∑ i ∈ Finset.range 6, ((i.factorial : ℝ))⁻¹ = 163 / 60 := by
    norm_num [Finset.sum_range_succ]
  have hexp1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6
    simpa [hsum] using h
  have hcube : (163 / 60 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hexp1 3
  have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h20 : (20 : ℝ) < (163 / 60 : ℝ) ^ 3 := by norm_num
  linarith [hcube, hexp3, h20]

private lemma five_exp_neg_three_le_quarter : 5 * Real.exp (-3) ≤ 1 / 4 := by
  have h20 := exp_three_gt_twenty
  have hpos : 0 < Real.exp 3 := Real.exp_pos 3
  have hdiv : (5 : ℝ) / Real.exp 3 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  calc 5 * Real.exp (-3) = 5 * (Real.exp 3)⁻¹ := by rw [Real.exp_neg]
    _ = 5 / Real.exp 3 := by rw [div_eq_mul_inv]
    _ ≤ 1 / 4 := hdiv

private noncomputable def asymptoticShellTerm (s : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else (5 * (k : ℝ)) ^ s * Real.exp (-α * (767 / 1024 : ℝ) * (k : ℝ) ^ 2)

private noncomputable def asymptoticGeomTerm (s : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else (5 * Real.exp (-3)) ^ s * (Real.exp (-(2 : ℝ) * (s : ℝ))) ^ (k - 1)

private lemma asymptoticShellTerm_le_geomTerm {s : ℕ} (_hs : 2 ≤ s) {α : ℝ}
    (hαc : 3 * (s : ℝ) ≤ α * (767 / 1024 : ℝ)) (k : ℕ) :
    asymptoticShellTerm s α k ≤ asymptoticGeomTerm s k := by
  by_cases hk : k = 0
  · simp [asymptoticShellTerm, asymptoticGeomTerm, hk]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hKpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hKge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hkm1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    have hST : asymptoticShellTerm s α k
        = (5 * (k : ℝ)) ^ s * Real.exp (-α * (767 / 1024 : ℝ) * (k : ℝ) ^ 2) := by
      simp [asymptoticShellTerm, hk]
    have hGT : asymptoticGeomTerm s k
        = (5 * Real.exp (-3)) ^ s * (Real.exp (-(2 : ℝ) * (s : ℝ))) ^ (k - 1) := by
      simp [asymptoticGeomTerm, hk]
    rw [hST, hGT]
    ·
      have hstep1 : (5 * (k : ℝ)) ^ s * Real.exp (-α * (767 / 1024 : ℝ) * (k : ℝ) ^ 2)
          ≤ (5 * (k : ℝ)) ^ s *
              Real.exp (-((3 : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hmul : 3 * (s : ℝ) * (k : ℝ) ^ 2 ≤ α * (767 / 1024 : ℝ) * (k : ℝ) ^ 2 := by
          have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
          exact mul_le_mul_of_nonneg_right hαc hk2
        nlinarith
      have hstep2 : (5 * (k : ℝ)) ^ s
          ≤ (5 * Real.exp ((k : ℝ) - 1)) ^ s := by
        have hKexp : (k : ℝ) ≤ Real.exp ((k : ℝ) - 1) := by
          have h := Real.add_one_le_exp ((k : ℝ) - 1)
          have h' : ((k : ℝ) - 1) + 1 = (k : ℝ) := by ring
          rwa [h'] at h
        have h5 : 5 * (k : ℝ) ≤ 5 * Real.exp ((k : ℝ) - 1) := by nlinarith
        exact pow_le_pow_left₀ (by positivity) h5 s
      have hstep3 : (5 * Real.exp ((k : ℝ) - 1)) ^ s
          = (5 : ℝ) ^ s * Real.exp ((s : ℝ) * ((k : ℝ) - 1)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
      have hstep4 : (5 * (k : ℝ)) ^ s *
            Real.exp (-((3 : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2)
          ≤ (5 : ℝ) ^ s * Real.exp (-(s : ℝ) * (2 * (k : ℝ) + 1)) := by
        calc (5 * (k : ℝ)) ^ s * Real.exp (-((3 : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2)
            ≤ (5 * Real.exp ((k : ℝ) - 1)) ^ s *
                Real.exp (-((3 : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hstep2 (Real.exp_nonneg _)
          _ = (5 : ℝ) ^ s * Real.exp ((s : ℝ) * ((k : ℝ) - 1)) *
                Real.exp (-((3 : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2) := by rw [hstep3]
          _ = (5 : ℝ) ^ s * Real.exp ((s : ℝ) * ((k : ℝ) - 1)
                + -((3 : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ (5 : ℝ) ^ s * Real.exp (-(s : ℝ) * (2 * (k : ℝ) + 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              have hquad : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) ^ 2 - (k : ℝ) + 1 := by
                nlinarith [sq_nonneg ((k : ℝ) - 1), hKge]
              nlinarith [mul_le_mul_of_nonneg_left hquad hs_nonneg]
      have hfinal : (5 : ℝ) ^ s * Real.exp (-(s : ℝ) * (2 * (k : ℝ) + 1))
          = (5 * Real.exp (-3)) ^ s * (Real.exp (-(2 : ℝ) * (s : ℝ))) ^ (k - 1) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have hexp : -(s : ℝ) * (2 * (k : ℝ) + 1)
            = (s : ℝ) * (-3) + ((k - 1 : ℕ) : ℝ) * (-(2 : ℝ) * (s : ℝ)) := by
          rw [hkm1]
          ring
        rw [hexp, Real.exp_add]
        ring
      linarith [hstep1, hstep4, hfinal]

private lemma asymptoticGeomTerm_hasSum {s : ℕ} (hs : 2 ≤ s) :
    HasSum (asymptoticGeomTerm s)
      ((5 * Real.exp (-3)) ^ s / (1 - Real.exp (-(2 : ℝ) * (s : ℝ)))) := by
  classical
  let C : ℝ := (5 * Real.exp (-3)) ^ s
  let r : ℝ := Real.exp (-(2 : ℝ) * (s : ℝ))
  have hr_abs : |r| < 1 := by
    have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
    rw [abs_of_nonneg hr_nonneg]
    have harg : -(2 : ℝ) * (s : ℝ) < 0 := by
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith
    have h := Real.exp_lt_exp.mpr harg
    simpa [r] using h
  have hgeoSumm : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_abs_lt_one hr_abs
  have hgeo : HasSum (fun n : ℕ => r ^ n) ((1 - r)⁻¹) := by
    rw [← tsum_geometric_of_abs_lt_one hr_abs]
    exact hgeoSumm.hasSum
  have hgHas : HasSum (fun n : ℕ => C * r ^ n) (C * (1 - r)⁻¹) :=
    hgeo.mul_left C
  have hshift : HasSum (fun n : ℕ => asymptoticGeomTerm s (n + 1))
      (C * (1 - r)⁻¹ - ∑ i ∈ Finset.range 1, asymptoticGeomTerm s i) := by
    have hsum1 : ∑ i ∈ Finset.range 1, asymptoticGeomTerm s i = 0 := by
      simp [asymptoticGeomTerm]
    have hfun : (fun n : ℕ => asymptoticGeomTerm s (n + 1)) = fun n => C * r ^ n := by
      funext n
      simp [asymptoticGeomTerm, C, r]
    rw [hsum1, sub_zero, hfun]
    exact hgHas
  have hGHas : HasSum (asymptoticGeomTerm s) (C * (1 - r)⁻¹) :=
    (hasSum_nat_add_iff' (f := asymptoticGeomTerm s) 1).mp hshift
  convert hGHas using 1
  simp [C, r, div_eq_mul_inv]

private lemma finite_sum_exp_le_geomTerm {s : ℕ} (hs : 2 ≤ s)
    (Λ : FullRankLattice s) (hmin : HasMinSqNorm Λ (767 / 1024 : ℝ))
    {α : ℝ} (hα : 0 < α) (hαc : 3 * (s : ℝ) ≤ α * (767 / 1024 : ℝ))
    (hGsumm : Summable (asymptoticGeomTerm s)) (S : Finset (NonzeroIntVec s)) :
    ∑ n ∈ S, Real.exp (-α * Λ.sqNorm n.1) ≤ ∑' k : ℕ, asymptoticGeomTerm s k := by
  classical
  let c₀ : ℝ := 767 / 1024
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hmin' : HasMinSqNorm Λ c₀ := by simpa [c₀] using hmin
  let g : NonzeroIntVec s → ℕ := fun n => shellIndex Λ c₀ n.1
  let Kset : Finset ℕ := S.image g
  let t : ℕ → Finset (NonzeroIntVec s) := fun k => S.filter (fun n => g n = k)
  have hdisj : (↑Kset : Set ℕ).PairwiseDisjoint t := by
    intro k₁ _ k₂ _ hne
    change Disjoint (t k₁) (t k₂)
    rw [Finset.disjoint_left]
    intro n h1 h2
    have h1' : g n = k₁ := (Finset.mem_filter.mp h1).2
    have h2' : g n = k₂ := (Finset.mem_filter.mp h2).2
    exact hne (h1'.symm.trans h2')
  have hcover : Kset.biUnion t = S := by
    ext n
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, _hk, hnt⟩
      exact (Finset.mem_filter.mp hnt).1
    · intro hnS
      refine ⟨g n, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨n, hnS, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hnS, rfl⟩
  have hdecomp : ∑ n ∈ S, Real.exp (-α * Λ.sqNorm n.1)
      = ∑ k ∈ Kset, ∑ n ∈ t k, Real.exp (-α * Λ.sqNorm n.1) := by
    rw [← hcover]
    exact Finset.sum_biUnion hdisj
  have hterm_bound : ∀ k ∈ Kset, ∑ n ∈ t k, Real.exp (-α * Λ.sqNorm n.1)
      ≤ asymptoticGeomTerm s k := by
    intro k hk
    have hk_ne : k ≠ 0 := by
      obtain ⟨n, _hnS, rfl⟩ := Finset.mem_image.mp hk
      exact Nat.one_le_iff_ne_zero.mp (shellIndex_ge_one Λ hc₀ hmin' n.2)
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    let Rk : ℝ := ((k + 1 : ℕ) : ℝ) * Real.sqrt c₀
    have hRk_nonneg : 0 ≤ Rk := by dsimp [Rk]; positivity
    have hsub : (t k).image (fun n : NonzeroIntVec s => n.1) ⊆ ballFinset Λ Rk := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      have hgn : g n = k := (Finset.mem_filter.mp hn).2
      have hgn' : shellIndex Λ c₀ n.1 = k := hgn
      have hlt := shellIndex_sqNorm_lt Λ hc₀ n.1
      rw [hgn'] at hlt
      rw [mem_ballFinset]
      simpa [Rk] using le_of_lt hlt
    have hcard_le_ball : (t k).card ≤ (ballFinset Λ Rk).card := by
      have himg : (t k).card = ((t k).image (fun n : NonzeroIntVec s => n.1)).card := by
        rw [Finset.card_image_of_injective]
        intro a b h
        exact Subtype.ext h
      rw [himg]
      exact Finset.card_le_card hsub
    have hcardR : ((t k).card : ℝ) ≤ (5 * (k : ℝ)) ^ s := by
      have hball_card : ((ballFinset Λ Rk).card : ℝ) ≤
          (1 + 2 * Rk / Real.sqrt c₀) ^ s :=
        lattice_ball_card_le (by omega : 1 ≤ s) Λ hc₀ hmin' Rk hRk_nonneg
      have hratio : 1 + 2 * Rk / Real.sqrt c₀ = 2 * (k : ℝ) + 3 := by
        dsimp [Rk]
        have hsqrt_ne : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.mpr hc₀).ne'
        field_simp [hsqrt_ne]
        push_cast
        ring
      have hle5 : 2 * (k : ℝ) + 3 ≤ 5 * (k : ℝ) := by linarith
      have hpow : (2 * (k : ℝ) + 3) ^ s ≤ (5 * (k : ℝ)) ^ s :=
        pow_le_pow_left₀ (by positivity) hle5 s
      calc ((t k).card : ℝ) ≤ ((ballFinset Λ Rk).card : ℝ) := by exact_mod_cast hcard_le_ball
        _ ≤ (1 + 2 * Rk / Real.sqrt c₀) ^ s := hball_card
        _ = (2 * (k : ℝ) + 3) ^ s := by rw [hratio]
        _ ≤ (5 * (k : ℝ)) ^ s := hpow
    have hsum_le : ∑ n ∈ t k, Real.exp (-α * Λ.sqNorm n.1)
        ≤ (t k).card * Real.exp (-α * c₀ * (k : ℝ) ^ 2) := by
      calc ∑ n ∈ t k, Real.exp (-α * Λ.sqNorm n.1)
          ≤ ∑ n ∈ t k, Real.exp (-α * c₀ * (k : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro n hn
            have hgn : g n = k := (Finset.mem_filter.mp hn).2
            have hgn' : shellIndex Λ c₀ n.1 = k := hgn
            have hlo := shellIndex_sq_le Λ hc₀ n.1
            rw [hgn'] at hlo
            apply Real.exp_le_exp.mpr
            have hmul : α * (((k : ℕ) : ℝ) ^ 2 * c₀) ≤ α * Λ.sqNorm n.1 :=
              mul_le_mul_of_nonneg_left hlo hα.le
            have hneg : -α * Λ.sqNorm n.1 ≤ -α * (((k : ℕ) : ℝ) ^ 2 * c₀) := by
              nlinarith
            have heq : -α * (((k : ℕ) : ℝ) ^ 2 * c₀) = -α * c₀ * (k : ℝ) ^ 2 := by ring
            rwa [heq] at hneg
        _ = (t k).card * Real.exp (-α * c₀ * (k : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hshell_eq : asymptoticShellTerm s α k
        = (5 * (k : ℝ)) ^ s * Real.exp (-α * c₀ * (k : ℝ) ^ 2) := by
      simp [asymptoticShellTerm, hk_ne, c₀]
    have hshell_le : ∑ n ∈ t k, Real.exp (-α * Λ.sqNorm n.1)
        ≤ asymptoticShellTerm s α k := by
      calc ∑ n ∈ t k, Real.exp (-α * Λ.sqNorm n.1)
          ≤ (t k).card * Real.exp (-α * c₀ * (k : ℝ) ^ 2) := hsum_le
        _ ≤ (5 * (k : ℝ)) ^ s * Real.exp (-α * c₀ * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcardR (Real.exp_nonneg _)
        _ = asymptoticShellTerm s α k := hshell_eq.symm
    exact le_trans hshell_le (asymptoticShellTerm_le_geomTerm hs hαc k)
  have hsum_geom : ∑ k ∈ Kset, ∑ n ∈ t k, Real.exp (-α * Λ.sqNorm n.1)
      ≤ ∑ k ∈ Kset, asymptoticGeomTerm s k :=
    Finset.sum_le_sum hterm_bound
  have hfin_geom : ∑ k ∈ Kset, asymptoticGeomTerm s k
      ≤ ∑' k : ℕ, asymptoticGeomTerm s k := by
    apply Summable.sum_le_tsum Kset
    · intro k _
      dsimp [asymptoticGeomTerm]
      split_ifs
      · norm_num
      · positivity
    · exact hGsumm
  rw [hdecomp]
  exact le_trans hsum_geom hfin_geom

private lemma thetaTail_le_tsum_geomTerm {s : ℕ} (hs : 2 ≤ s)
    (Λ : FullRankLattice s) (hmin : HasMinSqNorm Λ (767 / 1024 : ℝ))
    (j : ℕ) (hj : 2 * (s : ℝ) ≤ (2 : ℝ) ^ j) :
    thetaTail Λ ((2 : ℝ) ^ j * Real.pi) ≤
      ∑' k : ℕ, asymptoticGeomTerm s k := by
  classical
  let c₀ : ℝ := 767 / 1024
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hmin' : HasMinSqNorm Λ c₀ := by simpa [c₀] using hmin
  let α : ℝ := (2 : ℝ) ^ j * Real.pi
  have hα : 0 < α := by positivity
  have hαc : 3 * (s : ℝ) ≤ α * c₀ := by
    have hpi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have h1 : 2 * (s : ℝ) ≤ (2 : ℝ) ^ j := hj
    have h2 : 6 * c₀ * (s : ℝ) ≤ α * c₀ := by
      calc 6 * c₀ * (s : ℝ) = (2 * (s : ℝ)) * (3 * c₀) := by ring
        _ ≤ (2 : ℝ) ^ j * (Real.pi * c₀) := by
            apply mul_le_mul h1
            · exact mul_le_mul_of_nonneg_right hpi hc₀.le
            · positivity
            · positivity
        _ = α * c₀ := by dsimp [α]; ring
    have hcoef : (3 : ℝ) ≤ 6 * c₀ := by dsimp [c₀]; norm_num
    have hcoefs : 3 * (s : ℝ) ≤ 6 * c₀ * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg s)
    exact le_trans hcoefs h2
  have hαc' : 3 * (s : ℝ) ≤ α * (767 / 1024 : ℝ) := by simpa [c₀] using hαc
  have hGhas := asymptoticGeomTerm_hasSum hs
  have hGsumm : Summable (asymptoticGeomTerm s) := hGhas.summable
  have htotal : Summable (fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n)) :=
    summable_thetaTotal Λ hα hc₀ hmin'
  have hsum_f : Summable (fun n : NonzeroIntVec s => Real.exp (-α * Λ.sqNorm n.1)) :=
    summable_subtype_of_summable_nonneg
      (f := fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n))
      (fun _ => Real.exp_nonneg _) htotal
  have hθ_nonneg : 0 ≤ thetaTail Λ α := by
    rw [thetaTail]
    exact tsum_nonneg (fun _ => Real.exp_nonneg _)
  have hG_nonneg : 0 ≤ ∑' k : ℕ, asymptoticGeomTerm s k := by
    have h0 : ∀ k : ℕ, 0 ≤ asymptoticGeomTerm s k := by
      intro k
      dsimp [asymptoticGeomTerm]
      split_ifs
      · norm_num
      · positivity
    exact tsum_nonneg h0
  have hθeq : ENNReal.ofReal (thetaTail Λ α) =
      ∑' n : NonzeroIntVec s, ENNReal.ofReal (Real.exp (-α * Λ.sqNorm n.1)) := by
    rw [thetaTail]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hsum_f
  have hfinite : ∀ S : Finset (NonzeroIntVec s),
      ∑ n ∈ S, ENNReal.ofReal (Real.exp (-α * Λ.sqNorm n.1))
        ≤ ENNReal.ofReal (∑' k : ℕ, asymptoticGeomTerm s k) := by
    intro S
    have hSreal := finite_sum_exp_le_geomTerm hs Λ hmin hα hαc' hGsumm S
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hSreal
  have hθenn_le : ENNReal.ofReal (thetaTail Λ α)
      ≤ ENNReal.ofReal (∑' k : ℕ, asymptoticGeomTerm s k) := by
    rw [hθeq, tsum_eq_iSup_sum]
    exact iSup_le hfinite
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hθenn_le
  rwa [ENNReal.toReal_ofReal hθ_nonneg, ENNReal.toReal_ofReal hG_nonneg] at hto

theorem exists_explicit_const_thetaTail_lt_one_third {s : ℕ} (hs : 2 ≤ s)
    (Λ : FullRankLattice s) (hmin : HasMinSqNorm Λ (767 / 1024 : ℝ))
    (j : ℕ) (hj : 2 * (s : ℝ) ≤ (2 : ℝ) ^ j) :
    thetaTail Λ ((2 : ℝ) ^ j * Real.pi) < 1 / 3 := by
  have hbound := thetaTail_le_tsum_geomTerm hs Λ hmin j hj
  have hGtsum : ∑' k : ℕ, asymptoticGeomTerm s k
      = (5 * Real.exp (-3)) ^ s / (1 - Real.exp (-(2 : ℝ) * (s : ℝ))) :=
    (asymptoticGeomTerm_hasSum hs).tsum_eq
  rw [hGtsum] at hbound
  let C : ℝ := 5 * Real.exp (-3)
  let r : ℝ := Real.exp (-(2 : ℝ) * (s : ℝ))
  have hC_nonneg : 0 ≤ C := by positivity
  have hC_le : C ≤ 1 / 4 := five_exp_neg_three_le_quarter
  have hC_le_one : C ≤ 1 := by linarith
  have hCpow : C ^ s ≤ (1 / 4) ^ 2 := by
    calc C ^ s ≤ C ^ 2 := pow_le_pow_of_le_one hC_nonneg hC_le_one hs
      _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hC_nonneg hC_le 2
  have hCpow16 : C ^ s ≤ 1 / 16 := by
    calc C ^ s ≤ (1 / 4) ^ 2 := hCpow
      _ = 1 / 16 := by norm_num
  have harg : -(2 : ℝ) * (s : ℝ) ≤ -4 := by
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have hr_le_exp : r ≤ Real.exp (-4) := Real.exp_le_exp.mpr harg
  have hExp4_ge : (5 : ℝ) ≤ Real.exp 4 := by
    have h := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hExpNeg4 : Real.exp (-4) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 4 := Real.exp_pos 4
    have hdiv : (1 : ℝ) / Real.exp 4 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      nlinarith
    simpa [one_div] using hdiv
  have hr_le : r ≤ 1 / 2 := le_trans hr_le_exp hExpNeg4
  have hden : (1 : ℝ) / 2 ≤ 1 - r := by linarith
  have hdenpos : 0 < 1 - r := by linarith
  have hquot : C ^ s / (1 - r) ≤ 1 / 8 := by
    rw [div_le_iff₀ hdenpos]
    nlinarith [hCpow16, hden]
  have hbound' : thetaTail Λ ((2 : ℝ) ^ j * Real.pi) ≤ C ^ s / (1 - r) := by
    simpa [C, r] using hbound
  have hlt : (1 : ℝ) / 8 < 1 / 3 := by norm_num
  linarith

theorem exists_uniform_asymptotic_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 2 ≤ s → ∀ (Λ : FullRankLattice s),
      HasMinSqNorm Λ (767 / 1024 : ℝ) → ∀ j : ℕ,
      C * (s : ℝ) ≤ (2 : ℝ) ^ j →
      thetaTail Λ ((2 : ℝ) ^ j * Real.pi) < 1 / 3 := by
  refine ⟨2, by norm_num, ?_⟩
  intro s hs Λ hmin j hj
  exact exists_explicit_const_thetaTail_lt_one_third hs Λ hmin j hj

/-! ### Scaled identity counterexample -/

private noncomputable def scaledIdentityLattice (s : ℕ) : FullRankLattice s where
  B := Real.sqrt (767 / 1024 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ)
  det_ne_zero := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    have hc : (0 : ℝ) < 767 / 1024 := by norm_num
    exact pow_ne_zero _ (Real.sqrt_pos.mpr hc).ne'

private lemma scaledIdentityLattice_vec {s : ℕ} (n : Fin s → ℤ) (i : Fin s) :
    (scaledIdentityLattice s).vec n i =
      Real.sqrt (767 / 1024 : ℝ) * (n i : ℝ) := by
  dsimp [scaledIdentityLattice, FullRankLattice.vec]
  rw [mulVec_apply_sum]
  simp [Matrix.smul_apply, Matrix.one_apply]

private lemma scaledIdentityLattice_sqNorm {s : ℕ} (n : Fin s → ℤ) :
    (scaledIdentityLattice s).sqNorm n =
      (767 / 1024 : ℝ) * ∑ i : Fin s, (n i : ℝ) ^ 2 := by
  dsimp [FullRankLattice.sqNorm]
  simp_rw [scaledIdentityLattice_vec]
  have hc : (0 : ℝ) ≤ 767 / 1024 := by norm_num
  simp_rw [mul_pow, Real.sq_sqrt hc]
  rw [← Finset.mul_sum]

private lemma scaledIdentityLattice_hasMinSqNorm (s : ℕ) :
    HasMinSqNorm (scaledIdentityLattice s) (767 / 1024 : ℝ) := by
  intro n hn
  rw [scaledIdentityLattice_sqNorm n]
  have hsum_ge_one : (1 : ℝ) ≤ ∑ i : Fin s, (n i : ℝ) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin s, n i ≠ 0 := by
      by_contra h
      have hall : ∀ i : Fin s, n i = 0 := by
        intro i
        by_contra hi
        exact h ⟨i, hi⟩
      exact hn (funext hall)
    have hterm : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := int_cast_sq_ge_one hi
    have hle : (n i : ℝ) ^ 2 ≤ ∑ j : Fin s, (n j : ℝ) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
    linarith
  have hc : (0 : ℝ) ≤ 767 / 1024 := by norm_num
  calc (767 / 1024 : ℝ) = (767 / 1024 : ℝ) * 1 := by ring
    _ ≤ (767 / 1024 : ℝ) * ∑ i : Fin s, (n i : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_ge_one hc

private def standardIntVec {s : ℕ} (i : Fin s) : Fin s → ℤ :=
  fun j => if j = i then 1 else 0

private lemma standardIntVec_ne_zero {s : ℕ} (i : Fin s) : standardIntVec i ≠ 0 := by
  intro h
  have hval := congrFun h i
  simp [standardIntVec] at hval

private lemma neg_standardIntVec_ne_zero {s : ℕ} (i : Fin s) :
    -standardIntVec i ≠ 0 := by
  intro h
  have hval := congrFun h i
  simp [standardIntVec] at hval

private lemma standardIntVec_injective {s : ℕ} :
    Function.Injective (standardIntVec (s := s)) := by
  intro i j h
  by_contra hne
  have hval := congrFun h i
  have h1 : standardIntVec (s := s) i i = 1 := by simp [standardIntVec]
  have h2 : standardIntVec (s := s) j i = 0 := by
    simp [standardIntVec, hne]
  simp [h1, h2] at hval

private lemma standardIntVec_ne_neg_standardIntVec {s : ℕ} (i j : Fin s) :
    standardIntVec (s := s) i ≠ -standardIntVec j := by
  intro h
  have hval := congrFun h i
  have h1 : standardIntVec (s := s) i i = 1 := by simp [standardIntVec]
  by_cases hij : i = j
  · subst j
    simp [standardIntVec] at hval
  · have h2 : standardIntVec (s := s) j i = 0 := by
      simp [standardIntVec, hij]
    simp [h1, h2] at hval

private lemma standardIntVec_sq_sum {s : ℕ} (i : Fin s) :
    ∑ j : Fin s, (standardIntVec i j : ℝ) ^ 2 = 1 := by
  simp [standardIntVec]

private def signedBasisVec {s : ℕ} : Fin s ⊕ Fin s → NonzeroIntVec s
  | Sum.inl i => ⟨standardIntVec i, standardIntVec_ne_zero i⟩
  | Sum.inr i => ⟨-standardIntVec i, neg_standardIntVec_ne_zero i⟩

private lemma signedBasisVec_injective {s : ℕ} :
    Function.Injective (signedBasisVec (s := s)) := by
  intro x y hxy
  cases x with
  | inl i =>
      cases y with
      | inl j =>
          have hv : standardIntVec (s := s) i = standardIntVec j := congrArg Subtype.val hxy
          exact congrArg Sum.inl (standardIntVec_injective hv)
      | inr j =>
          have hv : standardIntVec (s := s) i = -standardIntVec j := congrArg Subtype.val hxy
          exact absurd hv (standardIntVec_ne_neg_standardIntVec i j)
  | inr i =>
      cases y with
      | inl j =>
          have hv : -standardIntVec (s := s) i = standardIntVec j := congrArg Subtype.val hxy
          exact absurd hv.symm (standardIntVec_ne_neg_standardIntVec j i)
      | inr j =>
          have hv : -standardIntVec (s := s) i = -standardIntVec j := congrArg Subtype.val hxy
          have hstd : standardIntVec (s := s) i = standardIntVec j := neg_injective hv
          exact congrArg Sum.inr (standardIntVec_injective hstd)

private lemma signedBasisVec_sqNorm (s : ℕ) (x : Fin s ⊕ Fin s) :
    (scaledIdentityLattice s).sqNorm (signedBasisVec (s := s) x).1 =
      (767 / 1024 : ℝ) := by
  cases x with
  | inl i =>
      dsimp [signedBasisVec]
      rw [scaledIdentityLattice_sqNorm, standardIntVec_sq_sum, mul_one]
  | inr i =>
      dsimp [signedBasisVec]
      have hsum_neg : ∑ j : Fin s, ((-standardIntVec i) j : ℝ) ^ 2 =
          ∑ j : Fin s, (standardIntVec i j : ℝ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        have hneg : ((-standardIntVec i) j : ℝ) = -(standardIntVec i j : ℝ) := by
          simp
        rw [hneg, neg_sq]
      rw [scaledIdentityLattice_sqNorm, hsum_neg, standardIntVec_sq_sum, mul_one]

private noncomputable def signedBasisFinset (s : ℕ) : Finset (NonzeroIntVec s) := by
  classical
  exact Finset.univ.image (signedBasisVec (s := s))

private lemma signedBasisFinset_card (s : ℕ) :
    (signedBasisFinset s).card = 2 * s := by
  classical
  dsimp [signedBasisFinset]
  rw [Finset.card_image_of_injective Finset.univ signedBasisVec_injective]
  simp [Fintype.card_sum]
  omega

private lemma signedBasisFinset_sqNorm {s : ℕ} {x : NonzeroIntVec s}
    (hx : x ∈ signedBasisFinset s) :
    (scaledIdentityLattice s).sqNorm x.1 = (767 / 1024 : ℝ) := by
  classical
  dsimp [signedBasisFinset] at hx
  rw [Finset.mem_image] at hx
  obtain ⟨y, _hy, rfl⟩ := hx
  exact signedBasisVec_sqNorm s y

theorem counterexample_scaled_identity_refutes_fixed_j0 (j₀ : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ Λ : FullRankLattice s,
      HasMinSqNorm Λ (767 / 1024 : ℝ) ∧
      Λ.B = Real.sqrt (767 / 1024 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ) ∧
      1 / 3 ≤ thetaTail Λ ((2 : ℝ) ^ j₀ * Real.pi) := by
  let α : ℝ := (2 : ℝ) ^ j₀ * Real.pi
  have hα : 0 < α := by positivity
  let c : ℝ := 767 / 1024
  have hc : 0 < c := by norm_num [c]
  let e : ℝ := Real.exp (-α * c)
  have he : 0 < e := Real.exp_pos _
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 3 : ℝ) / (2 * e))
  let s : ℕ := max N 2
  have hs : 2 ≤ s := le_max_right _ _
  have hN_le : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_max_left N 2
  have hratio : (1 / 3 : ℝ) / (2 * e) < (s : ℝ) := lt_of_lt_of_le hN hN_le
  have h2e_pos : 0 < 2 * e := by positivity
  have hineq : (1 / 3 : ℝ) < 2 * (s : ℝ) * e := by
    rw [div_lt_iff₀ h2e_pos] at hratio
    nlinarith
  let Λ : FullRankLattice s := scaledIdentityLattice s
  have hmin : HasMinSqNorm Λ (767 / 1024 : ℝ) := scaledIdentityLattice_hasMinSqNorm s
  have hmin' : HasMinSqNorm Λ c := by simpa [c] using hmin
  have htot : Summable (fun n : Fin s → ℤ => Real.exp (-α * Λ.sqNorm n)) :=
    summable_thetaTotal Λ hα hc hmin'
  have hsum_f : Summable (fun n : NonzeroIntVec s => Real.exp (-α * Λ.sqNorm n.1)) :=
    summable_subtype_of_summable_nonneg (fun _ => Real.exp_nonneg _) htot
  have hsum_le := Summable.sum_le_tsum (signedBasisFinset s)
    (fun x _ => Real.exp_nonneg (-α * Λ.sqNorm x.1)) hsum_f
  have hconst : ∑ x ∈ signedBasisFinset s, Real.exp (-α * Λ.sqNorm x.1)
      = ((signedBasisFinset s).card : ℝ) * e := by
    calc ∑ x ∈ signedBasisFinset s, Real.exp (-α * Λ.sqNorm x.1)
        = ∑ x ∈ signedBasisFinset s, e := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [signedBasisFinset_sqNorm hx]
      _ = ((signedBasisFinset s).card : ℝ) * e := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [signedBasisFinset_card] at hconst
  have hcast : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
  rw [hcast] at hconst
  have hlow : 2 * (s : ℝ) * e ≤ thetaTail Λ α := by
    calc 2 * (s : ℝ) * e
        = ∑ x ∈ signedBasisFinset s, Real.exp (-α * Λ.sqNorm x.1) := hconst.symm
      _ ≤ thetaTail Λ α := by simpa [thetaTail] using hsum_le
  have htail : 1 / 3 ≤ thetaTail Λ α := le_of_lt (lt_of_lt_of_le hineq hlow)
  exact ⟨s, hs, Λ, hmin, rfl, htail⟩

/-! ### Anisotropic diagonal counterexample -/

noncomputable def anisotropicGram (s : ℕ) (M : ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.diagonal (fun i : Fin s => if i.val = 0 then (767 / 1024 : ℝ) else M)

private noncomputable def anisotropicLattice (s : ℕ) (M : ℝ) (hM : 0 < M) :
    FullRankLattice s :=
  { B := Matrix.diagonal (fun i : Fin s =>
      if i.val = 0 then Real.sqrt (767 / 1024 : ℝ) else Real.sqrt M)
    det_ne_zero := by
      rw [Matrix.det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      split_ifs with hi
      · exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 767 / 1024)).ne'
      · exact (Real.sqrt_pos.mpr hM).ne' }

private lemma anisotropicLattice_sqNorm {s : ℕ} (M : ℝ) (hM : 0 < M)
    (n : Fin s → ℤ) :
    (anisotropicLattice s M hM).sqNorm n =
      ∑ i : Fin s,
        (if i.val = 0 then (767 / 1024 : ℝ) else M) * (n i : ℝ) ^ 2 := by
  have hvec : ∀ i : Fin s, (anisotropicLattice s M hM).vec n i =
      (if i.val = 0 then Real.sqrt (767 / 1024 : ℝ) else Real.sqrt M) *
        (n i : ℝ) := by
    intro i
    dsimp [anisotropicLattice, FullRankLattice.vec]
    rw [mulVec_apply_sum]
    simp [Matrix.diagonal_apply]
  have hsq : ∀ i : Fin s,
      (if i.val = 0 then Real.sqrt (767 / 1024 : ℝ) else Real.sqrt M) ^ 2 =
        (if i.val = 0 then (767 / 1024 : ℝ) else M) := by
    intro i
    split_ifs with hi
    · exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 767 / 1024)
    · exact Real.sq_sqrt hM.le
  dsimp [FullRankLattice.sqNorm]
  simp_rw [hvec, mul_pow, hsq]

private lemma anisotropicGram_min {s : ℕ} (_hs : 2 ≤ s) {M : ℝ}
    (hM_ge : (767 / 1024 : ℝ) ≤ M) :
    ∀ n : Fin s → ℤ, n ≠ 0 →
      (767 / 1024 : ℝ) ≤ ∑ i : Fin s,
        (anisotropicGram s M) i i * (n i : ℝ) ^ 2 := by
  intro n hn
  have hdiag : ∀ i : Fin s, (anisotropicGram s M) i i =
      (if i.val = 0 then (767 / 1024 : ℝ) else M) := by
    intro i
    simp [anisotropicGram]
  simp_rw [hdiag]
  obtain ⟨j, hj⟩ : ∃ j : Fin s, n j ≠ 0 := by
    by_contra h
    have hall : ∀ j : Fin s, n j = 0 := by
      intro j
      by_contra hj
      exact h ⟨j, hj⟩
    exact hn (funext hall)
  have hsqj : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := int_cast_sq_ge_one hj
  have hM_nonneg : 0 ≤ M := le_trans (by norm_num) hM_ge
  have hterm : (767 / 1024 : ℝ) ≤
      (if j.val = 0 then (767 / 1024 : ℝ) else M) * (n j : ℝ) ^ 2 := by
    by_cases h0 : j.val = 0
    · have h0' : (if j.val = 0 then (767 / 1024 : ℝ) else M) =
          (767 / 1024 : ℝ) := by simp [h0]
      rw [h0']
      simpa using mul_le_mul_of_nonneg_left hsqj (by norm_num : (0 : ℝ) ≤ 767 / 1024)
    · have h0' : (if j.val = 0 then (767 / 1024 : ℝ) else M) = M := by simp [h0]
      rw [h0']
      have hmul := mul_le_mul_of_nonneg_left hsqj hM_nonneg
      nlinarith [hmul, hM_ge]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)),
      0 ≤ (if i.val = 0 then (767 / 1024 : ℝ) else M) * (n i : ℝ) ^ 2 := by
    intro i _
    by_cases h0 : i.val = 0
    · simp [h0]
      positivity
    · simp [h0]
      positivity
  have hsum_ge := Finset.single_le_sum hnonneg (Finset.mem_univ j)
  linarith

private lemma anisotropicLattice_hasMinSqNorm {s : ℕ} (hs : 2 ≤ s) (M : ℝ)
    (hM : 0 < M) (hM_ge : (767 / 1024 : ℝ) ≤ M) :
    HasMinSqNorm (anisotropicLattice s M hM) (767 / 1024 : ℝ) := by
  intro n hn
  rw [anisotropicLattice_sqNorm M hM n]
  have h := anisotropicGram_min hs hM_ge n hn
  simpa [anisotropicGram] using h

theorem counterexample_anisotropic_diag_dual_min_to_zero {s : ℕ} (hs : 2 ≤ s) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℝ, (767 / 1024 : ℝ) ≤ M ∧
      (∀ n : Fin s → ℤ, n ≠ 0 →
        (767 / 1024 : ℝ) ≤
          ∑ i : Fin s, (anisotropicGram s M) i i * (n i : ℝ) ^ 2) ∧
      (∃ u : Fin s → ℝ, (∑ i : Fin s, (u i) ^ 2 = 1) ∧
        (∑ i : Fin s, ((anisotropicGram s M) i i)⁻¹ * (u i) ^ 2 < ε)) ∧
      ∃ Λ : FullRankLattice s,
        HasMinSqNorm Λ (767 / 1024 : ℝ) ∧
        Λ.B = Matrix.diagonal (fun i : Fin s =>
          if i.val = 0 then Real.sqrt (767 / 1024 : ℝ) else Real.sqrt M) := by
  let M : ℝ := max (767 / 1024 : ℝ) (1 / ε) + 1
  have hM_ge : (767 / 1024 : ℝ) ≤ M := by
    have hmax : (767 / 1024 : ℝ) ≤ max (767 / 1024 : ℝ) (1 / ε) := le_max_left _ _
    dsimp [M]
    linarith
  have hM_gt_inv : (1 / ε : ℝ) < M := by
    have hmax : (1 / ε : ℝ) ≤ max (767 / 1024 : ℝ) (1 / ε) := le_max_right _ _
    dsimp [M]
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 767 / 1024) hM_ge
  let i1 : Fin s := ⟨1, by omega⟩
  let u : Fin s → ℝ := fun i => if i = i1 then 1 else 0
  have hu_sq : ∑ i : Fin s, (u i) ^ 2 = 1 := by
    simp [u]
  have hquad : ∑ i : Fin s, ((anisotropicGram s M) i i)⁻¹ * (u i) ^ 2 = M⁻¹ := by
    simp [u, i1, anisotropicGram]
  have hprod : (1 : ℝ) < M * ε := by
    have h := hM_gt_inv
    rw [div_lt_iff₀ hε] at h
    exact h
  have hM_inv_lt : M⁻¹ < ε := by
    calc M⁻¹ = M⁻¹ * 1 := by ring
      _ < M⁻¹ * (M * ε) := mul_lt_mul_of_pos_left hprod (inv_pos.mpr hMpos)
      _ = ε := by field_simp [hMpos.ne']
  have hquad_lt : ∑ i : Fin s, ((anisotropicGram s M) i i)⁻¹ * (u i) ^ 2 < ε := by
    rw [hquad]
    exact hM_inv_lt
  refine ⟨M, hM_ge, anisotropicGram_min hs hM_ge, ?_, ?_⟩
  · exact ⟨u, hu_sq, hquad_lt⟩
  · exact ⟨anisotropicLattice s M hMpos,
      anisotropicLattice_hasMinSqNorm hs M hMpos hM_ge, rfl⟩

/-! ### Radix-three half-integral cosets -/

def halfIntSubgroup (s : ℕ) : AddSubgroup (Fin s → ℝ) where
  carrier := {v | ∀ i : Fin s, ∃ k : ℤ, v i = (k : ℝ) / 2}
  zero_mem' := by
    intro i
    exact ⟨0, by norm_num⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨ka, hka⟩ := ha i
    obtain ⟨kb, hkb⟩ := hb i
    refine ⟨ka + kb, ?_⟩
    rw [Pi.add_apply, hka, hkb]
    push_cast
    ring
  neg_mem' := by
    intro a ha i
    obtain ⟨k, hk⟩ := ha i
    refine ⟨-k, ?_⟩
    rw [Pi.neg_apply, hk]
    push_cast
    ring

noncomputable def radix3CosetFinset (s : ℕ) (a : Fin s → ℝ) :
    Finset ((Fin s → ℝ) ⧸ halfIntSubgroup s) := by
  classical
  exact Finset.univ.image (fun r : Fin s → Fin 3 =>
    QuotientAddGroup.mk (s := halfIntSubgroup s)
      (fun i : Fin s => ((r i : Fin 3) + a i) / 3))

private lemma radix3_half_integral_injective {s : ℕ} (a : Fin s → ℝ)
    {r₁ r₂ : Fin s → Fin 3}
    (hdiff : ∀ i : Fin s, ∃ m : ℤ,
      (((r₁ i : Fin 3) : ℝ) + a i) / 3 -
        (((r₂ i : Fin 3) : ℝ) + a i) / 3 = (m : ℝ) / 2) :
    r₁ = r₂ := by
  funext i
  obtain ⟨m, hm⟩ := hdiff i
  let d : ℤ := ((r₁ i).val : ℤ) - ((r₂ i).val : ℤ)
  have hreal : (d : ℝ) / 3 = (m : ℝ) / 2 := by
    calc (d : ℝ) / 3
        = (((r₁ i : Fin 3) : ℝ) + a i) / 3 -
            (((r₂ i : Fin 3) : ℝ) + a i) / 3 := by
          dsimp [d]
          push_cast
          ring
      _ = (m : ℝ) / 2 := hm
  have h6 : 2 * (d : ℝ) = 3 * (m : ℝ) := by
    have h := hreal
    field_simp at h
    linarith
  have hInt : 2 * d = 3 * m := by exact_mod_cast h6
  have h1 : (r₁ i).val < 3 := (r₁ i).isLt
  have h2 : (r₂ i).val < 3 := (r₂ i).isLt
  have hbounds : -2 ≤ d ∧ d ≤ 2 := by
    constructor <;> dsimp [d] <;> omega
  have hd0 : d = 0 := by
    have hcases : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hcases with h | h | h | h | h
    · rw [h] at hInt; omega
    · rw [h] at hInt; omega
    · exact h
    · rw [h] at hInt; omega
    · rw [h] at hInt; omega
  have hval : (r₁ i).val = (r₂ i).val := by
    dsimp [d] at hd0
    omega
  exact Fin.ext hval

private lemma radix3CosetFinset_card {s : ℕ} (a : Fin s → ℝ) :
    (radix3CosetFinset s a).card = 3 ^ s := by
  classical
  have hinj : Function.Injective (fun r : Fin s → Fin 3 =>
      QuotientAddGroup.mk (s := halfIntSubgroup s)
        (fun i : Fin s => ((r i : Fin 3) + a i) / 3)) := by
    intro r₁ r₂ hr
    apply radix3_half_integral_injective a
    intro i
    have hmem : - (fun j : Fin s => (((r₁ j : Fin 3) : ℝ) + a j) / 3) +
        (fun j : Fin s => (((r₂ j : Fin 3) : ℝ) + a j) / 3) ∈ halfIntSubgroup s :=
      (QuotientAddGroup.eq).mp hr
    obtain ⟨k, hk⟩ := hmem i
    refine ⟨-k, ?_⟩
    dsimp at hk
    push_cast
    linarith
  dsimp [radix3CosetFinset]
  rw [Finset.card_image_of_injective Finset.univ hinj]
  simp

theorem counterexample_radix3_half_integral_cosets {s : ℕ} (_hs : 1 ≤ s)
    (a : Fin s → ℝ) (_ha : ∀ i : Fin s, ∃ k : ℤ, 2 * a i = (k : ℝ)) :
    (∀ r₁ r₂ : Fin s → Fin 3,
      (∀ i : Fin s, ∃ m : ℤ,
        (((r₁ i : Fin 3) : ℝ) + a i) / 3 -
          (((r₂ i : Fin 3) : ℝ) + a i) / 3 = (m : ℝ) / 2) →
      r₁ = r₂) ∧
    (radix3CosetFinset s a).card = 3 ^ s :=
  ⟨fun _r₁ _r₂ h => radix3_half_integral_injective a h,
    radix3CosetFinset_card a⟩

end

end DelsarteThetaTailLean4
