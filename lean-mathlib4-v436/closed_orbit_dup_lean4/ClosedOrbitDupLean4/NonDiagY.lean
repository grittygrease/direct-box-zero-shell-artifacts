module
public import Mathlib

@[expose] public section

open scoped BigOperators Matrix
open MeasureTheory Metric

namespace ClosedOrbitDupLean4.NonDiagY

/-- The minimum squared-norm constant `c = 767 / 1024 = 3/4 - 2^(-10)`. -/
noncomputable def cMin : ℝ := 767 / 1024

lemma cMin_pos : 0 < cMin := by unfold cMin; norm_num

lemma cMin_lt_one : cMin < 1 := by unfold cMin; norm_num

/-- Unimodular sheared Gram matrix family `Y_t = [[1, t], [t, t^2 + 1]]`. -/
def shearY (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, t; t, t ^ 2 + 1]

/-- Unimodular shear basis-change matrix `U_t = [[1, t], [0, 1]] ∈ SL_2(ℤ)`. -/
def shearU (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, t; 0, 1]

/-- Inverse of `shearU t`. -/
def shearUInv (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, -t; 0, 1]

/-- Real version of `shearY t`. -/
noncomputable def shearYR (t : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), (t : ℝ); (t : ℝ), (t : ℝ) ^ 2 + 1]

/-- Exact inverse of `shearYR t` (`det = 1`). -/
noncomputable def shearYRInv (t : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(t : ℝ) ^ 2 + 1, -(t : ℝ); -(t : ℝ), (1 : ℝ)]

/-- Integer quadratic form `nᵀ Y n`. -/
def quadFormZ (Y : Matrix (Fin 2) (Fin 2) ℤ) (n : Fin 2 → ℤ) : ℤ :=
  ∑ i : Fin 2, ∑ j : Fin 2, n i * Y i j * n j

/-- Real quadratic form `xᵀ Y x`. -/
noncomputable def quadFormR (Y : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, x i * Y i j * x j

/-- Unimodular minimal vector `v_t = (-t, 1)` achieving `v_tᵀ Y_t v_t = 1`. -/
def minVec (t : ℤ) : Fin 2 → ℤ := ![-t, 1]

/-- Maximum diagonal entry `D_Y = max(Y_00, Y_11)` for `s = 2`. -/
def diagMax (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := max (Y 0 0) (Y 1 1)

theorem shearY_isSymm (t : ℤ) : (shearY t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearY]

theorem shearY_det (t : ℤ) : (shearY t).det = 1 := by
  simp [shearY, Matrix.det_fin_two]
  ring

theorem shearU_det (t : ℤ) : (shearU t).det = 1 := by
  simp [shearU, Matrix.det_fin_two]

theorem shearU_mul_inv (t : ℤ) : shearU t * shearUInv t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearU, shearUInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact unimodular factorization `Y_t = U_tᵀ * I_2 * U_t`. -/
theorem shearY_eq_transpose_mul (t : ℤ) : shearY t = (shearU t)ᵀ * shearU t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearY, shearU, Matrix.mul_apply, Fin.sum_univ_two, sq]

theorem shearYR_mul_inv (t : ℤ) : shearYR t * shearYRInv t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearYR, shearYRInv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quadFormZ_shearY (t : ℤ) (n : Fin 2 → ℤ) :
    quadFormZ (shearY t) n = (n 0 + t * n 1) ^ 2 + n 1 ^ 2 := by
  simp [quadFormZ, shearY, Fin.sum_univ_two]
  ring

/-- `Y_t` is strictly positive definite over `ℝ`. -/
theorem shearYR_posDef (t : ℤ) (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < quadFormR (shearYR t) x := by
  have hq : quadFormR (shearYR t) x = (x 0 + (t : ℝ) * x 1) ^ 2 + x 1 ^ 2 := by
    simp [quadFormR, shearYR, Fin.sum_univ_two]
    ring
  rw [hq]
  by_contra hle
  push Not at hle
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + (t : ℝ) * x 1), sq_nonneg (x 1)]
  have h0 : x 0 = 0 := by rw [h1] at hle; nlinarith [sq_nonneg (x 0)]
  apply hx
  funext i
  fin_cases i <;> assumption

/-- Every nonzero integer vector satisfies `nᵀ Y_t n ≥ 1 > 767/1024`. -/
theorem shearY_min_sq_norm_ge_one (t : ℤ) (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    1 ≤ quadFormZ (shearY t) n := by
  rw [quadFormZ_shearY]
  by_cases h1 : n 1 = 0
  · have h0 : n 0 ≠ 0 := by
      intro h0
      apply hn
      funext i
      fin_cases i <;> assumption
    rw [h1]
    have hsq : 1 ≤ n 0 ^ 2 := by
      have : 1 ≤ |n 0| := by
        have := abs_pos.mpr h0
        omega
      nlinarith [sq_abs (n 0)]
    linarith
  · have hsq : 1 ≤ n 1 ^ 2 := by
      have : 1 ≤ |n 1| := by
        have := abs_pos.mpr h1
        omega
      nlinarith [sq_abs (n 1)]
    nlinarith [sq_nonneg (n 0 + t * n 1)]

theorem shearY_min_sq_norm_ge_cMin (t : ℤ) (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    cMin ≤ (quadFormZ (shearY t) n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (quadFormZ (shearY t) n : ℝ) := by
    exact_mod_cast shearY_min_sq_norm_ge_one t n hn
  linarith [cMin_lt_one]

/-- The diagonal maximum grows quadratically: `D_Y(Y_t) = t^2 + 1`. -/
theorem diagMax_shearY (t : ℤ) : diagMax (shearY t) = t ^ 2 + 1 := by
  simp [diagMax, shearY]
  nlinarith

/-- The minimal vector `v_t = (-t, 1)` attains `v_tᵀ Y_t v_t = 1` for every `t`. -/
theorem minVec_quadForm_eq_one (t : ℤ) : quadFormZ (shearY t) (minVec t) = 1 := by
  rw [quadFormZ_shearY]
  simp [minVec]

theorem minVec_ne_zero (t : ℤ) : minVec t ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [minVec] at h1

/-- Refutation of `D_Y`-independent raw-coordinate Laurent degree:
for any desired degree bound `D`, there exists a unimodular SPD `Y` with
`min_{n≠0} nᵀ Y n ≥ 767/1024` and a minimal vector `v` with `vᵀ Y v = 1` whose
coordinate `|v_0|` and coordinate sum `|v_0 + v_1|` both exceed `D`. -/
theorem raw_coordinate_degree_blows_up (D : ℕ) :
    ∃ (t : ℤ) (v : Fin 2 → ℤ),
      (shearY t).IsSymm ∧
      (shearY t).det = 1 ∧
      (∀ n : Fin 2 → ℤ, n ≠ 0 → cMin ≤ (quadFormZ (shearY t) n : ℝ)) ∧
      v ≠ 0 ∧
      quadFormZ (shearY t) v = 1 ∧
      (D : ℤ) < |v 0| ∧
      (D : ℤ) < |v 0 + v 1| ∧
      diagMax (shearY t) = t ^ 2 + 1 := by
  refine ⟨(D : ℤ) + 2, minVec ((D : ℤ) + 2), shearY_isSymm _, shearY_det _,
    shearY_min_sq_norm_ge_cMin _, minVec_ne_zero _, minVec_quadForm_eq_one _, ?_, ?_,
    diagMax_shearY _⟩
  · simp [minVec]
    rw [abs_of_neg (by omega)]; omega
  · simp [minVec]
    rw [abs_of_neg (by omega)]; omega

/-- Dual quadratic form Cauchy–Schwarz for `shearYR t`:
`(wᵀ x)^2 ≤ (wᵀ Y_t⁻¹ w) * (xᵀ Y_t x)`. -/
theorem shearY_dual_cauchy_schwarz (t : ℤ) (w x : Fin 2 → ℝ) :
    (w 0 * x 0 + w 1 * x 1) ^ 2 ≤
      quadFormR (shearYRInv t) w * quadFormR (shearYR t) x := by
  have h1 : quadFormR (shearYRInv t) w = (w 0 * (t : ℝ) - w 1) ^ 2 + w 0 ^ 2 := by
    simp [quadFormR, shearYRInv, Fin.sum_univ_two]
    ring
  have h2 : quadFormR (shearYR t) x = (x 0 + (t : ℝ) * x 1) ^ 2 + x 1 ^ 2 := by
    simp [quadFormR, shearYR, Fin.sum_univ_two]
    ring
  rw [h1, h2]
  have hid :
      ((w 0 * (t : ℝ) - w 1) ^ 2 + w 0 ^ 2) * ((x 0 + (t : ℝ) * x 1) ^ 2 + x 1 ^ 2) -
        (w 0 * x 0 + w 1 * x 1) ^ 2 =
      ((w 0 * (t : ℝ) - w 1) * (x 0 + (t : ℝ) * x 1) + w 0 * x 1) ^ 2 := by ring
  nlinarith [hid, sq_nonneg ((w 0 * (t : ℝ) - w 1) * (x 0 + (t : ℝ) * x 1) + w 0 * x 1)]

/-- Unreduced direction `w = (1, 0)` has dual norm `wᵀ Y_t⁻¹ w = t^2 + 1 = D_Y`. -/
theorem unreduced_dual_norm_eq_diagMax (t : ℤ) :
    quadFormR (shearYRInv t) ![1, 0] = (t : ℝ) ^ 2 + 1 := by
  simp [quadFormR, shearYRInv, Fin.sum_univ_two]

/-- Reduced dual direction `w = (1, t)` has dual norm `wᵀ Y_t⁻¹ w = 1`, independent of `t` and `D_Y`! -/
theorem reduced_dual_norm_eq_one (t : ℤ) :
    quadFormR (shearYRInv t) ![1, (t : ℝ)] = 1 := by
  simp [quadFormR, shearYRInv, Fin.sum_univ_two]
  ring

/-- **Direction-independent ball-packing bound (Blichfeldt/Minkowski volume argument):**
for ANY dimension `s ≥ 1`, ANY finite set `S` of points in `EuclideanSpace ℝ (Fin s)`
lying in `closedBall 0 R` with pairwise distance at least `2 * r` (`r > 0`),
`|S| * r^s ≤ (R + r)^s`.
Applied to `B n` for a lattice with `min_{n≠0} nᵀ Y n ≥ 767/1024`, setting `r = √(767/1024) / 2`
yields a shell cardinality bound completely independent of `D_Y`. -/
theorem packing_card_bound {s : ℕ} (hs : 0 < s) (S : Finset (EuclideanSpace ℝ (Fin s)))
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hin : ∀ x ∈ S, ‖x‖ ≤ R)
    (hsep : Set.Pairwise (S : Set (EuclideanSpace ℝ (Fin s))) (fun x y => 2 * r ≤ dist x y)) :
    (S.card : ℝ) * r ^ s ≤ (R + r) ^ s := by
  have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin s))) (fun x => ball x r) := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    have hd := hsep hx hy hxy
    linarith
  have hsub : (⋃ x ∈ S, ball x r) ⊆ ball (0 : EuclideanSpace ℝ (Fin s)) (R + r) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
    rw [mem_ball_zero_iff]
    have h1 : dist z x < r := mem_ball.mp hzx
    have h2 : ‖x‖ ≤ R := hin x hx
    calc ‖z‖ = dist z 0 := (dist_zero_right z).symm
      _ ≤ dist z x + dist x 0 := dist_triangle z x 0
      _ = dist z x + ‖x‖ := by rw [dist_zero_right]
      _ < r + R := by linarith
      _ = R + r := by ring
  have hmeas_eq :
      volume (⋃ x ∈ S, ball x r) = ∑ x ∈ S, volume (ball x r) := by
    exact measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
  have hle : volume (⋃ x ∈ S, ball x r) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin s)) (R + r)) :=
    measure_mono hsub
  rw [hmeas_eq] at hle
  have hvol_ball : ∀ (c : EuclideanSpace ℝ (Fin s)) (ρ : ℝ), 0 ≤ ρ →
      volume (ball c ρ) = ENNReal.ofReal (ρ ^ s) * volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) := by
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    intro c ρ hρ
    rw [EuclideanSpace.volume_ball]
    have hcard : Fintype.card (Fin s) = s := Fintype.card_fin s
    rw [hcard]
    have h1 := EuclideanSpace.volume_ball (x := (0 : EuclideanSpace ℝ (Fin s))) (r := (1 : ℝ))
    rw [hcard] at h1
    rw [h1]
    simp [ENNReal.ofReal_pow hρ]
  have hsum :
      (∑ x ∈ S, volume (ball x r)) =
        (S.card : ENNReal) * (ENNReal.ofReal (r ^ s) * volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1)) := by
    rw [Finset.sum_congr rfl (fun x _ => hvol_ball x r hr.le)]
    simp [Finset.sum_const]
  rw [hsum, hvol_ball 0 (R + r) (by linarith)] at hle
  have hunit_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) := by
    exact Metric.measure_ball_pos volume 0 one_pos
  have hunit_ne_top : volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) ≠ ⊤ := by
    exact (Metric.isBounded_ball.measure_lt_top).ne
  have hunit_ne_zero : volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) ≠ 0 := hunit_pos.ne'
  have hcancel : (S.card : ENNReal) * ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal ((R + r) ^ s) := by
    have hmul :
        volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) *
            ((S.card : ENNReal) * ENNReal.ofReal (r ^ s)) ≤
          volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) * ENNReal.ofReal ((R + r) ^ s) := by
      calc volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) *
              ((S.card : ENNReal) * ENNReal.ofReal (r ^ s))
          = (S.card : ENNReal) * (ENNReal.ofReal (r ^ s) *
              volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1)) := by ring
        _ ≤ ENNReal.ofReal ((R + r) ^ s) * volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) := hle
        _ = volume (ball (0 : EuclideanSpace ℝ (Fin s)) 1) * ENNReal.ofReal ((R + r) ^ s) := by ring
    exact (ENNReal.mul_le_mul_iff_right hunit_ne_zero hunit_ne_top).mp hmul
  have hcast : ENNReal.ofReal ((S.card : ℝ) * r ^ s) ≤ ENNReal.ofReal ((R + r) ^ s) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact hcancel
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcast

/-- Specialization of `packing_card_bound` to `r = √(767/1024) / 2` (independent of `D_Y`). -/
theorem shell_card_bound_cMin {s : ℕ} (hs : 0 < s) (S : Finset (EuclideanSpace ℝ (Fin s)))
    {R : ℝ} (hR : 0 ≤ R)
    (hin : ∀ x ∈ S, ‖x‖ ≤ R)
    (hsep : Set.Pairwise (S : Set (EuclideanSpace ℝ (Fin s))) (fun x y => Real.sqrt cMin ≤ dist x y)) :
    (S.card : ℝ) * (Real.sqrt cMin / 2) ^ s ≤ (R + Real.sqrt cMin / 2) ^ s := by
  have hr : 0 < Real.sqrt cMin / 2 := by
    have := Real.sqrt_pos.mpr cMin_pos
    linarith
  apply packing_card_bound hs S hR hr hin
  intro x hx y hy hxy
  have := hsep hx hy hxy
  linarith

#print axioms shearY_min_sq_norm_ge_cMin
#print axioms shearY_eq_transpose_mul
#print axioms raw_coordinate_degree_blows_up
#print axioms shearY_dual_cauchy_schwarz
#print axioms unreduced_dual_norm_eq_diagMax
#print axioms reduced_dual_norm_eq_one
#print axioms packing_card_bound
#print axioms shell_card_bound_cMin

end ClosedOrbitDupLean4.NonDiagY
