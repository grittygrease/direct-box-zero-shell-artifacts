import SiegelGeomP1.SiegelPerturbation

/-!
# Exact rounding bounds for `MobiusCancellation`

This module constructs concrete rounding maps for the finite-precision
hypotheses of `SiegelGeomP1.MobiusCancellation`:

* `dyadicFloatRound`: relative dyadic rounding with unit roundoff `2^{-P}`,
  inhabiting `ScalarRounding (floatU P)`.
* `fixedPointRound`: absolute fixed-point rounding on the grid
  `(ℤ · 2^{-P}) + i (ℤ · 2^{-P})`, exact on grid additions, with explicit
  matrix multiply-add error bounds for `siegelN` and `siegelM` that feed
  directly into `peval_cancellation_bound` and `mobius_precision_sufficient`.
-/

namespace SiegelGeomP1
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder


noncomputable def dyadicStep (P : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (Int.floor (Real.logb 2 |x|) - (P : ℤ))

noncomputable def dyadicRoundReal (P : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    (Int.floor (x / dyadicStep P x) : ℝ) * dyadicStep P x

noncomputable def dyadicFloatRound (P : ℕ) (z : ℂ) : ℂ :=
  ⟨dyadicRoundReal P z.re, dyadicRoundReal P z.im⟩

lemma complex_ofReal_add_mul_I (a b : ℝ) :
    (a : ℂ) + (b : ℂ) * Complex.I = ⟨a, b⟩ := by
  apply Complex.ext <;> simp

lemma dyadicStep_pos (P : ℕ) (x : ℝ) : 0 < dyadicStep P x := by
  unfold dyadicStep
  exact zpow_pos (by norm_num : (0 : ℝ) < 2) _

lemma dyadicStep_le_mul {P : ℕ} {x : ℝ} (hx : x ≠ 0) :
    dyadicStep P x ≤ (2 : ℝ) ^ (-(P : ℤ)) * |x| := by
  let e : ℤ := Int.floor (Real.logb 2 |x|)
  have hxabs : 0 < |x| := abs_pos.mpr hx
  have hfloor : (e : ℝ) ≤ Real.logb 2 |x| := by
    dsimp [e]
    exact Int.floor_le _
  have hpow : (2 : ℝ) ^ e ≤ |x| := by
    have h1 : (2 : ℝ) ^ (e : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 |x|) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfloor
    rwa [Real.rpow_intCast,
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hxabs] at h1
  have hstep_eq : dyadicStep P x = (2 : ℝ) ^ e * (2 : ℝ) ^ (-(P : ℤ)) := by
    dsimp [dyadicStep, e]
    rw [show Int.floor (Real.logb 2 |x|) - (P : ℤ) =
        Int.floor (Real.logb 2 |x|) + (-(P : ℤ)) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-(P : ℤ)) := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  calc
    dyadicStep P x = (2 : ℝ) ^ e * (2 : ℝ) ^ (-(P : ℤ)) := hstep_eq
    _ ≤ |x| * (2 : ℝ) ^ (-(P : ℤ)) := mul_le_mul_of_nonneg_right hpow hnonneg
    _ = (2 : ℝ) ^ (-(P : ℤ)) * |x| := mul_comm _ _

lemma dyadicRoundReal_err (P : ℕ) (x : ℝ) :
    |dyadicRoundReal P x - x| ≤ (2 : ℝ) ^ (-(P : ℤ)) * |x| := by
  by_cases hx : x = 0
  · simp [dyadicRoundReal, hx]
  · let δ := dyadicStep P x
    let y := x / δ
    have hδpos : 0 < δ := dyadicStep_pos P x
    have hδle : δ ≤ (2 : ℝ) ^ (-(P : ℤ)) * |x| := dyadicStep_le_mul hx
    have hlo : (Int.floor y : ℝ) * δ ≤ x := by
      have h := Int.floor_le y
      have hm := mul_le_mul_of_nonneg_right h hδpos.le
      have hyx : y * δ = x := by
        dsimp [y]
        field_simp [hδpos.ne']
      rwa [hyx] at hm
    have hhi : x < (Int.floor y : ℝ) * δ + δ := by
      have h := Int.lt_floor_add_one y
      have hm := mul_lt_mul_of_pos_right h hδpos
      have hyx : y * δ = x := by
        dsimp [y]
        field_simp [hδpos.ne']
      rw [hyx, add_mul, one_mul] at hm
      exact hm
    have hround : dyadicRoundReal P x = (Int.floor y : ℝ) * δ := by
      dsimp [dyadicRoundReal, δ, y]
      rw [ite_eq_right hx]
    rw [hround]
    have habs : |(Int.floor y : ℝ) * δ - x| = x - (Int.floor y : ℝ) * δ := by
      rw [abs_of_nonpos]
      · ring
      · linarith [hlo]
    rw [habs]
    linarith [hhi, hδle]

lemma dyadicRoundReal_exists_rat (P : ℕ) (x : ℝ) :
    ∃ q : ℚ, dyadicRoundReal P x = (q : ℝ) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [dyadicRoundReal, hx]⟩
  · let e : ℤ := Int.floor (Real.logb 2 |x|)
    let δ : ℝ := (2 : ℝ) ^ (e - (P : ℤ))
    let q : ℚ := (Int.floor (x / δ) : ℚ) * (2 : ℚ) ^ (e - (P : ℤ))
    refine ⟨q, ?_⟩
    have hδ : dyadicStep P x = δ := rfl
    have hqcast : (q : ℝ) = (Int.floor (x / δ) : ℝ) * δ := by
      dsimp [q]
      rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_zpow]
      have h2 : (((2 : ℚ) : ℝ) = (2 : ℝ)) := by norm_num
      rw [h2]
    dsimp [dyadicRoundReal]
    rw [ite_eq_right hx, hδ]
    exact hqcast.symm

lemma dyadicRoundReal_exists_int_zpow (P : ℕ) (x : ℝ) :
    ∃ m k : ℤ, dyadicRoundReal P x = (m : ℝ) * (2 : ℝ) ^ k := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [dyadicRoundReal, hx]⟩
  · refine ⟨Int.floor (x / dyadicStep P x),
      Int.floor (Real.logb 2 |x|) - (P : ℤ), ?_⟩
    simp [dyadicRoundReal, hx, dyadicStep]

lemma dyadicFloatRound_exists_rat (P : ℕ) (z : ℂ) :
    ∃ a b : ℚ, dyadicFloatRound P z = (a : ℂ) + (b : ℂ) * Complex.I := by
  obtain ⟨a, ha⟩ := dyadicRoundReal_exists_rat P z.re
  obtain ⟨b, hb⟩ := dyadicRoundReal_exists_rat P z.im
  refine ⟨a, b, ?_⟩
  apply Complex.ext
  · simp [dyadicFloatRound, ha]
  · simp [dyadicFloatRound, hb]

lemma dyadicFloatRound_exists_int_zpow (P : ℕ) (z : ℂ) :
    ∃ m₁ m₂ k₁ k₂ : ℤ,
      dyadicFloatRound P z =
        (((m₁ : ℝ) * (2 : ℝ) ^ k₁ : ℝ) : ℂ) +
          (((m₂ : ℝ) * (2 : ℝ) ^ k₂ : ℝ) : ℂ) * Complex.I := by
  obtain ⟨m₁, k₁, h₁⟩ := dyadicRoundReal_exists_int_zpow P z.re
  obtain ⟨m₂, k₂, h₂⟩ := dyadicRoundReal_exists_int_zpow P z.im
  refine ⟨m₁, m₂, k₁, k₂, ?_⟩
  have hz : dyadicFloatRound P z =
      ⟨(m₁ : ℝ) * (2 : ℝ) ^ k₁, (m₂ : ℝ) * (2 : ℝ) ^ k₂⟩ := by
    apply Complex.ext <;> simp [dyadicFloatRound, h₁, h₂]
  refine hz.trans ?_
  exact (complex_ofReal_add_mul_I
    ((m₁ : ℝ) * (2 : ℝ) ^ k₁) ((m₂ : ℝ) * (2 : ℝ) ^ k₂)).symm

lemma dyadicFloatRound_err (P : ℕ) (z : ℂ) :
    ‖dyadicFloatRound P z - z‖ ≤ (2 : ℝ) ^ (-(P : ℤ)) * ‖z‖ := by
  let c : ℝ := (2 : ℝ) ^ (-(P : ℤ))
  have hc0 : 0 ≤ c := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  let rx := dyadicRoundReal P z.re
  let ry := dyadicRoundReal P z.im
  have hx := dyadicRoundReal_err P z.re
  have hy := dyadicRoundReal_err P z.im
  have hx2 : (rx - z.re) ^ 2 ≤ c ^ 2 * z.re ^ 2 := by
    calc
      (rx - z.re) ^ 2 = |rx - z.re| ^ 2 := by rw [sq_abs]
      _ ≤ (c * |z.re|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = c ^ 2 * z.re ^ 2 := by rw [mul_pow, sq_abs]
  have hy2 : (ry - z.im) ^ 2 ≤ c ^ 2 * z.im ^ 2 := by
    calc
      (ry - z.im) ^ 2 = |ry - z.im| ^ 2 := by rw [sq_abs]
      _ ≤ (c * |z.im|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      _ = c ^ 2 * z.im ^ 2 := by rw [mul_pow, sq_abs]
  have hnorm_sq : ‖dyadicFloatRound P z - z‖ ^ 2 = (rx - z.re) ^ 2 + (ry - z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    change Complex.normSq { re := rx - z.re, im := ry - z.im } = _
    rw [Complex.normSq_apply]
    ring
  have hzsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_apply]
    ring
  have hsq : ‖dyadicFloatRound P z - z‖ ^ 2 ≤ (c * ‖z‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hzsq]
    calc
      (rx - z.re) ^ 2 + (ry - z.im) ^ 2 ≤ c ^ 2 * z.re ^ 2 + c ^ 2 * z.im ^ 2 :=
        add_le_add hx2 hy2
      _ = c ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
  have hle := sq_le_sq.mp hsq
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hc0 (norm_nonneg _)),
    c] using hle

noncomputable def dyadicScalarRounding (P : ℕ) : ScalarRounding (floatU P) where
  fl_add a b := dyadicFloatRound P (a + b)
  fl_mul a b := dyadicFloatRound P (a * b)
  h_add a b := dyadicFloatRound_err P (a + b)
  h_mul a b := dyadicFloatRound_err P (a * b)



noncomputable def fixedScale (P : ℕ) : ℝ := (2 : ℝ) ^ (-(P : ℤ))

lemma fixedScale_pos (P : ℕ) : 0 < fixedScale P := by
  unfold fixedScale
  exact zpow_pos (by norm_num : (0 : ℝ) < 2) _

noncomputable def fixedRoundReal (P : ℕ) (x : ℝ) : ℝ :=
  (round (x / fixedScale P) : ℝ) * fixedScale P

noncomputable def fixedPointRound (P : ℕ) (z : ℂ) : ℂ :=
  ⟨fixedRoundReal P z.re, fixedRoundReal P z.im⟩

lemma fixedRoundReal_err (P : ℕ) (x : ℝ) :
    |fixedRoundReal P x - x| ≤ fixedScale P / 2 := by
  let y := x / fixedScale P
  have hδpos : 0 < fixedScale P := fixedScale_pos P
  have hround : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
  have hx : x = y * fixedScale P := by
    dsimp [y]
    field_simp [hδpos.ne']
  have hEq : fixedRoundReal P x - x = -((y - (round y : ℝ)) * fixedScale P) := by
    change (round y : ℝ) * fixedScale P - x = _
    rw [hx]
    ring
  rw [hEq, abs_neg, abs_mul, abs_of_pos hδpos]
  calc
    |y - (round y : ℝ)| * fixedScale P ≤ (1 / 2) * fixedScale P :=
      mul_le_mul_of_nonneg_right hround hδpos.le
    _ = fixedScale P / 2 := by ring

lemma sqrt_two_div_two_le_one : Real.sqrt 2 / 2 ≤ 1 := by
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma fixedPointRound_err_sqrt (P : ℕ) (z : ℂ) :
    ‖fixedPointRound P z - z‖ ≤ (Real.sqrt 2 / 2) * fixedScale P := by
  let δ := fixedScale P
  have hδpos : 0 < δ := fixedScale_pos P
  let dx := fixedRoundReal P z.re - z.re
  let dy := fixedRoundReal P z.im - z.im
  have hx := fixedRoundReal_err P z.re
  have hy := fixedRoundReal_err P z.im
  have hx2 : dx ^ 2 ≤ (δ / 2) ^ 2 := by
    calc
      dx ^ 2 = |dx| ^ 2 := by rw [sq_abs]
      _ ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 : dy ^ 2 ≤ (δ / 2) ^ 2 := by
    calc
      dy ^ 2 = |dy| ^ 2 := by rw [sq_abs]
      _ ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hnorm_sq : ‖fixedPointRound P z - z‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    change Complex.normSq { re := dx, im := dy } = _
    rw [Complex.normSq_apply]
    ring
  have hsq : ‖fixedPointRound P z - z‖ ^ 2 ≤
      ((Real.sqrt 2 / 2) * δ) ^ 2 := by
    rw [hnorm_sq]
    calc
      dx ^ 2 + dy ^ 2 ≤ (δ / 2) ^ 2 + (δ / 2) ^ 2 := add_le_add hx2 hy2
      _ = ((Real.sqrt 2 / 2) * δ) ^ 2 := by
            have hsq : ((Real.sqrt 2 / 2) * δ) ^ 2 = δ ^ 2 / 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
              ring
            rw [hsq]
            ring
  have hle := sq_le_sq.mp hsq
  have hr0 : 0 ≤ Real.sqrt 2 / 2 * δ :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg 2) (by norm_num)) hδpos.le
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr0] using hle

lemma fixedPointRound_err_le_scale (P : ℕ) (z : ℂ) :
    ‖fixedPointRound P z - z‖ ≤ fixedScale P := by
  have h1 := fixedPointRound_err_sqrt P z
  have h2 : (Real.sqrt 2 / 2) * fixedScale P ≤ fixedScale P := by
    simpa using mul_le_mul_of_nonneg_right sqrt_two_div_two_le_one
      (fixedScale_pos P).le
  exact h1.trans h2

lemma fixedPointRound_err (P : ℕ) (z : ℂ) :
    ‖fixedPointRound P z - z‖ ≤ (Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ)) ∧
    (Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ)) ≤ (2 : ℝ) ^ (-(P : ℤ)) := by
  constructor
  · simpa [fixedScale] using fixedPointRound_err_sqrt P z
  · have h := mul_le_mul_of_nonneg_right sqrt_two_div_two_le_one
      (fixedScale_pos P).le
    simpa [fixedScale] using h

def IsFixedPointGrid (P : ℕ) (z : ℂ) : Prop :=
  ∃ m n : ℤ, z.re = (m : ℝ) * fixedScale P ∧ z.im = (n : ℝ) * fixedScale P

lemma fixedPointRound_isGrid (P : ℕ) (z : ℂ) :
    IsFixedPointGrid P (fixedPointRound P z) := by
  refine ⟨round (z.re / fixedScale P), round (z.im / fixedScale P), ?_, ?_⟩
  · change (round (z.re / fixedScale P) : ℝ) * fixedScale P =
      (round (z.re / fixedScale P) : ℝ) * fixedScale P
    rfl
  · change (round (z.im / fixedScale P) : ℝ) * fixedScale P =
      (round (z.im / fixedScale P) : ℝ) * fixedScale P
    rfl

lemma fixedPointRound_exists_int (P : ℕ) (z : ℂ) :
    ∃ m n : ℤ, fixedPointRound P z =
      (((m : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) : ℝ) : ℂ) +
        (((n : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) : ℝ) : ℂ) * Complex.I := by
  let m : ℤ := round (z.re / fixedScale P)
  let n : ℤ := round (z.im / fixedScale P)
  refine ⟨m, n, ?_⟩
  have hre : fixedRoundReal P z.re = (m : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) := by
    dsimp [fixedRoundReal, m, fixedScale]
  have him : fixedRoundReal P z.im = (n : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) := by
    dsimp [fixedRoundReal, n, fixedScale]
  have hz : fixedPointRound P z =
      ⟨(m : ℝ) * (2 : ℝ) ^ (-(P : ℤ)), (n : ℝ) * (2 : ℝ) ^ (-(P : ℤ))⟩ := by
    apply Complex.ext
    · exact hre
    · exact him
  refine hz.trans ?_
  exact (complex_ofReal_add_mul_I
    ((m : ℝ) * (2 : ℝ) ^ (-(P : ℤ)))
    ((n : ℝ) * (2 : ℝ) ^ (-(P : ℤ)))).symm

lemma isFixedPointGrid_zero (P : ℕ) : IsFixedPointGrid P 0 := by
  refine ⟨0, 0, ?_, ?_⟩ <;> simp

lemma isFixedPointGrid_add {P : ℕ} {z w : ℂ}
    (hz : IsFixedPointGrid P z) (hw : IsFixedPointGrid P w) :
    IsFixedPointGrid P (z + w) := by
  obtain ⟨m₁, n₁, hm₁, hn₁⟩ := hz
  obtain ⟨m₂, n₂, hm₂, hn₂⟩ := hw
  refine ⟨m₁ + m₂, n₁ + n₂, ?_, ?_⟩
  · change z.re + w.re = ((m₁ + m₂ : ℤ) : ℝ) * fixedScale P
    rw [hm₁, hm₂]
    push_cast
    ring
  · change z.im + w.im = ((n₁ + n₂ : ℤ) : ℝ) * fixedScale P
    rw [hn₁, hn₂]
    push_cast
    ring

lemma fixedRoundReal_eq_of_grid {P : ℕ} {x : ℝ} {m : ℤ}
    (hx : x = (m : ℝ) * fixedScale P) :
    fixedRoundReal P x = x := by
  have hδpos : 0 < fixedScale P := fixedScale_pos P
  have hdiv : x / fixedScale P = (m : ℝ) := by
    rw [hx]
    field_simp [hδpos.ne']
  dsimp [fixedRoundReal]
  rw [hdiv, round_intCast]
  exact hx.symm

lemma fixedPointRound_eq_self_of_grid {P : ℕ} {z : ℂ}
    (hz : IsFixedPointGrid P z) : fixedPointRound P z = z := by
  obtain ⟨m, n, hm, hn⟩ := hz
  apply Complex.ext
  · change fixedRoundReal P z.re = z.re
    exact fixedRoundReal_eq_of_grid hm
  · change fixedRoundReal P z.im = z.im
    exact fixedRoundReal_eq_of_grid hn

noncomputable def fixedPointAdd (P : ℕ) (z w : ℂ) : ℂ :=
  fixedPointRound P (z + w)

noncomputable def fixedPointMul (P : ℕ) (z w : ℂ) : ℂ :=
  fixedPointRound P (z * w)

lemma fixedPointAdd_eq_add_of_grid {P : ℕ} {z w : ℂ}
    (hz : IsFixedPointGrid P z) (hw : IsFixedPointGrid P w) :
    fixedPointAdd P z w = z + w :=
  fixedPointRound_eq_self_of_grid (isFixedPointGrid_add hz hw)

lemma fixedPointRound_add_eq_of_grid {P : ℕ} {z w : ℂ}
    (hz : IsFixedPointGrid P z) (hw : IsFixedPointGrid P w) :
    fixedPointRound P (z + w) = z + w :=
  fixedPointRound_eq_self_of_grid (isFixedPointGrid_add hz hw)

lemma isFixedPointGrid_sum {n : ℕ} {P : ℕ} (f : Fin n → ℂ)
    (hf : ∀ i, IsFixedPointGrid P (f i)) :
    IsFixedPointGrid P (∑ i : Fin n, f i) := by
  induction n with
  | zero =>
      simp only [Fin.sum_univ_zero]
      exact isFixedPointGrid_zero P
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      exact isFixedPointGrid_add (hf 0)
        (ih (fun i => f (Fin.succ i)) (fun i => hf (Fin.succ i)))

lemma flSumFin_fixedPointAdd_eq_of_grid {n : ℕ} {P : ℕ} (f : Fin n → ℂ)
    (hf : ∀ k, IsFixedPointGrid P (f k)) :
    flSumFin (fixedPointAdd P) n f = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp [flSumFin]
  | succ n ih =>
      let g : Fin n → ℂ := fun i => f (Fin.succ i)
      have hg : ∀ i, IsFixedPointGrid P (g i) := fun i => hf (Fin.succ i)
      have hIH : flSumFin (fixedPointAdd P) n g = ∑ i : Fin n, g i := ih g hg
      rw [Fin.sum_univ_succ]
      change fixedPointAdd P (f 0) (flSumFin (fixedPointAdd P) n g) =
        f 0 + ∑ i : Fin n, g i
      rw [hIH]
      exact fixedPointAdd_eq_add_of_grid (hf 0) (isFixedPointGrid_sum g hg)

noncomputable def fixedMatMulAdd {s : ℕ} (P : ℕ)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  flMatMulAdd (fixedPointAdd P) (fixedPointMul P) A Ω B

lemma fixedMatMulAdd_entry_err {s : ℕ} (P : ℕ)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ) (i j : Fin s) :
    ‖fixedMatMulAdd P A Ω B i j - (A * Ω + B) i j‖ ≤
      ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * fixedScale P) := by
  let rerr := (Real.sqrt 2 / 2) * fixedScale P
  let p : Fin s → ℂ := fun k => fixedPointMul P (A i k) (Ω k j)
  let q : Fin s → ℂ := fun k => A i k * Ω k j
  have hp_grid : ∀ k, IsFixedPointGrid P (p k) := fun k => fixedPointRound_isGrid P _
  have hinner : flSumFin (fixedPointAdd P) s (fun k => p k) = ∑ k : Fin s, p k :=
    flSumFin_fixedPointAdd_eq_of_grid (fun k => p k) hp_grid
  have hval : fixedMatMulAdd P A Ω B i j =
      fixedPointRound P (B i j + ∑ k : Fin s, p k) := by
    dsimp [fixedMatMulAdd, flMatMulAdd]
    change flSumFin (fixedPointAdd P) (s + 1) (Fin.cons (B i j) p) = _
    simp [flSumFin, fixedPointAdd, hinner]
  have hcenter : (A * Ω + B) i j = B i j + ∑ k : Fin s, q k := by
    rw [Matrix.add_apply, Matrix.mul_apply, add_comm]
  rw [hval, hcenter]
  have hround_err : ‖fixedPointRound P (B i j + ∑ k : Fin s, p k) -
      (B i j + ∑ k : Fin s, p k)‖ ≤ rerr := fixedPointRound_err_sqrt P _
  have hsum_err : ‖(B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k)‖ ≤
      (s : ℝ) * rerr := by
    have hdiff : (B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k) =
        ∑ k : Fin s, (p k - q k) := by
      rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      ‖∑ k : Fin s, (p k - q k)‖ ≤ ∑ k : Fin s, ‖p k - q k‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin s, rerr := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact fixedPointRound_err_sqrt P (A i k * Ω k j)
      _ = (s : ℝ) * rerr := by
            simp [Finset.sum_const, Finset.card_univ]
  have htri : ‖fixedPointRound P (B i j + ∑ k : Fin s, p k) -
        (B i j + ∑ k : Fin s, q k)‖ ≤
      ‖fixedPointRound P (B i j + ∑ k : Fin s, p k) -
          (B i j + ∑ k : Fin s, p k)‖ +
        ‖(B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k)‖ := by
    have h := norm_add_le
      (fixedPointRound P (B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, p k))
      ((B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k))
    have heq : (fixedPointRound P (B i j + ∑ k : Fin s, p k) -
          (B i j + ∑ k : Fin s, p k)) +
        ((B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k)) =
        fixedPointRound P (B i j + ∑ k : Fin s, p k) -
          (B i j + ∑ k : Fin s, q k) := by abel
    rwa [heq] at h
  calc
    ‖fixedPointRound P (B i j + ∑ k : Fin s, p k) -
        (B i j + ∑ k : Fin s, q k)‖
        ≤ ‖fixedPointRound P (B i j + ∑ k : Fin s, p k) -
            (B i j + ∑ k : Fin s, p k)‖ +
          ‖(B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k)‖ := htri
    _ ≤ rerr + (s : ℝ) * rerr := add_le_add hround_err hsum_err
    _ = ((s : ℝ) + 1) * rerr := by ring

lemma fixedMatMulAdd_opNorm_err {s : ℕ} (P : ℕ)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ) :
    opNorm2C (fixedMatMulAdd P A Ω B - (A * Ω + B)) ≤
      (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * fixedScale P) := by
  let E := fixedMatMulAdd P A Ω B - (A * Ω + B)
  let rerr := (Real.sqrt 2 / 2) * fixedScale P
  have hrerr0 : 0 ≤ rerr :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg 2) (by norm_num)) (fixedScale_pos P).le
  have hfrob := opNorm2C_le_frobenius E
  have hsum : ∑ i : Fin s, ∑ j : Fin s, ‖E i j‖ ^ 2 ≤
      (s : ℝ) ^ 2 * (((s : ℝ) + 1) * rerr) ^ 2 := by
    calc
      ∑ i : Fin s, ∑ j : Fin s, ‖E i j‖ ^ 2
          ≤ ∑ i : Fin s, ∑ j : Fin s, (((s : ℝ) + 1) * rerr) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (fixedMatMulAdd_entry_err P A Ω B i j) 2
      _ = (s : ℝ) ^ 2 * (((s : ℝ) + 1) * rerr) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
            ring
  have hsqrt := Real.sqrt_le_sqrt hsum
  calc
    opNorm2C E ≤ Real.sqrt (∑ i : Fin s, ∑ j : Fin s, ‖E i j‖ ^ 2) := hfrob
    _ ≤ Real.sqrt ((s : ℝ) ^ 2 * (((s : ℝ) + 1) * rerr) ^ 2) := hsqrt
    _ = (s : ℝ) * (((s : ℝ) + 1) * rerr) := by
          have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
          have hK0 : 0 ≤ ((s : ℝ) + 1) * rerr := mul_nonneg (by linarith) hrerr0
          rw [show (s : ℝ) ^ 2 * (((s : ℝ) + 1) * rerr) ^ 2 =
            ((s : ℝ) * (((s : ℝ) + 1) * rerr)) ^ 2 by ring]
          exact Real.sqrt_sq (mul_nonneg hs0 hK0)
    _ = (s : ℝ) * ((s : ℝ) + 1) * rerr := by ring

lemma fixedMatMulAdd_l2OpNorm_err {s : ℕ} (P : ℕ)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ) :
    ‖fixedMatMulAdd P A Ω B - (A * Ω + B)‖ ≤
      (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ))) := by
  rw [← opNorm2C_eq_l2OpNorm]
  simpa [fixedScale] using fixedMatMulAdd_opNorm_err P A Ω B

lemma fixedMatMulAdd_siegelN_l2OpNorm_err {s : ℕ} (P : ℕ)
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) :
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀ (realToComplex Γ.toBlocks₁₂) -
        siegelN Γ Ω₀‖ ≤
      (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ))) := by
  simpa [siegelN] using
    fixedMatMulAdd_l2OpNorm_err P (realToComplex Γ.toBlocks₁₁) Ω₀
      (realToComplex Γ.toBlocks₁₂)

lemma fixedMatMulAdd_siegelM_l2OpNorm_err {s : ℕ} (P : ℕ)
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) :
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀ (realToComplex Γ.toBlocks₂₂) -
        siegelM Γ Ω₀‖ ≤
      (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ))) := by
  simpa [siegelM] using
    fixedMatMulAdd_l2OpNorm_err P (realToComplex Γ.toBlocks₂₁) Ω₀
      (realToComplex Γ.toBlocks₂₂)


lemma fixedConst_le_c1 (s : ℕ) :
    (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) ≤ c1 s := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsqrt : Real.sqrt 2 / 2 ≤ 1 := sqrt_two_div_two_le_one
  have h1 : (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) ≤
      (s : ℝ) * ((s : ℝ) + 1) * 1 := by
    have hnonneg : 0 ≤ (s : ℝ) * ((s : ℝ) + 1) :=
      mul_nonneg hs0 (by linarith)
    exact mul_le_mul_of_nonneg_left hsqrt hnonneg
  rw [mul_one] at h1
  have h2 : (s : ℝ) * ((s : ℝ) + 1) ≤ c1 s := by
    unfold c1
    have hs2 : 0 ≤ (s : ℝ) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (s : ℝ) ^ 3 := pow_nonneg hs0 3
    nlinarith
  exact h1.trans h2

lemma fixedMatMulAdd_siegelN_peval_bound {s : ℕ} (P : ℕ)
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ}
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ}
    {B_Γ B_Ω0 : ℝ}
    (hΓb : (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) ≤ B_Γ)
    (hΩ0 : 0 ≤ B_Ω0) :
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀ (realToComplex Γ.toBlocks₁₂) -
        siegelN Γ Ω₀‖ ≤ (2 : ℝ) ^ (-(P : ℤ)) * B_Γ * (1 + B_Ω0) := by
  let K : ℝ := (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2)
  have hscale : 0 ≤ (2 : ℝ) ^ (-(P : ℤ)) := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (by linarith))
      (div_nonneg (Real.sqrt_nonneg 2) (by norm_num))
  have hBΓ0 : 0 ≤ B_Γ := hK0.trans hΓb
  have hBprod : 0 ≤ B_Γ * B_Ω0 := mul_nonneg hBΓ0 hΩ0
  have hKle : K ≤ B_Γ * (1 + B_Ω0) := by
    have h : B_Γ ≤ B_Γ * (1 + B_Ω0) := by nlinarith
    exact hΓb.trans h
  have hbase := fixedMatMulAdd_siegelN_l2OpNorm_err P Γ Ω₀
  have hbase' : ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀
        (realToComplex Γ.toBlocks₁₂) - siegelN Γ Ω₀‖ ≤ K * (2 : ℝ) ^ (-(P : ℤ)) := by
    calc
      ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀
          (realToComplex Γ.toBlocks₁₂) - siegelN Γ Ω₀‖
          ≤ (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ))) := hbase
      _ = K * (2 : ℝ) ^ (-(P : ℤ)) := by dsimp [K]; ring
  calc
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀
        (realToComplex Γ.toBlocks₁₂) - siegelN Γ Ω₀‖ ≤ K * (2 : ℝ) ^ (-(P : ℤ)) := hbase'
    _ ≤ (B_Γ * (1 + B_Ω0)) * (2 : ℝ) ^ (-(P : ℤ)) :=
          mul_le_mul_of_nonneg_right hKle hscale
    _ = (2 : ℝ) ^ (-(P : ℤ)) * B_Γ * (1 + B_Ω0) := by ring

lemma fixedMatMulAdd_siegelM_peval_bound {s : ℕ} (P : ℕ)
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ}
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ}
    {B_Γ B_Ω0 : ℝ}
    (hΓb : (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) ≤ B_Γ)
    (hΩ0 : 0 ≤ B_Ω0) :
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀ (realToComplex Γ.toBlocks₂₂) -
        siegelM Γ Ω₀‖ ≤ (2 : ℝ) ^ (-(P : ℤ)) * B_Γ * (1 + B_Ω0) := by
  let K : ℝ := (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2)
  have hscale : 0 ≤ (2 : ℝ) ^ (-(P : ℤ)) := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (by linarith))
      (div_nonneg (Real.sqrt_nonneg 2) (by norm_num))
  have hBΓ0 : 0 ≤ B_Γ := hK0.trans hΓb
  have hBprod : 0 ≤ B_Γ * B_Ω0 := mul_nonneg hBΓ0 hΩ0
  have hKle : K ≤ B_Γ * (1 + B_Ω0) := by
    have h : B_Γ ≤ B_Γ * (1 + B_Ω0) := by nlinarith
    exact hΓb.trans h
  have hbase := fixedMatMulAdd_siegelM_l2OpNorm_err P Γ Ω₀
  have hbase' : ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀
        (realToComplex Γ.toBlocks₂₂) - siegelM Γ Ω₀‖ ≤ K * (2 : ℝ) ^ (-(P : ℤ)) := by
    calc
      ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀
          (realToComplex Γ.toBlocks₂₂) - siegelM Γ Ω₀‖
          ≤ (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ))) := hbase
      _ = K * (2 : ℝ) ^ (-(P : ℤ)) := by dsimp [K]; ring
  calc
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀
        (realToComplex Γ.toBlocks₂₂) - siegelM Γ Ω₀‖ ≤ K * (2 : ℝ) ^ (-(P : ℤ)) := hbase'
    _ ≤ (B_Γ * (1 + B_Ω0)) * (2 : ℝ) ^ (-(P : ℤ)) :=
          mul_le_mul_of_nonneg_right hKle hscale
    _ = (2 : ℝ) ^ (-(P : ℤ)) * B_Γ * (1 + B_Ω0) := by ring

lemma fixedMatMulAdd_siegelN_mobius_bound {s : ℕ} [NeZero s] (P : ℕ)
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} :
    opNorm2C (fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀
        (realToComplex Γ.toBlocks₁₂) - siegelN Γ Ω₀) ≤
      c1 s * floatU P * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
  have hbase := fixedMatMulAdd_siegelN_l2OpNorm_err P Γ Ω₀
  have hK := fixedConst_le_c1 s
  have hu : 0 ≤ floatU P := by
    rw [floatU_eq_rpow]
    exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hc1 : 0 ≤ c1 s := (c1_pos s).le
  have hγ1 : 1 ≤ opNorm2R Γ := one_le_opNorm2R_of_isSymplectic hΓ
  have ho0 : 0 ≤ opNorm2C Ω₀ := opNorm2C_nonneg Ω₀
  have hfactor : 1 ≤ opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
    have hγ0 : 0 ≤ opNorm2R Γ := opNorm2R_nonneg Γ
    nlinarith
  rw [opNorm2C_eq_l2OpNorm]
  have hbase' : ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀
        (realToComplex Γ.toBlocks₁₂) - siegelN Γ Ω₀‖ ≤
      (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) * floatU P := by
    calc
      ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀
          (realToComplex Γ.toBlocks₁₂) - siegelN Γ Ω₀‖
          ≤ (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ))) := hbase
      _ = (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) * floatU P := by
            rw [floatU]
            ring
  calc
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀
        (realToComplex Γ.toBlocks₁₂) - siegelN Γ Ω₀‖
        ≤ (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) * floatU P := hbase'
    _ ≤ c1 s * floatU P := mul_le_mul_of_nonneg_right hK hu
    _ ≤ c1 s * floatU P * (opNorm2R Γ * (opNorm2C Ω₀ + 1)) := by
          have hnonneg : 0 ≤ c1 s * floatU P := mul_nonneg hc1 hu
          exact le_trans (le_of_eq (mul_one _).symm)
            (mul_le_mul_of_nonneg_left hfactor hnonneg)
    _ = c1 s * floatU P * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by ring

lemma fixedMatMulAdd_siegelM_mobius_bound {s : ℕ} [NeZero s] (P : ℕ)
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} :
    opNorm2C (fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀
        (realToComplex Γ.toBlocks₂₂) - siegelM Γ Ω₀) ≤
      c1 s * floatU P * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
  have hbase := fixedMatMulAdd_siegelM_l2OpNorm_err P Γ Ω₀
  have hK := fixedConst_le_c1 s
  have hu : 0 ≤ floatU P := by
    rw [floatU_eq_rpow]
    exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hc1 : 0 ≤ c1 s := (c1_pos s).le
  have hγ1 : 1 ≤ opNorm2R Γ := one_le_opNorm2R_of_isSymplectic hΓ
  have ho0 : 0 ≤ opNorm2C Ω₀ := opNorm2C_nonneg Ω₀
  have hfactor : 1 ≤ opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
    have hγ0 : 0 ≤ opNorm2R Γ := opNorm2R_nonneg Γ
    nlinarith
  rw [opNorm2C_eq_l2OpNorm]
  have hbase' : ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀
        (realToComplex Γ.toBlocks₂₂) - siegelM Γ Ω₀‖ ≤
      (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) * floatU P := by
    calc
      ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀
          (realToComplex Γ.toBlocks₂₂) - siegelM Γ Ω₀‖
          ≤ (s : ℝ) * ((s : ℝ) + 1) * ((Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(P : ℤ))) := hbase
      _ = (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) * floatU P := by
            rw [floatU]
            ring
  calc
    ‖fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀
        (realToComplex Γ.toBlocks₂₂) - siegelM Γ Ω₀‖
        ≤ (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) * floatU P := hbase'
    _ ≤ c1 s * floatU P := mul_le_mul_of_nonneg_right hK hu
    _ ≤ c1 s * floatU P * (opNorm2R Γ * (opNorm2C Ω₀ + 1)) := by
          have hnonneg : 0 ≤ c1 s * floatU P := mul_nonneg hc1 hu
          exact le_trans (le_of_eq (mul_one _).symm)
            (mul_le_mul_of_nonneg_left hfactor hnonneg)
    _ = c1 s * floatU P * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by ring

noncomputable def fixedMobiusFloatEval {s : ℕ} (P : ℕ)
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) : MobiusFloatEval s P where
  u := floatU P
  hu := rfl
  N_hat := fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀ (realToComplex Γ.toBlocks₁₂)
  M_hat := fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀ (realToComplex Γ.toBlocks₂₂)
  Omega_hat :=
    fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀ (realToComplex Γ.toBlocks₁₂) *
      (fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀ (realToComplex Γ.toBlocks₂₂))⁻¹

lemma fixedMobiusFloatEval_N_err {s : ℕ} [NeZero s] (P : ℕ)
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} :
    opNorm2C ((fixedMobiusFloatEval P Γ Ω₀).N_hat - siegelN Γ Ω₀) ≤
      c1 s * (fixedMobiusFloatEval P Γ Ω₀).u * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
  simpa [fixedMobiusFloatEval] using
    fixedMatMulAdd_siegelN_mobius_bound (s := s) P hΓ (Ω₀ := Ω₀)

lemma fixedMobiusFloatEval_M_err {s : ℕ} [NeZero s] (P : ℕ)
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} :
    opNorm2C ((fixedMobiusFloatEval P Γ Ω₀).M_hat - siegelM Γ Ω₀) ≤
      c1 s * (fixedMobiusFloatEval P Γ Ω₀).u * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
  simpa [fixedMobiusFloatEval] using
    fixedMatMulAdd_siegelM_mobius_bound (s := s) P hΓ (Ω₀ := Ω₀)

theorem fixedMobiusFloatEval_precision_sufficient {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s) :
    opNorm2R (matIm (fixedMobiusFloatEval P Γ Ω₀).Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian := by
  exact mobius_precision_sufficient_of_peval_cancellation hΓ hΩ₀ hΩ
    (fixedMobiusFloatEval_N_err P hΓ) (fixedMobiusFloatEval_M_err P hΓ) rfl hP


lemma rpow_neg_natCast_eq_zpow (P : ℕ) :
    (2 : ℝ) ^ (-((P : ℕ) : ℝ)) = (2 : ℝ) ^ (-(P : ℤ)) := by
  rw [← Real.rpow_intCast (2 : ℝ) (-(P : ℤ))]
  congr 1

theorem fixedMatMulAdd_peval_cancellation_bound {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    {B_Γ B_Ω0 B_Ω' B_Minv α : ℝ}
    (hΓpos : 0 < B_Γ) (hΩ0 : 0 ≤ B_Ω0) (hΩ' : 0 ≤ B_Ω') (hMinv : 0 < B_Minv)
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hlam_le : eigMinSym (A := matIm (siegelAction Γ Ω₀))
        (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian ≤ 1 + B_Ω')
    (hΓb : (s : ℝ) * ((s : ℝ) + 1) * (Real.sqrt 2 / 2) ≤ B_Γ)
    (hM_norm : ‖(siegelM Γ Ω₀)⁻¹‖ ≤ B_Minv)
    (hΩ'_norm : ‖siegelAction Γ Ω₀‖ ≤ B_Ω')
    (hP : Real.logb 2 B_Γ + Real.logb 2 (1 + B_Ω0) + Real.logb 2 (1 + B_Ω') +
          Real.logb 2 B_Minv +
          Real.logb 2 (eigMinSym (A := matIm (siegelAction Γ Ω₀))
            (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian)⁻¹ +
          Real.logb 2 (2 / α) ≤ (P : ℝ)) :
    let N_hat := fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀ (realToComplex Γ.toBlocks₁₂)
    let M_hat := fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀ (realToComplex Γ.toBlocks₂₂)
    IsUnit M_hat.det ∧
    ‖N_hat * M_hat⁻¹ - siegelAction Γ Ω₀‖ ≤
      α * eigMinSym (A := matIm (siegelAction Γ Ω₀))
        (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian ∧
    ‖(N_hat * M_hat⁻¹).map Complex.im - (siegelAction Γ Ω₀).map Complex.im‖ ≤
      α * eigMinSym (A := matIm (siegelAction Γ Ω₀))
        (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian := by
  dsimp only
  let N_hat := fixedMatMulAdd P (realToComplex Γ.toBlocks₁₁) Ω₀ (realToComplex Γ.toBlocks₁₂)
  let M_hat := fixedMatMulAdd P (realToComplex Γ.toBlocks₂₁) Ω₀ (realToComplex Γ.toBlocks₂₂)
  have hδN : ‖N_hat - siegelN Γ Ω₀‖ ≤
      (2 : ℝ) ^ (-((P : ℕ) : ℝ)) * B_Γ * (1 + B_Ω0) := by
    dsimp [N_hat]
    have h := fixedMatMulAdd_siegelN_peval_bound (s := s) P (Γ := Γ) (Ω₀ := Ω₀)
      (B_Γ := B_Γ) (B_Ω0 := B_Ω0) hΓb hΩ0
    simpa [rpow_neg_natCast_eq_zpow P] using h
  have hδM : ‖M_hat - siegelM Γ Ω₀‖ ≤
      (2 : ℝ) ^ (-((P : ℕ) : ℝ)) * B_Γ * (1 + B_Ω0) := by
    dsimp [M_hat]
    have h := fixedMatMulAdd_siegelM_peval_bound (s := s) P (Γ := Γ) (Ω₀ := Ω₀)
      (B_Γ := B_Γ) (B_Ω0 := B_Ω0) hΓb hΩ0
    simpa [rpow_neg_natCast_eq_zpow P] using h
  have hres := peval_cancellation_bound_siegel (s := s) (Γ := Γ) (Ω₀ := Ω₀)
    (N_hat := N_hat) (M_hat := M_hat)
    (B_Γ := B_Γ) (B_Ω0 := B_Ω0) (B_Ω' := B_Ω') (B_Minv := B_Minv)
    (α := α) (P_eval := (P : ℝ))
    hΓ hΩ₀ hΓpos hΩ0 hΩ' hMinv hα_pos hα_le hlam_le hM_norm hΩ'_norm hδN hδM hP
  exact hres

theorem fixedMobiusFloatEval_precision_sufficient_det {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s) :
    IsUnit (fixedMobiusFloatEval P Γ Ω₀).M_hat.det ∧
    opNorm2R (matIm (fixedMobiusFloatEval P Γ Ω₀).Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian :=
  peval_cancellation_bound_siegel_of_mobius hΓ hΩ₀ hΩ
    (fixedMobiusFloatEval_N_err P hΓ) (fixedMobiusFloatEval_M_err P hΓ) rfl hP


end SiegelGeomP1
