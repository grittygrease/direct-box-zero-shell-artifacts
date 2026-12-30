import Mathlib

open Real MeasureTheory Set Filter
open scoped BigOperators

namespace ExactGaussianSmallYCore

noncomputable section

/-! ## Section 1: elementary inequalities -/

/-- Concavity tangent inequality for `x ↦ x ^ p` with `0 < p < 1`. -/
private lemma rpow_add_le_tangent {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (a + b) ^ p ≤ a ^ p + p * a ^ (p - 1) * b := by
  set t : ℝ := b / a with ht
  have ht0 : 0 ≤ t := div_nonneg hb ha.le
  have h1t : 0 < 1 + t := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := p) (w₂ := 1 - p)
    (p₁ := 1 + t) (p₂ := 1) hp0.le (by linarith) h1t.le zero_le_one (by ring)
  have hgm' : (1 + t) ^ p ≤ 1 + p * t := by
    have h1 : (1 : ℝ) ^ (1 - p) = 1 := Real.one_rpow _
    rw [h1, mul_one] at hgm
    linarith
  have hpow : a ^ p * t = a ^ (p - 1) * b := by
    rw [ht, Real.rpow_sub ha p 1, Real.rpow_one]
    field_simp [ha.ne']
  have hab : a + b = a * (1 + t) := by
    rw [ht]
    field_simp [ha.ne']
  calc (a + b) ^ p = a ^ p * (1 + t) ^ p := by
        rw [hab, Real.mul_rpow ha.le h1t.le]
    _ ≤ a ^ p * (1 + p * t) :=
        mul_le_mul_of_nonneg_left hgm' (Real.rpow_nonneg ha.le p)
    _ = a ^ p + p * a ^ (p - 1) * b := by
        rw [mul_add, mul_one]
        have hpt : a ^ p * (p * t) = p * (a ^ p * t) := by ring
        rw [hpt, hpow]
        ring

/-- Auxiliary weighted bound: `p * t ^ p ≤ p * t + (1 - p) * exp (-1)`. -/
private lemma p_mul_rpow_le {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 ≤ t) :
    p * t ^ p ≤ p * t + (1 - p) * Real.exp (-1) := by
  have h1p : 0 < 1 - p := by linarith
  have hp_le : p ≤ Real.exp (-(1 - p)) := by
    have h := Real.add_one_le_exp (-(1 - p))
    have heq : -(1 - p) + 1 = p := by ring
    rwa [heq] at h
  have hraise : p ^ (1 / (1 - p)) ≤ Real.exp (-1) := by
    have hq : (0 : ℝ) ≤ 1 / (1 - p) := by positivity
    have h := Real.rpow_le_rpow hp0.le hp_le hq
    have hrhs : (Real.exp (-(1 - p))) ^ (1 / (1 - p)) = Real.exp (-1) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    rwa [hrhs] at h
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := p) (w₂ := 1 - p)
    (p₁ := t) (p₂ := p ^ (1 / (1 - p))) hp0.le h1p.le ht0
    (Real.rpow_nonneg hp0.le _) (by ring)
  have hcombo : (p ^ (1 / (1 - p))) ^ (1 - p) = p := by
    rw [← Real.rpow_mul hp0.le]
    have h1 : (1 / (1 - p)) * (1 - p) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  rw [hcombo] at hgm
  have h2 : (1 - p) * p ^ (1 / (1 - p)) ≤ (1 - p) * Real.exp (-1) :=
    mul_le_mul_of_nonneg_left hraise h1p.le
  calc p * t ^ p = t ^ p * p := by ring
    _ ≤ p * t + (1 - p) * p ^ (1 / (1 - p)) := hgm
    _ ≤ p * t + (1 - p) * Real.exp (-1) := by linarith

/-! ## Section 2: pointwise exponential comparison -/

/-- Minus-branch pointwise comparison for `m ≥ 1`. -/
private lemma exp_minus_pointwise_le {y p u : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 5 / 4) (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ p *
        Real.exp (-Real.pi / y *
          (((m : ℝ) - (1 / 2 : ℝ) * u ^ (1 / p)) ^ 2 -
            (1 - p) * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ 2)) ≤
      (1 / 2 : ℝ) * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1) *
        Real.exp (-Real.pi * p / y * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ 2) := by
  set mr : ℝ := (m : ℝ) with hmrdef
  have hmr : (1 : ℝ) ≤ mr := by rw [hmrdef]; exact_mod_cast hm
  set v : ℝ := u ^ (1 / p) with hvdef
  have hv0 : 0 < v := by rw [hvdef]; exact Real.rpow_pos_of_pos hu0 _
  have hvp : v ^ p = u := by
    rw [hvdef, ← Real.rpow_mul hu0.le]
    have h : (1 / p) * p = 1 := by field_simp
    rw [h, Real.rpow_one]
  have hv_le_u : v ≤ u := by
    have h1 : (1 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
    have h := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 h1
    rw [hvdef]; simpa using h
  have hDelta_eq :
      ((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
          p * (mr - (1 / 2 : ℝ) * u) ^ 2 =
        (1 - p) * mr * (mr - u) + (mr - (p / 4) * (u + v)) * (u - v) := by
    ring
  have hbase_nn : 0 ≤ (1 - p) * mr * (mr - u) := by
    have h1 : 0 ≤ mr - u := by linarith
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) h1
  have hcoef_nn : 0 ≤ mr - (p / 4) * (u + v) := by
    have huv : u + v ≤ 2 := by linarith
    have h1 : p * (u + v) ≤ 1 * 2 := mul_le_mul hp1.le huv (by linarith) (by norm_num)
    rw [one_mul] at h1
    nlinarith
  have hcross_nn : 0 ≤ (mr - (p / 4) * (u + v)) * (u - v) :=
    mul_nonneg hcoef_nn (by linarith)
  have hDelta_ge : (1 - p) * mr * (mr - u) ≤
      ((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr - (1 / 2 : ℝ) * u) ^ 2 := by
    rw [hDelta_eq]; linarith
  have h2m_pos : 0 < 2 * mr - u := by linarith
  have hlog1 : Real.log (2 * mr - u) ≤ 2 * mr - u - 1 :=
    Real.log_le_sub_one_of_pos h2m_pos
  have hquad : 2 * mr - u - 1 ≤ 2 * mr * (mr - u) := by
    have hA : 0 ≤ (mr - 1) ^ 2 := sq_nonneg _
    have hB : 0 ≤ (mr - 1) * (1 - u) := mul_nonneg (by linarith) (by linarith)
    have hC : 0 ≤ 1 - u := by linarith
    nlinarith [hA, hB, hC]
  have hlog2 : Real.log (2 * mr - u) ≤ 2 * mr * (mr - u) := le_trans hlog1 hquad
  have hpi2 : (2 : ℝ) ≤ Real.pi / y := by
    rw [le_div_iff₀ hy0]
    nlinarith [Real.pi_gt_d2, hy1]
  have hlog3 : (1 - p) * Real.log (2 * mr - u) ≤
      (Real.pi / y) * ((1 - p) * mr * (mr - u)) := by
    have h1 : (1 - p) * Real.log (2 * mr - u) ≤ (1 - p) * (2 * mr * (mr - u)) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have h1' : (1 - p) * (2 * mr * (mr - u)) = 2 * ((1 - p) * mr * (mr - u)) := by ring
    rw [h1'] at h1
    have h3 : (2 : ℝ) * ((1 - p) * mr * (mr - u)) ≤
        (Real.pi / y) * ((1 - p) * mr * (mr - u)) :=
      mul_le_mul_of_nonneg_right hpi2 hbase_nn
    exact le_trans h1 h3
  have hpiy_pos : 0 < Real.pi / y := by positivity
  have hlog4 : (1 - p) * Real.log (2 * mr - u) ≤ (Real.pi / y) *
      (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr - (1 / 2 : ℝ) * u) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hDelta_ge hpiy_pos.le
    exact le_trans hlog3 h
  have hexp := Real.exp_le_exp.mpr hlog4
  have hLHS_exp : Real.exp ((1 - p) * Real.log (2 * mr - u)) = (2 * mr - u) ^ (1 - p) := by
    rw [Real.rpow_def_of_pos h2m_pos]
    congr 1
    ring
  rw [hLHS_exp] at hexp
  have hinv : Real.exp (-Real.pi / y *
      (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr - (1 / 2 : ℝ) * u) ^ 2)) ≤ (2 * mr - u) ^ (p - 1) := by
    have hE : (Real.exp (Real.pi / y *
        (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
          p * (mr - (1 / 2 : ℝ) * u) ^ 2)))⁻¹ =
        Real.exp (-Real.pi / y *
          (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
            p * (mr - (1 / 2 : ℝ) * u) ^ 2)) := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hX : ((2 * mr - u) ^ (1 - p))⁻¹ = (2 * mr - u) ^ (p - 1) := by
      rw [← Real.rpow_neg h2m_pos.le]
      congr 1
      ring
    rw [← hE, ← hX]
    have hpos : (0 : ℝ) < (2 * mr - u) ^ (1 - p) := Real.rpow_pos_of_pos h2m_pos _
    simpa [one_div] using one_div_le_one_div_of_le hpos hexp
  set W : ℝ := mr - (1 / 2 : ℝ) * u with hWdef
  have hmul := mul_le_mul_of_nonneg_right hinv
    (Real.exp_pos (-Real.pi * p / y * W ^ 2)).le
  have hpow_split : (1 / 2 : ℝ) ^ p * (2 * mr - u) ^ (p - 1) =
      (1 / 2 : ℝ) * W ^ (p - 1) := by
    have hWm : W = (2 * mr - u) * (1 / 2 : ℝ) := by rw [hWdef]; ring
    rw [hWm, Real.mul_rpow h2m_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
      Real.rpow_one]
    ring_nf
  have harg_eq : -Real.pi / y *
        (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2)) =
      (-Real.pi / y * (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
          p * W ^ 2)) + (-Real.pi * p / y * W ^ 2) := by
    rw [hWdef]; ring
  have hstep : Real.exp (-Real.pi / y *
        (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2))) =
      Real.exp (-Real.pi / y * (((mr - (1 / 2 : ℝ) * v) ^ 2 -
          (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) - p * W ^ 2)) *
        Real.exp (-Real.pi * p / y * W ^ 2) := by
    rw [harg_eq, Real.exp_add]
  calc (1 / 2 : ℝ) ^ p * Real.exp (-Real.pi / y *
        (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2)))
      = (1 / 2 : ℝ) ^ p * (Real.exp (-Real.pi / y * (((mr - (1 / 2 : ℝ) * v) ^ 2 -
            (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) - p * W ^ 2)) *
          Real.exp (-Real.pi * p / y * W ^ 2)) := by rw [hstep]
    _ ≤ (1 / 2 : ℝ) ^ p * ((2 * mr - u) ^ (p - 1) *
          Real.exp (-Real.pi * p / y * W ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 / 2 : ℝ) * W ^ (p - 1) * Real.exp (-Real.pi * p / y * W ^ 2) := by
          rw [← mul_assoc, hpow_split]
    _ = (1 / 2 : ℝ) * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1) *
          Real.exp (-Real.pi * p / y * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ 2) := by
          rw [hWdef, hmrdef]

private lemma exp_neg_one_lt : Real.exp (-1) < 37 / 100 := by
  rw [Real.exp_neg]
  rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
  have h := Real.exp_one_gt_d9
  nlinarith [h]

private lemma log_three_lt : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
  have h3 : (3 : ℝ) < ∑ i ∈ Finset.range 6, (11 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma plus_log_bound_eq_one {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (ht : (251 / 100 : ℝ) ≤ t) :
    Real.log (2 + u) ≤ t * (1 - Real.exp (-1) - (1 / 4) * Real.exp (-1)) := by
  have hlog_le : Real.log (2 + u) ≤ Real.log 3 :=
    Real.log_le_log (by linarith) (by linarith)
  have h1 : Real.log (2 + u) < 11 / 10 := lt_of_le_of_lt hlog_le log_three_lt
  have he := exp_neg_one_lt
  have hsmall : 1 - 37 / 100 - (1 / 4) * (37 / 100) ≤
      1 - Real.exp (-1) - (1 / 4) * Real.exp (-1) := by linarith
  have h2 : (251 / 100 : ℝ) * (1 - 37 / 100 - (1 / 4) * (37 / 100)) ≤
      t * (1 - Real.exp (-1) - (1 / 4) * Real.exp (-1)) := by
    calc (251 / 100 : ℝ) * (1 - 37 / 100 - (1 / 4) * (37 / 100))
        ≤ (251 / 100 : ℝ) * (1 - Real.exp (-1) - (1 / 4) * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ ≤ t * (1 - Real.exp (-1) - (1 / 4) * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_right ht (by linarith)
  have h3 : (11 / 10 : ℝ) ≤ (251 / 100) * (1 - 37 / 100 - (1 / 4) * (37 / 100)) := by
    norm_num
  linarith

private lemma plus_log_bound_ge_two {mr u t : ℝ} (hmr : 2 ≤ mr) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (ht : (251 / 100 : ℝ) ≤ t) :
    Real.log (2 * mr + u) ≤ t * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) := by
  have hpos : 0 < 2 * mr + u := by linarith
  have hlog_le : Real.log (2 * mr + u) ≤ 2 * mr := by
    have h1 := Real.log_le_log hpos (show 2 * mr + u ≤ 2 * mr + 1 by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * mr + 1 by linarith)
    linarith
  have he := exp_neg_one_lt
  have hA0 : 0 ≤ mr ^ 2 - (1 / 2) * mr - 1 / 8 := by
    have h := mul_nonneg (by linarith : (0 : ℝ) ≤ mr) (by linarith : (0 : ℝ) ≤ mr - 2)
    nlinarith [h]
  have hstep1 : 2 * mr ≤ (5 / 2) * (mr ^ 2 - (1 / 2) * mr - 1 / 8) := by
    have hA : 0 ≤ mr - 2 := by linarith
    have hB : 0 ≤ (5 / 2) * mr + 7 / 4 := by linarith
    have h := mul_nonneg hA hB
    nlinarith [h]
  have hstep2 : (5 / 2) * (mr ^ 2 - (1 / 2) * mr - 1 / 8) ≤
      (251 / 100) * (mr ^ 2 - (1 / 2) * mr - 1 / 8) :=
    mul_le_mul_of_nonneg_right (by norm_num) hA0
  have hstep3 : (251 / 100) * (mr ^ 2 - (1 / 2) * mr - 1 / 8) ≤
      (251 / 100) * (mr ^ 2 - (37 / 100) * mr - (1 / 4) * (37 / 100)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    nlinarith
  have hsmall : mr ^ 2 - (37 / 100) * mr - (1 / 4) * (37 / 100) ≤
      mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1) := by nlinarith [he]
  have hstep4 : (251 / 100) * (mr ^ 2 - (37 / 100) * mr - (1 / 4) * (37 / 100)) ≤
      t * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) := by
    calc (251 / 100 : ℝ) * (mr ^ 2 - (37 / 100) * mr - (1 / 4) * (37 / 100))
        ≤ (251 / 100 : ℝ) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ ≤ t * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_right ht (by nlinarith [he])
  linarith

/-- Plus-branch pointwise comparison for `m ≥ 1`. -/
private lemma exp_plus_pointwise_le {y p u : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 5 / 4) (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ p *
        Real.exp (-Real.pi / y *
          (((m : ℝ) + (1 / 2 : ℝ) * u ^ (1 / p)) ^ 2 -
            (1 - p) * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ 2)) ≤
      (1 / 2 : ℝ) * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1) *
        Real.exp (-Real.pi * p / y * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ 2) := by
  set mr : ℝ := (m : ℝ) with hmrdef
  have hmr : (1 : ℝ) ≤ mr := by rw [hmrdef]; exact_mod_cast hm
  set v : ℝ := u ^ (1 / p) with hvdef
  have hv0 : 0 < v := by rw [hvdef]; exact Real.rpow_pos_of_pos hu0 _
  have hvp : v ^ p = u := by
    rw [hvdef, ← Real.rpow_mul hu0.le]
    have h : (1 / p) * p = 1 := by field_simp
    rw [h, Real.rpow_one]
  have hv2p : (v ^ 2) ^ p = u ^ 2 := by
    have h1 : (v ^ 2) ^ p = v ^ (((2 : ℕ) : ℝ) * p) := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]
    have h2 : u ^ 2 = v ^ (p * ((2 : ℕ) : ℝ)) := by
      conv_lhs => rw [← hvp]
      rw [← Real.rpow_natCast (v ^ p) 2, ← Real.rpow_mul hv0.le]
    rw [h1, h2]
    congr 1
    push_cast
    ring
  have hDelta_eq :
      ((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
          p * (mr + (1 / 2 : ℝ) * u) ^ 2 =
        (1 - p) * mr ^ 2 + mr * (v - p * u) + (1 / 4) * (p * (v ^ 2 - u ^ 2)) := by
    ring
  have hvu : -(1 - p) * Real.exp (-1) ≤ v - p * u := by
    have h := p_mul_rpow_le (p := p) (t := v) hp0 hp1 hv0.le
    rw [hvp] at h
    have hid : v - p * u = (1 - p) * v - (p * u - p * v) := by ring
    have hvnn : 0 ≤ (1 - p) * v := mul_nonneg (by linarith) hv0.le
    linarith
  have hvu2 : -(1 - p) * Real.exp (-1) ≤ p * (v ^ 2 - u ^ 2) := by
    have h := p_mul_rpow_le (p := p) (t := v ^ 2) hp0 hp1 (sq_nonneg v)
    rw [hv2p] at h
    have hr : p * (v ^ 2 - u ^ 2) = p * v ^ 2 - p * u ^ 2 := by ring
    rw [hr]
    linarith
  have hDelta_ge : (1 - p) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) ≤
      ((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr + (1 / 2 : ℝ) * u) ^ 2 := by
    rw [hDelta_eq]
    have h1 : mr * (-(1 - p) * Real.exp (-1)) ≤ mr * (v - p * u) :=
      mul_le_mul_of_nonneg_left hvu (by linarith)
    have h2 : (1 / 4) * (-(1 - p) * Real.exp (-1)) ≤ (1 / 4) * (p * (v ^ 2 - u ^ 2)) :=
      mul_le_mul_of_nonneg_left hvu2 (by norm_num)
    nlinarith [h1, h2]
  have h2mu_pos : 0 < 2 * mr + u := by linarith
  have hpi_y : (251 / 100 : ℝ) ≤ Real.pi / y := by
    rw [le_div_iff₀ hy0]
    nlinarith [Real.pi_gt_d2, hy1]
  have hlog_numeric : Real.log (2 * mr + u) ≤
      (Real.pi / y) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) := by
    by_cases hm1 : m = 1
    · have hmr1 : mr = 1 := by rw [hmrdef, hm1]; norm_num
      have h2u : 2 * mr + u = 2 + u := by rw [hmr1]; ring
      rw [h2u, hmr1]
      simpa [one_pow, mul_one] using plus_log_bound_eq_one hu0 hu1 hpi_y
    · have hm2 : 2 ≤ m := by omega
      have hmr2 : (2 : ℝ) ≤ mr := by rw [hmrdef]; exact_mod_cast hm2
      exact plus_log_bound_ge_two hmr2 hu0 hu1 hpi_y
  have hlog_final : (1 - p) * Real.log (2 * mr + u) ≤ (Real.pi / y) *
      (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr + (1 / 2 : ℝ) * u) ^ 2) := by
    have h1 : (1 - p) * Real.log (2 * mr + u) ≤
        (1 - p) * ((Real.pi / y) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1))) :=
      mul_le_mul_of_nonneg_left hlog_numeric (by linarith)
    have h2 : (1 - p) * ((Real.pi / y) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1))) =
        (Real.pi / y) * ((1 - p) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1))) := by
      ring
    rw [h2] at h1
    have hpiy_nn : (0 : ℝ) ≤ Real.pi / y := by positivity
    have h3 := mul_le_mul_of_nonneg_left hDelta_ge hpiy_nn
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_final
  have hLHS_exp : Real.exp ((1 - p) * Real.log (2 * mr + u)) = (2 * mr + u) ^ (1 - p) := by
    rw [Real.rpow_def_of_pos h2mu_pos]
    congr 1
    ring
  rw [hLHS_exp] at hexp
  have hinv : Real.exp (-Real.pi / y *
      (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr + (1 / 2 : ℝ) * u) ^ 2)) ≤ (2 * mr + u) ^ (p - 1) := by
    have hE : (Real.exp (Real.pi / y *
        (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
          p * (mr + (1 / 2 : ℝ) * u) ^ 2)))⁻¹ =
        Real.exp (-Real.pi / y *
          (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
            p * (mr + (1 / 2 : ℝ) * u) ^ 2)) := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hX : ((2 * mr + u) ^ (1 - p))⁻¹ = (2 * mr + u) ^ (p - 1) := by
      rw [← Real.rpow_neg h2mu_pos.le]
      congr 1
      ring
    rw [← hE, ← hX]
    have hpos : (0 : ℝ) < (2 * mr + u) ^ (1 - p) := Real.rpow_pos_of_pos h2mu_pos _
    simpa [one_div] using one_div_le_one_div_of_le hpos hexp
  set W : ℝ := mr + (1 / 2 : ℝ) * u with hWdef
  have hmul := mul_le_mul_of_nonneg_right hinv
    (Real.exp_pos (-Real.pi * p / y * W ^ 2)).le
  have hpow_split : (1 / 2 : ℝ) ^ p * (2 * mr + u) ^ (p - 1) =
      (1 / 2 : ℝ) * W ^ (p - 1) := by
    have hWm : W = (2 * mr + u) * (1 / 2 : ℝ) := by rw [hWdef]; ring
    rw [hWm, Real.mul_rpow h2mu_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
      Real.rpow_one]
    ring_nf
  have harg_eq : -Real.pi / y *
        (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2)) =
      (-Real.pi / y * (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
          p * W ^ 2)) + (-Real.pi * p / y * W ^ 2) := by
    rw [hWdef]; ring
  have hstep : Real.exp (-Real.pi / y *
        (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2))) =
      Real.exp (-Real.pi / y * (((mr + (1 / 2 : ℝ) * v) ^ 2 -
          (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) - p * W ^ 2)) *
        Real.exp (-Real.pi * p / y * W ^ 2) := by
    rw [harg_eq, Real.exp_add]
  calc (1 / 2 : ℝ) ^ p * Real.exp (-Real.pi / y *
        (((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2)))
      = (1 / 2 : ℝ) ^ p * (Real.exp (-Real.pi / y * (((mr + (1 / 2 : ℝ) * v) ^ 2 -
            (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) - p * W ^ 2)) *
          Real.exp (-Real.pi * p / y * W ^ 2)) := by rw [hstep]
    _ ≤ (1 / 2 : ℝ) ^ p * ((2 * mr + u) ^ (p - 1) *
          Real.exp (-Real.pi * p / y * W ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 / 2 : ℝ) * W ^ (p - 1) * Real.exp (-Real.pi * p / y * W ^ 2) := by
          rw [← mul_assoc, hpow_split]
    _ = (1 / 2 : ℝ) * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1) *
          Real.exp (-Real.pi * p / y * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ 2) := by
          rw [hWdef, hmrdef]

/-! ## Section 3: the Gaussian kernel and its periodization -/

/-- One-dimensional Gaussian kernel with scale parameter `y`. -/
private noncomputable def gk (y t : ℝ) : ℝ :=
  (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * t ^ 2 / y)

/-- Periodization of the Gaussian kernel over `ℤ`. -/
private noncomputable def pg (y θ : ℝ) : ℝ :=
  ∑' m : ℤ, gk y (θ + (m : ℝ))

private lemma gk_pos {y t : ℝ} (hy : 0 < y) : 0 < gk y t := by
  unfold gk
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hy)) (Real.exp_pos _)

private lemma gk_nonneg {y t : ℝ} (hy : 0 < y) : 0 ≤ gk y t := (gk_pos hy).le

private lemma gk_even (y t : ℝ) : gk y (-t) = gk y t := by
  unfold gk
  rw [neg_sq]

private lemma gk_continuous (y : ℝ) : Continuous (fun t : ℝ => gk y t) := by
  unfold gk
  have h : Continuous fun t : ℝ => -Real.pi * t ^ 2 / y := by fun_prop
  exact continuous_const.mul (Real.continuous_exp.comp h)

private lemma gk_pow_eq {y p t : ℝ} (hy : 0 < y) :
    gk y t ^ p = y ^ (-(p / 2)) * Real.exp (-(p * Real.pi / y) * t ^ 2) := by
  unfold gk
  have hsqrt : (Real.sqrt y)⁻¹ = y ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]
  have hA : 0 ≤ y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy.le _
  have hB : 0 ≤ Real.exp (-Real.pi * t ^ 2 / y) := (Real.exp_pos _).le
  rw [hsqrt, Real.mul_rpow hA hB]
  have h1 : (y ^ (-(1 / 2 : ℝ))) ^ p = y ^ (-(p / 2)) := by
    rw [← Real.rpow_mul hy.le]
    congr 1
    ring
  have h2 : (Real.exp (-Real.pi * t ^ 2 / y)) ^ p =
      Real.exp (-(p * Real.pi / y) * t ^ 2) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hy.ne']
  rw [h1, h2]

private lemma summable_gk_nat {y a : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ => gk y (a + (n : ℝ))) := by
  have hc : -(Real.pi / (2 * y)) < 0 := by
    have h : (0 : ℝ) < Real.pi / (2 * y) := by positivity
    linarith
  have hnat_le : ∀ n : ℕ, (n : ℝ) ≤ ((n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one h1
      have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg hn0 (by linarith)
      nlinarith [hprod]
  have hexp : Summable (fun n : ℕ => Real.exp (-(Real.pi / (2 * y)) * (n : ℝ) ^ 2)) :=
    Real.summable_exp_nat_mul_of_ge hc (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le
  refine Summable.of_nonneg_of_le (fun n => gk_nonneg hy) (fun n => ?_)
    (Summable.mul_left ((Real.sqrt y)⁻¹ * Real.exp (Real.pi * a ^ 2 / y)) hexp)
  have hsq' : -Real.pi * (a + (n : ℝ)) ^ 2 ≤
      Real.pi * a ^ 2 + -(Real.pi / 2) * (n : ℝ) ^ 2 := by
    have h0 : 0 ≤ (a + (n : ℝ) / 2) ^ 2 := sq_nonneg _
    nlinarith [h0, Real.pi_pos]
  have hsq : -Real.pi * (a + (n : ℝ)) ^ 2 / y ≤
      Real.pi * a ^ 2 / y + -(Real.pi / (2 * y)) * (n : ℝ) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hsq' hy.le
    have h2 : (Real.pi * a ^ 2 + -(Real.pi / 2) * (n : ℝ) ^ 2) / y =
        Real.pi * a ^ 2 / y + -(Real.pi / (2 * y)) * (n : ℝ) ^ 2 := by
      field_simp
    linarith
  calc gk y (a + (n : ℝ))
      = (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (a + (n : ℝ)) ^ 2 / y) := rfl
    _ ≤ (Real.sqrt y)⁻¹ *
          Real.exp (Real.pi * a ^ 2 / y + -(Real.pi / (2 * y)) * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
    _ = (Real.sqrt y)⁻¹ * Real.exp (Real.pi * a ^ 2 / y) *
          Real.exp (-(Real.pi / (2 * y)) * (n : ℝ) ^ 2) := by
        rw [Real.exp_add]
        ring

private lemma summable_gk_int {y a : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ => gk y (a + (m : ℝ))) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [Int.cast_natCast] using summable_gk_nat (y := y) (a := a) hy
  · have h := summable_gk_nat (y := y) (a := -a) hy
    refine h.congr fun n => ?_
    have h1 : a + (((-n : ℤ) : ℝ)) = a - (n : ℝ) := by push_cast; ring
    rw [h1, ← gk_even y (a - (n : ℝ))]
    congr 1
    ring

private lemma summable_gk_shift_plus {y θ : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gk y (θ + ((k + 1 : ℕ) : ℝ))) := by
  have h := summable_gk_nat (y := y) (a := θ + 1) hy
  refine h.congr fun k => ?_
  congr 1
  push_cast
  ring

private lemma summable_gk_shift_minus {y θ : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
  have h := summable_gk_nat (y := y) (a := 1 - θ) hy
  refine h.congr fun k => ?_
  have h1 : θ - ((k + 1 : ℕ) : ℝ) = -((1 - θ) + ((k : ℕ) : ℝ)) := by push_cast; ring
  rw [h1, gk_even]

private lemma pg_nonneg {y : ℝ} (hy : 0 < y) (θ : ℝ) : 0 ≤ pg y θ := by
  unfold pg
  exact tsum_nonneg (fun m => gk_nonneg hy)

private lemma pg_even {y : ℝ} (θ : ℝ) : pg y (-θ) = pg y θ := by
  unfold pg
  have h1 : (fun m : ℤ => gk y (-θ + (m : ℝ))) =
      fun m : ℤ => gk y (θ + ((-m : ℤ) : ℝ)) := by
    funext m
    have h2 : -θ + (m : ℝ) = -(θ + ((-m : ℤ) : ℝ)) := by push_cast; ring
    rw [h2, gk_even]
  rw [h1]
  exact Equiv.tsum_eq (Equiv.neg ℤ) (fun m : ℤ => gk y (θ + (m : ℝ)))

private lemma pg_measurable (y : ℝ) : Measurable (pg y) := by
  unfold pg
  apply Measurable.tsum
  intro m
  have hcont : Continuous fun θ : ℝ => gk y (θ + (m : ℝ)) :=
    (gk_continuous y).comp (continuous_id.add continuous_const)
  exact hcont.measurable

private lemma pg_split {y θ : ℝ} (hy : 0 < y) :
    pg y θ = gk y θ +
      ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
  unfold pg
  let f : ℤ → ℝ := fun m => gk y (θ + (m : ℝ))
  have hpos : Summable (fun n : ℕ => f n) := by
    have h := summable_gk_nat (y := y) (a := θ) hy
    refine h.congr fun n => ?_
    simp only [f]
    congr 1
  have hB : Summable (fun k : ℕ => gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
    summable_gk_shift_minus hy
  have hneg : Summable (fun n : ℕ => f (-(n + 1))) := by
    refine hB.congr fun n => ?_
    simp only [f]
    congr 1
  have hA : Summable (fun k : ℕ => f (k + 1)) := by
    have h := summable_gk_shift_plus (y := y) (θ := θ) hy
    refine h.congr fun k => ?_
    simp only [f]
    congr 1
  have hsplit : ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n + 1)) :=
    tsum_of_nat_of_neg_add_one hpos hneg
  have hnat : ∑' n : ℕ, f n = f 0 + ∑' k : ℕ, f (k + 1) := by
    have h := Summable.sum_add_tsum_nat_add (f := fun n : ℕ => f n) 1 hpos
    simpa [Finset.sum_range_one] using h.symm
  have hcombine : (∑' k : ℕ, f (k + 1)) + ∑' k : ℕ, gk y (θ - ((k + 1 : ℕ) : ℝ)) =
      ∑' k : ℕ, (f (k + 1) + gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
    (Summable.tsum_add hA hB).symm
  have hBeq : (∑' n : ℕ, f (-(n + 1))) =
      ∑' k : ℕ, gk y (θ - ((k + 1 : ℕ) : ℝ)) := by
    refine tsum_congr fun n => ?_
    simp only [f]
    congr 1
  have hzero : f 0 = gk y θ := by
    simp [f]
  have hterm : ∀ k : ℕ, f (k + 1) = gk y (θ + ((k + 1 : ℕ) : ℝ)) := by
    intro k
    simp only [f]
    congr 1
  have hfin : ∑' k : ℕ, (f (k + 1) + gk y (θ - ((k + 1 : ℕ) : ℝ))) =
      ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
    tsum_congr fun k => by rw [hterm k]
  rw [hsplit, hnat, hzero, hBeq, add_assoc, hcombine, hfin]

/-! ## Section 4: change of variables and interval decomposition in `ℝ≥0∞` -/

private lemma image_half_rpow_Ioc {p : ℝ} (hp0 : 0 < p) :
    (fun u : ℝ => (1 / 2 : ℝ) * u ^ (1 / p)) '' Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (0 : ℝ) (1 / 2) := by
  ext θ
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hupos : 0 < u ^ (1 / p) := Real.rpow_pos_of_pos hu0 _
    have hu1' : u ^ (1 / p) ≤ 1 := by
      have h := Real.rpow_le_rpow hu0.le hu1 (by positivity : (0 : ℝ) ≤ 1 / p)
      simpa using h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hθ0, hθ1⟩
    have h2θ0 : 0 < 2 * θ := by linarith
    have h2θ1 : 2 * θ ≤ 1 := by linarith
    refine ⟨(2 * θ) ^ p, ⟨Real.rpow_pos_of_pos h2θ0 p, ?_⟩, ?_⟩
    · have h := Real.rpow_le_rpow h2θ0.le h2θ1 hp0.le
      simpa using h
    · show (1 / 2 : ℝ) * ((2 * θ) ^ p) ^ (1 / p) = θ
      have h1 : ((2 * θ) ^ p) ^ (1 / p) = 2 * θ := by
        rw [← Real.rpow_mul h2θ0.le]
        have hpne : p ≠ 0 := hp0.ne'
        have hp1 : p * (1 / p) = 1 := by field_simp
        rw [hp1, Real.rpow_one]
      rw [h1]
      ring

private lemma image_add_Ioc (c : ℝ) :
    (fun θ : ℝ => θ + c) '' Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc c (c + 1 / 2) := by
  ext t
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht0, ht1⟩
    exact ⟨t - c, ⟨by linarith, by linarith⟩, by ring⟩

private lemma image_sub_Ico (c : ℝ) :
    (fun θ : ℝ => c - θ) '' Set.Ioc (0 : ℝ) (1 / 2) = Set.Ico (c - 1 / 2) c := by
  ext t
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht0, ht1⟩
    exact ⟨c - t, ⟨by linarith, by linarith⟩, by ring⟩

private lemma subst_integrand_eq (p u X : ℝ) (hp0 : 0 < p) (hu0 : 0 < u) :
    ((1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1)) *
        (p * X * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ (p - 1)) =
      (1 / 2 : ℝ) ^ p * X := by
  have hpow : ((1 / 2 : ℝ) * u ^ (1 / p)) ^ (p - 1) =
      (1 / 2 : ℝ) ^ (p - 1) * u ^ (1 - 1 / p) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu0.le _)]
    congr 1
    rw [← Real.rpow_mul hu0.le]
    congr 1
    field_simp [hp0.ne']
  have hu_combine : u ^ (1 / p - 1) * u ^ (1 - 1 / p) = 1 := by
    rw [← Real.rpow_add hu0]
    have hzero : (1 / p - 1) + (1 - 1 / p) = 0 := by ring
    rw [hzero, Real.rpow_zero]
  have hhalf_combine : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (p - 1) = (1 / 2 : ℝ) ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  have hpp : (1 / p) * p = 1 := by field_simp [hp0.ne']
  rw [hpow]
  calc ((1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1)) *
        (p * X * ((1 / 2 : ℝ) ^ (p - 1) * u ^ (1 - 1 / p)))
      = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (p - 1)) * ((1 / p) * p) *
          (u ^ (1 / p - 1) * u ^ (1 - 1 / p)) * X := by ring
    _ = (1 / 2 : ℝ) ^ p * 1 * 1 * X := by rw [hhalf_combine, hpp, hu_combine]
    _ = (1 / 2 : ℝ) ^ p * X := by ring

private lemma lintegral_rpow_subst {p : ℝ} (hp0 : 0 < p) (F : ℝ → ℝ) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (p * F θ * θ ^ (p - 1)) =
      ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p))) := by
  have himg := image_half_rpow_Ioc (p := p) hp0
  have hderiv : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ (1 / p))
        ((1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1)) (Set.Ioc (0 : ℝ) 1) u := by
    intro u hu
    have hbase : HasDerivAt (fun u : ℝ => u ^ (1 / p)) ((1 / p) * u ^ (1 / p - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu.1))
    have h := hbase.const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * ((1 / p) * u ^ (1 / p - 1)) =
        (1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1) := by ring
    rw [heq] at h
    exact h.hasDerivWithinAt
  have hmono : MonotoneOn (fun u : ℝ => (1 / 2 : ℝ) * u ^ (1 / p)) (Set.Ioc (0 : ℝ) 1) := by
    intro a ha b _ hab
    have hpow : a ^ (1 / p) ≤ b ^ (1 / p) :=
      Real.rpow_le_rpow ha.1.le hab (by positivity)
    dsimp only
    linarith
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioc hderiv hmono (fun θ => ENNReal.ofReal (p * F θ * θ ^ (p - 1)))
  rw [himg] at hcov
  rw [hcov]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hfu_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1) := by
    have h := Real.rpow_nonneg hu.1.le (1 / p - 1)
    positivity
  rw [← ENNReal.ofReal_mul hfu_nonneg]
  congr 1
  exact subst_integrand_eq p u (F ((1 / 2 : ℝ) * u ^ (1 / p))) hp0 hu.1

private lemma lintegral_half_comp_mul (G : ℝ → ℝ) :
    ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * G ((1 / 2 : ℝ) * u)) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (G θ) := by
  have himg : (fun u : ℝ => (1 / 2 : ℝ) * u) '' Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (0 : ℝ) (1 / 2) := by
    ext θ
    constructor
    · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨2 * θ, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => (1 / 2 : ℝ) * u) (1 / 2 : ℝ) (Set.Ioc (0 : ℝ) 1) u := by
    intro u _
    have h : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u) (1 / 2 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul (1 / 2 : ℝ)
    exact h.hasDerivWithinAt
  have hmono : MonotoneOn (fun u : ℝ => (1 / 2 : ℝ) * u) (Set.Ioc (0 : ℝ) 1) := by
    intro a _ b _ hab
    dsimp only
    linarith
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioc hderiv hmono (fun θ => ENNReal.ofReal (G θ))
  rw [himg] at hcov
  have h1 : ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * G ((1 / 2 : ℝ) * u)) =
      ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (G ((1 / 2 : ℝ) * u)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [h1, ← hcov]

private lemma lintegral_Ioc_add_left (H : ℝ → ENNReal) (c : ℝ) :
    ∫⁻ t in Set.Ioc c (c + 1 / 2), H t =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (θ + c) := by
  have hderiv : ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun θ : ℝ => θ + c) 1 (Set.Ioc (0 : ℝ) (1 / 2)) θ := by
    intro θ _
    have h : HasDerivAt (fun θ : ℝ => θ + c) 1 θ := by
      simpa using (hasDerivAt_id θ).add_const c
    exact h.hasDerivWithinAt
  have hmono : MonotoneOn (fun θ : ℝ => θ + c) (Set.Ioc (0 : ℝ) (1 / 2)) := by
    intro a _ b _ hab
    dsimp only
    linarith
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioc hderiv hmono H
  rw [image_add_Ioc c] at hcov
  simpa using hcov

private lemma lintegral_Ioc_sub_left (H : ℝ → ENNReal) (c : ℝ) :
    ∫⁻ t in Set.Ioc (c - 1 / 2) c, H t =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (c - θ) := by
  have hderiv : ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun θ : ℝ => c - θ) (-1) (Set.Ioc (0 : ℝ) (1 / 2)) θ := by
    intro θ _
    have h : HasDerivAt (fun θ : ℝ => c - θ) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub c
    exact h.hasDerivWithinAt
  have hanti : AntitoneOn (fun θ : ℝ => c - θ) (Set.Ioc (0 : ℝ) (1 / 2)) := by
    intro a _ b _ hab
    dsimp only
    linarith
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    measurableSet_Ioc hderiv hanti H
  rw [image_sub_Ico c] at hcov
  rw [MeasureTheory.restrict_Ico_eq_restrict_Ioc] at hcov
  simpa using hcov

private lemma iUnion_Ioc_half :
    (⋃ k : ℕ, Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2)) = Set.Ioi (1 / 2 : ℝ) := by
  ext t
  constructor
  · intro ht
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 / 2 := by
      simp
    exact lt_of_le_of_lt hk1 hk.1
  · intro ht
    have ht' : (1 / 2 : ℝ) < t := ht
    set s : ℝ := t - 1 / 2 with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    have hk : ∃ k : ℕ, (k : ℝ) < s ∧ s ≤ (k : ℝ) + 1 := by
      by_cases hfl : ((Nat.floor s : ℕ) : ℝ) = s
      · have hpos : 0 < Nat.floor s := by
          have hlt : (0 : ℝ) < (Nat.floor s : ℝ) := by rw [hfl]; exact hs0
          exact_mod_cast hlt
        have hcast : ((Nat.floor s - 1 : ℕ) : ℝ) = (Nat.floor s : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hpos)]
          norm_num
        refine ⟨Nat.floor s - 1, ?_, ?_⟩
        · rw [hcast, hfl]; linarith
        · rw [hcast, hfl]; linarith
      · have hlt : ((Nat.floor s : ℕ) : ℝ) < s :=
          lt_of_le_of_ne (Nat.floor_le hs0.le) hfl
        exact ⟨Nat.floor s, hlt, (Nat.lt_floor_add_one s).le⟩
    obtain ⟨k, hk1, hk2⟩ := hk
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    constructor <;> linarith

private lemma lintegral_Ioi_partition (H : ℝ → ENNReal) :
    (∫⁻ t in Set.Ioi (0 : ℝ), H t) =
      (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), H t) +
        ∑' k : ℕ, ((∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1), H t) +
                   (∫⁻ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2), H t)) := by
  have hsplit0 : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioi (1 / 2) := by
    ext t
    constructor
    · intro ht
      by_cases h : t ≤ (1 / 2 : ℝ)
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h0, _⟩ | h)
      · exact h0
      · show (0 : ℝ) < t
        have h' : (1 / 2 : ℝ) < t := h
        linarith
  have hdisj0 : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioi (1 / 2)) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    exact not_lt.mpr h1.2 h2
  have hdisj : Pairwise (Function.onFun Disjoint
      fun k : ℕ => Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2)) := by
    intro k m hkm
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    rcases lt_or_gt_of_ne hkm with hlt | hlt
    · have hcast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have hcast : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith [h1.1, h2.2]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), H t
      = ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioi (1 / 2), H t := by rw [hsplit0]
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), H t) + (∫⁻ t in Set.Ioi (1 / 2), H t) :=
        MeasureTheory.lintegral_union measurableSet_Ioi hdisj0
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), H t) +
          (∫⁻ t in ⋃ k : ℕ, Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2), H t) := by
        rw [iUnion_Ioc_half]
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), H t) +
          ∑' k : ℕ, (∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2), H t) := by
        rw [MeasureTheory.lintegral_iUnion (fun k => measurableSet_Ioc) hdisj]
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), H t) +
          ∑' k : ℕ, ((∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1), H t) +
                     (∫⁻ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2), H t)) := by
        congr 1
        refine tsum_congr fun k => ?_
        have hun : Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2) =
            Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) ∪
              Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2) := by
          ext t
          constructor
          · intro ht
            by_cases h : t ≤ (k : ℝ) + 1
            · exact Or.inl ⟨ht.1, h⟩
            · exact Or.inr ⟨lt_of_not_ge h, ht.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, by linarith⟩
            · exact ⟨by linarith, h2⟩
        rw [hun]
        have hd : Disjoint (Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1))
            (Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2)) := by
          rw [Set.disjoint_left]
          intro t h1 h2
          exact not_lt.mpr h1.2 h2.1
        exact MeasureTheory.lintegral_union measurableSet_Ioc hd

/-! ## Section 5: the Gaussian `L^p` integral and branch comparisons -/

private lemma lintegral_gk_pow_Ioi {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (_hp1 : p < 1) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (gk y t ^ p * t ^ (p - 1)) =
      ENNReal.ofReal (Real.Gamma (p / 2) / (2 * (p * Real.pi) ^ (p / 2))) := by
  set b : ℝ := p * Real.pi / y with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hfun : ∀ t ∈ Set.Ioi (0 : ℝ),
      gk y t ^ p * t ^ (p - 1) =
        y ^ (-(p / 2)) * (t ^ (p - 1) * Real.exp (-b * t ^ 2)) := by
    intro t _
    rw [gk_pow_eq hy]
    rw [hbdef]
    ring
  have hcast : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (gk y t ^ p * t ^ (p - 1)) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (y ^ (-(p / 2)) * (t ^ (p - 1) * Real.exp (-b * t ^ 2))) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hfun t ht]
  rw [hcast]
  have hint : IntegrableOn
      (fun t : ℝ => y ^ (-(p / 2)) * (t ^ (p - 1) * Real.exp (-b * t ^ 2))) (Set.Ioi (0 : ℝ)) := by
    have hbase : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-b * t ^ 2))
        (Set.Ioi (0 : ℝ)) :=
      integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith : -1 < p - 1)
    exact hbase.const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => y ^ (-(p / 2)) * (t ^ (p - 1) * Real.exp (-b * t ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have h1 : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg ht0.le _
    have h2 : 0 ≤ Real.exp (-b * t ^ 2) := (Real.exp_pos _).le
    have h3 : 0 ≤ y ^ (-(p / 2)) := Real.rpow_nonneg hy.le _
    positivity
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hIoi : ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-b * t ^ 2) =
      b ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := p - 1) (b := b)
      (by norm_num) (by linarith) hb
    have hA : -(p - 1 + 1) / (2 : ℝ) = -(p / 2) := by ring
    have hB : (p - 1 + 1) / 2 = p / 2 := by ring
    have hrpow2 : ∀ t : ℝ, t ^ (2 : ℝ) = t ^ (2 : ℕ) := fun t => Real.rpow_two t
    rw [hA, hB] at h
    simpa only [hrpow2] using h
  rw [MeasureTheory.integral_const_mul, hIoi]
  have hcomb : y ^ (-(p / 2)) * b ^ (-(p / 2)) = ((p * Real.pi) ^ (p / 2))⁻¹ := by
    rw [← Real.mul_rpow hy.le hb.le]
    have hyb : y * b = p * Real.pi := by rw [hbdef]; field_simp [hy.ne']
    rw [hyb, Real.rpow_neg (mul_pos hp0 Real.pi_pos).le]
  calc y ^ (-(p / 2)) * (b ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2))
      = (y ^ (-(p / 2)) * b ^ (-(p / 2))) * (1 / 2) * Real.Gamma (p / 2) := by ring
    _ = ((p * Real.pi) ^ (p / 2))⁻¹ * (1 / 2) * Real.Gamma (p / 2) := by rw [hcomb]
    _ = Real.Gamma (p / 2) / (2 * (p * Real.pi) ^ (p / 2)) := by
        have hπpos : 0 < (p * Real.pi) ^ (p / 2) :=
          Real.rpow_pos_of_pos (mul_pos hp0 Real.pi_pos) _
        field_simp

private lemma sqrt_inv_eq_rpow_neg {y : ℝ} (hy : 0 < y) :
    (Real.sqrt y)⁻¹ = y ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]

private lemma hk_plus_eq {y p θ : ℝ} (hy : 0 < y) (m : ℕ) :
    p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + (m : ℝ)) =
      p * y ^ (-(p / 2)) *
        Real.exp (-Real.pi / y * (((m : ℝ) + θ) ^ 2 - (1 - p) * θ ^ 2)) * θ ^ (p - 1) := by
  rw [gk_pow_eq (p := p - 1) hy]
  unfold gk
  rw [sqrt_inv_eq_rpow_neg hy]
  have hpow : y ^ (-((p - 1) / 2)) * y ^ (-(1 / 2 : ℝ)) = y ^ (-(p / 2)) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hexp : Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2) *
        Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y) =
      Real.exp (-Real.pi / y * (((m : ℝ) + θ) ^ 2 - (1 - p) * θ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hy.ne']
    ring
  calc p * (y ^ (-((p - 1) / 2)) * Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2)) *
        θ ^ (p - 1) * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y))
      = p * (y ^ (-((p - 1) / 2)) * y ^ (-(1 / 2 : ℝ))) *
          (Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2) *
            Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)) * θ ^ (p - 1) := by ring
    _ = p * y ^ (-(p / 2)) *
          Real.exp (-Real.pi / y * (((m : ℝ) + θ) ^ 2 - (1 - p) * θ ^ 2)) * θ ^ (p - 1) := by
        rw [hpow, hexp]

private lemma hk_minus_eq {y p θ : ℝ} (hy : 0 < y) (m : ℕ) :
    p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - (m : ℝ)) =
      p * y ^ (-(p / 2)) *
        Real.exp (-Real.pi / y * (((m : ℝ) - θ) ^ 2 - (1 - p) * θ ^ 2)) * θ ^ (p - 1) := by
  rw [gk_pow_eq (p := p - 1) hy]
  unfold gk
  rw [sqrt_inv_eq_rpow_neg hy]
  have hpow : y ^ (-((p - 1) / 2)) * y ^ (-(1 / 2 : ℝ)) = y ^ (-(p / 2)) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hexp : Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2) *
        Real.exp (-Real.pi * (θ - (m : ℝ)) ^ 2 / y) =
      Real.exp (-Real.pi / y * (((m : ℝ) - θ) ^ 2 - (1 - p) * θ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hy.ne']
    ring
  calc p * (y ^ (-((p - 1) / 2)) * Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2)) *
        θ ^ (p - 1) * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * (θ - (m : ℝ)) ^ 2 / y))
      = p * (y ^ (-((p - 1) / 2)) * y ^ (-(1 / 2 : ℝ))) *
          (Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2) *
            Real.exp (-Real.pi * (θ - (m : ℝ)) ^ 2 / y)) * θ ^ (p - 1) := by ring
    _ = p * y ^ (-(p / 2)) *
          Real.exp (-Real.pi / y * (((m : ℝ) - θ) ^ 2 - (1 - p) * θ ^ 2)) * θ ^ (p - 1) := by
        rw [hpow, hexp]

private lemma lintegral_hk_minus_le {y p : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 5 / 4)
    (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : 1 ≤ m) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - (m : ℝ)))) ≤
      (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (gk y ((m : ℝ) - θ) ^ p * ((m : ℝ) - θ) ^ (p - 1))) := by
  let F : ℝ → ℝ := fun θ =>
    y ^ (-(p / 2)) * Real.exp (-Real.pi / y * (((m : ℝ) - θ) ^ 2 - (1 - p) * θ ^ 2))
  have h1 : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - (m : ℝ)))) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (p * F θ * θ ^ (p - 1)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [hk_minus_eq hy0 m]
    congr 1
    dsimp only [F]
    ring
  have h2 : (∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p)))) ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) * (gk y ((m : ℝ) - (1 / 2 : ℝ) * u) ^ p *
          ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1))) := by
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    have hpt := exp_minus_pointwise_le (y := y) (p := p) (u := u) (m := m)
      hy0 hy1 hp0 hp1 hu.1 hu.2 hm
    have hy_nn : 0 ≤ y ^ (-(p / 2)) := Real.rpow_nonneg hy0.le _
    have hmul := mul_le_mul_of_nonneg_left hpt hy_nn
    have hgk : gk y ((m : ℝ) - (1 / 2 : ℝ) * u) ^ p =
        y ^ (-(p / 2)) * Real.exp (-Real.pi * p / y * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ 2) := by
      rw [gk_pow_eq hy0]
      congr 2
      ring
    calc (1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p))
        = y ^ (-(p / 2)) * ((1 / 2 : ℝ) ^ p * Real.exp (-Real.pi / y *
            (((m : ℝ) - (1 / 2 : ℝ) * u ^ (1 / p)) ^ 2 -
              (1 - p) * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ 2))) := by
          dsimp only [F]; ring
      _ ≤ y ^ (-(p / 2)) * ((1 / 2 : ℝ) * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1) *
            Real.exp (-Real.pi * p / y * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ 2)) := hmul
      _ = (1 / 2 : ℝ) * (gk y ((m : ℝ) - (1 / 2 : ℝ) * u) ^ p *
            ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1)) := by
          rw [hgk]; ring
  have h3 : (∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) * (gk y ((m : ℝ) - (1 / 2 : ℝ) * u) ^ p *
          ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1)))) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (gk y ((m : ℝ) - θ) ^ p * ((m : ℝ) - θ) ^ (p - 1)) := by
    have h := lintegral_half_comp_mul (fun t : ℝ =>
      gk y ((m : ℝ) - t) ^ p * ((m : ℝ) - t) ^ (p - 1))
    simpa only [mul_assoc] using h
  calc (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - (m : ℝ))))
      = ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (p * F θ * θ ^ (p - 1)) := h1
    _ = ∫⁻ u in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p))) :=
        lintegral_rpow_subst hp0 F
    _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((1 / 2 : ℝ) * (gk y ((m : ℝ) - (1 / 2 : ℝ) * u) ^ p *
            ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1))) := h2
    _ = ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (gk y ((m : ℝ) - θ) ^ p * ((m : ℝ) - θ) ^ (p - 1)) := h3

private lemma lintegral_hk_plus_le {y p : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 5 / 4)
    (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : 1 ≤ m) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + (m : ℝ)))) ≤
      (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (gk y ((m : ℝ) + θ) ^ p * ((m : ℝ) + θ) ^ (p - 1))) := by
  let F : ℝ → ℝ := fun θ =>
    y ^ (-(p / 2)) * Real.exp (-Real.pi / y * (((m : ℝ) + θ) ^ 2 - (1 - p) * θ ^ 2))
  have h1 : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + (m : ℝ)))) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (p * F θ * θ ^ (p - 1)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [hk_plus_eq hy0 m]
    congr 1
    dsimp only [F]
    ring
  have h2 : (∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p)))) ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) * (gk y ((m : ℝ) + (1 / 2 : ℝ) * u) ^ p *
          ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1))) := by
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    have hpt := exp_plus_pointwise_le (y := y) (p := p) (u := u) (m := m)
      hy0 hy1 hp0 hp1 hu.1 hu.2 hm
    have hy_nn : 0 ≤ y ^ (-(p / 2)) := Real.rpow_nonneg hy0.le _
    have hmul := mul_le_mul_of_nonneg_left hpt hy_nn
    have hgk : gk y ((m : ℝ) + (1 / 2 : ℝ) * u) ^ p =
        y ^ (-(p / 2)) * Real.exp (-Real.pi * p / y * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ 2) := by
      rw [gk_pow_eq hy0]
      congr 2
      ring
    calc (1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p))
        = y ^ (-(p / 2)) * ((1 / 2 : ℝ) ^ p * Real.exp (-Real.pi / y *
            (((m : ℝ) + (1 / 2 : ℝ) * u ^ (1 / p)) ^ 2 -
              (1 - p) * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ 2))) := by
          dsimp only [F]; ring
      _ ≤ y ^ (-(p / 2)) * ((1 / 2 : ℝ) * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1) *
            Real.exp (-Real.pi * p / y * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ 2)) := hmul
      _ = (1 / 2 : ℝ) * (gk y ((m : ℝ) + (1 / 2 : ℝ) * u) ^ p *
            ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1)) := by
          rw [hgk]; ring
  have h3 : (∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) * (gk y ((m : ℝ) + (1 / 2 : ℝ) * u) ^ p *
          ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1)))) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (gk y ((m : ℝ) + θ) ^ p * ((m : ℝ) + θ) ^ (p - 1)) := by
    have h := lintegral_half_comp_mul (fun t : ℝ =>
      gk y ((m : ℝ) + t) ^ p * ((m : ℝ) + t) ^ (p - 1))
    simpa only [mul_assoc] using h
  calc (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + (m : ℝ))))
      = ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (p * F θ * θ ^ (p - 1)) := h1
    _ = ∫⁻ u in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p))) :=
        lintegral_rpow_subst hp0 F
    _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((1 / 2 : ℝ) * (gk y ((m : ℝ) + (1 / 2 : ℝ) * u) ^ p *
            ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1))) := h2
    _ = ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (gk y ((m : ℝ) + θ) ^ p * ((m : ℝ) + θ) ^ (p - 1)) := h3

private lemma pg_pointwise_bound {y p θ : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1)
    (hθ : 0 < θ) :
    pg y θ ^ p * θ ^ (p - 1) ≤ gk y θ ^ p * θ ^ (p - 1) +
      ∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                 p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
  have hT_nn : 0 ≤ ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
    tsum_nonneg fun k => add_nonneg (gk_nonneg hy) (gk_nonneg hy)
  have htan := rpow_add_le_tangent (a := gk y θ)
    (b := ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))))
    (gk_pos hy) hT_nn hp0 hp1
  have hθnn : 0 ≤ θ ^ (p - 1) := Real.rpow_nonneg hθ.le _
  have hmul := mul_le_mul_of_nonneg_right htan hθnn
  have hdist : p * gk y θ ^ (p - 1) *
        (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ)))) * θ ^ (p - 1) =
      ∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                 p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
    have hrearr : p * gk y θ ^ (p - 1) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ)))) * θ ^ (p - 1) =
        (p * gk y θ ^ (p - 1) * θ ^ (p - 1)) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ)))) := by ring
    rw [hrearr, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  calc pg y θ ^ p * θ ^ (p - 1)
      = (gk y θ + ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) +
          gk y (θ - ((k + 1 : ℕ) : ℝ)))) ^ p * θ ^ (p - 1) := by rw [pg_split hy]
    _ ≤ (gk y θ ^ p + p * gk y θ ^ (p - 1) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) +
            gk y (θ - ((k + 1 : ℕ) : ℝ))))) * θ ^ (p - 1) := hmul
    _ = gk y θ ^ p * θ ^ (p - 1) + p * gk y θ ^ (p - 1) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) +
            gk y (θ - ((k + 1 : ℕ) : ℝ)))) * θ ^ (p - 1) := by ring
    _ = gk y θ ^ p * θ ^ (p - 1) +
          ∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                     p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
        rw [hdist]

private lemma disjoint_Ioc_half :
    Pairwise (Function.onFun Disjoint fun k : ℕ => Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2)) := by
  intro k m hkm
  rw [Function.onFun, Set.disjoint_left]
  intro t h1 h2
  rcases lt_or_gt_of_ne hkm with hlt | hlt
  · have hcast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
    linarith [h1.2, h2.1]
  · have hcast : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    linarith [h1.1, h2.2]

private lemma lintegral_Ioi_half_partition (H : ℝ → ENNReal) :
    (∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t) =
      ∑' k : ℕ, ((∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1), H t) +
                 (∫⁻ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2), H t)) := by
  calc (∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t)
      = ∫⁻ t in ⋃ k : ℕ, Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2), H t := by
          rw [iUnion_Ioc_half]
    _ = ∑' k : ℕ, ∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2), H t := by
          rw [MeasureTheory.lintegral_iUnion (fun k => measurableSet_Ioc) disjoint_Ioc_half]
    _ = ∑' k : ℕ, ((∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1), H t) +
                   (∫⁻ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2), H t)) := by
          refine tsum_congr fun k => ?_
          have hun : Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2) =
              Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) ∪
                Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2) := by
            ext t
            constructor
            · intro ht
              by_cases h : t ≤ (k : ℝ) + 1
              · exact Or.inl ⟨ht.1, h⟩
              · exact Or.inr ⟨lt_of_not_ge h, ht.2⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, by linarith⟩
              · exact ⟨by linarith, h2⟩
          rw [hun]
          have hd : Disjoint (Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1))
              (Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2)) := by
            rw [Set.disjoint_left]
            intro t h1 h2
            exact not_lt.mpr h1.2 h2.1
          exact MeasureTheory.lintegral_union measurableSet_Ioc hd

private lemma lintegral_pg_le {y p : ℝ} (hy0 : 0 < y) (_hy1 : y ≤ 5 / 4)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (pg y θ ^ p * θ ^ (p - 1))) ≤
      (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (gk y θ ^ p * θ ^ (p - 1))) +
        ∑' k : ℕ,
          ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)))) +
           (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))))) := by
  let A : ℝ → ENNReal := fun θ => ENNReal.ofReal (gk y θ ^ p * θ ^ (p - 1))
  let Bp : ℕ → ℝ → ENNReal := fun k θ =>
    ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)))
  let Bm : ℕ → ℝ → ENNReal := fun k θ =>
    ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ)))
  have hgkm : Measurable (fun θ : ℝ => gk y θ) := (gk_continuous y).measurable
  have hpowm : Measurable (fun θ : ℝ => θ ^ (p - 1)) := by measurability
  have hmeasBp : ∀ k : ℕ, Measurable (Bp k) := by
    intro k
    apply ENNReal.measurable_ofReal.comp
    have h1 : Measurable (fun θ : ℝ => gk y θ ^ (p - 1)) := hgkm.pow_const (p - 1)
    have h3 : Measurable (fun θ : ℝ => gk y (θ + ((k + 1 : ℕ) : ℝ))) :=
      hgkm.comp (measurable_id.add measurable_const)
    exact ((measurable_const.mul h1).mul hpowm).mul h3
  have hmeasBm : ∀ k : ℕ, Measurable (Bm k) := by
    intro k
    apply ENNReal.measurable_ofReal.comp
    have h1 : Measurable (fun θ : ℝ => gk y θ ^ (p - 1)) := hgkm.pow_const (p - 1)
    have h3 : Measurable (fun θ : ℝ => gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
      hgkm.comp (measurable_id.sub measurable_const)
    exact ((measurable_const.mul h1).mul hpowm).mul h3
  have hmeasA : Measurable A := by
    apply ENNReal.measurable_ofReal.comp
    exact (hgkm.pow_const p).mul hpowm
  have hpt : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))),
      ENNReal.ofReal (pg y θ ^ p * θ ^ (p - 1)) ≤ A θ + ∑' k : ℕ, (Bp k θ + Bm k θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hb := pg_pointwise_bound hy0 hp0 hp1 hθ.1
    have hnnC : 0 ≤ p * gk y θ ^ (p - 1) * θ ^ (p - 1) := by
      have h1 : 0 ≤ gk y θ ^ (p - 1) := Real.rpow_nonneg (gk_nonneg hy0) _
      have h2 : 0 ≤ θ ^ (p - 1) := Real.rpow_nonneg hθ.1.le _
      positivity
    have hsumm : Summable (fun k : ℕ =>
        p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
        p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
      have hs := (summable_gk_shift_plus (y := y) (θ := θ) hy0).add
        (summable_gk_shift_minus (y := y) (θ := θ) hy0)
      have hmul := hs.mul_left (p * gk y θ ^ (p - 1) * θ ^ (p - 1))
      refine hmul.congr fun k => ?_
      ring
    have hnnp : ∀ k : ℕ, 0 ≤ p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
        gk y (θ + ((k + 1 : ℕ) : ℝ)) := fun k =>
      mul_nonneg hnnC (gk_nonneg hy0)
    have hnnm : ∀ k : ℕ, 0 ≤ p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
        gk y (θ - ((k + 1 : ℕ) : ℝ)) := fun k =>
      mul_nonneg hnnC (gk_nonneg hy0)
    have hnnA : 0 ≤ gk y θ ^ p * θ ^ (p - 1) :=
      mul_nonneg (Real.rpow_nonneg (gk_nonneg hy0) p) (Real.rpow_nonneg hθ.1.le _)
    calc ENNReal.ofReal (pg y θ ^ p * θ ^ (p - 1))
        ≤ ENNReal.ofReal (gk y θ ^ p * θ ^ (p - 1) +
            ∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                       p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ)))) :=
          ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal (gk y θ ^ p * θ ^ (p - 1)) +
            ENNReal.ofReal (∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ)))) := by
          rw [ENNReal.ofReal_add hnnA (tsum_nonneg fun k => add_nonneg (hnnp k) (hnnm k))]
      _ = A θ + ∑' k : ℕ, (Bp k θ + Bm k θ) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => add_nonneg (hnnp k) (hnnm k)) hsumm]
          congr 1
          refine tsum_congr fun k => ?_
          rw [ENNReal.ofReal_add (hnnp k) (hnnm k)]
  have hmeas_tsum : Measurable (fun θ : ℝ => ∑' k : ℕ, (Bp k θ + Bm k θ)) := by
    apply Measurable.tsum
    intro k
    exact (hmeasBp k).add (hmeasBm k)
  calc (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (pg y θ ^ p * θ ^ (p - 1)))
      ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), (A θ + ∑' k : ℕ, (Bp k θ + Bm k θ)) :=
        MeasureTheory.lintegral_mono_ae hpt
    _ = (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), A θ) +
          ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ∑' k : ℕ, (Bp k θ + Bm k θ) := by
        rw [MeasureTheory.lintegral_add_right' A hmeas_tsum.aemeasurable]
    _ = (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), A θ) +
          ∑' k : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), (Bp k θ + Bm k θ) := by
        refine congrArg (fun x => (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), A θ) + x) ?_
        exact MeasureTheory.lintegral_tsum (μ := volume.restrict (Set.Ioc (0 : ℝ) (1 / 2)))
          (f := fun k θ => Bp k θ + Bm k θ)
          (fun k => ((hmeasBp k).add (hmeasBm k)).aemeasurable)
    _ = (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), A θ) +
          ∑' k : ℕ, ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Bp k θ) +
                     (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Bm k θ)) := by
        congr 1
        refine tsum_congr fun k => ?_
        rw [MeasureTheory.lintegral_add_right' (Bp k) (hmeasBm k).aemeasurable]

theorem periodicGaussian1D_weighted_lp_le_small_y_zero {y p : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 5 / 4) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + m) ^ 2 / y)) ^ p *
        |θ| ^ (p - 1) ≤
      Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
  let H : ℝ → ENNReal := fun t => ENNReal.ofReal (gk y t ^ p * t ^ (p - 1))
  let P : ℝ → ENNReal := fun t => ENNReal.ofReal (pg y t ^ p * t ^ (p - 1))
  have hgoal : (∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1))) ≤
      ENNReal.ofReal (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) := by
    have hsym : (∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1))) =
        2 * (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ) := by
      have hIoc : Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) =
          Set.Ioc (-(1 / 2 : ℝ)) 0 ∪ Set.Ioc (0 : ℝ) (1 / 2) := by
        ext t
        constructor
        · intro ht
          by_cases h : t ≤ 0
          · exact Or.inl ⟨ht.1, h⟩
          · exact Or.inr ⟨lt_of_not_ge h, ht.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith⟩
          · exact ⟨by linarith, h2⟩
      have hdisj : Disjoint (Set.Ioc (-(1 / 2 : ℝ)) 0) (Set.Ioc (0 : ℝ) (1 / 2)) := by
        rw [Set.disjoint_left]
        intro t h1 h2
        linarith [h1.2, h2.1]
      have hneg : (∫⁻ θ in Set.Ioc (-(1 / 2 : ℝ)) 0,
            ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1))) =
          ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ := by
        have hsub := lintegral_Ioc_sub_left
          (fun t => ENNReal.ofReal (pg y t ^ p * |t| ^ (p - 1))) 0
        rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by ring] at hsub
        refine hsub.trans ?_
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        dsimp only [P]
        rw [zero_sub, pg_even, abs_neg, abs_of_pos hθ.1]
      calc (∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
            ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1)))
          = ∫⁻ θ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2),
              ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1)) := by
              rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc]
        _ = (∫⁻ θ in Set.Ioc (-(1 / 2 : ℝ)) 0,
              ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1))) +
            (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1))) := by
              rw [hIoc, MeasureTheory.lintegral_union measurableSet_Ioc hdisj]
        _ = (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ) +
            (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ) := by
              rw [hneg]
              congr 1
              refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
              dsimp only [P]
              rw [abs_of_pos hθ.1]
        _ = 2 * (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ) := by ring
    have hP : ∀ k : ℕ,
        (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (gk y (((k + 1 : ℕ) : ℝ) + θ) ^ p *
            (((k + 1 : ℕ) : ℝ) + θ) ^ (p - 1))) =
        ∫⁻ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2), H t := by
      intro k
      have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have h1 : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
            ENNReal.ofReal (gk y (((k + 1 : ℕ) : ℝ) + θ) ^ p *
              (((k + 1 : ℕ) : ℝ) + θ) ^ (p - 1))) =
          ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (θ + ((k + 1 : ℕ) : ℝ)) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        dsimp only [H]
        have harg : ((k + 1 : ℕ) : ℝ) + θ = θ + ((k + 1 : ℕ) : ℝ) := by ring
        rw [harg]
      rw [h1, hc, ← lintegral_Ioc_add_left H ((k : ℝ) + 1)]
      congr 1
      ring_nf
    have hM : ∀ k : ℕ,
        (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (gk y (((k + 1 : ℕ) : ℝ) - θ) ^ p *
            (((k + 1 : ℕ) : ℝ) - θ) ^ (p - 1))) =
        ∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1), H t := by
      intro k
      have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hc, ← lintegral_Ioc_sub_left H ((k : ℝ) + 1)]
      congr 1
      ring_nf
    have hmain : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ) ≤
        ENNReal.ofReal (Real.Gamma (p / 2) / (2 * (p * Real.pi) ^ (p / 2))) := by
      have hle := lintegral_pg_le hy0 hy1 hp0 hp1
      have htail : (∑' k : ℕ,
            ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                  gk y (θ + ((k + 1 : ℕ) : ℝ)))) +
             (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                  gk y (θ - ((k + 1 : ℕ) : ℝ)))))) ≤
          ∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t := by
        have h1 : (∑' k : ℕ,
              ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                    gk y (θ + ((k + 1 : ℕ) : ℝ)))) +
               (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                    gk y (θ - ((k + 1 : ℕ) : ℝ)))))) ≤
            ∑' k : ℕ,
              ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (gk y (((k + 1 : ℕ) : ℝ) + θ) ^ p *
                    (((k + 1 : ℕ) : ℝ) + θ) ^ (p - 1))) +
               (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (gk y (((k + 1 : ℕ) : ℝ) - θ) ^ p *
                    (((k + 1 : ℕ) : ℝ) - θ) ^ (p - 1)))) := by
          refine Summable.tsum_le_tsum (fun k => ?_) CompleteLattice.summable CompleteLattice.summable
          exact add_le_add (lintegral_hk_plus_le hy0 hy1 hp0 hp1 (k + 1) (by omega))
            (lintegral_hk_minus_le hy0 hy1 hp0 hp1 (k + 1) (by omega))
        have h2 : (∑' k : ℕ,
              ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (gk y (((k + 1 : ℕ) : ℝ) + θ) ^ p *
                    (((k + 1 : ℕ) : ℝ) + θ) ^ (p - 1))) +
               (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (gk y (((k + 1 : ℕ) : ℝ) - θ) ^ p *
                    (((k + 1 : ℕ) : ℝ) - θ) ^ (p - 1))))) =
            ∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t := by
          rw [lintegral_Ioi_half_partition H]
          refine tsum_congr fun k => ?_
          rw [hP k, hM k]
          exact add_comm _ _
        exact le_trans h1 (le_of_eq h2)
      have hsplit0 : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioi (1 / 2) := by
        ext t
        constructor
        · intro ht
          by_cases h : t ≤ (1 / 2 : ℝ)
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr (lt_of_not_ge h)
        · rintro (⟨h0, _⟩ | h)
          · exact h0
          · have h' : (1 / 2 : ℝ) < t := h
            exact lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h'
      have hdisj0 : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioi (1 / 2)) := by
        rw [Set.disjoint_left]
        intro t h1 h2
        exact not_lt.mpr h1.2 h2
      calc (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ)
          ≤ (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                ENNReal.ofReal (gk y θ ^ p * θ ^ (p - 1))) +
              ∑' k : ℕ,
                ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                    ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                      gk y (θ + ((k + 1 : ℕ) : ℝ)))) +
                 (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
                    ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                      gk y (θ - ((k + 1 : ℕ) : ℝ))))) := hle
        _ ≤ (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H θ) +
              ∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t := by
              exact add_le_add (le_of_eq rfl) htail
        _ = ∫⁻ t in Set.Ioi (0 : ℝ), H t := by
              rw [← MeasureTheory.lintegral_union measurableSet_Ioi hdisj0]
              rw [hsplit0.symm]
        _ = ENNReal.ofReal (Real.Gamma (p / 2) / (2 * (p * Real.pi) ^ (p / 2))) :=
              lintegral_gk_pow_Ioi hy0 hp0 hp1
    rw [hsym]
    calc 2 * (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ)
        ≤ 2 * ENNReal.ofReal (Real.Gamma (p / 2) / (2 * (p * Real.pi) ^ (p / 2))) := by
          gcongr
      _ = ENNReal.ofReal (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) := by
          have h2 : (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          have hpos : (0 : ℝ) < (p * Real.pi) ^ (p / 2) :=
            Real.rpow_pos_of_pos (mul_pos hp0 Real.pi_pos) _
          field_simp
  change ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), pg y θ ^ p * |θ| ^ (p - 1) ≤ _
  have hfin : 0 ≤ᵐ[volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))]
      fun θ : ℝ => pg y θ ^ p * |θ| ^ (p - 1) := by
    filter_upwards with θ
    exact mul_nonneg (Real.rpow_nonneg (pg_nonneg hy0 θ) p)
      (Real.rpow_nonneg (abs_nonneg θ) _)
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => pg y θ ^ p * |θ| ^ (p - 1))
      (volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) := by
    apply Measurable.aestronglyMeasurable
    have hpgm : Measurable (pg y) := pg_measurable y
    exact (by measurability : Measurable fun θ : ℝ => pg y θ ^ p * |θ| ^ (p - 1))
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hfin hmeas]
  calc (∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ENNReal.ofReal (pg y θ ^ p * |θ| ^ (p - 1))).toReal
      ≤ (ENNReal.ofReal (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hgoal
    _ = Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
        rw [ENNReal.toReal_ofReal]
        positivity

end

end ExactGaussianSmallYCore
