import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Sub-Threshold Determinant Inequality for HKZ-Reduced Profiles

Pure-mathematics formalization of Theorem 1.3 (and its approximate
`(1 + ε)`-reduced extension): for any finite rank `d ≥ 1`, positive squared
orthogonalization lengths `y : Fin d → ℝ`, threshold `0 < Y_under ≤ y 0`,
and positive supermultiplicative Hermite-constant function `γ : ℕ → ℝ`,

  `∏ i : Fin d, min (y i) Y_under ≥ Y_under ^ d * (γ d) ^ (-(d : ℤ))`

and in the `(1 + ε)`-approximate case (`ε ≥ 0`),

  `∏ i : Fin d, min (y i) Y_under ≥ Y_under ^ d * ((1 + ε) * γ d) ^ (-(d : ℤ))`.
-/

namespace HKZSp2s

open scoped BigOperators

/-- Axiomatic properties of the Hermite constant function `γ : ℕ → ℝ`:
positivity for `k ≥ 1`, `γ 1 ≥ 1`, and supermultiplicativity
`γ a ^ a * γ b ^ b ≤ γ (a + b) ^ (a + b)` (from orthogonal direct sums). -/
structure IsHermiteConst (γ : ℕ → ℝ) : Prop where
  pos : ∀ k, 1 ≤ k → 0 < γ k
  one_le : 1 ≤ γ 1
  supermul : ∀ a b, 1 ≤ a → 1 ≤ b → γ a ^ a * γ b ^ b ≤ γ (a + b) ^ (a + b)

/-- Scaling a Hermite-constant function by `κ ≥ 1` preserves `IsHermiteConst`.
This models `(1 + ε)`-approximate HKZ reduction cleanly with `κ = 1 + ε`. -/
theorem IsHermiteConst.scale {γ : ℕ → ℝ} (hγ : IsHermiteConst γ) {κ : ℝ} (hκ : 1 ≤ κ) :
    IsHermiteConst (fun k => κ * γ k) where
  pos k hk := mul_pos (lt_of_lt_of_le zero_lt_one hκ) (hγ.pos k hk)
  one_le := by
    have h1 := hγ.one_le
    nlinarith
  supermul a b ha hb := by
    rw [mul_pow, mul_pow, mul_pow]
    have hpow : κ ^ a * κ ^ b = κ ^ (a + b) := (pow_add κ a b).symm
    have hκp : 0 ≤ κ ^ (a + b) := pow_nonneg (le_trans zero_le_one hκ) _
    calc
      (κ ^ a * γ a ^ a) * (κ ^ b * γ b ^ b)
          = κ ^ (a + b) * (γ a ^ a * γ b ^ b) := by rw [← hpow]; ring
      _ ≤ κ ^ (a + b) * γ (a + b) ^ (a + b) :=
          mul_le_mul_of_nonneg_left (hγ.supermul a b ha hb) hκp

/-- Monotonicity of the clamped ratio `min y Y / Y` with respect to `Y`. -/
theorem min_div_le_min_div {y Y₁ Y₂ : ℝ} (hy : 0 < y) (hY₁ : 0 < Y₁) (h₁₂ : Y₁ ≤ Y₂) :
    min y Y₂ / Y₂ ≤ min y Y₁ / Y₁ := by
  have hY₂ : 0 < Y₂ := lt_of_lt_of_le hY₁ h₁₂
  rw [div_le_div_iff₀ hY₂ hY₁]
  by_cases h1 : y ≤ Y₁
  · have h2 : y ≤ Y₂ := le_trans h1 h₁₂
    rw [min_eq_left h1, min_eq_left h2]
    exact mul_le_mul_of_nonneg_left h₁₂ hy.le
  · push_neg at h1
    rw [min_eq_right h1.le]
    calc
      min y Y₂ * Y₁ ≤ Y₂ * Y₁ := mul_le_mul_of_nonneg_right (min_le_right y Y₂) hY₁.le
      _ = Y₁ * Y₂ := mul_comm _ _

/-- Ratio form of the Hermite determinant bound on every contiguous sub-interval
`[a, b)` whose leading entry dominates the rest of the interval. -/
def IsPrefixDomHermite (γ : ℕ → ℝ) (κ : ℝ) {d : ℕ} (y : Fin d → ℝ) : Prop :=
  ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ d),
    (∀ (k : Fin (b - a)), y ⟨a + k.val, by omega⟩ ≤ y ⟨a, by omega⟩) →
    (y ⟨a, by omega⟩ / (κ * γ (b - a))) ^ (b - a) ≤
      ∏ k : Fin (b - a), y ⟨a + k.val, by omega⟩

/-- Full HKZ contiguous sub-interval Hermite condition (every projected sub-interval
`[a, b)` satisfies Hermite's inequality with first vector `y a`). -/
def IsHKZSubIntervalHermite (γ : ℕ → ℝ) (κ : ℝ) {d : ℕ} (y : Fin d → ℝ) : Prop :=
  ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ d),
    (y ⟨a, by omega⟩ / (κ * γ (b - a))) ^ (b - a) ≤
      ∏ k : Fin (b - a), y ⟨a + k.val, by omega⟩

theorem IsHKZSubIntervalHermite.toPrefixDom {γ : ℕ → ℝ} {κ : ℝ} {d : ℕ} {y : Fin d → ℝ}
    (h : IsHKZSubIntervalHermite γ κ y) : IsPrefixDomHermite γ κ y :=
  fun a b hab hb _ => h a b hab hb

/-- Nonnegative real product monotonicity helper (avoids version-sensitive `prod_le_prod` arity). -/
lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))

/-- Helper: splitting `∏ i : Fin d, f i` at `j ≤ d`. -/
private lemma prod_fin_split {d j : ℕ} (hj : j ≤ d) (f : Fin d → ℝ) :
    ∏ i : Fin d, f i =
      (∏ k : Fin j, f ⟨k.val, by omega⟩) *
      (∏ k : Fin (d - j), f ⟨j + k.val, by omega⟩) := by
  let e : Fin j ⊕ Fin (d - j) ≃ Fin d :=
    { toFun := fun
        | Sum.inl k => ⟨k.val, by omega⟩
        | Sum.inr k => ⟨j + k.val, by omega⟩
      invFun := fun i =>
        if h : i.val < j then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨i.val - j, by omega⟩
      left_inv := fun
        | Sum.inl k => by simp [k.isLt]
        | Sum.inr k => by
          have : ¬(j + k.val < j) := by omega
          simp [this]
      right_inv := fun i => by
        by_cases h : i.val < j
        · simp [h]
        · simp [h]
          exact Fin.ext (by dsimp; omega) }
  rw [← Equiv.prod_comp e f, Fintype.prod_sum_type]
  rfl

/-- Core normalized induction: for any `d ≥ 1`, positive `y : Fin d → ℝ` satisfying
`IsPrefixDomHermite γ 1 y`, and `IsHermiteConst γ`,
`γ d ^ (-d) ≤ ∏ i, min (y i) (y 0) / y 0`. -/
theorem sub_threshold_det_ratio_ineq {γ : ℕ → ℝ} (hγ : IsHermiteConst γ) :
    ∀ {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (_hy : ∀ i, 0 < y i)
      (_hH : IsPrefixDomHermite γ 1 y),
      (γ d) ^ (-(d : ℤ)) ≤ ∏ i : Fin d, (min (y i) (y ⟨0, hd⟩) / y ⟨0, hd⟩) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd y hy hH
    set y0 := y ⟨0, hd⟩
    have hy0 : 0 < y0 := hy ⟨0, hd⟩
    by_cases hall : ∀ i : Fin d, y i ≤ y0
    · -- All entries are at most `y0`; apply Hermite directly on `[0, d)`.
      have hmin : ∀ i : Fin d, min (y i) y0 = y i := fun i => min_eq_left (hall i)
      have hprod_eq :
          ∏ i : Fin d, (min (y i) y0 / y0) = (∏ i : Fin d, y i) / y0 ^ d := by
        simp_rw [hmin]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
      rw [hprod_eq]
      have hh := hH 0 d (by omega) le_rfl (fun k => by simpa using hall ⟨k.val, by omega⟩)
      simp only [Nat.sub_zero, one_mul, Nat.zero_add] at hh
      have hγd : 0 < γ d := hγ.pos d hd
      have hγpow : 0 < (γ d) ^ d := pow_pos hγd d
      have hy0pow : 0 < y0 ^ d := pow_pos hy0 d
      have hhh : (y0 / γ d) ^ d ≤ ∏ i : Fin d, y i := by
        convert hh using 2
      calc
        (γ d) ^ (-(d : ℤ)) = ((γ d) ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
        _ = (y0 / γ d) ^ d / y0 ^ d := by
            rw [div_pow]
            field_simp [hy0pow.ne', hγpow.ne']
        _ ≤ (∏ i : Fin d, y i) / y0 ^ d :=
            div_le_div_of_nonneg_right hhh hy0pow.le
    · -- Pick the least index `j ≥ 1` with `y j > y0`.
      push_neg at hall
      let S : Finset (Fin d) := Finset.univ.filter (fun i => y0 < y i)
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let jFin : Fin d := S.min' hS
      have hj_gt : y0 < y jFin := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hj_ne0 : jFin.val ≠ 0 := by
        intro h0
        have : jFin = ⟨0, hd⟩ := Fin.ext h0
        rw [this] at hj_gt
        exact lt_irrefl _ hj_gt
      have hj_pos : 1 ≤ jFin.val := Nat.one_le_iff_ne_zero.mpr hj_ne0
      have hj_lt : jFin.val < d := jFin.isLt
      have hprefix : ∀ (k : Fin jFin.val), y ⟨k.val, by omega⟩ ≤ y0 := by
        intro k
        by_contra hgt
        push_neg at hgt
        have hmem : (⟨k.val, by omega⟩ : Fin d) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have hle : jFin ≤ ⟨k.val, by omega⟩ := Finset.min'_le S _ hmem
        exact not_lt_of_ge hle k.isLt
      -- Piece 1: `[0, j)` directly by Hermite on the prefix.
      have hpiece1 :
          (γ jFin.val) ^ (-(jFin.val : ℤ)) ≤
            ∏ k : Fin jFin.val, (min (y ⟨k.val, by omega⟩) y0 / y0) := by
        have hmin1 : ∀ k : Fin jFin.val, min (y ⟨k.val, by omega⟩) y0 = y ⟨k.val, by omega⟩ :=
          fun k => min_eq_left (hprefix k)
        simp_rw [hmin1]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
        have hh := hH 0 jFin.val (by omega) (le_of_lt hj_lt)
          (fun k => by simpa using hprefix ⟨k.val, by omega⟩)
        simp only [Nat.sub_zero, one_mul, Nat.zero_add] at hh
        have hγj : 0 < (γ jFin.val) ^ jFin.val := pow_pos (hγ.pos jFin.val hj_pos) _
        have hy0j : 0 < y0 ^ jFin.val := pow_pos hy0 _
        calc
          (γ jFin.val) ^ (-(jFin.val : ℤ)) = ((γ jFin.val) ^ jFin.val)⁻¹ := by
              rw [zpow_neg, zpow_natCast]
          _ = (y0 / γ jFin.val) ^ jFin.val / y0 ^ jFin.val := by
              rw [div_pow]
              field_simp [hy0j.ne', hγj.ne']
          _ ≤ (∏ k : Fin jFin.val, y ⟨k.val, by omega⟩) / y0 ^ jFin.val :=
              div_le_div_of_nonneg_right hh hy0j.le
      -- Piece 2: `[j, d)` by strong induction on `d - j < d`, then monotonicity `y0 < y j`.
      let d2 := d - jFin.val
      have hd2_pos : 1 ≤ d2 := by omega
      have hd2_lt : d2 < d := by omega
      let y2 : Fin d2 → ℝ := fun k => y ⟨jFin.val + k.val, by omega⟩
      have hy2_pos : ∀ k : Fin d2, 0 < y2 k := fun k => hy _
      have hH2 : IsPrefixDomHermite γ 1 y2 := by
        intro a b hab hb hdom
        have := hH (jFin.val + a) (jFin.val + b) (by omega) (by omega) (fun k => by
          have hk := hdom ⟨k.val, by omega⟩
          simpa [y2, Nat.add_assoc] using hk)
        have hsub : jFin.val + b - (jFin.val + a) = b - a := by omega
        convert this using 1
        · rw [hsub]
        · refine Fintype.prod_equiv (finCongr hsub.symm) _ _ (fun k => ?_)
          dsimp only [y2]; congr 1; exact Fin.ext (by dsimp; omega)
      have hih2 := ih d2 hd2_lt hd2_pos y2 hy2_pos hH2
      have hpiece2 :
          (γ d2) ^ (-(d2 : ℤ)) ≤
            ∏ k : Fin d2, (min (y2 k) y0 / y0) := by
        calc
          (γ d2) ^ (-(d2 : ℤ))
              ≤ ∏ k : Fin d2, (min (y2 k) (y2 ⟨0, hd2_pos⟩) / y2 ⟨0, hd2_pos⟩) := hih2
          _ ≤ ∏ k : Fin d2, (min (y2 k) y0 / y0) := by
              refine real_prod_le_prod (fun k _ => ?_) (fun k _ => ?_)
              · exact div_nonneg (le_min (hy2_pos k).le (hy2_pos _).le) (hy2_pos _).le
              · have h0eq : y2 ⟨0, hd2_pos⟩ = y jFin := by
                  simp [y2]
                rw [h0eq]
                exact min_div_le_min_div (hy2_pos k) hy0 hj_gt.le
      -- Combine via supermultiplicativity `γ j ^ j * γ (d - j) ^ (d - j) ≤ γ d ^ d`.
      rw [prod_fin_split (le_of_lt hj_lt) (fun i => min (y i) y0 / y0)]
      have hnonneg1 : 0 ≤ (γ jFin.val) ^ (-(jFin.val : ℤ)) :=
        zpow_nonneg (hγ.pos jFin.val hj_pos).le _
      have hnonneg2 : 0 ≤ (γ d2) ^ (-(d2 : ℤ)) :=
        zpow_nonneg (hγ.pos d2 hd2_pos).le _
      have hsup : (γ jFin.val) ^ jFin.val * (γ d2) ^ d2 ≤ (γ d) ^ d := by
        have := hγ.supermul jFin.val d2 hj_pos hd2_pos
        rwa [show jFin.val + d2 = d by omega] at this
      have hγj_pos : 0 < (γ jFin.val) ^ jFin.val := pow_pos (hγ.pos jFin.val hj_pos) _
      have hγ2_pos : 0 < (γ d2) ^ d2 := pow_pos (hγ.pos d2 hd2_pos) _
      have hγd_pos : 0 < (γ d) ^ d := pow_pos (hγ.pos d hd) _
      calc
        (γ d) ^ (-(d : ℤ)) = ((γ d) ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
        _ ≤ ((γ jFin.val) ^ jFin.val * (γ d2) ^ d2)⁻¹ :=
            inv_anti₀ (mul_pos hγj_pos hγ2_pos) hsup
        _ = (γ jFin.val) ^ (-(jFin.val : ℤ)) * (γ d2) ^ (-(d2 : ℤ)) := by
            rw [mul_inv, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        _ ≤ (∏ k : Fin jFin.val, (min (y ⟨k.val, by omega⟩) y0 / y0)) *
            (∏ k : Fin d2, (min (y2 k) y0 / y0)) :=
            mul_le_mul hpiece1 hpiece2 hnonneg2
              (le_trans hnonneg1 hpiece1)

/-- Theorem 1.3 (`sub_threshold_det_ineq`): exact sub-threshold determinant inequality
for any HKZ-profile sequence `y : Fin d → ℝ` (`d ≥ 1`) with `0 < Y_under ≤ y 0`. -/
theorem sub_threshold_det_ineq {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hH : IsPrefixDomHermite γ 1 y) :
    Y_under ^ d * (γ d) ^ (-(d : ℤ)) ≤ ∏ i : Fin d, min (y i) Y_under := by
  have hratio : (γ d) ^ (-(d : ℤ)) ≤ ∏ i : Fin d, (min (y i) Y_under / Y_under) := by
    calc
      (γ d) ^ (-(d : ℤ))
          ≤ ∏ i : Fin d, (min (y i) (y ⟨0, hd⟩) / y ⟨0, hd⟩) :=
            sub_threshold_det_ratio_ineq hγ hd y hy hH
      _ ≤ ∏ i : Fin d, (min (y i) Y_under / Y_under) := by
            refine real_prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
            · exact div_nonneg (le_min (hy i).le (hy _).le) (hy _).le
            · exact min_div_le_min_div (hy i) hY hY0
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin] at hratio
  have hYd : 0 < Y_under ^ d := pow_pos hY d
  calc
    Y_under ^ d * (γ d) ^ (-(d : ℤ))
        ≤ Y_under ^ d * ((∏ i : Fin d, min (y i) Y_under) / Y_under ^ d) :=
          mul_le_mul_of_nonneg_left hratio hYd.le
    _ = ∏ i : Fin d, min (y i) Y_under := by field_simp [hYd.ne']

/-- Instantiation of Theorem 1.3 directly from the full HKZ sub-interval Hermite condition. -/
theorem hermite_sub_threshold_of_hkz {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hH : IsHKZSubIntervalHermite γ 1 y) :
    Y_under ^ d * (γ d) ^ (-(d : ℤ)) ≤ ∏ i : Fin d, min (y i) Y_under :=
  sub_threshold_det_ineq hγ hd y hy Y_under hY hY0 hH.toPrefixDom

/-- `(1 + ε)`-approximate HKZ version of Theorem 1.3 (accounting for finite-precision
or approximate SVP reduction factor `1 + ε` on squared lengths). -/
theorem sub_threshold_det_ineq_approx {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {ε : ℝ} (hε : 0 ≤ ε)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hH : IsPrefixDomHermite γ (1 + ε) y) :
    Y_under ^ d * (1 + ε) ^ (-(d : ℤ)) * (γ d) ^ (-(d : ℤ)) ≤
      ∏ i : Fin d, min (y i) Y_under := by
  have h1ε : 1 ≤ 1 + ε := by linarith
  have hH' : IsPrefixDomHermite (fun k => (1 + ε) * γ k) 1 y := by
    intro a b hab hb hdom
    simpa only [one_mul] using hH a b hab hb hdom
  have hmain := sub_threshold_det_ineq (hγ.scale h1ε) hd y hy Y_under hY hY0 hH'
  have hpow : ((1 + ε) * γ d) ^ (-(d : ℤ)) = (1 + ε) ^ (-(d : ℤ)) * (γ d) ^ (-(d : ℤ)) :=
    mul_zpow (1 + ε) (γ d) (-(d : ℤ))
  rwa [hpow, ← mul_assoc] at hmain

/-- Full HKZ sub-interval instantiation for `(1 + ε)`-approximate HKZ profiles. -/
theorem hermite_sub_threshold_of_hkz_approx {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {ε : ℝ} (hε : 0 ≤ ε)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hH : IsHKZSubIntervalHermite γ (1 + ε) y) :
    Y_under ^ d * (1 + ε) ^ (-(d : ℤ)) * (γ d) ^ (-(d : ℤ)) ≤
      ∏ i : Fin d, min (y i) Y_under :=
  sub_threshold_det_ineq_approx hγ hε hd y hy Y_under hY hY0 hH.toPrefixDom

/-- Upper-bound replacement corollary (e.g. substituting Blichfeldt's `γ̄ d` for `γ d`). -/
theorem sub_threshold_det_ineq_of_upper {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under γ_up : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hup : γ d ≤ γ_up) (hH : IsPrefixDomHermite γ 1 y) :
    Y_under ^ d * γ_up ^ (-(d : ℤ)) ≤ ∏ i : Fin d, min (y i) Y_under := by
  have hγd : 0 < γ d := hγ.pos d hd
  have hpow : γ_up ^ (-(d : ℤ)) ≤ (γ d) ^ (-(d : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hγd d) (pow_le_pow_left₀ hγd.le hup d)
  calc
    Y_under ^ d * γ_up ^ (-(d : ℤ))
        ≤ Y_under ^ d * (γ d) ^ (-(d : ℤ)) :=
          mul_le_mul_of_nonneg_left hpow (pow_pos hY d).le
    _ ≤ ∏ i : Fin d, min (y i) Y_under :=
          sub_threshold_det_ineq hγ hd y hy Y_under hY hY0 hH

/-- Reciprocal square-root form convenient for volume-packing and theta-series bounds:
`∏ i, √(Y_under / min (y i) Y_under) ≤ (κ * γ d) ^ (d / 2)`. -/
theorem prod_sqrt_ratio_le_of_sub_threshold {d : ℕ} {y : Fin d → ℝ} {Y_under c : ℝ}
    (hy : ∀ i, 0 < y i) (hY : 0 < Y_under) (hc : 0 < c)
    (hdet : Y_under ^ d * c ^ (-(d : ℤ)) ≤ ∏ i : Fin d, min (y i) Y_under) :
    ∏ i : Fin d, Real.sqrt (Y_under / min (y i) Y_under) ≤ c ^ ((d : ℝ) / 2) := by
  have hmin_pos : ∀ i : Fin d, 0 < min (y i) Y_under := fun i => lt_min (hy i) hY
  have hsq_eq : (∏ i : Fin d, Real.sqrt (Y_under / min (y i) Y_under)) ^ 2 =
      Y_under ^ d / ∏ i : Fin d, min (y i) Y_under := by
    rw [← Finset.prod_pow]
    have : ∀ i : Fin d, (Real.sqrt (Y_under / min (y i) Y_under)) ^ 2 =
        Y_under / min (y i) Y_under := fun i =>
      Real.sq_sqrt (div_nonneg hY.le (hmin_pos i).le)
    simp_rw [this, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  have hprod_pos : 0 < ∏ i : Fin d, min (y i) Y_under := Finset.prod_pos (fun i _ => hmin_pos i)
  have hcd_pos : 0 < c ^ d := pow_pos hc d
  have hsq_le : (∏ i : Fin d, Real.sqrt (Y_under / min (y i) Y_under)) ^ 2 ≤
      (c ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [hsq_eq, ← Real.rpow_natCast (c ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hc.le]
    have hhalf : (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) := by push_cast; ring
    rw [hhalf, Real.rpow_natCast, div_le_iff₀ hprod_pos]
    have hdet' : Y_under ^ d ≤ c ^ d * ∏ i : Fin d, min (y i) Y_under := by
      have := mul_le_mul_of_nonneg_left hdet hcd_pos.le
      have hcancel : c ^ d * (Y_under ^ d * c ^ (-(d : ℤ))) = Y_under ^ d := by
        rw [zpow_neg, zpow_natCast]; field_simp [hcd_pos.ne']
      linarith
    exact hdet'
  have hlhs_nn : 0 ≤ ∏ i : Fin d, Real.sqrt (Y_under / min (y i) Y_under) :=
    Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ c ^ ((d : ℝ) / 2) := Real.rpow_nonneg hc.le _
  nlinarith

/-- Corollary of Theorem 1.3 giving `∏ i, √(Y_under / min (y i) Y_under) ≤ (γ d)^(d/2)`. -/
theorem prod_sqrt_ratio_le_hkz {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hH : IsPrefixDomHermite γ 1 y) :
    ∏ i : Fin d, Real.sqrt (Y_under / min (y i) Y_under) ≤ (γ d) ^ ((d : ℝ) / 2) :=
  prod_sqrt_ratio_le_of_sub_threshold hy hY (hγ.pos d hd)
    (sub_threshold_det_ineq hγ hd y hy Y_under hY hY0 hH)

/-- Approximate HKZ corollary: `∏ i, √(Y_under / min (y i) Y_under) ≤ ((1+ε) * γ d)^(d/2)`. -/
theorem prod_sqrt_ratio_le_hkz_approx {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {ε : ℝ} (hε : 0 ≤ ε)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hH : IsPrefixDomHermite γ (1 + ε) y) :
    ∏ i : Fin d, Real.sqrt (Y_under / min (y i) Y_under) ≤
      ((1 + ε) * γ d) ^ ((d : ℝ) / 2) := by
  have h1ε : 1 ≤ 1 + ε := by linarith
  have hH' : IsPrefixDomHermite (fun k => (1 + ε) * γ k) 1 y := by
    intro a b hab hb hdom
    simpa only [one_mul] using hH a b hab hb hdom
  exact prod_sqrt_ratio_le_hkz (hγ.scale h1ε) hd y hy Y_under hY hY0 hH'

/-- Inverse product form: `(γ d / Y_under)^(d/2) ≥ (∏ i, √(min (y i) Y_under))⁻¹`. -/
theorem inv_prod_sqrt_min_le_hkz {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hd⟩)
    (hH : IsPrefixDomHermite γ 1 y) :
    (∏ i : Fin d, Real.sqrt (min (y i) Y_under))⁻¹ ≤ (γ d / Y_under) ^ ((d : ℝ) / 2) := by
  have h := prod_sqrt_ratio_le_hkz hγ hd y hy Y_under hY hY0 hH
  have hmin_pos : ∀ i : Fin d, 0 < min (y i) Y_under := fun i => lt_min (hy i) hY
  have hrewrite :
      ∏ i : Fin d, Real.sqrt (Y_under / min (y i) Y_under) =
        Y_under ^ ((d : ℝ) / 2) * (∏ i : Fin d, Real.sqrt (min (y i) Y_under))⁻¹ := by
    simp_rw [Real.sqrt_div hY.le, div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Y_under ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul hY.le]
    congr 1; ring
  rw [hrewrite] at h
  have hYd : 0 < Y_under ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hY _
  rw [Real.div_rpow (hγ.pos d hd).le hY.le, le_div_iff₀ hYd]
  linarith

end HKZSp2s
