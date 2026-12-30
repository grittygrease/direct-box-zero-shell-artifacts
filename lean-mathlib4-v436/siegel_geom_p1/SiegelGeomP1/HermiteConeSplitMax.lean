import SiegelGeomP1.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-!
# Splitting the Hermite cone suffix maximum

This file proves the log-space convexity reduction for the Hermite cone suffix optimization:
the maximum of the clamped suffix product over the whole Hermite cone equals its value over
the unsplit Hermite cone.  The arguments are parameterized over an abstract superadditive
Hermite constant `γ`, and also instantiated at the explicit Minkowski bound `γ t = t`.
-/

namespace SiegelGeomP1

open scoped Classical

/-- Hypotheses satisfied by a Hermite constant function `γ : ℕ → ℝ`. -/
def IsHermiteGamma (γ : ℕ → ℝ) : Prop :=
  γ 1 = 1 ∧
  (∀ t : ℕ, 1 ≤ t → 1 ≤ γ t) ∧
  (∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b →
    (γ a) ^ a * (γ b) ^ b ≤ (γ (a + b)) ^ (a + b))

/-- Logarithmic Hermite cost `c t = t log (γ t)`. -/
noncomputable def hermiteLogC (γ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * Real.log (γ t)

/-- Cone condition for a positive sequence `y : Fin d → ℝ` tied to `γ`. -/
def IsHermiteConeSeq (γ : ℕ → ℝ) (d : ℕ) (y : Fin d → ℝ) : Prop :=
  0 < d ∧
  (∀ i : Fin d, 0 < y i) ∧
  (∀ hd : 0 < d, 1 ≤ y ⟨0, hd⟩) ∧
  ∀ (i j : ℕ) (hij : i < j) (hjd : j ≤ d),
    y ⟨i, lt_of_lt_of_le hij hjd⟩ ^ (j - i) *
      γ (j - i) ^ (-((j - i : ℕ) : ℝ)) ≤
    ∏ k ∈ Finset.univ.filter (fun k : Fin d => i ≤ k.val ∧ k.val < j), y k

/-- Unsplit cone: Hermite cone with `y 0 = 1` and `y i ≤ 1`. -/
def IsUnsplitHermiteConeSeq (γ : ℕ → ℝ) (d : ℕ) (y : Fin d → ℝ) : Prop :=
  IsHermiteConeSeq γ d y ∧
  (∀ hd : 0 < d, y ⟨0, hd⟩ = 1) ∧
  ∀ i : Fin d, y i ≤ 1

/-- Clamped suffix product over the last `m` coordinates. -/
noncomputable def clampedSuffixProd (d m : ℕ) (y : Fin d → ℝ) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val), (min (y k) 1) ^ (-(1 / 2 : ℝ))

/-- Log-space cone condition corresponding to `IsHermiteConeSeq`. -/
def IsLogConeSeq (c : ℕ → ℝ) (d : ℕ) (x : Fin d → ℝ) : Prop :=
  0 < d ∧
  (∀ hd : 0 < d, 0 ≤ x ⟨0, hd⟩) ∧
  ∀ (i j : ℕ) (hij : i < j) (hjd : j ≤ d),
    ((j - i : ℕ) : ℝ) * x ⟨i, lt_of_lt_of_le hij hjd⟩ - c (j - i) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin d => i ≤ k.val ∧ k.val < j), x k

/-- Unsplit log cone: `x 0 = 0` and `x i ≤ 0`. -/
def IsUnsplitLogConeSeq (c : ℕ → ℝ) (d : ℕ) (x : Fin d → ℝ) : Prop :=
  IsLogConeSeq c d x ∧
  (∀ hd : 0 < d, x ⟨0, hd⟩ = 0) ∧
  ∀ i : Fin d, x i ≤ 0

/-- Sum of `max 0 (-x k)` over the last `m` coordinates. -/
noncomputable def logSuffixObj (d m : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val), max 0 (-x k)

lemma hermiteLogC_one {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ) :
    hermiteLogC γ 1 = 0 := by
  simp [hermiteLogC, hγ.1]

lemma hermiteLogC_nonneg {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {t : ℕ} (ht : 1 ≤ t) : 0 ≤ hermiteLogC γ t := by
  unfold hermiteLogC
  have hlog : 0 ≤ Real.log (γ t) := Real.log_nonneg (hγ.2.1 t ht)
  exact mul_nonneg (Nat.cast_nonneg t) hlog

lemma hermiteLogC_superadd {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {a : ℕ} (ha : 1 ≤ a) {b : ℕ} (hb : 1 ≤ b) :
    hermiteLogC γ a + hermiteLogC γ b ≤ hermiteLogC γ (a + b) := by
  have hposa : 0 < γ a := lt_of_lt_of_le zero_lt_one (hγ.2.1 a ha)
  have hposb : 0 < γ b := lt_of_lt_of_le zero_lt_one (hγ.2.1 b hb)
  have hposab : 0 < γ (a + b) :=
    lt_of_lt_of_le zero_lt_one (hγ.2.1 (a + b) (by omega))
  have hpow : 0 < (γ a) ^ a * (γ b) ^ b :=
    mul_pos (pow_pos hposa a) (pow_pos hposb b)
  have h := hγ.2.2 a ha b hb
  have hlog := Real.log_le_log hpow h
  rw [Real.log_mul (pow_ne_zero a (ne_of_gt hposa)) (pow_ne_zero b (ne_of_gt hposb)),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [Nat.cast_add] at hlog
  unfold hermiteLogC
  rw [Nat.cast_add]
  linarith

lemma logC_mono_of_nonneg_superadd {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t)
    (hc_add : ∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b → c a + c b ≤ c (a + b))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : c a ≤ c b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hb : 1 ≤ b - a := by omega
    have h := hc_add a ha (b - a) hb
    have hnonneg : 0 ≤ c (b - a) := hc_nonneg (b - a) hb
    have hsum : a + (b - a) = b := Nat.add_sub_of_le hab
    rw [hsum] at h
    linarith

lemma hermiteLogC_mono {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : hermiteLogC γ a ≤ hermiteLogC γ b :=
  logC_mono_of_nonneg_superadd (fun _ ht => hermiteLogC_nonneg hγ ht)
    (fun _ ha' _ hb' => hermiteLogC_superadd hγ ha' hb') ha hab

/-- Continuity of a finite sum of real-valued continuous functions. -/
lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h3 : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := h1.add h2
    simpa [Finset.sum_insert ha] using h3

lemma card_filter_fin_val {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < b)).card = b - a := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < b)
  have hS : S.card = (Finset.range (b - a)).card := by
    refine Finset.card_bij (fun k hk => k.val - a) ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 h
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      ext
      omega
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      have hlt : a + t < n := by omega
      refine ⟨⟨a + t, hlt⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change a ≤ a + t ∧ a + t < b
        omega
      · change a + t - a = t
        omega
  simpa [S] using hS

lemma sum_fin_filter_shift {d d' gap : ℕ} (hgap : d = gap + d')
    (f : Fin d → ℝ) (g : Fin d' → ℝ)
    (hfg : ∀ t : Fin d', f ⟨gap + t.val, by omega⟩ = g t)
    {a b : ℕ} :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => gap + a ≤ k.val ∧ k.val < gap + b), f k
      = ∑ t ∈ Finset.univ.filter (fun t : Fin d' => a ≤ t.val ∧ t.val < b), g t := by
  classical
  refine Finset.sum_bij
    (fun (k : Fin d) (hk : k ∈ Finset.univ.filter
        (fun k : Fin d => gap + a ≤ k.val ∧ k.val < gap + b)) =>
      (⟨k.val - gap, by
        have hk' := (Finset.mem_filter.mp hk).2
        omega⟩ : Fin d'))
    ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change a ≤ k.val - gap ∧ k.val - gap < b
    omega
  · intro k1 hk1 k2 hk2 heq
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    have hv : k1.val - gap = k2.val - gap :=
      congrArg (fun x : Fin d' => x.val) heq
    ext
    omega
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have hlt : gap + t.val < d := by omega
    refine ⟨⟨gap + t.val, hlt⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change gap + a ≤ gap + t.val ∧ gap + t.val < gap + b
      omega
    · ext
      change gap + t.val - gap = t.val
      omega
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have ht : k.val - gap < d' := by omega
    have h := hfg ⟨k.val - gap, ht⟩
    have hk_eq : (⟨gap + (k.val - gap), by omega⟩ : Fin d) = k := by
      ext
      change gap + (k.val - gap) = k.val
      omega
    rw [hk_eq] at h
    exact h

lemma sum_fin_filter_shift_le {d d' gap : ℕ} (hgap : d = gap + d')
    (F : Fin d → ℝ) (G : Fin d' → ℝ)
    (hFG : ∀ t : Fin d', F ⟨gap + t.val, by omega⟩ ≤ G t)
    {a b : ℕ} :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => gap + a ≤ k.val ∧ k.val < gap + b), F k
      ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin d' => a ≤ t.val ∧ t.val < b), G t := by
  classical
  have hEq := sum_fin_filter_shift (d := d) (d' := d') (gap := gap) hgap F
    (fun t : Fin d' => F ⟨gap + t.val, by omega⟩) (fun _ => rfl) (a := a) (b := b)
  rw [hEq]
  exact Finset.sum_le_sum (fun t _ => hFG t)

lemma sum_fin_filter_cast {d j : ℕ} (hj : j ≤ d) (f : Fin d → ℝ) (g : Fin j → ℝ)
    (hfg : ∀ t : Fin j, g t = f ⟨t.val, by omega⟩) {a b : ℕ} (hb : b ≤ j) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin j => a ≤ k.val ∧ k.val < b), g k
      = ∑ k ∈ Finset.univ.filter (fun k : Fin d => a ≤ k.val ∧ k.val < b), f k := by
  classical
  symm
  refine Finset.sum_bij
    (fun (k : Fin d) (hk : k ∈ Finset.univ.filter
        (fun k : Fin d => a ≤ k.val ∧ k.val < b)) =>
      (⟨k.val, by
        have hk' := (Finset.mem_filter.mp hk).2
        omega⟩ : Fin j))
    ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change a ≤ k.val ∧ k.val < b
    exact hk'
  · intro k1 hk1 k2 hk2 heq
    have hv : k1.val = k2.val := congrArg (fun x : Fin j => x.val) heq
    ext
    exact hv
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have hlt : t.val < d := by omega
    refine ⟨⟨t.val, hlt⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change a ≤ t.val ∧ t.val < b
      exact ht'
    · ext
      rfl
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have h := hfg ⟨k.val, by omega⟩
    exact h.symm

lemma sum_fin_filter_split {d : ℕ} (f : Fin d → ℝ) {a j b : ℕ}
    (hab : a ≤ j) (hjb : j ≤ b) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => a ≤ k.val ∧ k.val < b), f k
      = (∑ k ∈ Finset.univ.filter (fun k : Fin d => a ≤ k.val ∧ k.val < j), f k)
        + (∑ k ∈ Finset.univ.filter (fun k : Fin d => j ≤ k.val ∧ k.val < b), f k) := by
  classical
  let S := Finset.univ.filter (fun k : Fin d => a ≤ k.val ∧ k.val < b)
  let S1 := Finset.univ.filter (fun k : Fin d => a ≤ k.val ∧ k.val < j)
  let S2 := Finset.univ.filter (fun k : Fin d => j ≤ k.val ∧ k.val < b)
  have hS : S = S1 ∪ S2 := by
    ext k
    have h1 : (k ∈ S) ↔ (a ≤ k.val ∧ k.val < b) := by simp [S]
    have h2 : (k ∈ S1) ↔ (a ≤ k.val ∧ k.val < j) := by simp [S1]
    have h3 : (k ∈ S2) ↔ (j ≤ k.val ∧ k.val < b) := by simp [S2]
    rw [h1, Finset.mem_union, h2, h3]
    constructor
    · rintro ⟨hak, hkb⟩
      rcases lt_or_ge k.val j with hkj | hjk
      · exact Or.inl ⟨hak, hkj⟩
      · exact Or.inr ⟨hjk, hkb⟩
    · rintro (⟨hak, hkj⟩ | ⟨hjk, hkb⟩)
      · exact ⟨hak, by omega⟩
      · exact ⟨by omega, hkb⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  change ∑ k ∈ S, f k = ∑ k ∈ S1, f k + ∑ k ∈ S2, f k
  rw [hS, Finset.sum_union hdisj]

lemma isLogConeSeq_log_of_hermite {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d : ℕ} {y : Fin d → ℝ} (hy : IsHermiteConeSeq γ d y) :
    IsLogConeSeq (hermiteLogC γ) d (fun k => Real.log (y k)) := by
  rcases hy with ⟨hd, hpos, h0, hcone⟩
  refine ⟨hd, ?_, ?_⟩
  · intro hd'
    exact Real.log_nonneg (h0 hd')
  · intro i j hij hjd
    let i' : Fin d := ⟨i, lt_of_lt_of_le hij hjd⟩
    have hpos_i : 0 < y i' := hpos i'
    have hposγ : 0 < γ (j - i) :=
      lt_of_lt_of_le zero_lt_one (hγ.2.1 (j - i) (by omega))
    have hpow_pos : 0 < (y i') ^ (j - i) * (γ (j - i)) ^ (-((j - i : ℕ) : ℝ)) :=
      mul_pos (pow_pos hpos_i _) (Real.rpow_pos_of_pos hposγ _)
    have hle := Real.log_le_log hpow_pos (hcone i j hij hjd)
    have hlog_lhs :
        Real.log ((y i') ^ (j - i) * (γ (j - i)) ^ (-((j - i : ℕ) : ℝ))) =
          ((j - i : ℕ) : ℝ) * Real.log (y i') - hermiteLogC γ (j - i) := by
      rw [Real.log_mul (pow_ne_zero _ (ne_of_gt hpos_i))
          (ne_of_gt (Real.rpow_pos_of_pos hposγ _)),
        Real.log_pow, Real.log_rpow hposγ]
      unfold hermiteLogC
      ring
    have hlog_rhs :
        Real.log (∏ k ∈ Finset.univ.filter (fun k : Fin d => i ≤ k.val ∧ k.val < j), y k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => i ≤ k.val ∧ k.val < j), Real.log (y k) := by
      rw [Real.log_prod (fun k _ => ne_of_gt (hpos k))]
    rw [hlog_lhs, hlog_rhs] at hle
    exact hle

lemma isHermiteConeSeq_exp_of_log {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d : ℕ} {x : Fin d → ℝ} (hx : IsLogConeSeq (hermiteLogC γ) d x) :
    IsHermiteConeSeq γ d (fun k => Real.exp (x k)) := by
  rcases hx with ⟨hd, hx0, hcone⟩
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro i
    exact Real.exp_pos _
  · intro hd'
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (hx0 hd')
  · intro i j hij hjd
    let i' : Fin d := ⟨i, lt_of_lt_of_le hij hjd⟩
    have hγpos : 0 < γ (j - i) :=
      lt_of_lt_of_le zero_lt_one (hγ.2.1 (j - i) (by omega))
    have hle := hcone i j hij hjd
    have hL :
        (Real.exp (x i')) ^ (j - i) * (γ (j - i)) ^ (-((j - i : ℕ) : ℝ)) =
          Real.exp (((j - i : ℕ) : ℝ) * x i' - hermiteLogC γ (j - i)) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hγpos, ← Real.exp_add]
      congr 1
      unfold hermiteLogC
      ring
    have hR :
        ∏ k ∈ Finset.univ.filter (fun k : Fin d => i ≤ k.val ∧ k.val < j),
            Real.exp (x k) =
          Real.exp (∑ k ∈ Finset.univ.filter
            (fun k : Fin d => i ≤ k.val ∧ k.val < j), x k) := by
      rw [Real.exp_sum]
    rw [hL, hR]
    exact Real.exp_le_exp.mpr hle

lemma isUnsplitLogConeSeq_log_of_hermite {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d : ℕ} {y : Fin d → ℝ} (hy : IsUnsplitHermiteConeSeq γ d y) :
    IsUnsplitLogConeSeq (hermiteLogC γ) d (fun k => Real.log (y k)) := by
  rcases hy with ⟨hyCone, hy0, hyle⟩
  refine ⟨isLogConeSeq_log_of_hermite hγ hyCone, ?_, ?_⟩
  · intro hd
    change Real.log (y ⟨0, hd⟩) = 0
    rw [hy0 hd, Real.log_one]
  · intro i
    exact Real.log_nonpos (le_of_lt (hyCone.2.1 i)) (hyle i)

lemma isUnsplitHermiteConeSeq_exp_of_log {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d : ℕ} {x : Fin d → ℝ} (hx : IsUnsplitLogConeSeq (hermiteLogC γ) d x) :
    IsUnsplitHermiteConeSeq γ d (fun k => Real.exp (x k)) := by
  rcases hx with ⟨hxLog, hx0, hxle⟩
  refine ⟨isHermiteConeSeq_exp_of_log hγ hxLog, ?_, ?_⟩
  · intro hd
    change Real.exp (x ⟨0, hd⟩) = 1
    rw [hx0 hd, Real.exp_zero]
  · intro i
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (hxle i)

lemma Real.log_min_one {a : ℝ} (ha : 0 < a) :
    Real.log (min a 1) = min (Real.log a) 0 := by
  by_cases h : a ≤ 1
  · rw [min_eq_left h, min_eq_left (Real.log_nonpos (le_of_lt ha) h)]
  · have hge : 1 ≤ a := le_of_not_ge h
    rw [min_eq_right hge, min_eq_right (Real.log_nonneg hge), Real.log_one]

lemma neg_min_zero (u : ℝ) : -(min u 0) = max 0 (-u) := by
  rcases le_total u 0 with h | h
  · simp [min_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  · simp [min_eq_right h, max_eq_left (neg_nonpos.mpr h)]

lemma clampedSuffixProd_eq_exp_logSuffixObj {d m : ℕ} {y : Fin d → ℝ}
    (hy : ∀ i : Fin d, 0 < y i) :
    clampedSuffixProd d m y =
      Real.exp ((1 / 2) * logSuffixObj d m (fun k => Real.log (y k))) := by
  classical
  unfold clampedSuffixProd logSuffixObj
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro k _
  have hpos : 0 < y k := hy k
  have hminpos : 0 < min (y k) 1 := lt_min hpos zero_lt_one
  rw [Real.rpow_def_of_pos hminpos, Real.log_min_one hpos]
  change Real.exp (min (Real.log (y k)) 0 * (-(1 / 2 : ℝ))) =
    Real.exp ((1 / 2) * max 0 (-Real.log (y k)))
  congr 1
  rw [← neg_min_zero]
  ring

lemma zero_isUnsplitLogConeSeq {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t) {d : ℕ} (hd : 0 < d) :
    IsUnsplitLogConeSeq c d (fun _ => 0) := by
  refine ⟨⟨hd, ?_, ?_⟩, ?_, ?_⟩
  · intro _
    rfl
  · intro i j hij hjd
    have hji : 1 ≤ j - i := by omega
    have hc := hc_nonneg (j - i) hji
    simp only [mul_zero, zero_sub, Finset.sum_const_zero]
    exact neg_nonpos.mpr hc
  · intro _
    rfl
  · intro _
    rfl

lemma Finset.sum_le_of_nonpos_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → ℝ} {a : α} (ha : a ∈ s) (hf : ∀ k ∈ s, k ≠ a → f k ≤ 0) :
    ∑ k ∈ s, f k ≤ f a := by
  rw [← Finset.add_sum_erase s f ha]
  have hsum : ∑ k ∈ s.erase a, f k ≤ 0 :=
    Finset.sum_nonpos (fun k hk =>
      hf k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
  linarith

lemma isUnsplitLogConeSeq_bounds {c : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    {x : Fin d → ℝ} (hx : IsUnsplitLogConeSeq c d x) :
    x ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-c d) 0) := by
  rw [Set.mem_pi]
  intro i _
  refine ⟨?_, hx.2.2 i⟩
  have hx0 : x ⟨0, hd⟩ = 0 := hx.2.1 hd
  have hcone := hx.1.2.2 0 d hd le_rfl
  have hfilter : (Finset.univ.filter
      (fun k : Fin d => 0 ≤ k.val ∧ k.val < d)) = Finset.univ := by
    refine Finset.filter_true_of_mem ?_
    intro k _
    exact ⟨Nat.zero_le k.val, k.isLt⟩
  have hsum_all : ∑ k : Fin d, x k ≤ x i := by
    refine Finset.sum_le_of_nonpos_of_mem (Finset.mem_univ i) ?_
    intro k _ _
    exact hx.2.2 k
  have hd0 : d - 0 = d := by omega
  have hidx : (⟨0, lt_of_lt_of_le hd le_rfl⟩ : Fin d) = ⟨0, hd⟩ := by
    ext
    rfl
  have hL : ((d - 0 : ℕ) : ℝ) * x ⟨0, lt_of_lt_of_le hd le_rfl⟩ - c (d - 0) = -c d := by
    rw [hd0, hidx, hx0]
    ring
  have hR : (∑ k ∈ Finset.univ.filter (fun k : Fin d => 0 ≤ k.val ∧ k.val < d), x k)
      = ∑ k : Fin d, x k := by
    rw [hfilter]
  rw [hL, hR] at hcone
  linarith

lemma continuous_logSuffixObj (d m : ℕ) :
    Continuous (fun x : Fin d → ℝ => logSuffixObj d m x) := by
  classical
  unfold logSuffixObj
  refine continuous_finset_sum_real _ ?_
  intro k _
  exact continuous_const.max (continuous_apply k).neg

lemma isClosed_isUnsplitLogConeSeq (c : ℕ → ℝ) {d : ℕ} (hd : 0 < d) :
    IsClosed {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} := by
  classical
  let S0 : Set (Fin d → ℝ) := {x | x ⟨0, hd⟩ = 0}
  let S1 : Set (Fin d → ℝ) := ⋂ i : Fin d, {x | x i ≤ 0}
  let S2 : Set (Fin d → ℝ) := ⋂ p : Fin d × Fin (d + 1), {x |
    p.1.val < p.2.val →
      ((p.2.val - p.1.val : ℕ) : ℝ) * x p.1 - c (p.2.val - p.1.val) ≤
        ∑ k ∈ Finset.univ.filter
          (fun k : Fin d => p.1.val ≤ k.val ∧ k.val < p.2.val), x k}
  have hS : {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} = S0 ∩ (S1 ∩ S2) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S0, S1, S2, Set.mem_iInter]
    constructor
    · rintro ⟨⟨hd', hx0, hcone⟩, hxzero, hxle⟩
      refine ⟨hxzero hd, fun i => hxle i, ?_⟩
      intro p hp
      have hjd' : p.2.val ≤ d := Nat.lt_succ_iff.mp p.2.isLt
      have h := hcone p.1.val p.2.val hp hjd'
      simpa using h
    · rintro ⟨hx0, hxle, hcone2⟩
      have hxzero : ∀ hd' : 0 < d, x ⟨0, hd'⟩ = 0 := by
        intro hd'
        have heq : (⟨0, hd'⟩ : Fin d) = ⟨0, hd⟩ := by
          ext
          rfl
        rw [heq, hx0]
      refine ⟨⟨hd, ?_, ?_⟩, ?_, ?_⟩
      · intro hd'
        rw [hxzero hd']
      · intro a b hab hbd
        have hia : a < d := lt_of_lt_of_le hab hbd
        have hjb : b < d + 1 := Nat.lt_succ_of_le hbd
        have h := hcone2 (⟨a, hia⟩, ⟨b, hjb⟩) hab
        simpa using h
      · intro hd'
        exact hxzero hd'
      · exact hxle
  have hS0 : IsClosed S0 := isClosed_eq (continuous_apply _) continuous_const
  have hS1 : IsClosed S1 :=
    isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
  have hS2 : IsClosed S2 := by
    refine isClosed_iInter fun p => ?_
    by_cases hp : p.1.val < p.2.val
    · have hL : Continuous (fun x : Fin d → ℝ =>
          ((p.2.val - p.1.val : ℕ) : ℝ) * x p.1 - c (p.2.val - p.1.val)) := by
        exact ((continuous_apply p.1).const_mul _).sub continuous_const
      have hR : Continuous (fun x : Fin d → ℝ =>
          ∑ k ∈ Finset.univ.filter
            (fun k : Fin d => p.1.val ≤ k.val ∧ k.val < p.2.val), x k) := by
        refine continuous_finset_sum_real _ ?_
        intro k _
        exact continuous_apply k
      have hclosed : IsClosed {x : Fin d → ℝ |
          ((p.2.val - p.1.val : ℕ) : ℝ) * x p.1 - c (p.2.val - p.1.val) ≤
            ∑ k ∈ Finset.univ.filter
              (fun k : Fin d => p.1.val ≤ k.val ∧ k.val < p.2.val), x k} :=
        isClosed_le hL hR
      simpa [hp] using hclosed
    · have huniv : {x : Fin d → ℝ |
          p.1.val < p.2.val →
            ((p.2.val - p.1.val : ℕ) : ℝ) * x p.1 - c (p.2.val - p.1.val) ≤
              ∑ k ∈ Finset.univ.filter
                (fun k : Fin d => p.1.val ≤ k.val ∧ k.val < p.2.val), x k} = Set.univ := by
        ext x
        simp [hp]
      rw [huniv]
      exact isClosed_univ
  rw [hS]
  exact hS0.inter (hS1.inter hS2)

lemma isCompact_isUnsplitLogConeSeq {c : ℕ → ℝ} {d : ℕ} (hd : 0 < d) :
    IsCompact {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-c d) 0)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_isUnsplitLogConeSeq c hd) ?_
  intro x hx
  exact isUnsplitLogConeSeq_bounds hd hx

noncomputable def unsplitLogOpt (c : ℕ → ℝ) (d m : ℕ) : ℝ :=
  sSup (logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x})

noncomputable def unsplitOpt (γ : ℕ → ℝ) (d m : ℕ) : ℝ :=
  Real.exp ((1 / 2) * unsplitLogOpt (hermiteLogC γ) d m)

lemma unsplitLogOpt_isGreatest {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t) {d m : ℕ} (hd : 0 < d) :
    IsGreatest (logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x})
      (unsplitLogOpt c d m) := by
  have hcomp := isCompact_isUnsplitLogConeSeq (c := c) hd
  have himg : IsCompact
      (logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x}) :=
    hcomp.image (continuous_logSuffixObj d m)
  have hne : (logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x}).Nonempty := by
    refine ⟨logSuffixObj d m (fun _ => 0), ?_⟩
    exact ⟨fun _ => 0, zero_isUnsplitLogConeSeq hc_nonneg hd, rfl⟩
  exact himg.isGreatest_sSup hne

lemma isUnsplitLogConeSeq_prependZeros {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t)
    (hc_add : ∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b → c a + c b ≤ c (a + b))
    {d d' : ℕ} (hdd' : d' ≤ d) (hd' : 0 < d')
    {z : Fin d' → ℝ} (hz : IsUnsplitLogConeSeq c d' z) :
    IsUnsplitLogConeSeq c d (fun k : Fin d =>
      if hk : k.val < d - d' then 0 else z ⟨k.val - (d - d'), by omega⟩) := by
  classical
  let x : Fin d → ℝ := fun k =>
    if hk : k.val < d - d' then 0 else z ⟨k.val - (d - d'), by omega⟩
  change IsUnsplitLogConeSeq c d x
  have hxval_lt : ∀ (a : ℕ) (ha : a < d), a < d - d' → x ⟨a, ha⟩ = 0 := by
    intro a ha h
    simp [x, h]
  have hxval_ge : ∀ (a : ℕ) (ha : a < d), d - d' ≤ a →
      x ⟨a, ha⟩ = z ⟨a - (d - d'), by omega⟩ := by
    intro a ha hge
    have hnot : ¬ a < d - d' := by omega
    simp [x, hnot]
  have hx0 : ∀ hd0 : 0 < d, x ⟨0, hd0⟩ = 0 := by
    intro hd0
    by_cases h : (0 : ℕ) < d - d'
    · exact hxval_lt 0 hd0 h
    · have hge : d - d' ≤ 0 := by omega
      rw [hxval_ge 0 hd0 hge]
      have hidx : (⟨0 - (d - d'), by omega⟩ : Fin d') = ⟨0, hd'⟩ := by
        ext
        change 0 - (d - d') = 0
        omega
      rw [hidx]
      exact hz.2.1 hd'
  have hxle : ∀ i : Fin d, x i ≤ 0 := by
    intro i
    by_cases h : i.val < d - d'
    · simp [x, h]
    · have hge : d - d' ≤ i.val := by omega
      rw [show x i = z ⟨i.val - (d - d'), by omega⟩ from by
        have hnot : ¬ i.val < d - d' := by omega
        simp [x, hnot]]
      exact hz.2.2 _
  have hgapd : d = (d - d') + d' := by omega
  have hfg_shift : ∀ t : Fin d',
      x ⟨(d - d') + t.val, by omega⟩ = z t := by
    intro t
    have hnot : ¬ (d - d') + t.val < d - d' := by omega
    simp [x, hnot]
  have hxcone : IsLogConeSeq c d x := by
    refine ⟨by omega, ?_, ?_⟩
    · intro hd0
      rw [hx0 hd0]
    · intro i j hij hjd
      by_cases hcase1 : j ≤ d - d'
      · have hsum0 : (∑ k ∈ Finset.univ.filter
            (fun k : Fin d => i ≤ k.val ∧ k.val < j), x k) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          have hklt : k.val < d - d' := by omega
          exact hxval_lt k.val k.isLt hklt
        have hxi0 : x ⟨i, lt_of_lt_of_le hij hjd⟩ = 0 := by
          have hilt : i < d - d' := by omega
          exact hxval_lt i (lt_of_lt_of_le hij hjd) hilt
        rw [hsum0, hxi0]
        simp only [mul_zero, zero_sub]
        exact neg_nonpos.mpr (hc_nonneg (j - i) (by omega))
      · by_cases hcase2 : d - d' ≤ i
        · have hxi_eq : x ⟨i, lt_of_lt_of_le hij hjd⟩ =
              z ⟨i - (d - d'), by omega⟩ :=
            hxval_ge i (lt_of_lt_of_le hij hjd) hcase2
          have hsum := sum_fin_filter_shift (d := d) (d' := d') (gap := d - d') hgapd
            x z hfg_shift (a := i - (d - d')) (b := j - (d - d'))
          have hgi : (d - d') + (i - (d - d')) = i := by omega
          have hgj : (d - d') + (j - (d - d')) = j := by omega
          rw [hgi, hgj] at hsum
          rw [hsum, hxi_eq]
          have hcone := hz.1.2.2 (i - (d - d')) (j - (d - d')) (by omega) (by omega)
          have hdiff : (j - (d - d')) - (i - (d - d')) = j - i := by omega
          rw [hdiff] at hcone
          simpa using hcone
        · have hltj : d - d' < j := by omega
          have hlti : i < d - d' := by omega
          have hsplit := sum_fin_filter_split (d := d) (f := x)
            (a := i) (j := d - d') (b := j) (by omega) (by omega)
          have hsum1 : (∑ k ∈ Finset.univ.filter
              (fun k : Fin d => i ≤ k.val ∧ k.val < d - d'), x k) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro k hk
            have hk' := (Finset.mem_filter.mp hk).2
            have hklt : k.val < d - d' := by omega
            exact hxval_lt k.val k.isLt hklt
          have hsum2 : (∑ k ∈ Finset.univ.filter
              (fun k : Fin d => d - d' ≤ k.val ∧ k.val < j), x k) =
              ∑ t ∈ Finset.univ.filter
                (fun t : Fin d' => 0 ≤ t.val ∧ t.val < j - (d - d')), z t := by
            have h := sum_fin_filter_shift (d := d) (d' := d') (gap := d - d') hgapd
              x z hfg_shift (a := 0) (b := j - (d - d'))
            have h0 : (d - d') + 0 = d - d' := by omega
            have hg : (d - d') + (j - (d - d')) = j := by omega
            rw [h0, hg] at h
            exact h
          have hxi0 : x ⟨i, lt_of_lt_of_le hij hjd⟩ = 0 :=
            hxval_lt i (lt_of_lt_of_le hij hjd) hlti
          rw [hsplit, hsum1, hsum2, hxi0]
          simp only [zero_add, mul_zero, zero_sub]
          have h0 := hz.1.2.2 0 (j - (d - d')) (by omega) (by omega)
          have hz0 : z ⟨0, by omega⟩ = 0 := hz.2.1 hd'
          have h0' : -c (j - (d - d')) ≤
              ∑ t ∈ Finset.univ.filter
                (fun t : Fin d' => 0 ≤ t.val ∧ t.val < j - (d - d')), z t := by
            have hdiff0 : (j - (d - d')) - 0 = j - (d - d') := by omega
            rw [hdiff0] at h0
            simpa [hz0] using h0
          have hmono : c (j - (d - d')) ≤ c (j - i) :=
            logC_mono_of_nonneg_superadd hc_nonneg hc_add (by omega) (by omega)
          nlinarith [neg_le_neg hmono]
  exact ⟨hxcone, fun hd0 => hx0 hd0, hxle⟩

lemma logSuffixObj_prependZeros {d d' m : ℕ} (hdd' : d' ≤ d) (hm : m ≤ d')
    (z : Fin d' → ℝ) :
    logSuffixObj d m (fun k : Fin d =>
      if hk : k.val < d - d' then 0 else z ⟨k.val - (d - d'), by omega⟩)
      = logSuffixObj d' m z := by
  classical
  unfold logSuffixObj
  have hgapd : d = (d - d') + d' := by omega
  have hdm : d - m = (d - d') + (d' - m) := by omega
  have hfilter_eq : (Finset.univ.filter (fun k : Fin d => d - m ≤ k.val)) =
      Finset.univ.filter (fun k : Fin d =>
        (d - d') + (d' - m) ≤ k.val ∧ k.val < (d - d') + d') := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · intro h
      omega
  have hfilter_eq' : (Finset.univ.filter (fun t : Fin d' => d' - m ≤ t.val)) =
      Finset.univ.filter (fun t : Fin d' => d' - m ≤ t.val ∧ t.val < d') := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h, t.isLt⟩, fun h => h.1⟩
  let x : Fin d → ℝ := fun k =>
    if hk : k.val < d - d' then 0 else z ⟨k.val - (d - d'), by omega⟩
  let F : Fin d → ℝ := fun k => max 0 (-x k)
  let G : Fin d' → ℝ := fun t => max 0 (-z t)
  change (∑ k ∈ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val), F k) =
    (∑ t ∈ Finset.univ.filter (fun t : Fin d' => d' - m ≤ t.val), G t)
  have hfg : ∀ t : Fin d', F ⟨(d - d') + t.val, by omega⟩ = G t := by
    intro t
    have hnot : ¬ (d - d') + t.val < d - d' := by omega
    simp [F, G, x, hnot]
  rw [hfilter_eq]
  have h := sum_fin_filter_shift (d := d) (d' := d') (gap := d - d') hgapd
    F G hfg (a := d' - m) (b := d')
  rw [h, hfilter_eq']

lemma unsplitLogOpt_le_of_le_dim {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t)
    (hc_add : ∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b → c a + c b ≤ c (a + b))
    {d d' m : ℕ} (hd' : 1 ≤ d') (hdd' : d' ≤ d) (hm : m ≤ d') :
    unsplitLogOpt c d' m ≤ unsplitLogOpt c d m := by
  classical
  have hd'pos : 0 < d' := by omega
  have hdpos : 0 < d := by omega
  have hgreat' := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := d') (m := m) hd'pos
  obtain ⟨z, hz, hzval⟩ :=
    (Set.mem_image (logSuffixObj d' m)
      {x : Fin d' → ℝ | IsUnsplitLogConeSeq c d' x} (unsplitLogOpt c d' m)).mp hgreat'.1
  let x : Fin d → ℝ := fun k =>
    if hk : k.val < d - d' then 0 else z ⟨k.val - (d - d'), by omega⟩
  have hx : IsUnsplitLogConeSeq c d x :=
    isUnsplitLogConeSeq_prependZeros hc_nonneg hc_add hdd' hd'pos hz
  have hobj : logSuffixObj d m x = logSuffixObj d' m z :=
    logSuffixObj_prependZeros hdd' hm z
  have hgreat := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := d) (m := m) hdpos
  have hxle : logSuffixObj d m x ≤ unsplitLogOpt c d m :=
    hgreat.2 (show logSuffixObj d m x ∈
      logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} from ⟨x, hx, rfl⟩)
  calc
    unsplitLogOpt c d' m = logSuffixObj d' m z := hzval.symm
    _ = logSuffixObj d m x := hobj.symm
    _ ≤ unsplitLogOpt c d m := hxle

lemma unsplitLogOpt_concat_le {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t)
    (hc_add : ∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b → c a + c b ≤ c (a + b))
    {d m j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) (hjm : d - m ≤ j) :
    unsplitLogOpt c j (j - (d - m)) + unsplitLogOpt c (d - j) (d - 1 - j)
      ≤ unsplitLogOpt c d m := by
  classical
  let m1 := j - (d - m)
  let m2 := d - 1 - j
  have hm1 : m1 ≤ j := Nat.sub_le _ _
  have hm2 : m2 ≤ d - j := by
    dsimp [m2]
    omega
  have hd1 : 0 < j := by omega
  have hd2 : 0 < d - j := by omega
  have hd : 0 < d := by omega
  have hgreat1 := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := j) (m := m1) hd1
  obtain ⟨u, hu, huval⟩ :=
    (Set.mem_image (logSuffixObj j m1)
      {x : Fin j → ℝ | IsUnsplitLogConeSeq c j x} (unsplitLogOpt c j m1)).mp hgreat1.1
  have hgreat2 := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := d - j) (m := m2) hd2
  obtain ⟨v, hv, hvval⟩ :=
    (Set.mem_image (logSuffixObj (d - j) m2)
      {x : Fin (d - j) → ℝ | IsUnsplitLogConeSeq c (d - j) x}
      (unsplitLogOpt c (d - j) m2)).mp hgreat2.1
  have hv0 : v ⟨0, hd2⟩ = 0 := hv.2.1 hd2
  let x : Fin d → ℝ := fun k =>
    if hk : k.val < j then u ⟨k.val, hk⟩ else v ⟨k.val - j, by omega⟩
  have hfg_u : ∀ t : Fin j, u t = x ⟨t.val, by omega⟩ := by
    intro t
    have hlt : t.val < j := t.isLt
    simp [x, hlt]
  have hfg_v : ∀ t : Fin (d - j), x ⟨j + t.val, by omega⟩ = v t := by
    intro t
    have hnot : ¬ j + t.val < j := by omega
    simp [x, hnot]
  have hgapd : d = j + (d - j) := by omega
  have hx0 : ∀ hd0 : 0 < d, x ⟨0, hd0⟩ = 0 := by
    intro hd0
    have hlt : (0 : ℕ) < j := by omega
    have h := hu.2.1 hd1
    simp [x, hlt, h]
  have hxle : ∀ i : Fin d, x i ≤ 0 := by
    intro i
    by_cases hi : i.val < j
    · simp [x, hi]
      exact hu.2.2 ⟨i.val, hi⟩
    · have hge : j ≤ i.val := by omega
      rw [show x i = v ⟨i.val - j, by omega⟩ from by
        have hnot : ¬ i.val < j := by omega
        simp [x, hnot]]
      exact hv.2.2 _
  have hxcone : IsLogConeSeq c d x := by
    refine ⟨hd, ?_, ?_⟩
    · intro hd0
      rw [hx0 hd0]
    · intro a b hab hbd
      by_cases hb : b ≤ j
      · have hxa : x ⟨a, lt_of_lt_of_le hab hbd⟩ = u ⟨a, by omega⟩ := by
          have halt : a < j := by omega
          simp [x, halt]
        have hsum := sum_fin_filter_cast (d := d) (j := j) (by omega)
          x u (fun t => by
            have hux : u t = x ⟨t.val, by omega⟩ := hfg_u t
            exact hux) (by omega : b ≤ j) (a := a) (b := b)
        -- hsum : sum u = sum x
        rw [← hsum, hxa]
        have hc := hu.1.2.2 a b hab hb
        simpa using hc
      · by_cases ha : j ≤ a
        · have hxa : x ⟨a, lt_of_lt_of_le hab hbd⟩ = v ⟨a - j, by omega⟩ := by
            have hnot : ¬ a < j := by omega
            simp [x, hnot]
          have hsum := sum_fin_filter_shift (d := d) (d' := d - j) (gap := j) hgapd
            x v hfg_v (a := a - j) (b := b - j)
          have hgi : j + (a - j) = a := by omega
          have hgj : j + (b - j) = b := by omega
          rw [hgi, hgj] at hsum
          rw [hsum, hxa]
          have hc := hv.1.2.2 (a - j) (b - j) (by omega) (by omega)
          have hdiff : (b - j) - (a - j) = b - a := by omega
          rw [hdiff] at hc
          simpa using hc
        · have haj : a < j := by omega
          have hjb : j < b := by omega
          have hsplit := sum_fin_filter_split (d := d) (f := x)
            (a := a) (j := j) (b := b) (by omega) (by omega)
          have hsum1 := sum_fin_filter_cast (d := d) (j := j) (by omega)
            x u (fun t => by
              have hux : u t = x ⟨t.val, by omega⟩ := hfg_u t
              exact hux) (by omega : j ≤ j) (a := a) (b := j)
          have hsum2 := sum_fin_filter_shift (d := d) (d' := d - j) (gap := j) hgapd
            x v hfg_v (a := 0) (b := b - j)
          have h0j : j + 0 = j := by omega
          have hbj : j + (b - j) = b := by omega
          rw [h0j, hbj] at hsum2
          have hxa : x ⟨a, lt_of_lt_of_le hab hbd⟩ = u ⟨a, by omega⟩ := by
            have halt : a < j := by omega
            simp [x, halt]
          rw [hsplit, ← hsum1, hsum2, hxa]
          have h1 := hu.1.2.2 a j haj (le_rfl : j ≤ j)
          have h2 := hv.1.2.2 0 (b - j) (by omega) (by omega)
          have h2' : -c (b - j) ≤
              ∑ t ∈ Finset.univ.filter
                (fun t : Fin (d - j) => 0 ≤ t.val ∧ t.val < b - j), v t := by
            have hdiff0 : (b - j) - 0 = b - j := by omega
            rw [hdiff0] at h2
            simpa [hv0] using h2
          have hnat : b - a = (j - a) + (b - j) := by omega
          have hsuper : c (j - a) + c (b - j) ≤ c (b - a) := by
            have h := hc_add (j - a) (by omega) (b - j) (by omega)
            simpa [hnat] using h
          have hu_nonpos : u ⟨a, by omega⟩ ≤ 0 := hu.2.2 _
          have h3 : ((b - j : ℕ) : ℝ) * u ⟨a, by omega⟩ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hu_nonpos
          have hneg : -c (b - a) ≤ -(c (j - a) + c (b - j)) := by linarith
          have hcast : ((b - a : ℕ) : ℝ) =
              ((j - a : ℕ) : ℝ) + ((b - j : ℕ) : ℝ) := by
            rw [hnat]
            push_cast
            ring
          rw [hcast, add_mul]
          linarith
  have hx : IsUnsplitLogConeSeq c d x := ⟨hxcone, hx0, hxle⟩
  have hfirst : (∑ k ∈ Finset.univ.filter
      (fun k : Fin d => d - m ≤ k.val ∧ k.val < j), max 0 (-x k)) =
      logSuffixObj j m1 u := by
    unfold logSuffixObj
    have hjm1 : j - m1 = d - m := by
      dsimp [m1]
      omega
    have hFG : ∀ t : Fin j, (fun t : Fin j => max 0 (-u t)) t =
        (fun k : Fin d => max 0 (-x k)) ⟨t.val, by omega⟩ := by
      intro t
      have hux : u t = x ⟨t.val, by omega⟩ := hfg_u t
      change max 0 (-u t) = max 0 (-x ⟨t.val, by omega⟩)
      rw [hux]
    have hsum := sum_fin_filter_cast (d := d) (j := j) (by omega)
      (fun k : Fin d => max 0 (-x k)) (fun t : Fin j => max 0 (-u t))
      hFG (by omega : j ≤ j) (a := d - m) (b := j)
    rw [← hsum]
    have hfilter : (Finset.univ.filter
        (fun t : Fin j => d - m ≤ t.val ∧ t.val < j)) =
        Finset.univ.filter (fun t : Fin j => j - m1 ≤ t.val) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rw [hjm1]
        exact h.1
      · intro h
        rw [hjm1] at h
        exact ⟨h, t.isLt⟩
    rw [hfilter]
  have hS2 : (∑ k ∈ Finset.univ.filter
      (fun k : Fin d => j ≤ k.val ∧ k.val < d), max 0 (-x k)) =
      logSuffixObj (d - j) m2 v := by
    let F : Fin d → ℝ := fun k => max 0 (-x k)
    let G : Fin (d - j) → ℝ := fun t => max 0 (-v t)
    have hFG : ∀ t : Fin (d - j), F ⟨j + t.val, by omega⟩ = G t := by
      intro t
      have hvx : x ⟨j + t.val, by omega⟩ = v t := hfg_v t
      simp [F, G, hvx]
    have hshift := sum_fin_filter_shift (d := d) (d' := d - j) (gap := j) hgapd
      F G hFG (a := 0) (b := d - j)
    have h0 : j + 0 = j := by omega
    have hdj : j + (d - j) = d := by omega
    rw [h0, hdj] at hshift
    change (∑ k ∈ Finset.univ.filter
      (fun k : Fin d => j ≤ k.val ∧ k.val < d), F k) = _
    rw [hshift]
    have hfilter_all : (Finset.univ.filter
        (fun t : Fin (d - j) => 0 ≤ t.val ∧ t.val < d - j)) = Finset.univ := by
      refine Finset.filter_true_of_mem ?_
      intro t _
      exact ⟨Nat.zero_le t.val, t.isLt⟩
    rw [hfilter_all]
    unfold logSuffixObj
    change (∑ t : Fin (d - j), G t) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin (d - j) => (d - j) - m2 ≤ t.val), G t)
    have hmdiff : (d - j) - m2 = 1 := by
      dsimp [m2]
      omega
    have hsum_all : (∑ t : Fin (d - j), G t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (d - j) => 1 ≤ t.val), G t := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro t _ ht
      have hnot : ¬ 1 ≤ t.val := by
        intro h1
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩)
      have htv : t.val = 0 := by omega
      have ht_eq : t = ⟨0, hd2⟩ := by
        ext
        exact htv
      simp [G, ht_eq, hv0]
    rw [hsum_all, hmdiff]
  have hobj : logSuffixObj d m x =
      logSuffixObj j m1 u + logSuffixObj (d - j) m2 v := by
    have hfilter : (Finset.univ.filter (fun k : Fin d => d - m ≤ k.val)) =
        Finset.univ.filter (fun k : Fin d => d - m ≤ k.val ∧ k.val < d) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h, k.isLt⟩, fun h => h.1⟩
    unfold logSuffixObj
    rw [hfilter]
    have hsplit := sum_fin_filter_split (d := d) (f := fun k : Fin d => max 0 (-x k))
      (a := d - m) (j := j) (b := d) (by omega) (by omega)
    rw [hsplit]
    rw [hfirst, hS2]
    rfl
  have hxle' : logSuffixObj d m x ≤ unsplitLogOpt c d m := by
    have hgreat := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := d) (m := m) hd
    exact hgreat.2 (show logSuffixObj d m x ∈
      logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} from ⟨x, hx, rfl⟩)
  calc
    unsplitLogOpt c j (j - (d - m)) + unsplitLogOpt c (d - j) (d - 1 - j)
        = unsplitLogOpt c j m1 + unsplitLogOpt c (d - j) m2 := rfl
    _ = logSuffixObj j m1 u + logSuffixObj (d - j) m2 v := by rw [huval, hvval]
    _ = logSuffixObj d m x := hobj.symm
    _ ≤ unsplitLogOpt c d m := hxle'

lemma isLogConeSeq_sub_const {c : ℕ → ℝ} {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ}
    (hx : IsLogConeSeq c d x) {a : ℝ} (ha : a ≤ x ⟨0, hd⟩) :
    IsLogConeSeq c d (fun k => x k - a) := by
  classical
  rcases hx with ⟨_, hx0, hcone⟩
  refine ⟨hd, ?_, ?_⟩
  · intro hd'
    have hx0' : 0 ≤ x ⟨0, hd'⟩ := hx0 hd'
    have ha' : a ≤ x ⟨0, hd'⟩ := by
      have hidx : (⟨0, hd'⟩ : Fin d) = ⟨0, hd⟩ := by
        ext
        rfl
      rw [hidx]
      exact ha
    linarith
  · intro i j hij hjd
    let S := Finset.univ.filter (fun k : Fin d => i ≤ k.val ∧ k.val < j)
    have hsum_sub : (∑ k ∈ S, (x k - a)) =
        (∑ k ∈ S, x k) - ((j - i : ℕ) : ℝ) * a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_fin_val hjd, nsmul_eq_mul]
    change ((j - i : ℕ) : ℝ) * (x ⟨i, lt_of_lt_of_le hij hjd⟩ - a) - c (j - i) ≤
      ∑ k ∈ S, (x k - a)
    rw [hsum_sub]
    have h := hcone i j hij hjd
    have hcard : ((j - i : ℕ) : ℝ) * (x ⟨i, lt_of_lt_of_le hij hjd⟩ - a) =
        ((j - i : ℕ) : ℝ) * x ⟨i, lt_of_lt_of_le hij hjd⟩ -
          ((j - i : ℕ) : ℝ) * a := mul_sub _ _ _
    rw [hcard]
    linarith

lemma logSuffixObj_sub_const_le {d m : ℕ} (x : Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    logSuffixObj d m x ≤ logSuffixObj d m (fun k => x k - a) := by
  classical
  unfold logSuffixObj
  refine Finset.sum_le_sum ?_
  intro k _
  have hneg : -x k ≤ -(x k - a) := by linarith
  exact max_le (le_max_left _ _) (le_trans hneg (le_max_right _ _))

lemma isLogConeSeq_shiftSub {c : ℕ → ℝ} {d : ℕ} {x : Fin d → ℝ}
    (hx : IsLogConeSeq c d x) {start : ℕ} (hstart : start < d) :
    IsLogConeSeq c (d - start)
      (fun t : Fin (d - start) =>
        x ⟨start + t.val, by omega⟩ - x ⟨start, hstart⟩) := by
  classical
  rcases hx with ⟨hd, hx0, hcone⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro hd'
    change 0 ≤ x ⟨start + (0 : ℕ), by omega⟩ - x ⟨start, hstart⟩
    have hidx : (⟨start + (0 : ℕ), by omega⟩ : Fin d) = ⟨start, hstart⟩ := by
      ext
      change start + 0 = start
      omega
    rw [hidx, sub_self]
  · intro i j hij hjd
    let z : Fin (d - start) → ℝ := fun t =>
      x ⟨start + t.val, by omega⟩ - x ⟨start, hstart⟩
    change ((j - i : ℕ) : ℝ) * z ⟨i, lt_of_lt_of_le hij hjd⟩ - c (j - i) ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j), z t
    have hgapd : d = start + (d - start) := by omega
    have hshift := sum_fin_filter_shift (d := d) (d' := d - start) (gap := start) hgapd
      x (fun t : Fin (d - start) => x ⟨start + t.val, by omega⟩)
      (fun _ => rfl) (a := i) (b := j)
    have hcard : (Finset.univ.filter
        (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j)).card = j - i :=
      card_filter_fin_val hjd
    have hsum_z :
        (∑ t ∈ Finset.univ.filter
            (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j), z t) =
          (∑ k ∈ Finset.univ.filter
              (fun k : Fin d => start + i ≤ k.val ∧ k.val < start + j), x k) -
            ((j - i : ℕ) : ℝ) * x ⟨start, hstart⟩ := by
      calc
        (∑ t ∈ Finset.univ.filter
            (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j), z t)
            = (∑ t ∈ Finset.univ.filter
                (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j),
                (x ⟨start + t.val, by omega⟩ - x ⟨start, hstart⟩)) := rfl
        _ = (∑ t ∈ Finset.univ.filter
                (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j),
                x ⟨start + t.val, by omega⟩) -
              ∑ t ∈ Finset.univ.filter
                (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j),
                x ⟨start, hstart⟩ := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ t ∈ Finset.univ.filter
                (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j),
                x ⟨start + t.val, by omega⟩) -
              ((Finset.univ.filter
                (fun t : Fin (d - start) => i ≤ t.val ∧ t.val < j)).card •
                x ⟨start, hstart⟩) := by
              rw [Finset.sum_const]
        _ = (∑ k ∈ Finset.univ.filter
                (fun k : Fin d => start + i ≤ k.val ∧ k.val < start + j), x k) -
              ((j - i : ℕ) : ℝ) * x ⟨start, hstart⟩ := by
              rw [← hshift, hcard, nsmul_eq_mul]
    have hcone' := hcone (start + i) (start + j) (by omega) (by omega)
    have hdiff : start + j - (start + i) = j - i := by omega
    rw [hdiff] at hcone'
    have hsub : ((j - i : ℕ) : ℝ) * z ⟨i, lt_of_lt_of_le hij hjd⟩ - c (j - i) =
        (((j - i : ℕ) : ℝ) * x ⟨start + i, by omega⟩ - c (j - i)) -
          ((j - i : ℕ) : ℝ) * x ⟨start, hstart⟩ := by
      change ((j - i : ℕ) : ℝ) *
        (x ⟨start + i, by omega⟩ - x ⟨start, hstart⟩) - c (j - i) = _
      ring
    rw [hsub, hsum_z]
    linarith

lemma logSuffixObj_shiftSub_le {d m : ℕ} (x : Fin d → ℝ) {start : ℕ} (hstart : start < d)
    (hlt : start < d - m) (hxstart : 0 ≤ x ⟨start, hstart⟩) :
    logSuffixObj d m x ≤ logSuffixObj (d - start) m
      (fun t : Fin (d - start) => x ⟨start + t.val, by omega⟩ - x ⟨start, hstart⟩) := by
  classical
  let z : Fin (d - start) → ℝ := fun t =>
    x ⟨start + t.val, by omega⟩ - x ⟨start, hstart⟩
  let F : Fin d → ℝ := fun k => max 0 (-x k)
  let G : Fin (d - start) → ℝ := fun t => max 0 (-z t)
  have hgapd : d = start + (d - start) := by omega
  have hFG : ∀ t : Fin (d - start), F ⟨start + t.val, by omega⟩ ≤ G t := by
    intro t
    have hz : z t = x ⟨start + t.val, by omega⟩ - x ⟨start, hstart⟩ := rfl
    have hx_ge : z t ≤ x ⟨start + t.val, by omega⟩ := by
      rw [hz]
      linarith
    have hneg : -x ⟨start + t.val, by omega⟩ ≤ -z t := by linarith
    exact max_le (le_max_left _ _) (le_trans hneg (le_max_right _ _))
  have hshift := sum_fin_filter_shift_le (d := d) (d' := d - start) (gap := start) hgapd
    F G hFG (a := d - m - start) (b := d - start)
  have hfilter_x : (Finset.univ.filter (fun k : Fin d => d - m ≤ k.val)) =
      Finset.univ.filter (fun k : Fin d =>
        start + (d - m - start) ≤ k.val ∧ k.val < start + (d - start)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · intro h
      omega
  have hfilter_z : (Finset.univ.filter
      (fun t : Fin (d - start) => (d - start) - m ≤ t.val)) =
      Finset.univ.filter (fun t : Fin (d - start) =>
        d - m - start ≤ t.val ∧ t.val < d - start) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · intro h
      omega
  unfold logSuffixObj
  change (∑ k ∈ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val), F k) ≤
    (∑ t ∈ Finset.univ.filter
      (fun t : Fin (d - start) => (d - start) - m ≤ t.val), G t)
  rw [hfilter_x, hfilter_z]
  exact hshift

lemma logSuffixObj_zero (d : ℕ) (x : Fin d → ℝ) : logSuffixObj d 0 x = 0 := by
  classical
  unfold logSuffixObj
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hk' := (Finset.mem_filter.mp hk).2
  have hklt := k.isLt
  omega

lemma unsplitLogOpt_zero {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t) {d : ℕ} (hd : 0 < d) :
    unsplitLogOpt c d 0 = 0 := by
  classical
  have hgreat := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := d) (m := 0) hd
  obtain ⟨x, _, hxval⟩ :=
    (Set.mem_image (logSuffixObj d 0)
      {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} (unsplitLogOpt c d 0)).mp hgreat.1
  rw [logSuffixObj_zero d x] at hxval
  exact hxval.symm

lemma isLogConeSeq_castLE {c : ℕ → ℝ} {d j : ℕ} {x : Fin d → ℝ}
    (hx : IsLogConeSeq c d x) (hj : j ≤ d) (hjpos : 0 < j) :
    IsLogConeSeq c j (fun t : Fin j => x ⟨t.val, by omega⟩) := by
  classical
  rcases hx with ⟨hd, hx0, hcone⟩
  refine ⟨hjpos, ?_, ?_⟩
  · intro hd'
    change 0 ≤ x ⟨0, by omega⟩
    have hidx : (⟨0, by omega⟩ : Fin d) = ⟨0, hd⟩ := by
      ext
      rfl
    rw [hidx]
    exact hx0 hd
  · intro a b hab hb
    have hsum := sum_fin_filter_cast (d := d) (j := j) hj
      x (fun t : Fin j => x ⟨t.val, by omega⟩)
      (fun _ => rfl) hb (a := a) (b := b)
    rw [hsum]
    have h := hcone a b hab (by omega)
    simpa using h

lemma logSuffixObj_split_at_max_le {d m j : ℕ} (x : Fin d → ℝ)
    (hjd : j < d) (hjm : d - m ≤ j)
    (hxj : 0 ≤ x ⟨j, hjd⟩) :
    logSuffixObj d m x ≤
      logSuffixObj j (j - (d - m)) (fun t : Fin j => x ⟨t.val, by omega⟩) +
      logSuffixObj (d - j) (d - 1 - j)
        (fun t : Fin (d - j) => x ⟨j + t.val, by omega⟩ - x ⟨j, hjd⟩) := by
  classical
  let m1 := j - (d - m)
  let m2 := d - 1 - j
  let u : Fin j → ℝ := fun t => x ⟨t.val, by omega⟩
  let z : Fin (d - j) → ℝ := fun t => x ⟨j + t.val, by omega⟩ - x ⟨j, hjd⟩
  have hd2 : 0 < d - j := by omega
  have hxghost : 0 ≤ x ⟨j, hjd⟩ := hxj
  have hfilter : (Finset.univ.filter (fun k : Fin d => d - m ≤ k.val)) =
      Finset.univ.filter (fun k : Fin d => d - m ≤ k.val ∧ k.val < d) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h, k.isLt⟩, fun h => h.1⟩
  unfold logSuffixObj
  change (∑ k ∈ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val), max 0 (-x k)) ≤
    (∑ t ∈ Finset.univ.filter (fun t : Fin j => j - m1 ≤ t.val), max 0 (-u t)) +
    (∑ t ∈ Finset.univ.filter
      (fun t : Fin (d - j) => (d - j) - m2 ≤ t.val), max 0 (-z t))
  rw [hfilter]
  have hsplit := sum_fin_filter_split (d := d) (f := fun k : Fin d => max 0 (-x k))
    (a := d - m) (j := j) (b := d) (by omega) (by omega)
  rw [hsplit]
  have hpart1 : (∑ k ∈ Finset.univ.filter
      (fun k : Fin d => d - m ≤ k.val ∧ k.val < j), max 0 (-x k)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin j => j - m1 ≤ t.val), max 0 (-u t) := by
    have hjm1 : j - m1 = d - m := by
      dsimp [m1]
      omega
    have hFG : ∀ t : Fin j, (fun t : Fin j => max 0 (-u t)) t =
        (fun k : Fin d => max 0 (-x k)) ⟨t.val, by omega⟩ := by
      intro t
      change max 0 (-u t) = max 0 (-x ⟨t.val, by omega⟩)
      rfl
    have hsum := sum_fin_filter_cast (d := d) (j := j) (by omega)
      (fun k : Fin d => max 0 (-x k)) (fun t : Fin j => max 0 (-u t))
      hFG (by omega : j ≤ j) (a := d - m) (b := j)
    rw [← hsum]
    have hfilter_t : (Finset.univ.filter
        (fun t : Fin j => d - m ≤ t.val ∧ t.val < j)) =
        Finset.univ.filter (fun t : Fin j => j - m1 ≤ t.val) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rw [hjm1]
        exact h.1
      · intro h
        rw [hjm1] at h
        exact ⟨h, t.isLt⟩
    rw [hfilter_t]
  have hpart2 : (∑ k ∈ Finset.univ.filter
      (fun k : Fin d => j ≤ k.val ∧ k.val < d), max 0 (-x k)) ≤
      ∑ t ∈ Finset.univ.filter
        (fun t : Fin (d - j) => (d - j) - m2 ≤ t.val), max 0 (-z t) := by
    let F : Fin d → ℝ := fun k => max 0 (-x k)
    let G : Fin (d - j) → ℝ := fun t => max 0 (-z t)
    have hgapd : d = j + (d - j) := by omega
    have hFG : ∀ t : Fin (d - j), F ⟨j + t.val, by omega⟩ ≤ G t := by
      intro t
      have hz_def : z t = x ⟨j + t.val, by omega⟩ - x ⟨j, hjd⟩ := rfl
      have hx_ge : z t ≤ x ⟨j + t.val, by omega⟩ := by
        rw [hz_def]
        linarith
      have hneg : -x ⟨j + t.val, by omega⟩ ≤ -z t := by linarith
      exact max_le (le_max_left _ _) (le_trans hneg (le_max_right _ _))
    have hshift := sum_fin_filter_shift_le (d := d) (d' := d - j) (gap := j) hgapd
      F G hFG (a := 0) (b := d - j)
    have h0 : j + 0 = j := by omega
    have hdj : j + (d - j) = d := by omega
    rw [h0, hdj] at hshift
    have hfilter_all : (Finset.univ.filter
        (fun t : Fin (d - j) => 0 ≤ t.val ∧ t.val < d - j)) = Finset.univ := by
      refine Finset.filter_true_of_mem ?_
      intro t _
      exact ⟨Nat.zero_le t.val, t.isLt⟩
    rw [hfilter_all] at hshift
    have hmdiff : (d - j) - m2 = 1 := by
      dsimp [m2]
      omega
    have hG0 : G ⟨0, hd2⟩ = 0 := by
      dsimp [G, z]
      change max 0 (-(x ⟨j, by omega⟩ - x ⟨j, hjd⟩)) = 0
      have hidx : (⟨j, by omega⟩ : Fin d) = ⟨j, hjd⟩ := by
        ext
        rfl
      rw [hidx, sub_self]
      simp
    have hsub : (∑ t : Fin (d - j), G t) =
        ∑ t ∈ Finset.univ.filter
          (fun t : Fin (d - j) => (d - j) - m2 ≤ t.val), G t := by
      rw [hmdiff]
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro t _ ht
      have hnot : ¬ 1 ≤ t.val := by
        intro h1
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩)
      have htv : t.val = 0 := by omega
      have ht_eq : t = ⟨0, hd2⟩ := by
        ext
        exact htv
      simp [ht_eq, hG0, G]
    calc
      (∑ k ∈ Finset.univ.filter
          (fun k : Fin d => j ≤ k.val ∧ k.val < d), max 0 (-x k))
          = ∑ k ∈ Finset.univ.filter
              (fun k : Fin d => j ≤ k.val ∧ k.val < d), F k := rfl
      _ ≤ ∑ t : Fin (d - j), G t := hshift
      _ = ∑ t ∈ Finset.univ.filter
            (fun t : Fin (d - j) => (d - j) - m2 ≤ t.val), G t := hsub
      _ = ∑ t ∈ Finset.univ.filter
            (fun t : Fin (d - j) => (d - j) - m2 ≤ t.val), max 0 (-z t) := rfl
  rw [hpart1]
  exact add_le_add le_rfl hpart2

theorem logSuffixObj_le_unsplitLogOpt {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t)
    (hc_add : ∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b → c a + c b ≤ c (a + b)) :
    ∀ (d : ℕ) (m : ℕ) (x : Fin d → ℝ), 1 ≤ d → m ≤ d →
      IsLogConeSeq c d x → logSuffixObj d m x ≤ unsplitLogOpt c d m := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m x hd hm hx
    have hdpos : 0 < d := by omega
    by_cases hm0 : m = 0
    · subst m
      rw [logSuffixObj_zero d x, unsplitLogOpt_zero hc_nonneg hdpos]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      let S : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => 0 ≤ x k)
      have hSne : S.Nonempty := by
        refine ⟨⟨0, hdpos⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.1 hdpos⟩
      let j : Fin d := S.max' hSne
      have hjmem : j ∈ S := Finset.max'_mem S hSne
      have hxj : 0 ≤ x j := (Finset.mem_filter.mp hjmem).2
      have hjmax : ∀ k : Fin d, 0 ≤ x k → k ≤ j := by
        intro k hk
        have h := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
        simpa [j] using h
      have hafter_val : ∀ k : Fin d, j.val < k.val → x k < 0 := by
        intro k hk
        by_contra hnot
        have hxk : 0 ≤ x k := le_of_not_gt hnot
        have hle : k ≤ j := hjmax k hxk
        have hval : k.val ≤ j.val := hle
        omega
      by_cases hj0 : j.val = 0
      · let x0 : ℝ := x j
        have hj_eq : j = ⟨0, hdpos⟩ := by
          ext
          exact hj0
        have hx0_nonneg : 0 ≤ x ⟨0, hdpos⟩ := by
          simpa [hj_eq] using hxj
        have hx0_eq : x0 = x ⟨0, hdpos⟩ := by
          dsimp [x0]
          rw [hj_eq]
        have hx0_nonneg' : 0 ≤ x0 := by
          rw [hx0_eq]
          exact hx0_nonneg
        let z : Fin d → ℝ := fun k => x k - x0
        have hzcone : IsLogConeSeq c d z :=
          isLogConeSeq_sub_const hdpos hx (a := x0) (le_of_eq hx0_eq)
        have hz0 : ∀ hd' : 0 < d, z ⟨0, hd'⟩ = 0 := by
          intro hd'
          have hidx : (⟨0, hd'⟩ : Fin d) = j := by
            ext
            omega
          dsimp [z]
          rw [hidx]
          dsimp [x0]
          ring
        have hzle : ∀ i : Fin d, z i ≤ 0 := by
          intro i
          by_cases hi0 : i.val = 0
          · have hidx : i = j := by
              ext
              omega
            dsimp [z, x0]
            rw [hidx, sub_self]
          · have hxi : x i < 0 := hafter_val i (by omega)
            dsimp [z, x0]
            linarith
        have hzunsplit : IsUnsplitLogConeSeq c d z := ⟨hzcone, hz0, hzle⟩
        have hobj : logSuffixObj d m x ≤ logSuffixObj d m z :=
          logSuffixObj_sub_const_le x hx0_nonneg'
        have hgreat := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := d) (m := m) hdpos
        have hopt : logSuffixObj d m z ≤ unsplitLogOpt c d m :=
          hgreat.2 (show logSuffixObj d m z ∈
            logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} from
              ⟨z, hzunsplit, rfl⟩)
        exact le_trans hobj hopt
      · have hjpos_nat : 0 < j.val := by omega
        have hstart : j.val < d := j.isLt
        have hxj_start : 0 ≤ x ⟨j.val, hstart⟩ := by
          have hjx : x ⟨j.val, hstart⟩ = x j := by congr 1
          rw [hjx]
          exact hxj
        by_cases hjlt : j.val < d - m
        · let z : Fin (d - j.val) → ℝ := fun t =>
            x ⟨j.val + t.val, by omega⟩ - x ⟨j.val, hstart⟩
          have hzlog : IsLogConeSeq c (d - j.val) z :=
            isLogConeSeq_shiftSub hx hstart
          have hobj : logSuffixObj d m x ≤ logSuffixObj (d - j.val) m z :=
            logSuffixObj_shiftSub_le x hstart hjlt hxj_start
          have hmle : m ≤ d - j.val := by omega
          have hih := ih (d - j.val) (by omega) m z (by omega) hmle hzlog
          have hmono := unsplitLogOpt_le_of_le_dim hc_nonneg hc_add
            (d := d) (d' := d - j.val) (m := m) (by omega) (by omega) hmle
          exact le_trans hobj (le_trans hih hmono)
        · have hjm : d - m ≤ j.val := by omega
          let m1 := j.val - (d - m)
          let m2 := d - 1 - j.val
          let u : Fin j.val → ℝ := fun t => x ⟨t.val, by omega⟩
          let z : Fin (d - j.val) → ℝ := fun t =>
            x ⟨j.val + t.val, by omega⟩ - x ⟨j.val, hstart⟩
          have hulog : IsLogConeSeq c j.val u :=
            isLogConeSeq_castLE hx (by omega : j.val ≤ d) hjpos_nat
          have hm1 : m1 ≤ j.val := Nat.sub_le _ _
          have huih := ih j.val (by omega) m1 u (by omega) hm1 hulog
          have hzlog : IsLogConeSeq c (d - j.val) z :=
            isLogConeSeq_shiftSub hx hstart
          have hm2 : m2 ≤ d - j.val := by
            dsimp [m2]
            omega
          have hzih := ih (d - j.val) (by omega) m2 z (by omega) hm2 hzlog
          have hobj : logSuffixObj d m x ≤
              logSuffixObj j.val m1 u + logSuffixObj (d - j.val) m2 z :=
            logSuffixObj_split_at_max_le x hstart hjm hxj_start
          have hsum : logSuffixObj j.val m1 u + logSuffixObj (d - j.val) m2 z ≤
              unsplitLogOpt c j.val m1 + unsplitLogOpt c (d - j.val) m2 :=
            add_le_add huih hzih
          have hconcat := unsplitLogOpt_concat_le hc_nonneg hc_add
            (d := d) (m := m) (j := j.val) (by omega) hstart hjm
          exact le_trans hobj (le_trans hsum hconcat)

lemma logSuffixObj_le_cd {c : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    {m : ℕ} {x : Fin d → ℝ} (hx : IsUnsplitLogConeSeq c d x) :
    logSuffixObj d m x ≤ c d := by
  classical
  have hx0 : x ⟨0, hd⟩ = 0 := hx.2.1 hd
  have hxle : ∀ k : Fin d, x k ≤ 0 := hx.2.2
  have hcone := hx.1.2.2 0 d hd le_rfl
  have hfilter : (Finset.univ.filter (fun k : Fin d => 0 ≤ k.val ∧ k.val < d)) =
      Finset.univ := by
    refine Finset.filter_true_of_mem ?_
    intro k _
    exact ⟨Nat.zero_le k.val, k.isLt⟩
  have hd0 : d - 0 = d := by omega
  have hidx : (⟨0, lt_of_lt_of_le hd le_rfl⟩ : Fin d) = ⟨0, hd⟩ := by
    ext
    rfl
  have hL : ((d - 0 : ℕ) : ℝ) * x ⟨0, lt_of_lt_of_le hd le_rfl⟩ - c (d - 0) = -c d := by
    rw [hd0, hidx, hx0]
    ring
  have hR : (∑ k ∈ Finset.univ.filter (fun k : Fin d => 0 ≤ k.val ∧ k.val < d), x k)
      = ∑ k : Fin d, x k := by
    rw [hfilter]
  rw [hL, hR] at hcone
  have hterm : ∀ k : Fin d, max 0 (-x k) = -x k := by
    intro k
    exact max_eq_right (neg_nonneg.mpr (hxle k))
  unfold logSuffixObj
  have hsub : (∑ k ∈ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val), max 0 (-x k)) ≤
      ∑ k : Fin d, (-x k) := by
    simp only [hterm]
    have hp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
      (fun k : Fin d => d - m ≤ k.val) (fun k : Fin d => -x k)
    have hnonneg : 0 ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ d - m ≤ k.val), -x k :=
      Finset.sum_nonneg (fun k _ => neg_nonneg.mpr (hxle k))
    linarith
  have htotal : (∑ k : Fin d, (-x k)) ≤ c d := by
    rw [Finset.sum_neg_distrib]
    linarith
  exact le_trans hsub htotal

lemma unsplitLogOpt_le_cd {c : ℕ → ℝ}
    (hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ c t) {d m : ℕ} (hd : 0 < d) :
    unsplitLogOpt c d m ≤ c d := by
  classical
  have hgreat := unsplitLogOpt_isGreatest (c := c) hc_nonneg (d := d) (m := m) hd
  obtain ⟨x, hx, hval⟩ :=
    (Set.mem_image (logSuffixObj d m)
      {x : Fin d → ℝ | IsUnsplitLogConeSeq c d x} (unsplitLogOpt c d m)).mp hgreat.1
  rw [← hval]
  exact logSuffixObj_le_cd hd hx

lemma hermiteLogC_unsplitLogOpt_le_cd {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d m : ℕ} (hd : 0 < d) :
    unsplitLogOpt (hermiteLogC γ) d m ≤ hermiteLogC γ d :=
  unsplitLogOpt_le_cd (fun _ ht => hermiteLogC_nonneg hγ ht) hd

lemma hermite_cone_suffix_split_max_le {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) {y : Fin d → ℝ}
    (hy : IsHermiteConeSeq γ d y) :
    clampedSuffixProd d m y ≤ unsplitOpt γ d m := by
  classical
  have hd : 1 ≤ d := le_trans hm1 hmd
  have hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ hermiteLogC γ t :=
    fun _ ht => hermiteLogC_nonneg hγ ht
  have hc_add : ∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b →
      hermiteLogC γ a + hermiteLogC γ b ≤ hermiteLogC γ (a + b) :=
    fun _ ha _ hb => hermiteLogC_superadd hγ ha hb
  let x : Fin d → ℝ := fun k => Real.log (y k)
  have hx : IsLogConeSeq (hermiteLogC γ) d x :=
    isLogConeSeq_log_of_hermite hγ hy
  have hobj : logSuffixObj d m x ≤ unsplitLogOpt (hermiteLogC γ) d m :=
    logSuffixObj_le_unsplitLogOpt hc_nonneg hc_add d m x hd hmd hx
  have hclamp : clampedSuffixProd d m y =
      Real.exp ((1 / 2) * logSuffixObj d m x) :=
    clampedSuffixProd_eq_exp_logSuffixObj hy.2.1
  rw [hclamp]
  unfold unsplitOpt
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hobj (by norm_num)

lemma unsplitOpt_isGreatest {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    IsGreatest
      (clampedSuffixProd d m '' {y : Fin d → ℝ | IsUnsplitHermiteConeSeq γ d y})
      (unsplitOpt γ d m) := by
  classical
  have hdpos : 0 < d := by omega
  have hc_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ hermiteLogC γ t :=
    fun _ ht => hermiteLogC_nonneg hγ ht
  have hloggreat := unsplitLogOpt_isGreatest (c := hermiteLogC γ) hc_nonneg
    (d := d) (m := m) hdpos
  constructor
  · obtain ⟨x, hx, hxval⟩ :=
      (Set.mem_image (logSuffixObj d m)
        {x : Fin d → ℝ | IsUnsplitLogConeSeq (hermiteLogC γ) d x}
        (unsplitLogOpt (hermiteLogC γ) d m)).mp hloggreat.1
    let y : Fin d → ℝ := fun k => Real.exp (x k)
    have hy : IsUnsplitHermiteConeSeq γ d y :=
      isUnsplitHermiteConeSeq_exp_of_log hγ hx
    have hlogy : (fun k : Fin d => Real.log (y k)) = x := by
      funext k
      dsimp [y]
      exact Real.log_exp (x k)
    have hclamp : clampedSuffixProd d m y =
        Real.exp ((1 / 2) * logSuffixObj d m x) := by
      rw [clampedSuffixProd_eq_exp_logSuffixObj hy.1.2.1, hlogy]
    have hval : clampedSuffixProd d m y = unsplitOpt γ d m := by
      rw [hclamp, hxval]
      rfl
    exact ⟨y, hy, hval⟩
  · intro z hz
    obtain ⟨y, hy, hyval⟩ :=
      (Set.mem_image (clampedSuffixProd d m)
        {y : Fin d → ℝ | IsUnsplitHermiteConeSeq γ d y} z).mp hz
    let x : Fin d → ℝ := fun k => Real.log (y k)
    have hx : IsUnsplitLogConeSeq (hermiteLogC γ) d x :=
      isUnsplitLogConeSeq_log_of_hermite hγ hy
    have hobj : logSuffixObj d m x ≤ unsplitLogOpt (hermiteLogC γ) d m :=
      hloggreat.2 (show logSuffixObj d m x ∈
        logSuffixObj d m '' {x : Fin d → ℝ | IsUnsplitLogConeSeq (hermiteLogC γ) d x} from
          ⟨x, hx, rfl⟩)
    have hclamp : clampedSuffixProd d m y =
        Real.exp ((1 / 2) * logSuffixObj d m x) :=
      clampedSuffixProd_eq_exp_logSuffixObj hy.1.2.1
    rw [← hyval, hclamp]
    unfold unsplitOpt
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hobj (by norm_num)

lemma hermite_cone_suffix_split_max_isGreatest {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    IsGreatest
      (clampedSuffixProd d m '' {y : Fin d → ℝ | IsHermiteConeSeq γ d y})
      (unsplitOpt γ d m) := by
  classical
  have huns := unsplitOpt_isGreatest hγ hm1 hmd
  constructor
  · obtain ⟨y, hy, hyval⟩ :=
      (Set.mem_image (clampedSuffixProd d m)
        {y : Fin d → ℝ | IsUnsplitHermiteConeSeq γ d y}
        (unsplitOpt γ d m)).mp huns.1
    exact ⟨y, hy.1, hyval⟩
  · intro z hz
    obtain ⟨y, hy, hyval⟩ :=
      (Set.mem_image (clampedSuffixProd d m)
        {y : Fin d → ℝ | IsHermiteConeSeq γ d y} z).mp hz
    rw [← hyval]
    exact hermite_cone_suffix_split_max_le hγ hm1 hmd hy

theorem hermite_cone_suffix_split_max_eq {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    sSup (clampedSuffixProd d m '' {y : Fin d → ℝ | IsHermiteConeSeq γ d y})
      = unsplitOpt γ d m :=
  (hermite_cone_suffix_split_max_isGreatest hγ hm1 hmd).csSup_eq

theorem hermite_cone_suffix_split_max_eq_unsplit {γ : ℕ → ℝ} (hγ : IsHermiteGamma γ)
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    sSup (clampedSuffixProd d m '' {y : Fin d → ℝ | IsHermiteConeSeq γ d y})
      = sSup (clampedSuffixProd d m '' {y : Fin d → ℝ | IsUnsplitHermiteConeSeq γ d y}) := by
  rw [hermite_cone_suffix_split_max_eq hγ hm1 hmd]
  exact (unsplitOpt_isGreatest hγ hm1 hmd).csSup_eq.symm

noncomputable def cMinkowski (t : ℕ) : ℝ := (t : ℝ) * Real.log (t : ℝ)

lemma cMinkowski_eq_hermiteLogC (t : ℕ) :
    cMinkowski t = hermiteLogC (fun t : ℕ => (t : ℝ)) t := rfl

lemma isHermiteGamma_natCast : IsHermiteGamma (fun t : ℕ => (t : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro t ht
    change (1 : ℝ) ≤ (t : ℝ)
    exact_mod_cast ht
  · intro a ha b hb
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hab0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg (a + b)
    have hA : (a : ℝ) ^ a ≤ (((a + b : ℕ) : ℝ)) ^ a :=
      pow_le_pow_left₀ ha0 (by push_cast; linarith) a
    have hB : (b : ℝ) ^ b ≤ (((a + b : ℕ) : ℝ)) ^ b :=
      pow_le_pow_left₀ hb0 (by push_cast; linarith) b
    have hmul := mul_le_mul hA hB (pow_nonneg hb0 b) (pow_nonneg hab0 a)
    calc
      (a : ℝ) ^ a * (b : ℝ) ^ b
          ≤ (((a + b : ℕ) : ℝ)) ^ a * (((a + b : ℕ) : ℝ)) ^ b := hmul
      _ = (((a + b : ℕ) : ℝ)) ^ (a + b) := by rw [← pow_add]

lemma cMinkowski_nonneg {t : ℕ} (ht : 1 ≤ t) : 0 ≤ cMinkowski t :=
  hermiteLogC_nonneg isHermiteGamma_natCast ht

lemma cMinkowski_superadd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cMinkowski a + cMinkowski b ≤ cMinkowski (a + b) :=
  hermiteLogC_superadd isHermiteGamma_natCast ha hb

lemma unsplitOpt_natCast_eq (d m : ℕ) :
    unsplitOpt (fun t : ℕ => (t : ℝ)) d m =
      Real.exp ((1 / 2) * unsplitLogOpt cMinkowski d m) := rfl

lemma unsplitLogOpt_cMinkowski_le_cd {d m : ℕ} (hd : 0 < d) :
    unsplitLogOpt cMinkowski d m ≤ cMinkowski d :=
  unsplitLogOpt_le_cd (c := cMinkowski) (fun _ ht => cMinkowski_nonneg ht) hd

theorem hermite_cone_suffix_split_max_eq_minkowski {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    sSup (clampedSuffixProd d m ''
      {y : Fin d → ℝ | IsHermiteConeSeq (fun t : ℕ => (t : ℝ)) d y})
      = unsplitOpt (fun t : ℕ => (t : ℝ)) d m :=
  hermite_cone_suffix_split_max_eq isHermiteGamma_natCast hm1 hmd

theorem hermite_cone_suffix_split_max_eq_unsplit_minkowski {d m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    sSup (clampedSuffixProd d m ''
      {y : Fin d → ℝ | IsHermiteConeSeq (fun t : ℕ => (t : ℝ)) d y})
      = sSup (clampedSuffixProd d m ''
        {y : Fin d → ℝ | IsUnsplitHermiteConeSeq (fun t : ℕ => (t : ℝ)) d y}) :=
  hermite_cone_suffix_split_max_eq_unsplit isHermiteGamma_natCast hm1 hmd

end SiegelGeomP1
