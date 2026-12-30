import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Squarefree.Basic

noncomputable section

namespace SturmTarskiPositivity

open Polynomial Set

/-! ## Sub-item (d): Sturm–Tarski positivity & odd-multiplicity criterion on `[a, b]` -/

theorem poly_pos_on_Icc_iff_no_roots {Q : ℝ[X]} {a b : ℝ} (hab : a ≤ b) :
    (0 < Q.eval a ∧ ∀ t ∈ Set.Icc a b, Q.eval t ≠ 0) ↔
      ∀ t ∈ Set.Icc a b, 0 < Q.eval t := by
  constructor
  · rintro ⟨ha, hne⟩ t ht
    by_contra hnp; push Not at hnp
    have hlt : Q.eval t < 0 := lt_of_le_of_ne hnp (hne t ht)
    have hivt := intermediate_value_Icc' ht.1 Q.continuous.continuousOn
    obtain ⟨c, hc, hce⟩ := hivt ⟨hlt.le, ha.le⟩
    exact hne c ⟨hc.1, le_trans hc.2 ht.2⟩ hce
  · intro hall
    exact ⟨hall a ⟨le_rfl, hab⟩, fun t ht => (hall t ht).ne'⟩

theorem poly_Q_pos_iff {U V : ℝ[X]} {δ a b : ℝ} (hab : a ≤ b) :
    let Q : ℝ[X] := U ^ 2 + V ^ 2 - C (4 * δ ^ 2)
    (0 < Q.eval a ∧ 0 < Q.eval b ∧ ∀ t ∈ Set.Ioo a b, Q.eval t ≠ 0) ↔
      ∀ t ∈ Set.Icc a b, 4 * δ ^ 2 < (U.eval t) ^ 2 + (V.eval t) ^ 2 := by
  intro Q
  have hQ_eval : ∀ t : ℝ, Q.eval t = (U.eval t) ^ 2 + (V.eval t) ^ 2 - 4 * δ ^ 2 := by
    intro t; simp [Q]
  constructor
  · rintro ⟨ha, hb, hioo⟩ t ht
    have hne : ∀ x ∈ Set.Icc a b, Q.eval x ≠ 0 := by
      intro x hx
      by_cases hxa : x = a
      · rw [hxa]; exact ha.ne'
      · by_cases hxb : x = b
        · rw [hxb]; exact hb.ne'
        · exact hioo x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    have := (poly_pos_on_Icc_iff_no_roots hab).mp ⟨ha, hne⟩ t ht
    rw [hQ_eval] at this; linarith
  · intro hall
    refine ⟨by rw [hQ_eval]; linarith [hall a ⟨le_rfl, hab⟩],
      by rw [hQ_eval]; linarith [hall b ⟨hab, le_rfl⟩],
      fun t ht => by rw [hQ_eval]; linarith [hall t ⟨ht.1.le, ht.2.le⟩]⟩

theorem exists_sq_mul_sqfree (V : ℝ[X]) (hV : V ≠ 0) :
    ∃ (S V_odd : ℝ[X]), S ≠ 0 ∧ V_odd ≠ 0 ∧ Squarefree V_odd ∧ V = S ^ 2 * V_odd := by
  have haux : ∀ n : ℕ, ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ n →
      ∃ (S V_odd : ℝ[X]), S ≠ 0 ∧ V_odd ≠ 0 ∧ Squarefree V_odd ∧ p = S ^ 2 * V_odd := by
    intro n
    induction n with
    | zero =>
        intro p hp hdeg
        refine ⟨1, p, one_ne_zero, hp, ?_, by simp⟩
        have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
        rw [Polynomial.natDegree_eq_zero] at h0
        rcases h0 with ⟨c, rfl⟩
        have hc : c ≠ 0 := fun h => hp (by simp [h])
        exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).squarefree
    | succ n ih =>
        intro p hp hdeg
        by_cases hsq : Squarefree p
        · exact ⟨1, p, one_ne_zero, hp, hsq, by simp⟩
        · rw [Squarefree] at hsq; push Not at hsq
          rcases hsq with ⟨d, hd_dvd, hd_not_unit⟩
          have hd_ne : d ≠ 0 := fun h => by
            rw [h, mul_zero] at hd_dvd; exact hp (zero_dvd_iff.mp hd_dvd)
          have hd_deg : 0 < d.natDegree := by
            by_contra h0; push Not at h0
            have := Nat.eq_zero_of_le_zero h0
            rw [Polynomial.natDegree_eq_zero] at this
            rcases this with ⟨c, rfl⟩
            exact hd_not_unit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hd_ne (by simp [hc])))
          rcases hd_dvd with ⟨q, hq_eq⟩
          have hq_ne : q ≠ 0 := fun h => by rw [h, mul_zero] at hq_eq; exact hp hq_eq
          have hdeg_sum : p.natDegree = 2 * d.natDegree + q.natDegree := by
            rw [hq_eq, Polynomial.natDegree_mul (mul_ne_zero hd_ne hd_ne) hq_ne,
              Polynomial.natDegree_mul hd_ne hd_ne]; ring
          have hq_deg : q.natDegree ≤ n := by omega
          obtain ⟨S₀, V_odd, hS₀, hVodd, hVodd_sq, hq_fac⟩ := ih q hq_ne hq_deg
          refine ⟨d * S₀, V_odd, mul_ne_zero hd_ne hS₀, hVodd, hVodd_sq, ?_⟩
          rw [hq_eq, hq_fac]; ring
  exact haux V.natDegree V hV le_rfl

theorem odd_mult_iff_isRoot_sqfree {V S V_odd : ℝ[X]} (hS : S ≠ 0) (hVodd : V_odd ≠ 0)
    (hsq : Squarefree V_odd) (hfac : V = S ^ 2 * V_odd) (t : ℝ) :
    Odd (V.rootMultiplicity t) ↔ V_odd.IsRoot t := by
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  have hmult : V.rootMultiplicity t = 2 * S.rootMultiplicity t + V_odd.rootMultiplicity t := by
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hS2 hVodd),
      pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero hS hS)]
    ring
  have hle1 : V_odd.rootMultiplicity t ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hdvd : (X - C t) ^ 2 ∣ V_odd :=
      (Polynomial.le_rootMultiplicity_iff hVodd).mp hgt
    rw [pow_two] at hdvd
    have hu := hsq (X - C t) hdvd
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have : (X - C t : ℝ[X]).natDegree = 1 := by simp
    omega
  rw [hmult]
  constructor
  · intro hodd
    have hpos : V_odd.rootMultiplicity t ≠ 0 := fun h0 => by
      rw [h0, add_zero] at hodd
      exact Nat.not_odd_iff_even.mpr (even_two_mul _) hodd
    exact (Polynomial.rootMultiplicity_pos hVodd).mp (Nat.pos_of_ne_zero hpos)
  · intro hroot
    have hpos : 0 < V_odd.rootMultiplicity t := (Polynomial.rootMultiplicity_pos hVodd).mpr hroot
    have heq1 : V_odd.rootMultiplicity t = 1 := le_antisymm hle1 hpos
    rw [heq1]; exact ⟨S.rootMultiplicity t, rfl⟩

theorem rootMultiplicity_sign_dichotomy {V : ℝ[X]} (hV : V ≠ 0) (t₀ : ℝ) :
    ∃ ε > 0, ∀ s : ℝ, 0 < s → s < ε →
      (Odd (V.rootMultiplicity t₀) → V.eval (t₀ - s) * V.eval (t₀ + s) < 0) ∧
      (Even (V.rootMultiplicity t₀) → 0 < V.eval (t₀ - s) * V.eval (t₀ + s)) := by
  set k := V.rootMultiplicity t₀
  have hdvd : (X - C t₀) ^ k ∣ V := Polynomial.pow_rootMultiplicity_dvd V t₀
  rcases hdvd with ⟨W, hW_eq⟩
  have hW_ne : W.eval t₀ ≠ 0 := by
    intro h0
    have h1 : (X - C t₀) ∣ W := Polynomial.dvd_iff_isRoot.mpr h0
    rcases h1 with ⟨W', hW'⟩
    have h2 : (X - C t₀) ^ (k + 1) ∣ V := ⟨W', by rw [hW_eq, hW', pow_succ]; ring⟩
    have hle := (Polynomial.le_rootMultiplicity_iff hV).mpr h2
    omega
  have hcont : ContinuousAt (fun x : ℝ => W.eval x) t₀ := W.continuous.continuousAt
  have hmem : ∀ᶠ x in nhds t₀, 0 < W.eval x * W.eval t₀ := by
    have hpos : 0 < W.eval t₀ * W.eval t₀ := mul_self_pos.mpr hW_ne
    exact (hcont.mul continuousAt_const).eventually (Ioi_mem_nhds hpos)
  rw [Metric.eventually_nhds_iff] at hmem
  rcases hmem with ⟨ε, hε_pos, hε⟩
  refine ⟨ε, hε_pos, fun s hs0 hsε => ?_⟩
  have hW_lo : 0 < W.eval (t₀ - s) * W.eval t₀ :=
    hε (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have hW_hi : 0 < W.eval (t₀ + s) * W.eval t₀ :=
    hε (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hW_same : 0 < W.eval (t₀ - s) * W.eval (t₀ + s) := by
    have : (W.eval (t₀ - s) * W.eval (t₀ + s)) * (W.eval t₀ * W.eval t₀) =
        (W.eval (t₀ - s) * W.eval t₀) * (W.eval (t₀ + s) * W.eval t₀) := by ring
    nlinarith [mul_self_pos.mpr hW_ne]
  have hprod : V.eval (t₀ - s) * V.eval (t₀ + s) =
      (-1 : ℝ) ^ k * s ^ (2 * k) * (W.eval (t₀ - s) * W.eval (t₀ + s)) := by
    have hlo : V.eval (t₀ - s) = (-s) ^ k * W.eval (t₀ - s) := by rw [hW_eq]; simp
    have hhi : V.eval (t₀ + s) = s ^ k * W.eval (t₀ + s) := by rw [hW_eq]; simp
    rw [hlo, hhi, neg_eq_neg_one_mul, mul_pow, two_mul, pow_add]; ring
  have hs_pos : 0 < s ^ (2 * k) := pow_pos hs0 _
  constructor
  · intro hodd; rw [hprod, hodd.neg_one_pow]; nlinarith
  · intro heven; rw [hprod, heven.neg_one_pow]; nlinarith

theorem slit_plane_iff_roots_pos {U V : ℝ[X]} {a b : ℝ} :
    (∀ t ∈ Set.Icc a b, (⟨U.eval t, V.eval t⟩ : ℂ) ∈ Complex.slitPlane) ↔
      ∀ t ∈ Set.Icc a b, V.eval t = 0 → 0 < U.eval t := by
  constructor
  · intro h t ht hVt
    rcases h t ht with hre | him
    · exact hre
    · exact absurd hVt him
  · intro h t ht
    by_cases hVt : V.eval t = 0
    · exact Or.inl (h t ht hVt)
    · exact Or.inr hVt

theorem odd_part_misses_tangent_zero_counterexample :
    let U : ℝ[X] := -1
    let S : ℝ[X] := X - C (1 / 2)
    let V : ℝ[X] := S ^ 2
    let V_odd : ℝ[X] := 1
    V = S ^ 2 * V_odd ∧ Squarefree V_odd ∧
    (∀ t : ℝ, ¬ V_odd.IsRoot t) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (⟨U.eval (1 / 2), V.eval (1 / 2)⟩ : ℂ) ∉ Complex.slitPlane := by
  refine ⟨by simp, isUnit_one.squarefree, by simp [Polynomial.IsRoot], by norm_num, ?_⟩
  simp [Complex.mem_slitPlane_iff]

theorem V_odd_misses_Q_dip_counterexample :
    let U : ℝ[X] := 2 * X - 1
    let V : ℝ[X] := C (1 / 10 : ℝ)
    let δ : ℝ := 1 / 4
    let Q : ℝ[X] := U ^ 2 + V ^ 2 - C (4 * δ ^ 2)
    0 < Q.eval 0 ∧ 0 < Q.eval 1 ∧ V.eval 0 ≠ 0 ∧ V.eval 1 ≠ 0 ∧
    (∀ t : ℝ, ¬ V.IsRoot t) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    Q.eval (1 / 2) < 0 := by
  norm_num [Polynomial.IsRoot]

#print axioms poly_pos_on_Icc_iff_no_roots
#print axioms poly_Q_pos_iff
#print axioms exists_sq_mul_sqfree
#print axioms odd_mult_iff_isRoot_sqfree
#print axioms rootMultiplicity_sign_dichotomy
#print axioms slit_plane_iff_roots_pos
#print axioms odd_part_misses_tangent_zero_counterexample
#print axioms V_odd_misses_Q_dip_counterexample

end SturmTarskiPositivity
