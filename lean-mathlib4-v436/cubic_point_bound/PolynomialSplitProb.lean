import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-!
# Zero-Assumption `ZMod p` Polynomial Splitting Probability (`CZ-LV`)

Proves the Cantor–Zassenhaus splitting bound over `ZMod p` for every odd prime `p`
directly from the Jacobsthal sum `∑ u : ZMod p, χ(u) * χ(u + d) = -1` (`d ≠ 0`),
yielding `2 * good.card ≥ p + 3 > p` for the root-plus-gcd test on any nonzero polynomial
with at least two distinct roots in `ZMod p` (and explicitly specialized to monic squarefree
degree-2 and degree-4 polynomials that split into linear factors).
-/

namespace Track5CubicSplit

open Polynomial
open scoped BigOperators Classical

/-- **Jacobsthal sum identity over `ZMod p` (odd prime `p`)**: for every `d ≠ 0`,
`∑ u : ZMod p, χ(u) * χ(u + d) = -1`. -/
theorem jacobsthal_sum_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) :
    ∑ u : ZMod p, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hsplit :
      ∑ u : ZMod p, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) =
        ∑ u ∈ Finset.univ.erase (0 : ZMod p),
          quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    simp
  rw [hsplit]
  have hrew :
      ∀ u ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) =
          quadraticChar (ZMod p) (1 + d * u⁻¹) := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hmul_eq : u * (u + d) = u ^ 2 * (1 + d * u⁻¹) := by
      field_simp [hu0]
    calc quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d)
        = quadraticChar (ZMod p) (u * (u + d)) := (map_mul _ _ _).symm
      _ = quadraticChar (ZMod p) (u ^ 2 * (1 + d * u⁻¹)) := by rw [hmul_eq]
      _ = quadraticChar (ZMod p) (u ^ 2) * quadraticChar (ZMod p) (1 + d * u⁻¹) := map_mul _ _ _
      _ = 1 * quadraticChar (ZMod p) (1 + d * u⁻¹) := by
            rw [quadraticChar_sq_one' hu0]
      _ = quadraticChar (ZMod p) (1 + d * u⁻¹) := one_mul _
  rw [Finset.sum_congr rfl hrew]
  have hbij :
      ∑ u ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (1 + d * u⁻¹) =
        ∑ v ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) v := by
    refine Finset.sum_bij (fun u _ => 1 + d * u⁻¹) ?_ ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h0 : d * u⁻¹ = 0 := by linear_combination heq
      exact mul_ne_zero hd (inv_ne_zero hu0) h0
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : d * u₁⁻¹ = d * u₂⁻¹ := by linear_combination heq
      have h2 : u₁⁻¹ = u₂⁻¹ := mul_left_cancel₀ hd h1
      exact inv_injective h2
    · intro v hv
      have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
      have hsub : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
      refine ⟨d * (v - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hsub),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hd, hsub]
      ring
    · intro _ _; rfl
  rw [hbij]
  have hsum0 : ∑ v : ZMod p, quadraticChar (ZMod p) v = 0 :=
    quadraticChar_sum_zero hchar
  have htotal :
      quadraticChar (ZMod p) 1 +
          ∑ v ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) v = 0 := by
    rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ZMod p))]
    exact hsum0
  have hχ1 : quadraticChar (ZMod p) 1 = 1 := map_one _
  linarith

/-- Exact count from the Jacobsthal sum: for odd prime `p` and `d ≠ 0`,
`2 * #{u : ZMod p | χ(u) * χ(u + d) = -1} = p - 1`. -/
theorem two_mul_card_jacobsthal_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) :
    2 * (Finset.univ.filter (fun u : ZMod p =>
      quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1)).card = p - 1 := by
  let S : Finset (ZMod p) := (Finset.univ.erase 0).erase (-d)
  let Sp := S.filter (fun u => quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = 1)
  let Sm := S.filter (fun u => quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1)
  have hneg_mem : -d ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hd, Finset.mem_univ _⟩
  have hScard : S.card = p - 2 := by
    have h1 : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
    rw [Finset.card_erase_of_mem hneg_mem, h1]
    omega
  have hpart : ∀ u ∈ S,
      quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = 1 ∨
      quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1 := by
    intro u hu
    have hu_neg : u ≠ -d := (Finset.mem_erase.mp hu).1
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hud0 : u + d ≠ 0 := fun h => hu_neg (eq_neg_of_add_eq_zero_left h)
    have hprod_ne : u * (u + d) ≠ 0 := mul_ne_zero hu0 hud0
    rw [← map_mul]
    exact quadraticChar_dichotomy hprod_ne
  have hunion : Sp ∪ Sm = S := by
    ext u
    simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases hpart u h with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  have hdisj : Disjoint Sp Sm := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hadd : Sp.card + Sm.card = p - 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hsumS :
      ∑ u ∈ S, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1 := by
    have hJ := jacobsthal_sum_eq_neg_one hp hd
    have h0 : ∑ u ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at hJ
      simpa using hJ
    rw [← Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p)) _ hneg_mem] at h0
    simpa [S] using h0
  have hsub : (Sp.card : ℤ) - (Sm.card : ℤ) = -1 := by
    calc (Sp.card : ℤ) - (Sm.card : ℤ)
        = (∑ _u ∈ Sp, (1 : ℤ)) + (∑ _u ∈ Sm, (-1 : ℤ)) := by simp; ring
      _ = (∑ u ∈ Sp, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d)) +
          (∑ u ∈ Sm, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d)) := by
            congr 1
            · exact Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2.symm)
            · exact Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2.symm)
      _ = ∑ u ∈ Sp ∪ Sm, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) :=
            (Finset.sum_union hdisj).symm
      _ = -1 := by rw [hunion, hsumS]
  have hfilter_eq :
      Finset.univ.filter (fun u : ZMod p =>
        quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1) = Sm := by
    ext u
    simp only [Sm, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · intro hneg; subst hneg; simp at h
      · intro h0; subst h0; simp at h
    · exact fun h => h.2
  rw [hfilter_eq]
  have hp_ge3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  omega

/-- Single-trial Cantor–Zassenhaus splitting predicate for `f : (ZMod p)[X]` at shift `a`. -/
noncomputable def CzSplits {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (a : ZMod p) : Prop :=
  f.IsRoot (-a) ∨
    let g := EuclideanDomain.gcd f ((X + C a) ^ ((p - 1) / 2) - 1)
    1 ≤ g.natDegree ∧ g.natDegree < f.natDegree

/-- **Zero-assumption single-trial `CZ-LV` splitting bound**: for every odd prime `p` and every
nonzero `f : (ZMod p)[X]` with at least two distinct roots `r₁ ≠ r₂` in `ZMod p`, at least
`(p + 3) / 2` shifts `a : ZMod p` satisfy `CzSplits f a` (written `p + 3 ≤ 2 * good.card`). -/
theorem czSplits_card_ge_p_add_three {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hf0 : f ≠ 0)
    {r₁ r₂ : ZMod p} (hr₁ : f.IsRoot r₁) (hr₂ : f.IsRoot r₂) (hne : r₁ ≠ r₂) :
    p + 3 ≤ 2 * (Finset.univ.filter (fun a : ZMod p => CzSplits f a)).card := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  let d : ZMod p := r₁ - r₂
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let Jneg : Finset (ZMod p) := Finset.univ.filter (fun u : ZMod p =>
    quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u + d) = -1)
  let S_mid : Finset (ZMod p) := Jneg.image (fun u => u - r₂)
  let S_roots : Finset (ZMod p) := {-r₁, -r₂}
  have hmid_card : 2 * S_mid.card = p - 1 := by
    have hinj : Function.Injective (fun u : ZMod p => u - r₂) := fun x y h => by
      linear_combination h
    rw [Finset.card_image_of_injective _ hinj]
    exact two_mul_card_jacobsthal_neg_one hp hd
  have hroots_card : S_roots.card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact hne (neg_injective heq)
  have hdisj : Disjoint S_roots S_mid := by
    rw [Finset.disjoint_left]
    intro a ha_r ha_m
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha_m
    have hχ := (Finset.mem_filter.mp hu).2
    simp only [S_roots, Finset.mem_insert, Finset.mem_singleton] at ha_r
    rcases ha_r with h1 | h2
    · have hu_eq : u = -d := by simp [d]; linear_combination h1
      rw [hu_eq] at hχ; simp at hχ
    · have hu_eq : u = 0 := by linear_combination h2
      rw [hu_eq] at hχ; simp at hχ
  have hsub : S_roots ∪ S_mid ⊆ Finset.univ.filter (fun a : ZMod p => CzSplits f a) := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    rcases Finset.mem_union.mp ha with ha_r | ha_m
    · left
      simp only [S_roots, Finset.mem_insert, Finset.mem_singleton] at ha_r
      rcases ha_r with rfl | rfl <;> simpa
    · right
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha_m
      have hχ := (Finset.mem_filter.mp hu).2
      let a : ZMod p := u - r₂
      have hr2_shift : r₂ + a = u := by simp [a]
      have hr1_shift : r₁ + a = u + d := by simp [a, d]; ring
      have hu0 : u ≠ 0 := by intro h0; rw [h0] at hχ; simp at hχ
      have hud0 : u + d ≠ 0 := by intro h0; rw [h0] at hχ; simp at hχ
      have hdich :
          (quadraticChar (ZMod p) u = 1 ∧ quadraticChar (ZMod p) (u + d) = -1) ∨
          (quadraticChar (ZMod p) u = -1 ∧ quadraticChar (ZMod p) (u + d) = 1) := by
        rcases quadraticChar_dichotomy hu0 with h1 | h1 <;>
          rcases quadraticChar_dichotomy hud0 with h2 | h2 <;>
          rw [h1, h2] at hχ <;> norm_num at hχ
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      let hpoly : (ZMod p)[X] := (X + C a) ^ ((p - 1) / 2) - 1
      let g : (ZMod p)[X] := EuclideanDomain.gcd f hpoly
      have hpow_eq : ∀ z : ZMod p, z ≠ 0 →
          (hpoly.IsRoot (z - a) ↔ quadraticChar (ZMod p) z = 1) := by
        intro z hz
        rw [Polynomial.IsRoot]
        have heval : hpoly.eval (z - a) = z ^ ((p - 1) / 2) - 1 := by
          simp [hpoly]
        rw [heval, sub_eq_zero, quadraticChar_one_iff_isSquare hz,
          FiniteField.isSquare_iff hchar hz, ZMod.card p]
        have hhalf : (p - 1) / 2 = p / 2 := by
          rcases (Fact.out : p.Prime).eq_two_or_odd with h2 | hodd
          · exact (hp h2).elim
          · omega
        rw [hhalf]
      have hroots_split : ∃ rt rf : ZMod p,
          f.IsRoot rt ∧ hpoly.IsRoot rt ∧ f.IsRoot rf ∧ ¬ hpoly.IsRoot rf := by
        rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨r₂, r₁, hr₂, ?_, hr₁, ?_⟩
          · have h := (hpow_eq u hu0).mpr h1
            rwa [show u - a = r₂ by simp [a]] at h
          · have h := (hpow_eq (u + d) hud0).not.mpr (by rw [h2]; norm_num)
            rwa [show u + d - a = r₁ by simp [a, d]] at h
        · refine ⟨r₁, r₂, hr₁, ?_, hr₂, ?_⟩
          · have h := (hpow_eq (u + d) hud0).mpr h2
            rwa [show u + d - a = r₁ by simp [a, d]] at h
          · have h := (hpow_eq u hu0).not.mpr (by rw [h1]; norm_num)
            rwa [show u - a = r₂ by simp [a]] at h
      obtain ⟨rt, rf, hrt_f, hrt_h, hrf_f, hrf_h⟩ := hroots_split
      have hg_rt : g.IsRoot rt :=
        Polynomial.isRoot_gcd_iff_isRoot_left_right.mpr ⟨hrt_f, hrt_h⟩
      have hg_rf : ¬ g.IsRoot rf :=
        fun hg => hrf_h (Polynomial.isRoot_gcd_iff_isRoot_left_right.mp hg).2
      have hg_dvd : g ∣ f := EuclideanDomain.gcd_dvd_left f hpoly
      obtain ⟨q, hq⟩ := hg_dvd
      have hg0 : g ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hq
        exact hf0 hq
      have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact hf0 hq
      have hg_pos : 1 ≤ g.natDegree := by
        have hle := Polynomial.natDegree_le_of_dvd (Polynomial.dvd_iff_isRoot.mpr hg_rt) hg0
        rwa [Polynomial.natDegree_X_sub_C] at hle
      have hq_rf : q.IsRoot rf := by
        rw [Polynomial.IsRoot, hq, Polynomial.eval_mul] at hrf_f
        exact (mul_eq_zero.mp hrf_f).resolve_left hg_rf
      have hq_pos : 1 ≤ q.natDegree := by
        have hle := Polynomial.natDegree_le_of_dvd (Polynomial.dvd_iff_isRoot.mpr hq_rf) hq0
        rwa [Polynomial.natDegree_X_sub_C] at hle
      have hdeg_lt : g.natDegree < f.natDegree := by
        rw [hq, Polynomial.natDegree_mul hg0 hq0]
        omega
      exact ⟨hg_pos, hdeg_lt⟩
  have hcard_le : 2 + S_mid.card ≤ (Finset.univ.filter (fun a : ZMod p => CzSplits f a)).card := by
    calc 2 + S_mid.card
        = S_roots.card + S_mid.card := by rw [hroots_card]
      _ = (S_roots ∪ S_mid).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ.filter (fun a : ZMod p => CzSplits f a)).card := Finset.card_le_card hsub
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).pos
  omega

/-- Strict `> 1/2` corollary: `p < 2 * good.card`. -/
theorem czSplits_card_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hf0 : f ≠ 0)
    {r₁ r₂ : ZMod p} (hr₁ : f.IsRoot r₁) (hr₂ : f.IsRoot r₂) (hne : r₁ ≠ r₂) :
    p < 2 * (Finset.univ.filter (fun a : ZMod p => CzSplits f a)).card := by
  have h := czSplits_card_ge_p_add_three hp hf0 hr₁ hr₂ hne
  omega

/-- Any squarefree polynomial over `ZMod p` of degree `≥ 2` that splits into linear factors
has at least two distinct roots in `ZMod p`, so `2 * good.card ≥ p + 3`. -/
theorem czSplits_card_ge_of_splits {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hmonic : f.Monic) (hsf : Squarefree f)
    (hsplits : f.Splits) (hdeg : 2 ≤ f.natDegree) :
    p + 3 ≤ 2 * (Finset.univ.filter (fun a : ZMod p => CzSplits f a)).card := by
  have hf0 : f ≠ 0 := hmonic.ne_zero
  have hcard_roots : f.roots.card = f.natDegree :=
    (Polynomial.splits_iff_card_roots).mp hsplits
  have hnodup : f.roots.Nodup :=
    (Polynomial.nodup_roots_iff_of_splits hf0 hsplits).mpr (by
      exact (PerfectField.separable_iff_squarefree.mpr hsf))
  have hfinset_card : 2 ≤ f.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
    exact hdeg
  obtain ⟨r₁, hr₁_mem, r₂, hr₂_mem, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < f.roots.toFinset.card)
  have hr₁ : f.IsRoot r₁ :=
    (Polynomial.mem_roots hf0).mp (Multiset.mem_toFinset.mp hr₁_mem)
  have hr₂ : f.IsRoot r₂ :=
    (Polynomial.mem_roots hf0).mp (Multiset.mem_toFinset.mp hr₂_mem)
  exact czSplits_card_ge_p_add_three hp hf0 hr₁ hr₂ hne

/-- **Degree-2 specialization**: for any odd prime `p` and any monic squarefree quadratic
`f : (ZMod p)[X]` that splits, `2 * good.card ≥ p + 3`. -/
theorem czSplits_card_ge_deg2_splits {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hmonic : f.Monic) (hsf : Squarefree f)
    (hsplits : f.Splits) (hdeg : f.natDegree = 2) :
    p + 3 ≤ 2 * (Finset.univ.filter (fun a : ZMod p => CzSplits f a)).card :=
  czSplits_card_ge_of_splits hp hmonic hsf hsplits (by omega)

/-- **Degree-4 specialization**: for any odd prime `p` and any monic squarefree quartic
`f : (ZMod p)[X]` that splits, `2 * good.card ≥ p + 3`. -/
theorem czSplits_card_ge_deg4_splits {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hmonic : f.Monic) (hsf : Squarefree f)
    (hsplits : f.Splits) (hdeg : f.natDegree = 4) :
    p + 3 ≤ 2 * (Finset.univ.filter (fun a : ZMod p => CzSplits f a)).card :=
  czSplits_card_ge_of_splits hp hmonic hsf hsplits (by omega)

/-- Exact splitting criterion for a quadratic over `ZMod p` (odd prime `p`). -/
theorem deg2_splits_iff_isSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₂ a₁ a₀ : ZMod p} (ha₂ : a₂ ≠ 0) :
    (C a₂ * X ^ 2 + C a₁ * X + C a₀).Splits ↔ IsSquare (a₁ ^ 2 - 4 * a₂ * a₀) := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  let f : (ZMod p)[X] := C a₂ * X ^ 2 + C a₁ * X + C a₀
  constructor
  · intro hsp
    have hdeg : f.natDegree = 2 := by
      have hle : f.natDegree ≤ 2 := by
        dsimp only [f]
        compute_degree!
      have hcoeff : f.coeff 2 = a₂ := by
        simp [f]
      have hge : 2 ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ ha₂)
      exact le_antisymm hle hge
    have hcard : f.roots.card = 2 := by
      rw [Polynomial.splits_iff_card_roots.mp hsp, hdeg]
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < f.roots.card)
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hdeg; omega
    have hroot : f.eval r = 0 := (Polynomial.mem_roots hf0).mp hr
    refine ⟨2 * a₂ * r + a₁, ?_⟩
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hroot
    linear_combination -4 * a₂ * hroot
  · rintro ⟨s, hs⟩
    let r₁ : ZMod p := (-a₁ + s) * (2 * a₂)⁻¹
    let r₂ : ZMod p := (-a₁ - s) * (2 * a₂)⁻¹
    have hfac : f = C a₂ * (X - C r₁) * (X - C r₂) := by
      have hsum : r₁ + r₂ = -a₁ * a₂⁻¹ := by
        simp only [r₁, r₂]; field_simp [h2ne, ha₂]; ring
      have hprod : r₁ * r₂ = a₀ * a₂⁻¹ := by
        simp only [r₁, r₂]
        field_simp [h2ne, ha₂]
        linear_combination hs
      calc f = C a₂ * (X ^ 2 + C (a₁ * a₂⁻¹) * X + C (a₀ * a₂⁻¹)) := by
              simp only [f, mul_add, ← mul_assoc, ← map_mul]
              rw [show a₂ * a₁ * a₂⁻¹ = a₁ by field_simp [ha₂],
                  show a₂ * a₀ * a₂⁻¹ = a₀ by field_simp [ha₂]]
        _ = C a₂ * (X - C r₁) * (X - C r₂) := by
              rw [show X ^ 2 + C (a₁ * a₂⁻¹) * X + C (a₀ * a₂⁻¹) =
                    (X - C r₁) * (X - C r₂) by
                rw [show (X - C r₁) * (X - C r₂) =
                      X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) by
                  simp only [map_add, map_mul]; ring]
                rw [hsum, hprod]
                simp only [map_neg, map_mul]
                ring]
              ring
    change f.Splits
    rw [hfac]
    have hs1 : (X - C r₁).Splits := by
      rw [sub_eq_add_neg, ← map_neg]
      exact Polynomial.Splits.X_add_C (-r₁)
    have hs2 : (X - C r₂).Splits := by
      rw [sub_eq_add_neg, ← map_neg]
      exact Polynomial.Splits.X_add_C (-r₂)
    exact ((Polynomial.Splits.C a₂).mul hs1).mul hs2

/-- **`t`-trial failure probability amplification over `(ZMod p)^t`**:
for odd prime `p`, nonzero `f` with two distinct roots `r₁ ≠ r₂`, and any `t : ℕ`,
`2 ^ t * #{v : Fin t → ZMod p | ∀ i, ¬ CzSplits f (v i)} ≤ p ^ t`. -/
theorem cz_trial_failure_card_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hf0 : f ≠ 0)
    {r₁ r₂ : ZMod p} (hr₁ : f.IsRoot r₁) (hr₂ : f.IsRoot r₂) (hne : r₁ ≠ r₂)
    (t : ℕ) :
    2 ^ t * (Finset.univ.filter (fun v : Fin t → ZMod p => ∀ i, ¬ CzSplits f (v i))).card ≤
      p ^ t := by
  let good : Finset (ZMod p) := Finset.univ.filter (fun a => CzSplits f a)
  let bad : Finset (ZMod p) := Finset.univ.filter (fun a => ¬ CzSplits f a)
  have hsum : good.card + bad.card = p := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (fun a => CzSplits f a)
    simpa [good, bad, ZMod.card p] using h
  have hgood : p < 2 * good.card := czSplits_card_ge hp hf0 hr₁ hr₂ hne
  have hbad : 2 * bad.card ≤ p := by omega
  have hpi :
      Finset.univ.filter (fun v : Fin t → ZMod p => ∀ i, ¬ CzSplits f (v i)) =
        Fintype.piFinset (fun _ : Fin t => bad) := by
    ext v
    simp [bad, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hbad t

end Track5CubicSplit
