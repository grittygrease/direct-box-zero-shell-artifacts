import ThetaHomotopyAnalyticLean4.RieszBlaschkeRayFull
import ThetaHomotopyAnalyticLean4.BorelCaratheodoryPhase
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace TightRayPhase

open Complex Metric Set Filter
open RieszBlaschkeRayFull BorelCaratheodoryPhase
open scoped BigOperators

/-! ## Ray geometry and the tight explicit constant -/

/-- Point `t e^{iθ}` on the ray of angle `θ` at real parameter `t`. -/
def rayPt (θ t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

lemma rayPt_zero (θ : ℝ) : rayPt θ 0 = 0 := by
  simp [rayPt]

lemma norm_rayPt (θ t : ℝ) : ‖rayPt θ t‖ = |t| := by
  unfold rayPt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma rayPt_continuous (θ : ℝ) : Continuous (fun t : ℝ => rayPt θ t) := by
  unfold rayPt
  exact Complex.continuous_ofReal.mul continuous_const

/-- The tight linear phase constant produced by the Blaschke factorization at radius `r1`,
    with Jensen outer radius `(1 + ρ) / 2`. -/
def tightConst (R ρ r1 : ℝ) : ℝ :=
  2 * R / (r1 - R) + (3 * Real.pi / 2) / Real.log (((1 + ρ) / 2) / r1)

/-! ## Choosing `r1 ∈ ((2R+ρ)/3, (R+2ρ)/3)` avoiding the zero moduli -/

private lemma finite_zeros_closedBall_aux {f : ℂ → ℂ} {b : ℝ}
    (hb1 : b < 1) (hf_an : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) b ∧ f z = 0}.Finite := by
  have hU : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
  have hor := AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (U := ball (0 : ℂ) 1) hf_an hU
  have hnot : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1) := by
    intro h
    have := h (mem_ball_self (by norm_num : (0 : ℝ) < 1))
    simpa using hf0 this
  have hcod : {x : ℂ | f x ≠ 0} ∈ Filter.codiscreteWithin (ball (0 : ℂ) 1) :=
    hor.resolve_left hnot
  have hKsub : closedBall (0 : ℂ) b ⊆ ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hb1
  have hKcomp : IsCompact (closedBall (0 : ℂ) b) := ProperSpace.isCompact_closedBall 0 b
  have hcodK : {x : ℂ | f x ≠ 0} ∈ Filter.codiscreteWithin (closedBall (0 : ℂ) b) :=
    (Filter.codiscreteWithin_mono hKsub) hcod
  have hfin := IsCompact.finite_sdiff_of_mem_codiscreteWithin hKcomp hcodK
  convert hfin using 1
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_not]

lemma exists_good_r1 {f : ℂ → ℂ} {R ρ : ℝ}
    (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0) :
    ∃ r1 : ℝ, (2 * R + ρ) / 3 < r1 ∧ r1 < (R + 2 * ρ) / 3 ∧
      ∀ z ∈ closedBall (0 : ℂ) ρ, f z = 0 → ‖z‖ ≠ r1 := by
  classical
  have hρ0 : 0 < ρ := lt_trans hR0 hRρ
  have hfin := finite_zeros_closedBall_aux (f := f) (b := ρ) hρ1 hf_an hf0
  let a : ℝ := (2 * R + ρ) / 3
  let b : ℝ := (R + 2 * ρ) / 3
  have hab : a < b := by dsimp [a, b]; linarith
  let F : Finset ℝ := (hfin.image norm).toFinset
  have hFmem : ∀ x : ℝ, x ∈ F ↔ ∃ z : ℂ, z ∈ closedBall (0 : ℂ) ρ ∧ f z = 0 ∧ ‖z‖ = x := by
    intro x
    change x ∈ (hfin.image norm).toFinset ↔
      ∃ z : ℂ, z ∈ closedBall (0 : ℂ) ρ ∧ f z = 0 ∧ ‖z‖ = x
    rw [Set.Finite.mem_toFinset (hfin.image norm)]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz.1, hz.2, rfl⟩
    · rintro ⟨z, hz1, hz2, rfl⟩; exact ⟨z, ⟨hz1, hz2⟩, rfl⟩
  let H := F.filter (fun r => r ∈ Set.Ioo a b)
  have hr_exists : ∃ r ∈ Set.Ioo a b, r ∉ F := by
    by_cases hH : H = ∅
    · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      intro hmem
      have hmemH : (a + b) / 2 ∈ H := Finset.mem_filter.mpr ⟨hmem, ⟨by linarith, by linarith⟩⟩
      rw [hH] at hmemH
      simp at hmemH
    · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH
      set u := H.min' hHne
      have hu_mem : u ∈ H := Finset.min'_mem H hHne
      have hu_gt : a < u := (Finset.mem_filter.mp hu_mem).2.1
      have hu_lt : u < b := (Finset.mem_filter.mp hu_mem).2.2
      obtain ⟨r, har, hru⟩ := exists_between hu_gt
      refine ⟨r, ⟨har, lt_trans hru hu_lt⟩, ?_⟩
      intro hmem
      have hmemH : r ∈ H := Finset.mem_filter.mpr ⟨hmem, ⟨har, lt_trans hru hu_lt⟩⟩
      have hle : u ≤ r := Finset.min'_le H r hmemH
      linarith
  obtain ⟨r, hr_ab, hr_notF⟩ := hr_exists
  refine ⟨r, hr_ab.1, hr_ab.2, ?_⟩
  intro z hz hfz hznorm
  exact hr_notF ((hFmem r).mpr ⟨z, hz, hfz, hznorm⟩)

/-! ## Comparison of continuous logarithms along an interval -/

private lemma continuousOn_eq_of_mem_int {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : ContinuousOn g (Icc 0 R)) (hint : ∀ t ∈ Icc 0 R, ∃ n : ℤ, g t = (n : ℝ)) :
    ∀ t ∈ Icc 0 R, g t = g 0 := by
  intro t ht
  obtain ⟨n0, hn0⟩ := hint 0 ⟨le_rfl, hR⟩
  obtain ⟨nt, hnt⟩ := hint t ht
  by_contra hne
  have hnt_ne : (nt : ℝ) ≠ (n0 : ℝ) := by
    intro h; apply hne; rw [hn0, hnt, h]
  have hgsub : ContinuousOn g (Icc 0 t) :=
    hg.mono (fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)
  rcases lt_or_gt_of_ne hnt_ne with hlt | hgt
  · -- `g t < g 0`, so `nt + 1 ≤ n0`; midpoint `nt + 1/2`
    have hnt_ge : (nt : ℝ) + 1 ≤ (n0 : ℝ) := by
      have hZ : nt < n0 := by exact_mod_cast hlt
      have hZ' : nt + 1 ≤ n0 := by omega
      exact_mod_cast hZ'
    have hc : (nt : ℝ) + 1 / 2 ∈ Icc (g t) (g 0) := by
      rw [hn0, hnt]; constructor <;> linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' ht.1 hgsub hc
    obtain ⟨ns, hns⟩ := hint s ⟨hs.1, le_trans hs.2 ht.2⟩
    have h2 : (2 * ns : ℤ) = 2 * nt + 1 := by
      have hr : 2 * (ns : ℝ) = 2 * (nt : ℝ) + 1 := by
        rw [hns] at hgs; rw [hgs]; ring
      exact_mod_cast hr
    omega
  · -- `g 0 < g t`, so `n0 + 1 ≤ nt`; midpoint `n0 + 1/2`
    have hnt_le : (n0 : ℝ) + 1 ≤ (nt : ℝ) := by
      have hZ : n0 < nt := by exact_mod_cast hgt
      have hZ' : n0 + 1 ≤ nt := by omega
      exact_mod_cast hZ'
    have hc : (n0 : ℝ) + 1 / 2 ∈ Icc (g 0) (g t) := by
      rw [hn0, hnt]; constructor <;> linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht.1 hgsub hc
    obtain ⟨ns, hns⟩ := hint s ⟨hs.1, le_trans hs.2 ht.2⟩
    have h2 : (2 * ns : ℤ) = 2 * n0 + 1 := by
      have hr : 2 * (ns : ℝ) = 2 * (n0 : ℝ) + 1 := by
        rw [hns] at hgs; rw [hgs]; ring
      exact_mod_cast hr
    omega

lemma im_sub_eq_of_continuous_exp_eq {u v : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hu : ContinuousOn u (Icc 0 R)) (hv : ContinuousOn v (Icc 0 R))
    (hexp : ∀ t ∈ Icc 0 R, Complex.exp (u t) = Complex.exp (v t)) :
    ∀ t ∈ Icc 0 R, (u t - u 0).im = (v t - v 0).im := by
  classical
  have hcont_im : ContinuousOn (fun t : ℝ => (u t - v t).im / (2 * Real.pi)) (Icc 0 R) := by
    have h1 : ContinuousOn (fun t : ℝ => u t - v t) (Icc 0 R) := hu.sub hv
    have h2 : ContinuousOn (fun t : ℝ => (u t - v t).im) (Icc 0 R) :=
      Complex.continuous_im.comp_continuousOn h1
    exact h2.div_const (2 * Real.pi)
  have hval_int : ∀ t ∈ Icc 0 R, ∃ n : ℤ, (u t - v t).im / (2 * Real.pi) = (n : ℝ) := by
    intro t ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp t ht)
    refine ⟨n, ?_⟩
    have hsub : u t - v t = (n : ℂ) * (2 * Real.pi * Complex.I) := by rw [hn]; ring
    have him : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [hsub, him]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  have hconst := continuousOn_eq_of_mem_int hR hcont_im hval_int
  intro t ht
  have hval_eq : (u t - v t).im / (2 * Real.pi) = (u 0 - v 0).im / (2 * Real.pi) :=
    hconst t ht
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have him_eq : (u t - v t).im = (u 0 - v 0).im := by
    have h := congrArg (fun x : ℝ => x * (2 * Real.pi)) hval_eq
    rwa [div_mul_cancel₀ _ hpi, div_mul_cancel₀ _ hpi] at h
  simp only [Complex.sub_im] at him_eq ⊢
  linarith

/-! ## Continuous logarithms of a horizontal segment and of Blaschke factors on a ray -/

lemma exists_continuous_log_segment_horiz (b : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hno : ∀ t ∈ Icc (0 : ℝ) R, (t : ℂ) - b ≠ 0) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Icc 0 R) ∧
      (∀ t ∈ Icc 0 R, Complex.exp (F t) = (t : ℂ) - b) ∧
      (∀ t ∈ Icc 0 R, |(F t - F 0).im| ≤ Real.pi) := by
  by_cases hy : b.im = 0
  · -- `b` is real
    have hb : b = (b.re : ℂ) := by
      apply Complex.ext <;> simp [hy]
    let x : ℝ := b.re
    have hnot : ¬ (0 ≤ x ∧ x ≤ R) := by
      rintro ⟨hx0, hxR⟩
      apply hno x ⟨hx0, hxR⟩
      rw [hb]
      change ((b.re : ℝ) : ℂ) - (b.re : ℂ) = 0
      ring
    have hx_cases : x < 0 ∨ R < x := by
      by_cases hneg : x < 0
      · exact Or.inl hneg
      · have hx0 : 0 ≤ x := le_of_not_gt hneg
        by_cases hgt : R < x
        · exact Or.inr hgt
        · exfalso; exact hnot ⟨hx0, le_of_not_gt hgt⟩
    rcases hx_cases with hx | hx
    · -- `b < 0`, use positive real log
      let F : ℝ → ℂ := fun t => (Real.log (t - x) : ℂ)
      refine ⟨F, ?_, ?_, ?_⟩
      · have hcont : ContinuousOn (fun t : ℝ => t - x) (Icc 0 R) :=
          (continuous_id.sub continuous_const).continuousOn
        have hlog : ContinuousOn (fun t : ℝ => Real.log (t - x)) (Icc 0 R) :=
          hcont.log (fun t ht => by linarith [ht.1, hx])
        exact Complex.continuous_ofReal.comp_continuousOn hlog
      · intro t ht
        have hpos : 0 < t - x := by linarith [ht.1, hx]
        have h1 : Complex.exp (F t) = ((Real.exp (Real.log (t - x)) : ℝ) : ℂ) := by
          simp [F, Complex.ofReal_exp]
        have h2 : ((Real.exp (Real.log (t - x)) : ℝ) : ℂ) = ((t - x : ℝ) : ℂ) := by
          rw [Real.exp_log hpos]
        have h3 : ((t - x : ℝ) : ℂ) = (t : ℂ) - b := by
          rw [hb]
          change ((t - b.re : ℝ) : ℂ) = (t : ℂ) - (b.re : ℂ)
          push_cast
          ring
        exact h1.trans (h2.trans h3)
      · intro t ht
        have hsub : (F t - F 0).im = 0 := by
          simp [F, Complex.sub_im]
        rw [hsub, abs_zero]
        exact Real.pi_pos.le
    · -- `b > R`, use positive real log plus `i π`
      let F : ℝ → ℂ := fun t => (Real.log (x - t) : ℂ) + (Real.pi : ℂ) * Complex.I
      refine ⟨F, ?_, ?_, ?_⟩
      · have hcont : ContinuousOn (fun t : ℝ => x - t) (Icc 0 R) :=
          (continuous_const.sub continuous_id).continuousOn
        have hlog : ContinuousOn (fun t : ℝ => Real.log (x - t)) (Icc 0 R) :=
          hcont.log (fun t ht => by linarith [ht.2, hx])
        have h1 : ContinuousOn (fun t : ℝ => (Real.log (x - t) : ℂ)) (Icc 0 R) :=
          Complex.continuous_ofReal.comp_continuousOn hlog
        exact h1.add continuousOn_const
      · intro t ht
        have hpos : 0 < x - t := by linarith [ht.2, hx]
        have h1 : Complex.exp (F t) =
            Complex.exp ((Real.log (x - t) : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
          simp only [F]
          rw [Complex.exp_add]
        have h2 : Complex.exp (F t) = -((x - t : ℝ) : ℂ) := by
          rw [h1, ← Complex.ofReal_exp, Real.exp_log hpos, Complex.exp_pi_mul_I]
          ring
        have h3 : -((x - t : ℝ) : ℂ) = (t : ℂ) - b := by
          rw [hb]
          have hxeq : x = b.re := rfl
          rw [hxeq]
          push_cast
          ring
        exact h2.trans h3
      · intro t ht
        have hsub : (F t - F 0).im = 0 := by
          simp [F, Complex.sub_im]
        rw [hsub, abs_zero]
        exact Real.pi_pos.le
  · -- `b.im ≠ 0`, principal log works along the horizontal line
    let F : ℝ → ℂ := fun t => Complex.log ((t : ℂ) - b)
    have hcont_line : ContinuousOn (fun t : ℝ => (t : ℂ) - b) (Icc 0 R) :=
      (Complex.continuous_ofReal.sub continuous_const).continuousOn
    have hslit : ∀ t ∈ Icc 0 R, ((t : ℂ) - b) ∈ Complex.slitPlane := by
      intro t ht
      rw [Complex.mem_slitPlane_iff]
      right
      simp [Complex.sub_im]
      exact hy
    have hcont : ContinuousOn F (Icc 0 R) := hcont_line.clog hslit
    refine ⟨F, hcont, ?_, ?_⟩
    · intro t ht
      have hne : ((t : ℂ) - b) ≠ 0 := hno t ht
      exact Complex.exp_log hne
    · intro t ht
      have h0mem : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
      have hne_t : ((t : ℂ) - b) ≠ 0 := hno t ht
      have hne_0 : ((0 : ℂ) - b) ≠ 0 := hno 0 h0mem
      have him_t : (F t).im = ((t : ℂ) - b).arg := by
        simp [F, Complex.log_im]
      have him_0 : (F 0).im = ((0 : ℂ) - b).arg := by
        simp [F, Complex.log_im]
      have hsign : ((t : ℂ) - b).im = -b.im := by simp
      have hsign0 : ((0 : ℂ) - b).im = -b.im := by simp
      have hbound : |(F t).im - (F 0).im| < Real.pi := by
        rw [him_t, him_0]
        by_cases hbneg : b.im < 0
        · have hpos_t : 0 < ((t : ℂ) - b).im := by rw [hsign]; linarith
          have hpos_0 : 0 < ((0 : ℂ) - b).im := by rw [hsign0]; linarith
          have hgt_t : 0 < ((t : ℂ) - b).arg := by
            have hnn : 0 ≤ ((t : ℂ) - b).arg := Complex.arg_nonneg_iff.mpr hpos_t.le
            have hne0 : ((t : ℂ) - b).arg ≠ 0 := by
              intro h0
              have := (Complex.arg_eq_zero_iff.mp h0).2
              linarith
            exact lt_of_le_of_ne hnn (Ne.symm hne0)
          have hgt_0 : 0 < ((0 : ℂ) - b).arg := by
            have hnn : 0 ≤ ((0 : ℂ) - b).arg := Complex.arg_nonneg_iff.mpr hpos_0.le
            have hne0 : ((0 : ℂ) - b).arg ≠ 0 := by
              intro h0
              have := (Complex.arg_eq_zero_iff.mp h0).2
              linarith
            exact lt_of_le_of_ne hnn (Ne.symm hne0)
          have hlt_t : ((t : ℂ) - b).arg < Real.pi :=
            Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hpos_t))
          have hlt_0 : ((0 : ℂ) - b).arg < Real.pi :=
            Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hpos_0))
          rw [abs_lt]
          constructor <;> linarith
        · have hbge : 0 ≤ b.im := le_of_not_gt hbneg
          have hneg : b.im > 0 := lt_of_le_of_ne hbge (Ne.symm hy)
          have hneg_t : ((t : ℂ) - b).im < 0 := by rw [hsign]; linarith
          have hneg_0 : ((0 : ℂ) - b).im < 0 := by rw [hsign0]; linarith
          have hlt_t : ((t : ℂ) - b).arg < 0 := Complex.arg_neg_iff.mpr hneg_t
          have hlt_0 : ((0 : ℂ) - b).arg < 0 := Complex.arg_neg_iff.mpr hneg_0
          have hgt_t : -Real.pi < ((t : ℂ) - b).arg := Complex.neg_pi_lt_arg _
          have hgt_0 : -Real.pi < ((0 : ℂ) - b).arg := Complex.neg_pi_lt_arg _
          rw [abs_lt]
          constructor <;> linarith
      exact le_of_lt hbound

lemma blaschke_den_re_pos {r R θ t : ℝ} {a : ℂ}
    (hr : 0 < r) (ht0 : 0 ≤ t) (htR : t ≤ R) (hRr : R < r) (ha : ‖a‖ < r) :
    0 < (((r : ℂ) ^ 2 - starRingEnd ℂ a * rayPt θ t).re) := by
  have hnormz : ‖rayPt θ t‖ = t := by
    rw [norm_rayPt, abs_of_nonneg ht0]
  have hre_le : (starRingEnd ℂ a * rayPt θ t).re ≤ ‖a‖ * t := by
    calc (starRingEnd ℂ a * rayPt θ t).re
        ≤ |(starRingEnd ℂ a * rayPt θ t).re| := le_abs_self _
      _ ≤ ‖starRingEnd ℂ a * rayPt θ t‖ := Complex.abs_re_le_norm _
      _ = ‖starRingEnd ℂ a‖ * ‖rayPt θ t‖ := norm_mul _ _
      _ = ‖a‖ * t := by rw [Complex.norm_conj, hnormz]
  have hre_eq : (((r : ℂ) ^ 2 - starRingEnd ℂ a * rayPt θ t).re) =
      r ^ 2 - (starRingEnd ℂ a * rayPt θ t).re := by
    rw [Complex.sub_re]
    have h1 : (((r : ℂ) ^ 2).re) = r ^ 2 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    rw [h1]
  rw [hre_eq]
  have h1 : ‖a‖ * t ≤ ‖a‖ * R := mul_le_mul_of_nonneg_left htR (norm_nonneg a)
  have h2 : ‖a‖ * R ≤ ‖a‖ * r := mul_le_mul_of_nonneg_left hRr.le (norm_nonneg a)
  nlinarith [ha]

lemma exists_blaschke_ray_log {r R θ : ℝ} {a : ℂ}
    (hr0 : 0 < r) (hR0 : 0 ≤ R) (hRr : R < r) (ha : ‖a‖ < r)
    (hno : ∀ t ∈ Icc 0 R, rayPt θ t ≠ a) :
    ∃ ell : ℝ → ℂ, ContinuousOn ell (Icc 0 R) ∧
      (∀ t ∈ Icc 0 R, Complex.exp (ell t) = blaschkeFactor r a (rayPt θ t)) ∧
      (∀ t ∈ Icc 0 R, |(ell t - ell 0).im| ≤ 3 * Real.pi / 2) := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with he_def
  set b : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * a with hb_def
  have he_inv : e * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [he_def, ← Complex.exp_add]
    have hzero : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hfac : ∀ t : ℝ, rayPt θ t - a = e * ((t : ℂ) - b) := by
    intro t
    calc rayPt θ t - a = (t : ℂ) * e - a := by rfl
      _ = (t : ℂ) * e - (e * Complex.exp (-(θ : ℂ) * Complex.I)) * a := by rw [he_inv]; ring
      _ = (t : ℂ) * e - e * (Complex.exp (-(θ : ℂ) * Complex.I) * a) := by ring
      _ = e * ((t : ℂ) - b) := by rw [hb_def]; ring
  have hno_b : ∀ t ∈ Icc 0 R, (t : ℂ) - b ≠ 0 := by
    intro t ht hzero
    apply hno t ht
    have h := hfac t
    rw [hzero] at h
    have h' : rayPt θ t - a = 0 := by simpa using h
    exact sub_eq_zero.mp h'
  obtain ⟨Nlog, hNcont, hNexp, hNim⟩ :=
    exists_continuous_log_segment_horiz b R hR0 hno_b
  let D : ℝ → ℂ := fun t => (r : ℂ) ^ 2 - starRingEnd ℂ a * rayPt θ t
  have hDre : ∀ t ∈ Icc 0 R, 0 < (D t).re := by
    intro t ht
    exact blaschke_den_re_pos hr0 ht.1 ht.2 hRr ha
  have hDcont : ContinuousOn D (Icc 0 R) := by
    exact continuous_const.continuousOn.sub
      (continuous_const.mul (rayPt_continuous θ)).continuousOn
  have hDslit : ∀ t ∈ Icc 0 R, D t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (hDre t ht)
  let Dlog : ℝ → ℂ := fun t => Complex.log (D t)
  have hDlog_cont : ContinuousOn Dlog (Icc 0 R) := hDcont.clog hDslit
  have hDlog_exp : ∀ t ∈ Icc 0 R, Complex.exp (Dlog t) = D t := by
    intro t ht
    have hne : D t ≠ 0 := by
      intro hzero
      have := hDre t ht
      rw [hzero] at this
      simp at this
    exact Complex.exp_log hne
  have hDlog_im : ∀ t ∈ Icc 0 R, |(Dlog t).im| < Real.pi / 2 := by
    intro t ht
    have h1 : (Dlog t).im = (D t).arg := by simp [Dlog, Complex.log_im]
    rw [h1]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hDre t ht))
  have hDlog0_im : (Dlog 0).im = 0 := by
    have hD0 : D 0 = ((r ^ 2 : ℝ) : ℂ) := by
      simp [D, rayPt_zero]
    have h1 : (Dlog 0).im = (D 0).arg := by simp [Dlog, Complex.log_im]
    rw [h1, hD0, Complex.arg_ofReal_of_nonneg (sq_nonneg r)]
  let ell : ℝ → ℂ := fun t => Complex.log (r : ℂ) + (θ : ℂ) * Complex.I + Nlog t - Dlog t
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  refine ⟨ell, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun t : ℝ => Complex.log (r : ℂ) + (θ : ℂ) * Complex.I + Nlog t)
        (Icc 0 R) := continuousOn_const.add hNcont
    exact h1.sub hDlog_cont
  · intro t ht
    have hDne : D t ≠ 0 := by
      intro hzero
      have := hDre t ht
      rw [hzero] at this
      simp at this
    calc Complex.exp (ell t)
        = Complex.exp (Complex.log (r : ℂ) + (θ : ℂ) * Complex.I + Nlog t) / Complex.exp (Dlog t) := by
          simp only [ell]
          rw [Complex.exp_sub]
      _ = (Complex.exp (Complex.log (r : ℂ)) * e * Complex.exp (Nlog t)) / Complex.exp (Dlog t) := by
          rw [Complex.exp_add, Complex.exp_add, he_def]
      _ = ((r : ℂ) * e * ((t : ℂ) - b)) / D t := by
          rw [Complex.exp_log hrne, hNexp t ht, hDlog_exp t ht]
      _ = ((r : ℂ) * (rayPt θ t - a)) / D t := by
          have hmul : (r : ℂ) * e * ((t : ℂ) - b) = (r : ℂ) * (rayPt θ t - a) := by
            calc (r : ℂ) * e * ((t : ℂ) - b) = (r : ℂ) * (e * ((t : ℂ) - b)) := by ring
              _ = (r : ℂ) * (rayPt θ t - a) := by rw [← hfac t]
          rw [hmul]
      _ = blaschkeFactor r a (rayPt θ t) := by rfl
  · intro t ht
    have hdiff : ell t - ell 0 = (Nlog t - Nlog 0) - (Dlog t - Dlog 0) := by
      simp only [ell]
      ring
    have him : (ell t - ell 0).im =
        (Nlog t - Nlog 0).im - (Dlog t - Dlog 0).im := by
      rw [hdiff]
      simp [Complex.sub_im]
    calc |(ell t - ell 0).im|
        = |(Nlog t - Nlog 0).im - (Dlog t - Dlog 0).im| := by rw [him]
      _ ≤ |(Nlog t - Nlog 0).im| + |(Dlog t - Dlog 0).im| := by
            set X : ℝ := (Nlog t - Nlog 0).im
            set Y : ℝ := (Dlog t - Dlog 0).im
            calc |X - Y| = |X + (-Y)| := by ring_nf
              _ ≤ |X| + |-Y| := abs_add_le X (-Y)
              _ = |X| + |Y| := by rw [abs_neg]
      _ ≤ Real.pi + Real.pi / 2 := by
            have hN := hNim t ht
            have hD : |(Dlog t - Dlog 0).im| ≤ Real.pi / 2 := by
              have hsub : (Dlog t - Dlog 0).im = (Dlog t).im - (Dlog 0).im := by simp
              rw [hsub, hDlog0_im, sub_zero]
              exact (hDlog_im t ht).le
            linarith
      _ = 3 * Real.pi / 2 := by ring

/-! ## Blaschke quotient with zero-free analytic extension to the closed disk -/

private lemma analyticAt_finset_prod_aux {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {z : ℂ}
    (hF : ∀ u ∈ s, AnalyticAt ℂ (F u) z) :
    AnalyticAt ℂ (fun w => ∏ u ∈ s, F u w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
  | @insert a s ha ih =>
      have h1 : AnalyticAt ℂ (F a) z := hF a (by simp [ha])
      have h2 : AnalyticAt ℂ (fun w => ∏ u ∈ s, F u w) z :=
        ih (fun u hu => hF u (by simp [hu]))
      have hprod : (fun w : ℂ => ∏ u ∈ insert a s, F u w) =
          fun w : ℂ => F a w * ∏ u ∈ s, F u w := by
        funext w
        rw [Finset.prod_insert ha]
      rw [hprod]
      exact h1.mul h2

private lemma exists_blaschke_quotient {f : ℂ → ℂ} {M A r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (_hM : 0 < M) (hA : 0 < A)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (hf0_ge : A ≤ ‖f 0‖)
    (hzf : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (P Q : ℂ → ℂ),
      (∀ u ∈ Z, ‖u‖ < r) ∧
      (∀ u ∈ Z, 1 ≤ m u) ∧
      (∀ u, u ∉ Z → MeromorphicOn.divisor f (ball 0 r) u = 0) ∧
      (∀ u ∈ Z, (m u : ℤ) = MeromorphicOn.divisor f (ball 0 r) u) ∧
      (∀ z, P z = ∏ u ∈ Z, (blaschkeFactor r u z) ^ (m u)) ∧
      AnalyticOnNhd ℂ Q (closedBall (0 : ℂ) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, Q z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖Q z‖ ≤ M) ∧
      A ≤ ‖Q 0‖ ∧
      (∀ z ∈ ball (0 : ℂ) r, f z = P z * Q z) := by
  classical
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hf0 : f 0 ≠ 0 := by
    intro h
    have := hf0_ge
    rw [h, norm_zero] at this
    linarith
  have h_r_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) r) :=
    hf_an.mono (Metric.ball_subset_ball hr1.le)
  have h_mer : MeromorphicOn f (ball (0 : ℂ) r) := h_r_an.meromorphicOn
  obtain ⟨g, Z, mZ, hZnorm, hZpos, hZout, hZcast, hg_an, hg_ne, hdecomp⟩ :=
    blaschke_zero_factorization (f := f) (r := r) hr0 hr1 hf_an hf0
  let P : ℂ → ℂ := fun z => ∏ u ∈ Z, (blaschkeFactor r u z) ^ (mZ u)
  let H : ℂ → ℂ := fun z => ∏ u ∈ Z, (((r : ℂ) ^ 2 - starRingEnd ℂ u * z) / (r : ℂ)) ^ (mZ u)
  let q : ℂ → ℂ := fun z => if z ∈ ball (0 : ℂ) r then g z * H z else f z / P z
  have hden_closed : ∀ z ∈ closedBall (0 : ℂ) r, ∀ u ∈ Z,
      (r : ℂ) ^ 2 - starRingEnd ℂ u * z ≠ 0 := by
    intro z hz u hu h
    have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      norm_mul, Complex.norm_conj] at hnorm
    have hzu : ‖u‖ < r := hZnorm u hu
    have hzv : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
    nlinarith [norm_nonneg u, norm_nonneg z]
  have hH_ne : ∀ z ∈ ball (0 : ℂ) r, H z ≠ 0 := by
    intro z hz
    simp only [H]
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    exact pow_ne_zero _ (div_ne_zero (hden_closed z (Metric.ball_subset_closedBall hz) u hu) hrne)
  have hB_ne_sphere : ∀ z ∈ sphere (0 : ℂ) r, ∀ u ∈ Z, blaschkeFactor r u z ≠ 0 := by
    intro z hz u hu
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    unfold blaschkeFactor
    refine div_ne_zero (mul_ne_zero hrne (sub_ne_zero.mpr ?_))
      (hden_closed z (by simpa [mem_closedBall, dist_zero_right] using hzr.le) u hu)
    intro hzu
    have : ‖u‖ = r := by rw [← hzu, hzr]
    linarith [hZnorm u hu]
  have hP_ne_sphere : ∀ z ∈ sphere (0 : ℂ) r, P z ≠ 0 := by
    intro z hz
    simp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    exact pow_ne_zero _ (hB_ne_sphere z hz u hu)
  have hP_norm_sphere : ∀ z ∈ sphere (0 : ℂ) r, ‖P z‖ = 1 := by
    intro z hz
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    simp only [P]
    rw [norm_prod]
    refine Finset.prod_eq_one fun u hu => ?_
    rw [norm_pow, blaschkeFactor_norm_eq_one_on_sphere hr0 (hZnorm u hu) hzr, one_pow]
  have hB_an_closed : ∀ z ∈ closedBall (0 : ℂ) r, ∀ u ∈ Z,
      AnalyticAt ℂ (fun w => blaschkeFactor r u w) z := by
    intro z hz u hu
    unfold blaschkeFactor
    have hnum : AnalyticAt ℂ (fun w : ℂ => (r : ℂ) * (w - u)) z :=
      analyticAt_const.mul (analyticAt_id.sub (analyticAt_const (v := u)))
    have hden : AnalyticAt ℂ (fun w : ℂ => (r : ℂ) ^ 2 - starRingEnd ℂ u * w) z :=
      (analyticAt_const (v := (r : ℂ) ^ 2)).sub
        ((analyticAt_const (v := starRingEnd ℂ u)).mul analyticAt_id)
    exact hnum.div hden (hden_closed z hz u hu)
  have hP_an_closed : ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ P z := by
    intro z hz
    exact analyticAt_finset_prod_aux Z (fun u hu => (hB_an_closed z hz u hu).pow (mZ u))
  have hH_an : ∀ z : ℂ, AnalyticAt ℂ H z := by
    intro z
    refine analyticAt_finset_prod_aux Z (z := z) (fun u _ => ?_)
    have hbase : AnalyticAt ℂ
        (fun w : ℂ => ((r : ℂ) ^ 2 - starRingEnd ℂ u * w) / (r : ℂ)) z :=
      ((analyticAt_const (v := (r : ℂ) ^ 2)).sub
        ((analyticAt_const (v := starRingEnd ℂ u)).mul analyticAt_id)).div
        analyticAt_const hrne
    exact hbase.pow (mZ u)
  have hdecomp' : ∀ z ∈ ball (0 : ℂ) r, f z = P z * q z := by
    intro z hz
    have h := hdecomp z hz
    have hq : q z = g z * H z := by
      dsimp only [q]
      rw [ite_eq_left hz]
    rw [hq]
    exact h
  have hP0_le : ‖P 0‖ ≤ 1 := by
    have hnorm : ‖P 0‖ = ∏ u ∈ Z, (‖u‖ / r) ^ (mZ u) := by
      simp only [P]
      rw [norm_prod]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [norm_pow, blaschkeFactor_at_zero hr0 u]
    rw [hnorm]
    have hprod_le : ∀ S ⊆ Z, ∏ u ∈ S, (‖u‖ / r) ^ (mZ u) ≤ 1 := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          have haZ : a ∈ Z := hS (Finset.mem_insert_self a S)
          have hSZ : S ⊆ Z := fun v hv => hS (Finset.mem_insert_of_mem hv)
          have ha0 : 0 ≤ ‖a‖ / r := div_nonneg (norm_nonneg a) hr0.le
          have ha1 : ‖a‖ / r ≤ 1 := (div_le_one hr0).mpr (le_of_lt (hZnorm a haZ))
          have hpow1 : (‖a‖ / r) ^ (mZ a) ≤ 1 := pow_le_one₀ ha0 ha1
          have hprod0 : 0 ≤ ∏ v ∈ S, (‖v‖ / r) ^ (mZ v) :=
            Finset.prod_nonneg fun v _ => pow_nonneg (div_nonneg (norm_nonneg v) hr0.le) _
          calc (‖a‖ / r) ^ (mZ a) * ∏ v ∈ S, (‖v‖ / r) ^ (mZ v)
              ≤ 1 * ∏ v ∈ S, (‖v‖ / r) ^ (mZ v) :=
                mul_le_mul_of_nonneg_right hpow1 hprod0
            _ = ∏ v ∈ S, (‖v‖ / r) ^ (mZ v) := one_mul _
            _ ≤ 1 := ih hSZ
    exact hprod_le Z (fun _ h => h)
  have hq_ne_ball : ∀ z ∈ ball (0 : ℂ) r, q z ≠ 0 := by
    intro z hz
    have h1 : q z = g z * H z := by
      dsimp only [q]
      rw [ite_eq_left hz]
    rw [h1]
    exact mul_ne_zero (hg_ne z hz) (hH_ne z hz)
  have hq_ne_closed : ∀ z ∈ closedBall (0 : ℂ) r, q z ≠ 0 := by
    intro z hz
    by_cases hzb : z ∈ ball (0 : ℂ) r
    · exact hq_ne_ball z hzb
    · have hzsphere : z ∈ sphere (0 : ℂ) r := by
        have hmem : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
        have hnot : ¬ ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hzb
        simp only [mem_sphere, dist_zero_right]
        exact le_antisymm hmem (le_of_not_gt hnot)
      have hq_eq : q z = f z / P z := by
        dsimp only [q]
        rw [ite_eq_right hzb]
      rw [hq_eq]
      exact div_ne_zero (hzf z hzsphere) (hP_ne_sphere z hzsphere)
  have hq_an : AnalyticOnNhd ℂ q (closedBall (0 : ℂ) r) := by
    intro z hz
    by_cases hzb : z ∈ ball (0 : ℂ) r
    · have hev : q =ᶠ[nhds z] (fun w => g w * H w) := by
        filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
        dsimp only [q]
        rw [ite_eq_left hw]
      exact ((hg_an z hzb).mul (hH_an z)).congr hev.symm
    · have hzsphere : z ∈ sphere (0 : ℂ) r := by
        have hmem : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
        have hnot : ¬ ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hzb
        simp only [mem_sphere, dist_zero_right]
        exact le_antisymm hmem (le_of_not_gt hnot)
      have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hzsphere
      have hf_an_z : AnalyticAt ℂ f z := hf_an z (by
        simp only [mem_ball, dist_zero_right]
        rw [hzr]; exact hr1)
      have hP_an_z : AnalyticAt ℂ P z := hP_an_closed z hz
      have hPz : P z ≠ 0 := hP_ne_sphere z hzsphere
      have hevP : ∀ᶠ w in nhds z, P w ≠ 0 := hP_an_z.continuousAt.eventually_ne hPz
      have hev : q =ᶠ[nhds z] (fun w => f w / P w) := by
        filter_upwards [hevP] with w hwP
        by_cases hwb : w ∈ ball (0 : ℂ) r
        · have hfw : f w = P w * q w := hdecomp' w hwb
          have : f w / P w = q w := by
            rw [hfw, mul_div_cancel_left₀ (q w) hwP]
          exact this.symm
        · dsimp only [q]
          rw [ite_eq_right hwb]
      exact (hf_an_z.div hP_an_z hPz).congr hev.symm
  have hq_le_sphere : ∀ z ∈ sphere (0 : ℂ) r, ‖q z‖ ≤ M := by
    intro z hz
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    have hzb : z ∉ ball (0 : ℂ) r := by
      intro h
      have h1 : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using h
      linarith
    have hq_eq : q z = f z / P z := by
      dsimp only [q]
      rw [ite_eq_right hzb]
    rw [hq_eq, norm_div, hP_norm_sphere z hz]
    have hfz_le : ‖f z‖ ≤ M := hf_le z (by
      simp only [mem_ball, dist_zero_right]
      rw [hzr]; exact hr1)
    rw [div_one]
    exact hfz_le
  have hq_le_closed : ∀ z ∈ closedBall (0 : ℂ) r, ‖q z‖ ≤ M := by
    intro z hz
    have hdiff : DiffContOnCl ℂ q (ball (0 : ℂ) r) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact hq_an.differentiableOn
    have hfront : ∀ x ∈ frontier (ball (0 : ℂ) r), ‖q x‖ ≤ M := by
      intro x hx
      rw [frontier_ball (0 : ℂ) hr0.ne'] at hx
      exact hq_le_sphere x hx
    have hzmem : z ∈ closure (ball (0 : ℂ) r) := by
      rwa [closure_ball (0 : ℂ) hr0.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfront hzmem
  have hq0_lower : A ≤ ‖q 0‖ := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
    have hf0_eq : f 0 = P 0 * q 0 := hdecomp' 0 h0b
    have hnorm : ‖f 0‖ = ‖P 0‖ * ‖q 0‖ := by rw [hf0_eq, norm_mul]
    nlinarith [hf0_ge, hP0_le, norm_nonneg (P 0), norm_nonneg (q 0), hnorm]
  refine ⟨Z, mZ, P, q, hZnorm, hZpos, hZout, hZcast, (fun _ => rfl), hq_an, hq_ne_closed,
    hq_le_closed, hq0_lower, hdecomp'⟩

lemma jensen_zero_count_le {f : ℂ → ℂ} {M A r ρ2 : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hM : 0 < M) (hA : 0 < A) (hr0 : 0 < r) (hrρ2 : r < ρ2) (hρ2_1 : ρ2 < 1)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzf : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0)
    (hZnorm : ∀ u ∈ Z, ‖u‖ < r)
    (_hmpos : ∀ u ∈ Z, 1 ≤ m u)
    (hZout : ∀ u, u ∉ Z → MeromorphicOn.divisor f (ball 0 r) u = 0)
    (hZcast : ∀ u ∈ Z, (m u : ℤ) = MeromorphicOn.divisor f (ball 0 r) u) :
    (∑ u ∈ Z, (m u : ℝ)) ≤ Real.log (M / A) / Real.log (ρ2 / r) := by
  classical
  have hρ20 : 0 < ρ2 := lt_trans hr0 hrρ2
  have hf0_ne : f 0 ≠ 0 := by
    intro h
    have := hf0_ge
    rw [h, norm_zero] at this
    linarith
  let F : ℂ → ℂ := fun z => (M : ℂ)⁻¹ * f z
  have hF_an : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) ρ2) := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := by
      have hle : ‖z‖ ≤ ρ2 := by simpa [mem_closedBall, dist_zero_right] using hz
      simp only [mem_ball, dist_zero_right]
      linarith
    exact (analyticAt_const (v := (M : ℂ)⁻¹)).mul (hf_an z hz1)
  have hF0_ne : F 0 ≠ 0 := by
    simp only [F, mul_ne_zero_iff]
    refine ⟨?_, hf0_ne⟩
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')
  have hF_bound : ∀ z ∈ sphere (0 : ℂ) ρ2, ‖F z‖ ≤ 1 := by
    intro z hz
    have hzr : ‖z‖ = ρ2 := by simpa [mem_sphere, dist_zero_right] using hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, hzr]
      exact hρ2_1
    have hfz : ‖f z‖ ≤ M := hf_le z hz1
    simp only [F, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le]
    rw [inv_mul_le_iff₀ hM]
    simpa using hfz
  have hF_an' : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) |ρ2|) := by
    simpa [abs_of_pos hρ20] using hF_an
  have hF_bound' : ∀ z ∈ sphere (0 : ℂ) |ρ2|, ‖F z‖ ≤ 1 := by
    simpa [abs_of_pos hρ20] using hF_bound
  have hj := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := r) (R := ρ2) (M := 1)
    (f := F) (by simpa [abs_of_pos hr0] using hr0)
    (by
      have hρ2abs : |ρ2| = ρ2 := abs_of_pos hρ20
      rw [abs_of_pos hr0, hρ2abs]
      exact hrρ2)
    le_rfl hF_an' hF0_ne hF_bound'
  rw [abs_of_pos hr0] at hj
  have hdivF : MeromorphicOn.divisor F (closedBall (0 : ℂ) r) =
      MeromorphicOn.divisor f (closedBall (0 : ℂ) r) := by
    have hF_eq : F = (fun _ : ℂ => (M : ℂ)⁻¹) • f := by
      funext z; simp [F]
    rw [hF_eq]
    exact MeromorphicOn.divisor_const_smul (s := (M : ℂ)⁻¹)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne'))
  rw [hdivF] at hj
  -- rewrite the log factor
  have hlogF : Real.log (1 / ‖F 0‖) = Real.log (M / ‖f 0‖) := by
    have hnorm : ‖F 0‖ = M⁻¹ * ‖f 0‖ := by
      simp [F, Complex.norm_real, Real.norm_of_nonneg hM.le, norm_inv]
    rw [hnorm]
    have h1 : 1 / (M⁻¹ * ‖f 0‖) = M / ‖f 0‖ := by
      field_simp [hM.ne']
    rw [h1]
  rw [hlogF] at hj
  have hlog_le : Real.log (M / ‖f 0‖) ≤ Real.log (M / A) := by
    have hf0pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0_ne
    exact Real.log_le_log (div_pos hM hf0pos) (div_le_div_of_nonneg_left hM.le hA hf0_ge)
  have hden_pos : 0 < Real.log (ρ2 / r) := Real.log_pos ((one_lt_div hr0).mpr hrρ2)
  have hfin_supp : (MeromorphicOn.divisor f (closedBall (0 : ℂ) r)).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _
      (ProperSpace.isCompact_closedBall (0 : ℂ) r)
  have hcast : ((∑ᶠ u, MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u : ℤ) : ℝ) =
      ∑ᶠ u, (MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u : ℝ) :=
    map_finsum (Int.castRingHom ℝ) hfin_supp
  rw [hcast] at hj
  have hj_le : (∑ᶠ u, (MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u : ℝ)) ≤
      Real.log (M / A) / Real.log (ρ2 / r) := by
    calc (∑ᶠ u, (MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u : ℝ))
        ≤ Real.log (M / ‖f 0‖) / Real.log (ρ2 / r) := hj
      _ ≤ Real.log (M / A) / Real.log (ρ2 / r) := div_le_div_of_nonneg_right hlog_le hden_pos.le
  -- compare the finsum with the finite sum over `Z`
  have hr1 : r < 1 := lt_trans hrρ2 hρ2_1
  have h_an_cb : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r) :=
    hf_an.mono (Metric.closedBall_subset_ball hr1)
  have h_mer_cb : MeromorphicOn f (closedBall (0 : ℂ) r) := h_an_cb.meromorphicOn
  have hD_value : ∀ u : ℂ, MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u =
      if u ∈ Z then (m u : ℤ) else 0 := by
    intro u
    by_cases hmem : u ∈ Z
    · rw [ite_eq_left hmem]
      have hu_ball : u ∈ ball (0 : ℂ) r := by
        simpa [mem_ball, dist_zero_right] using hZnorm u hmem
      have hres := congrArg (fun E => E u)
        (MeromorphicOn.divisor_restrict h_mer_cb (Metric.ball_subset_closedBall))
      rw [Function.locallyFinsuppWithin.restrict_apply, ite_eq_left hu_ball] at hres
      calc MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u
          = MeromorphicOn.divisor f (ball (0 : ℂ) r) u := hres
        _ = (m u : ℤ) := (hZcast u hmem).symm
    · rw [ite_eq_right hmem]
      by_cases hcb : u ∈ closedBall (0 : ℂ) r
      · by_cases hb : u ∈ ball (0 : ℂ) r
        · have hres := congrArg (fun E => E u)
            (MeromorphicOn.divisor_restrict h_mer_cb (Metric.ball_subset_closedBall))
          rw [Function.locallyFinsuppWithin.restrict_apply, ite_eq_left hb] at hres
          calc MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u
              = MeromorphicOn.divisor f (ball (0 : ℂ) r) u := hres
            _ = 0 := hZout u hmem
        · have hsphere : u ∈ sphere (0 : ℂ) r := by
            have hle : ‖u‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hcb
            have hnot : ¬ ‖u‖ < r := by simpa [mem_ball, dist_zero_right] using hb
            simp only [mem_sphere, dist_zero_right]
            exact le_antisymm hle (le_of_not_gt hnot)
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply h_an_cb hcb]
          have hao : analyticOrderAt f u = 0 :=
            analyticOrderAt_eq_zero.mpr (Or.inr (hzf u hsphere))
          simp [hao]
      · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem
          (MeromorphicOn.divisor f (closedBall (0 : ℂ) r)) hcb
  have hsum_eq : (∑ᶠ u, (MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u : ℝ)) =
      ∑ u ∈ Z, (m u : ℝ) := by
    rw [finsum_eq_sum_of_support_subset
      (fun u : ℂ => (MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u : ℝ)) ?_]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hDu : MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u = (m u : ℤ) := by
        rw [hD_value u]
        simp [hu]
      rw [hDu]
      simp
    · intro u hu
      by_contra hnotZ
      apply hu
      have hDu : MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u = 0 := by
        rw [hD_value u]
        split_ifs with hmem
        · exfalso
          exact hnotZ (by simpa using hmem)
        · rfl
      change ((MeromorphicOn.divisor f (closedBall (0 : ℂ) r) u : ℤ) : ℝ) = 0
      rw [hDu]
      simp
  rw [← hsum_eq]
  exact hj_le

/-! ## Main tight ray phase theorems -/

lemma tight_ray_phase_at_r1 {f L : ℂ → ℂ} {M A R ρ r1 θ : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (hf0_ge : A ≤ ‖f 0‖)
    (hr1R : R < r1) (hr1ρ : r1 < ρ)
    (hr1_avoid : ∀ z ∈ closedBall (0 : ℂ) ρ, f z = 0 → ‖z‖ ≠ r1)
    (hray_ne : ∀ t ∈ Icc (0 : ℝ) R, f (rayPt θ t) ≠ 0)
    (hLexp : ∀ t ∈ Icc 0 R, Complex.exp (L (rayPt θ t)) = f (rayPt θ t))
    (hLcont : ContinuousOn (fun t => L (rayPt θ t)) (Icc 0 R)) :
    ∀ t ∈ Icc 0 R,
      |(L (rayPt θ t) - L (rayPt θ 0)).im| ≤
        tightConst R ρ r1 * Real.log (M / A) := by
  classical
  have _ := hRρ
  have hr0 : 0 < r1 := lt_trans hR0 hr1R
  have hr1_1 : r1 < 1 := lt_trans hr1ρ hρ1
  have hzf : ∀ z ∈ sphere (0 : ℂ) r1, f z ≠ 0 := by
    intro z hz hfz
    have hzr : ‖z‖ = r1 := by simpa [mem_sphere, dist_zero_right] using hz
    have hzc : z ∈ closedBall (0 : ℂ) ρ := by
      simp only [mem_closedBall, dist_zero_right]
      rw [hzr]
      exact hr1ρ.le
    exact hr1_avoid z hzc hfz hzr
  obtain ⟨Z, m, P, Q, hZnorm, hZpos, hZout, hZcast, hPdef, hQ_an, hQ_ne, hQ_le,
      hQ0_ge, hfPQ⟩ :=
    exists_blaschke_quotient (f := f) (M := M) (A := A) (r := r1)
      hr0 hr1_1 hM hA hf_an hf_le hf0_ge hzf
  have hr1_ρ2 : r1 < (1 + ρ) / 2 := by linarith
  have hρ2_1 : (1 + ρ) / 2 < 1 := by linarith
  have hJ := jensen_zero_count_le (f := f) (M := M) (A := A) (r := r1)
    (ρ2 := (1 + ρ) / 2) (Z := Z) (m := m)
    hM hA hr0 hr1_ρ2 hρ2_1 hf_an hf_le hf0_ge hzf hZnorm hZpos hZout hZcast
  have hden_pos : 0 < Real.log (((1 + ρ) / 2) / r1) :=
    Real.log_pos ((one_lt_div hr0).mpr hr1_ρ2)
  have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) r1) :=
    (hQ_an.mono (Metric.ball_subset_closedBall)).differentiableOn
  obtain ⟨LG, _hLG0, hLG_deriv, hLG_exp⟩ :=
    exists_holomorphic_log_on_ball (w₀ := (0 : ℂ)) (R := r1) hr0 hQ_diff
      (fun z hz => hQ_ne z (Metric.ball_subset_closedBall hz))
  have hLG_diff : DifferentiableOn ℂ LG (ball (0 : ℂ) r1) := fun z hz =>
    (hLG_deriv z hz).differentiableAt.differentiableWithinAt
  have hLG_re : ∀ z ∈ ball (0 : ℂ) r1, (LG z).re = Real.log ‖Q z‖ := by
    intro z hz
    have hQeq : Complex.exp (LG z) = Q z := hLG_exp z hz
    have hnorm : ‖Q z‖ = Real.exp ((LG z).re) := by
      rw [← hQeq, Complex.norm_exp]
    rw [hnorm, Real.log_exp]
  have hLG_re_le : ∀ z ∈ ball (0 : ℂ) r1, (LG z).re ≤ Real.log M := by
    intro z hz
    rw [hLG_re z hz]
    have hQz_pos : 0 < ‖Q z‖ :=
      norm_pos_iff.mpr (hQ_ne z (Metric.ball_subset_closedBall hz))
    have hQz_le : ‖Q z‖ ≤ M := hQ_le z (Metric.ball_subset_closedBall hz)
    exact Real.log_le_log hQz_pos hQz_le
  have hQ0_pos : 0 < ‖Q 0‖ :=
    norm_pos_iff.mpr (hQ_ne 0 (mem_closedBall_self hr0.le))
  have hLG0_re : (LG 0).re = Real.log ‖Q 0‖ := hLG_re 0 (mem_ball_self hr0)
  have hlogQ0_le : Real.log (M / ‖Q 0‖) ≤ Real.log (M / A) :=
    Real.log_le_log (div_pos hM hQ0_pos)
      (div_le_div_of_nonneg_left hM.le hA hQ0_ge)
  have hray_mem_ball : ∀ t ∈ Icc (0 : ℝ) R, rayPt θ t ∈ ball (0 : ℂ) r1 := by
    intro t ht
    simp only [mem_ball, dist_zero_right, norm_rayPt, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hr1R
  have hf_an_ball : AnalyticOnNhd ℂ f (ball (0 : ℂ) r1) :=
    hf_an.mono (Metric.ball_subset_ball hr1_1.le)
  have hfu_zero : ∀ u ∈ Z, f u = 0 := by
    intro u hu
    by_contra hne
    have hubl : u ∈ ball (0 : ℂ) r1 := by
      simpa [mem_ball, dist_zero_right] using hZnorm u hu
    have hao : analyticOrderAt f u = 0 :=
      (hf_an_ball u hubl).analyticOrderAt_eq_zero.mpr hne
    have hdiv0 : MeromorphicOn.divisor f (ball (0 : ℂ) r1) u = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_an_ball hubl]
      simp [hao]
    have hmu0 : (m u : ℤ) = 0 := by
      rw [hZcast u hu, hdiv0]
    have hpos := hZpos u hu
    omega
  have hray_ne_u : ∀ u ∈ Z, ∀ t ∈ Icc (0 : ℝ) R, rayPt θ t ≠ u := by
    intro u hu t ht hzu
    exact hray_ne t ht (by rw [hzu]; exact hfu_zero u hu)
  have hexists_ell : ∀ u ∈ Z, ∃ e : ℝ → ℂ,
      ContinuousOn e (Icc 0 R) ∧
      (∀ t ∈ Icc 0 R, Complex.exp (e t) = blaschkeFactor r1 u (rayPt θ t)) ∧
      (∀ t ∈ Icc 0 R, |(e t - e 0).im| ≤ 3 * Real.pi / 2) := by
    intro u hu
    exact exists_blaschke_ray_log (r := r1) (R := R) (θ := θ) (a := u)
      hr0 hR0.le hr1R (hZnorm u hu) (hray_ne_u u hu)
  have hexall : ∀ u : ℂ, ∃ e : ℝ → ℂ, u ∈ Z →
      ContinuousOn e (Icc 0 R) ∧
      (∀ t ∈ Icc 0 R, Complex.exp (e t) = blaschkeFactor r1 u (rayPt θ t)) ∧
      (∀ t ∈ Icc 0 R, |(e t - e 0).im| ≤ 3 * Real.pi / 2) := by
    intro u
    by_cases hu : u ∈ Z
    · obtain ⟨e, he⟩ := hexists_ell u hu
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => (hu h).elim⟩
  choose ell hell using hexall
  let LB : ℝ → ℂ := fun t => ∑ u ∈ Z, (m u : ℂ) * ell u t
  have hLB_cont : ContinuousOn LB (Icc 0 R) := by
    change ContinuousOn (fun t : ℝ => ∑ u ∈ Z, (m u : ℂ) * ell u t) (Icc 0 R)
    refine continuousOn_finsetSum (f := fun u t => (m u : ℂ) * ell u t) Z
      (fun u hu => ?_)
    exact continuousOn_const.mul (hell u hu).1
  have hLB_exp : ∀ t ∈ Icc 0 R, Complex.exp (LB t) = P (rayPt θ t) := by
    intro t ht
    rw [hPdef (rayPt θ t)]
    change Complex.exp (∑ u ∈ Z, (m u : ℂ) * ell u t) =
      ∏ u ∈ Z, (blaschkeFactor r1 u (rayPt θ t)) ^ (m u)
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [Complex.exp_nat_mul (ell u t) (m u), (hell u hu).2.1 t ht]
  have hLB_bound : ∀ t ∈ Icc 0 R,
      |(LB t - LB 0).im| ≤ (3 * Real.pi / 2) * ∑ u ∈ Z, (m u : ℝ) := by
    intro t ht
    have hdiff : LB t - LB 0 = ∑ u ∈ Z, (m u : ℂ) * (ell u t - ell u 0) := by
      change (∑ u ∈ Z, (m u : ℂ) * ell u t) -
        (∑ u ∈ Z, (m u : ℂ) * ell u 0) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    have him : (LB t - LB 0).im =
        ∑ u ∈ Z, (((m u : ℂ) * (ell u t - ell u 0)).im) := by
      rw [hdiff]
      simp
    calc |(LB t - LB 0).im|
        = |∑ u ∈ Z, (((m u : ℂ) * (ell u t - ell u 0)).im)| := by rw [him]
      _ ≤ ∑ u ∈ Z, |(((m u : ℂ) * (ell u t - ell u 0)).im)| :=
          Finset.abs_sum_le_sum_abs
            (fun u => (((m u : ℂ) * (ell u t - ell u 0)).im)) Z
      _ ≤ ∑ u ∈ Z, (m u : ℝ) * (3 * Real.pi / 2) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hterm : (((m u : ℂ) * (ell u t - ell u 0)).im) =
              (m u : ℝ) * (ell u t - ell u 0).im := by
            simp [Complex.mul_im]
          rw [hterm, abs_mul, abs_of_nonneg (Nat.cast_nonneg (m u))]
          exact mul_le_mul_of_nonneg_left ((hell u hu).2.2 t ht) (Nat.cast_nonneg (m u))
      _ = (3 * Real.pi / 2) * ∑ u ∈ Z, (m u : ℝ) := by
          rw [← Finset.sum_mul]
          ring
  let Lray : ℝ → ℂ := fun t => LG (rayPt θ t) + LB t
  have hLray_cont : ContinuousOn Lray (Icc 0 R) := by
    have hLG_cont_ball : ContinuousOn LG (ball (0 : ℂ) r1) := hLG_diff.continuousOn
    have hLG_ray_cont : ContinuousOn (fun t => LG (rayPt θ t)) (Icc 0 R) :=
      hLG_cont_ball.comp (rayPt_continuous θ).continuousOn hray_mem_ball
    exact hLG_ray_cont.add hLB_cont
  have hLray_exp : ∀ t ∈ Icc 0 R, Complex.exp (Lray t) = f (rayPt θ t) := by
    intro t ht
    have hmem := hray_mem_ball t ht
    change Complex.exp (LG (rayPt θ t) + LB t) = f (rayPt θ t)
    rw [Complex.exp_add, hLG_exp (rayPt θ t) hmem, hLB_exp t ht]
    rw [hfPQ (rayPt θ t) hmem]
    ring
  have hLray_bound : ∀ t ∈ Icc 0 R,
      |(Lray t - Lray 0).im| ≤ tightConst R ρ r1 * Real.log (M / A) := by
    intro t ht
    have htri : |(Lray t - Lray 0).im| ≤
        |(LG (rayPt θ t) - LG 0).im| + |(LB t - LB 0).im| := by
      have hdecomp : Lray t - Lray 0 =
          (LG (rayPt θ t) - LG 0) + (LB t - LB 0) := by
        simp only [Lray, rayPt_zero]
        ring
      rw [hdecomp]
      calc |((LG (rayPt θ t) - LG 0) + (LB t - LB 0)).im|
          = |(LG (rayPt θ t) - LG 0).im + (LB t - LB 0).im| := by simp
        _ ≤ |(LG (rayPt θ t) - LG 0).im| + |(LB t - LB 0).im| := abs_add_le _ _
    have hw : ‖rayPt θ t‖ ≤ R := by
      rw [norm_rayPt, abs_of_nonneg ht.1]
      exact ht.2
    have hbc := borel_caratheodory_sub_zero (g := LG) (B := Real.log M)
      (R := r1) (r := R) hr0 hR0.le hr1R hLG_diff hLG_re_le (w := rayPt θ t) hw
    have hlogdiff : Real.log M - (LG 0).re = Real.log (M / ‖Q 0‖) := by
      rw [hLG0_re, Real.log_div hM.ne' hQ0_pos.ne']
    have hcoef_nn : 0 ≤ 2 * R / (r1 - R) := by positivity
    have hLG_norm : ‖LG (rayPt θ t) - LG 0‖ ≤
        (2 * R / (r1 - R)) * Real.log (M / A) := by
      refine le_trans hbc ?_
      rw [hlogdiff]
      exact mul_le_mul_of_nonneg_left hlogQ0_le hcoef_nn
    have hLG_im : |(LG (rayPt θ t) - LG 0).im| ≤
        (2 * R / (r1 - R)) * Real.log (M / A) :=
      le_trans (Complex.abs_im_le_norm _) hLG_norm
    have hLB_bd : |(LB t - LB 0).im| ≤
        ((3 * Real.pi / 2) / Real.log (((1 + ρ) / 2) / r1)) * Real.log (M / A) := by
      calc |(LB t - LB 0).im|
          ≤ (3 * Real.pi / 2) * ∑ u ∈ Z, (m u : ℝ) := hLB_bound t ht
        _ ≤ (3 * Real.pi / 2) * (Real.log (M / A) /
              Real.log (((1 + ρ) / 2) / r1)) :=
            mul_le_mul_of_nonneg_left hJ (by positivity)
        _ = ((3 * Real.pi / 2) / Real.log (((1 + ρ) / 2) / r1)) * Real.log (M / A) := by
            ring
    have htight : (2 * R / (r1 - R)) * Real.log (M / A) +
        ((3 * Real.pi / 2) / Real.log (((1 + ρ) / 2) / r1)) * Real.log (M / A) =
        tightConst R ρ r1 * Real.log (M / A) := by
      unfold tightConst
      ring
    calc |(Lray t - Lray 0).im|
        ≤ |(LG (rayPt θ t) - LG 0).im| + |(LB t - LB 0).im| := htri
      _ ≤ (2 * R / (r1 - R)) * Real.log (M / A) +
          ((3 * Real.pi / 2) / Real.log (((1 + ρ) / 2) / r1)) * Real.log (M / A) :=
          add_le_add hLG_im hLB_bd
      _ = tightConst R ρ r1 * Real.log (M / A) := htight
  have hcmp := im_sub_eq_of_continuous_exp_eq hR0.le hLcont hLray_cont
    (fun t ht => by rw [hLexp t ht, hLray_exp t ht])
  intro t ht
  rw [hcmp t ht]
  exact hLray_bound t ht

lemma tight_ray_phase_of_log {f L : ℂ → ℂ} {M A R ρ θ : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (hf0_ge : A ≤ ‖f 0‖)
    (hray_ne : ∀ t ∈ Icc (0 : ℝ) R, f (rayPt θ t) ≠ 0)
    (hLexp : ∀ t ∈ Icc 0 R, Complex.exp (L (rayPt θ t)) = f (rayPt θ t))
    (hLcont : ContinuousOn (fun t => L (rayPt θ t)) (Icc 0 R)) :
    ∃ r1 : ℝ, (2 * R + ρ) / 3 < r1 ∧ r1 < (R + 2 * ρ) / 3 ∧
      ∀ t ∈ Icc 0 R, |(L (rayPt θ t) - L (rayPt θ 0)).im| ≤
        tightConst R ρ r1 * Real.log (M / A) := by
  have hf0_ne : f 0 ≠ 0 := by
    intro h
    have := hf0_ge
    rw [h, norm_zero] at this
    linarith
  obtain ⟨r1, hab, hba, havoid⟩ := exists_good_r1 hR0 hRρ hρ1 hf_an hf0_ne
  have hr1R : R < r1 := by linarith
  have hr1ρ : r1 < ρ := by linarith
  refine ⟨r1, hab, hba, ?_⟩
  exact tight_ray_phase_at_r1 hM hA hR0 hRρ hρ1 hf_an hf_le hf0_ge
    hr1R hr1ρ havoid hray_ne hLexp hLcont

lemma tight_ray_phase_phi_sq_of_log {f L2 : ℂ → ℂ} {M A R ρ θ : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (hf0_ge : A ≤ ‖f 0‖)
    (hray_ne : ∀ t ∈ Icc (0 : ℝ) R, f (rayPt θ t) ≠ 0)
    (hL2exp : ∀ t ∈ Icc 0 R, Complex.exp (L2 (rayPt θ t)) = (f (rayPt θ t)) ^ 2)
    (hL2cont : ContinuousOn (fun t => L2 (rayPt θ t)) (Icc 0 R)) :
    ∃ r1 : ℝ, (2 * R + ρ) / 3 < r1 ∧ r1 < (R + 2 * ρ) / 3 ∧
      ∀ t ∈ Icc 0 R, |(L2 (rayPt θ t) - L2 (rayPt θ 0)).im| ≤
        2 * tightConst R ρ r1 * Real.log (M / A) := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have hf2_an : AnalyticOnNhd ℂ (fun z => (f z) ^ 2) (ball 0 1) := fun z hz =>
    (hf_an z hz).pow 2
  have hf2_le : ∀ z ∈ ball (0 : ℂ) 1, ‖(f z) ^ 2‖ ≤ M ^ 2 := by
    intro z hz
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf_le z hz) 2
  have hf2_0_ge : A ^ 2 ≤ ‖(f 0) ^ 2‖ := by
    rw [norm_pow]
    exact pow_le_pow_left₀ hA.le hf0_ge 2
  have hray2_ne : ∀ t ∈ Icc (0 : ℝ) R, (f (rayPt θ t)) ^ 2 ≠ 0 := by
    intro t ht
    exact pow_ne_zero 2 (hray_ne t ht)
  obtain ⟨r1, hab, hba, hbound⟩ :=
    tight_ray_phase_of_log (f := fun z => (f z) ^ 2) (L := L2)
      (M := M ^ 2) (A := A ^ 2) (R := R) (ρ := ρ) (θ := θ)
      hM2 hA2 hR0 hRρ hρ1 hf2_an hf2_le hf2_0_ge hray2_ne hL2exp hL2cont
  refine ⟨r1, hab, hba, fun t ht => ?_⟩
  have hb := hbound t ht
  have hlog : Real.log (M ^ 2 / A ^ 2) = 2 * Real.log (M / A) := by
    have hsq : M ^ 2 / A ^ 2 = (M / A) ^ 2 := by rw [div_pow]
    rw [hsq, Real.log_pow]
    push_cast
    ring
  rw [hlog] at hb
  calc |(L2 (rayPt θ t) - L2 (rayPt θ 0)).im|
      ≤ tightConst R ρ r1 * (2 * Real.log (M / A)) := hb
    _ = 2 * tightConst R ρ r1 * Real.log (M / A) := by ring

end TightRayPhase
