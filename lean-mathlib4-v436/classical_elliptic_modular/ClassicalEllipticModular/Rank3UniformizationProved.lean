import ClassicalEllipticModular.Rank3UniformizationBridge
import ClassicalEllipticModular.WeierstrassPUniformization

/-!
# Unconditional Elimination of `SigmaAllNonzero` and `UniformizesTriple`

For any `L : PeriodPair` with `L.ω₁ = 1`, `L.ω₂ = τ`, `0 < τ.im`, `q = exp(2πiτ)`,
`A = -L.g₂ / 4`, `B = -L.g₃ / 4`, and lattice-independent triple `(zP, zQ, zZ)`,
this module constructs the normalized Weierstrass `℘`-function `sigmaP q`
directly from `sigmaNormProd q`, and proves unconditionally:

1. `sigmaAllNonzero_of_not_inLattice` & `slice1Nonvanishing_of_not_inLattice`:
   pure lattice non-membership discharges `SigmaAllNonzero` and `Slice1Nonvanishing`.
2. `sigma_pair_eq_sigmaP_sub`:
   `σ(z - w) σ(z + w) / (σ(z)² σ(w)²) = sigmaP q w - sigmaP q z`.
3. `sigma_two_eq_neg_deriv_sigmaP`: `σ(2z) / σ(z)⁴ = -deriv (sigmaP q) z`.
4. `sigma_three_point_eq`: the three-point Frobenius–Stickelberger identity
   via doubly-periodic Liouville in `zZ`.
5. `sigmaP_add_eq_chordX`, `sigma_chord_PQ`, `sigma_chord_QP`: the addition
   theorem and chord identities (from `sigma_three_point_eq` at `zZ = -(zP + zQ)`).
6. `sigmaP_double_x_eq`, `sigmaP_double_y_eq`, `sigma_three_eq_psi3`,
   `sigma_four_eq_psi4`: duplication formulas and division-polynomial identities.
7. `uniformizesTriple_of_eq_sigmaP`: all 15 fields of `UniformizesTriple` for
   any function agreeing with `sigmaP q` off `Λ_τ` and satisfying the curve ODE.
8. `weierstrassP_eq_sigmaP`, `sigma_pair_eq_weierstrassP_sub`,
   `uniformizesTriple_of_periodPair`, `isAlgebraicRank3Net_of_periodPair`:
   connects `sigmaP q` to Mathlib's `PeriodPair` and eliminates BOTH
   `SigmaAllNonzero` and `UniformizesTriple`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`,
`partial`, `implemented_by`, `extern`, or `opaque`.
-/

namespace ClassicalEllipticModular.Rank3UniformizationProved

open Complex Metric Filter Topology
open ClassicalEllipticModular.Rank3EllipticNet
open Rank3UniformizationBridge
open WeierstrassPUniformization

/-! ## 1. Lattice helpers and basic `sigmaNormProd` properties -/

/-- The normalized period lattice `Λ_τ = ℤ + ℤτ`. -/
def InLattice (τ z : ℂ) : Prop :=
  ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ

lemma InLattice.zero (τ : ℂ) : InLattice τ 0 :=
  ⟨0, 0, by simp⟩

lemma InLattice.one (τ : ℂ) : InLattice τ 1 :=
  ⟨1, 0, by simp⟩

lemma InLattice.tau (τ : ℂ) : InLattice τ τ :=
  ⟨0, 1, by simp⟩

lemma InLattice.neg {τ z : ℂ} (hz : InLattice τ z) : InLattice τ (-z) := by
  rcases hz with ⟨m, n, rfl⟩
  exact ⟨-m, -n, by push_cast; ring⟩

lemma InLattice.add {τ z w : ℂ} (hz : InLattice τ z) (hw : InLattice τ w) :
    InLattice τ (z + w) := by
  rcases hz with ⟨m₁, n₁, rfl⟩
  rcases hw with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩

lemma InLattice.sub {τ z w : ℂ} (hz : InLattice τ z) (hw : InLattice τ w) :
    InLattice τ (z - w) := by
  rcases hz with ⟨m₁, n₁, rfl⟩
  rcases hw with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ - m₂, n₁ - n₂, by push_cast; ring⟩

lemma InLattice.add_one_iff {τ z : ℂ} :
    InLattice τ (z + 1) ↔ InLattice τ z :=
  ⟨fun h => by simpa using h.sub (InLattice.one τ), fun h => h.add (InLattice.one τ)⟩

lemma InLattice.add_tau_iff {τ z : ℂ} :
    InLattice τ (z + τ) ↔ InLattice τ z :=
  ⟨fun h => by simpa using h.sub (InLattice.tau τ), fun h => h.add (InLattice.tau τ)⟩

lemma InLattice.neg_iff {τ z : ℂ} :
    InLattice τ (-z) ↔ InLattice τ z :=
  ⟨fun h => by simpa using h.neg, InLattice.neg⟩

lemma norm_q_lt_one {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) : ‖q‖ < 1 := by
  rw [hq_eq]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * τ =
      ((2 : ℂ) * (Real.pi : ℂ) * τ) * Complex.I := by ring
  rw [harg, Complex.norm_exp_mul_I]
  have him : ((2 : ℂ) * (Real.pi : ℂ) * τ).im = 2 * Real.pi * τ.im := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [him, Real.exp_lt_one_iff]
  have hpos : 0 < 2 * Real.pi * τ.im :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ
  linarith

lemma q_mem_ball {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    q ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [Metric.mem_ball, dist_zero_right] using norm_q_lt_one hτ hq_eq

theorem sigmaNormProd_eq_zero_iff_inLattice {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q z = 0 ↔ InLattice τ z := by
  constructor
  · intro hz
    obtain ⟨m, n, hmn⟩ :=
      (ClassicalEllipticModular.Rank3EllipticNet.sigmaNormProd_eq_zero_iff hτ hq_eq).mp hz
    exact ⟨m, n, hmn⟩
  · rintro ⟨m, n, hmn⟩
    exact (ClassicalEllipticModular.Rank3EllipticNet.sigmaNormProd_eq_zero_iff hτ hq_eq).mpr
      ⟨m, n, hmn⟩

theorem sigmaNormProd_ne_zero_iff_not_inLattice {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q z ≠ 0 ↔ ¬ InLattice τ z :=
  not_congr (sigmaNormProd_eq_zero_iff_inLattice hτ hq_eq)

theorem deriv_sigmaNormProd_zero {q : ℂ} (hq : ‖q‖ < 1) :
    deriv (sigmaNormProd q) 0 = 1 :=
  (hasDerivAt_sigmaNormProd_zero hq).deriv

/-- Step 1: pure lattice non-membership implies `SigmaAllNonzero q zP zQ zZ`. -/
theorem sigmaAllNonzero_of_not_inLattice {τ q zP zQ zZ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hlin : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬ InLattice τ ((a : ℂ) * zP + (b : ℂ) * zQ + (c : ℂ) * zZ)) :
    SigmaAllNonzero q zP zQ zZ := by
  intro a b c hne
  exact (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr (hlin a b c hne)

/-- Pure lattice non-membership implies `Slice1Nonvanishing (sigma3Net q zP zQ zZ)`. -/
theorem slice1Nonvanishing_of_not_inLattice {τ q zP zQ zZ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hlin : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬ InLattice τ ((a : ℂ) * zP + (b : ℂ) * zQ + (c : ℂ) * zZ)) :
    Slice1Nonvanishing (sigma3Net q zP zQ zZ) :=
  slice1Nonvanishing_sigma3Net (sigmaAllNonzero_of_not_inLattice hτ hq_eq hlin)

/-! ## 2. Analytic helpers: entire division, doubly-periodic Liouville, simple poles -/

private lemma differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) :=
  differentiableOn_univ.mp (hf.differentiableOn.deriv isOpen_univ)

private lemma sigmaNormProd_sub_one (q z : ℂ) :
    sigmaNormProd q (z - 1) = -sigmaNormProd q z := by
  have h := sigmaNormProd_add_one q (z - 1)
  rw [sub_add_cancel] at h
  linear_combination h

private lemma sigmaNormProd_sub_tau {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q (z - τ) =
      -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
        sigmaNormProd q z := by
  have h := sigmaNormProd_add_tau (τ := τ) (z := z - τ) hτ hq_eq
  rw [sub_add_cancel] at h
  have hmul : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) = 1 := by
    rw [← Complex.exp_add]
    have : (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) +
        (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc sigmaNormProd q (z - τ)
      = 1 * sigmaNormProd q (z - τ) := (one_mul _).symm
    _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ)) *
          sigmaNormProd q (z - τ) := by rw [hmul]
    _ = -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) *
            sigmaNormProd q (z - τ)) := by ring
    _ = -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          sigmaNormProd q z := by rw [← h]

private lemma sigmaNormProd_add_lattice {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (m n : ℤ) :
    ∃ c k : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ)) =
        c * Complex.exp (k * z) * sigmaNormProd q z := by
  have hm : ∀ (m : ℤ), ∃ c : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, sigmaNormProd q (z + (m : ℂ)) = c * sigmaNormProd q z := by
    intro m
    induction m using Int.induction_on with
    | zero => exact ⟨1, one_ne_zero, fun z => by simp⟩
    | succ m ih =>
      rcases ih with ⟨c, hc, hfac⟩
      refine ⟨-c, neg_ne_zero.mpr hc, fun z => ?_⟩
      rw [show z + (((m : ℤ) + 1 : ℤ) : ℂ) = (z + ((m : ℤ) : ℂ)) + 1 by push_cast; ring,
        sigmaNormProd_add_one, hfac z]
      ring
    | pred m ih =>
      rcases ih with ⟨c, hc, hfac⟩
      refine ⟨-c, neg_ne_zero.mpr hc, fun z => ?_⟩
      rw [show z + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (z + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring,
        sigmaNormProd_sub_one, hfac z]
      ring
  have hn : ∀ (n : ℤ), ∃ c k : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, sigmaNormProd q (z + (n : ℂ) * τ) = c * Complex.exp (k * z) * sigmaNormProd q z := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, fun z => by simp⟩
    | succ n ih =>
      rcases ih with ⟨c, k, hc, hfac⟩
      refine ⟨-c * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ), k - 2 * (Real.pi : ℂ) * Complex.I,
        mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _), fun z => ?_⟩
      rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (z + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring,
        sigmaNormProd_add_tau hτ hq_eq, hfac z]
      have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
            (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp ((k - 2 * (Real.pi : ℂ) * Complex.I) * z) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * (c * Complex.exp (k * z) * sigmaNormProd q z)
          = -c * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z)) * sigmaNormProd q z := by ring
        _ = -c * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) *
            Complex.exp ((k - 2 * (Real.pi : ℂ) * Complex.I) * z)) * sigmaNormProd q z := by rw [hexp]
        _ = _ := by ring
    | pred n ih =>
      rcases ih with ⟨c, k, hc, hfac⟩
      refine ⟨-c * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ), k + 2 * (Real.pi : ℂ) * Complex.I,
        mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _), fun z => ?_⟩
      rw [show z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring,
        sigmaNormProd_sub_tau hτ hq_eq, hfac z]
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
            (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp ((k + 2 * (Real.pi : ℂ) * Complex.I) * z) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * (c * Complex.exp (k * z) * sigmaNormProd q z)
          = -c * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z)) * sigmaNormProd q z := by ring
        _ = -c * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) *
            Complex.exp ((k + 2 * (Real.pi : ℂ) * Complex.I) * z)) * sigmaNormProd q z := by rw [hexp]
        _ = _ := by ring
  rcases hm m with ⟨cm, hcm, hfm⟩
  rcases hn n with ⟨cn, kn, hcn, hfn⟩
  refine ⟨cn * cm * Complex.exp (kn * (m : ℂ)), kn,
    mul_ne_zero (mul_ne_zero hcn hcm) (Complex.exp_ne_zero _), fun z => ?_⟩
  rw [show z + ((m : ℂ) + (n : ℂ) * τ) = (z + (m : ℂ)) + (n : ℂ) * τ by ring,
    hfn (z + (m : ℂ)), hfm z, show kn * (z + (m : ℂ)) = kn * (m : ℂ) + kn * z by ring,
    Complex.exp_add]
  ring

private lemma deriv_sigmaNormProd_ne_zero_of_inLattice {τ ω q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hω : InLattice τ ω) :
    deriv (sigmaNormProd q) ω ≠ 0 := by
  have hqnorm : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  rcases hω with ⟨m, n, rfl⟩
  rcases sigmaNormProd_add_lattice hτ hq_eq m n with ⟨c, k, hc, hfac⟩
  have hL : HasDerivAt (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ)))
      (deriv (sigmaNormProd q) ((m : ℂ) + (n : ℂ) * τ)) 0 := by
    have hd : HasDerivAt (sigmaNormProd q)
        (deriv (sigmaNormProd q) (0 + ((m : ℂ) + (n : ℂ) * τ)))
        (0 + ((m : ℂ) + (n : ℂ) * τ)) := by
      rw [zero_add]
      exact (differentiable_sigmaNormProd hqnorm ((m : ℂ) + (n : ℂ) * τ)).hasDerivAt
    have hcomp := hd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const _)
    change HasDerivAt (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ))) _ 0 at hcomp
    rw [zero_add, mul_one] at hcomp
    exact hcomp
  have hR : HasDerivAt (fun z : ℂ => c * Complex.exp (k * z) * sigmaNormProd q z) c 0 := by
    have hE : HasDerivAt (fun z : ℂ => c * Complex.exp (k * z)) (c * k) 0 := by
      have hlin : HasDerivAt (fun z : ℂ => k * z) k 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul k
      simpa using ((Complex.hasDerivAt_exp (k * 0)).comp (0 : ℂ) hlin).const_mul c
    convert hE.mul (hasDerivAt_sigmaNormProd_zero hqnorm) using 1
    simp [sigmaNormProd_zero]
  rw [show (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ))) =
      fun z : ℂ => c * Complex.exp (k * z) * sigmaNormProd q z from funext hfac] at hL
  rw [hL.unique hR]
  exact hc

private lemma sigmaNormProd_ne_zero_eventually {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, sigmaNormProd q z ≠ 0 := by
  have hqnorm : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  by_cases h0 : sigmaNormProd q z₀ = 0
  · have hω : InLattice τ z₀ := (sigmaNormProd_eq_zero_iff_inLattice hτ hq_eq).mp h0
    have hdne : deriv (sigmaNormProd q) z₀ ≠ 0 :=
      deriv_sigmaNormProd_ne_zero_of_inLattice hτ hq_eq hω
    have hslope := hasDerivAt_iff_tendsto_slope.mp (differentiable_sigmaNormProd hqnorm z₀).hasDerivAt
    have hev : ∀ᶠ z in 𝓝[≠] z₀, slope (sigmaNormProd q) z₀ z ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hdne)
    filter_upwards [hev] with z hz hz0
    apply hz
    simp [slope_def_field, hz0, h0]
  · exact mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne.preimage (differentiable_sigmaNormProd hqnorm).continuous).mem_nhds h0)

private lemma not_inLattice_shift_eventually {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (a z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, ¬ InLattice τ (z + a) := by
  have h := sigmaNormProd_ne_zero_eventually hτ hq_eq (z₀ + a)
  have htend : Tendsto (fun z : ℂ => z + a) (𝓝[≠] z₀) (𝓝[≠] (z₀ + a)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.add continuous_const).tendsto z₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro heq
    exact Set.mem_compl_singleton_iff.mp hz (add_right_cancel heq)
  filter_upwards [htend.eventually h] with z hz
  exact (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mp hz

private lemma isOpen_not_inLattice {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    IsOpen {z : ℂ | ¬ InLattice τ z} := by
  have hqnorm : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have heq : {z : ℂ | ¬ InLattice τ z} = {z : ℂ | sigmaNormProd q z ≠ 0} := by
    ext z; exact (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).symm
  rw [heq]
  exact isOpen_ne.preimage (differentiable_sigmaNormProd hqnorm).continuous

private lemma periodic_add_lattice {τ : ℂ} {f : ℂ → ℂ}
    (h1 : ∀ z, f (z + 1) = f z) (hτp : ∀ z, f (z + τ) = f z) (m n : ℤ) (z : ℂ) :
    f (z + ((m : ℂ) + (n : ℂ) * τ)) = f z := by
  have h1s : ∀ x, f (x - 1) = f x := fun x => by
    have h := h1 (x - 1); rw [sub_add_cancel] at h; exact h.symm
  have hτs : ∀ x, f (x - τ) = f x := fun x => by
    have h := hτp (x - τ); rw [sub_add_cancel] at h; exact h.symm
  have hm : ∀ x, f (x + (m : ℂ)) = f x := by
    intro x
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show x + (((m : ℤ) + 1 : ℤ) : ℂ) = (x + ((m : ℤ) : ℂ)) + 1 by push_cast; ring, h1]
      exact ih
    | pred m ih =>
      rw [show x + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (x + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring, h1s]
      exact ih
  have hn : ∀ x, f (x + (n : ℂ) * τ) = f x := by
    intro x
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show x + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring, hτp]
      exact ih
    | pred n ih =>
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (x + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring, hτs]
      exact ih
  rw [show z + ((m : ℂ) + (n : ℂ) * τ) = (z + (m : ℂ)) + (n : ℂ) * τ by ring, hn, hm]

private lemma periodic_add_lattice_on {τ : ℂ} {f : ℂ → ℂ} {P : ℂ → Prop}
    (hP1 : ∀ z, P (z + 1) ↔ P z) (hPτ : ∀ z, P (z + τ) ↔ P z)
    (h1 : ∀ z, P z → f (z + 1) = f z) (hτp : ∀ z, P z → f (z + τ) = f z)
    (m n : ℤ) {z : ℂ} (hz : P z) :
    P (z + ((m : ℂ) + (n : ℂ) * τ)) ∧ f (z + ((m : ℂ) + (n : ℂ) * τ)) = f z := by
  have hP1s : ∀ x, P (x - 1) ↔ P x := fun x => by
    have h := hP1 (x - 1); rw [sub_add_cancel] at h; exact h.symm
  have hPτs : ∀ x, P (x - τ) ↔ P x := fun x => by
    have h := hPτ (x - τ); rw [sub_add_cancel] at h; exact h.symm
  have h1s : ∀ x, P x → f (x - 1) = f x := fun x hx => by
    have h := h1 (x - 1) ((hP1s x).mpr hx); rw [sub_add_cancel] at h; exact h.symm
  have hτs : ∀ x, P x → f (x - τ) = f x := fun x hx => by
    have h := hτp (x - τ) ((hPτs x).mpr hx); rw [sub_add_cancel] at h; exact h.symm
  have hm : ∀ (k : ℤ) {x : ℂ}, P x → P (x + (k : ℂ)) ∧ f (x + (k : ℂ)) = f x := by
    intro k; induction k using Int.induction_on with
    | zero => intro x hx; exact ⟨by simpa using hx, by simp⟩
    | succ k ih =>
      intro x hx; obtain ⟨hPk, hfk⟩ := ih hx
      rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) = (x + ((k : ℤ) : ℂ)) + 1 by push_cast; ring]
      exact ⟨(hP1 _).mpr hPk, (h1 _ hPk).trans hfk⟩
    | pred k ih =>
      intro x hx; obtain ⟨hPk, hfk⟩ := ih hx
      rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) = (x + ((-(k : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring]
      exact ⟨(hP1s _).mpr hPk, (h1s _ hPk).trans hfk⟩
  have hn : ∀ (k : ℤ) {x : ℂ}, P x → P (x + (k : ℂ) * τ) ∧ f (x + (k : ℂ) * τ) = f x := by
    intro k; induction k using Int.induction_on with
    | zero => intro x hx; exact ⟨by simpa using hx, by simp⟩
    | succ k ih =>
      intro x hx; obtain ⟨hPk, hfk⟩ := ih hx
      rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((k : ℤ) : ℂ) * τ) + τ by push_cast; ring]
      exact ⟨(hPτ _).mpr hPk, (hτp _ hPk).trans hfk⟩
    | pred k ih =>
      intro x hx; obtain ⟨hPk, hfk⟩ := ih hx
      rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ = (x + ((-(k : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring]
      exact ⟨(hPτs _).mpr hPk, (hτs _ hPk).trans hfk⟩
  obtain ⟨hPm, hfm⟩ := hm m hz
  obtain ⟨hPn, hfn⟩ := hn n hPm
  have heq : z + ((m : ℂ) + (n : ℂ) * τ) = (z + (m : ℂ)) + (n : ℂ) * τ := by ring
  exact ⟨by rw [heq]; exact hPn, by rw [heq, hfn, hfm]⟩

private lemma isBounded_of_doubly_periodic {τ : ℂ} (hτ : 0 < τ.im) {H : ℂ → ℂ}
    (hcont : Continuous H) (h1 : ∀ z, H (z + 1) = H z) (hτp : ∀ z, H (z + τ) = H z) :
    Bornology.IsBounded (Set.range H) := by
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * τ
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let P : Set ℂ := φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hP_compact : IsCompact P := (isCompact_Icc.prod isCompact_Icc).image hφ
  have hsub : Set.range H ⊆ H '' P := by
    rintro _ ⟨z, rfl⟩
    let t : ℝ := z.im / τ.im
    let s : ℝ := z.re - t * τ.re
    let n : ℤ := ⌊t⌋
    let m : ℤ := ⌊s⌋
    let z₀ : ℂ := φ (s - (m : ℝ), t - (n : ℝ))
    have hz₀_mem : z₀ ∈ P :=
      ⟨(s - (m : ℝ), t - (n : ℝ)),
        ⟨⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩,
         ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩⟩, rfl⟩
    have hzeq : z = z₀ + ((m : ℂ) + (n : ℂ) * τ) := by
      apply Complex.ext
      · simp [z₀, φ, s, Complex.add_re, Complex.mul_re]; ring
      · simp [z₀, φ, t, Complex.add_im, Complex.mul_im]
        have hne : τ.im ≠ 0 := hτ.ne'
        field_simp [hne]; ring
    exact ⟨z₀, hz₀_mem, by rw [hzeq, periodic_add_lattice h1 hτp m n z₀]⟩
  exact (hP_compact.image hcont).isBounded.subset hsub

private lemma eq_const_of_doubly_periodic {τ : ℂ} (hτ : 0 < τ.im) {H : ℂ → ℂ}
    (hdiff : Differentiable ℂ H) (h1 : ∀ z, H (z + 1) = H z) (hτp : ∀ z, H (z + τ) = H z)
    (a b : ℂ) : H a = H b :=
  hdiff.apply_eq_apply_of_bounded (isBounded_of_doubly_periodic hτ hdiff.continuous h1 hτp) a b

private lemma exists_entire_eq_mul_id {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, f z = z * g z) ∧ g 0 = deriv f 0 := by
  let g : ℂ → ℂ := fun z => if z = 0 then deriv f 0 else f z / z
  refine ⟨g, ?_, ?_, by simp [g]⟩
  · intro z₀
    by_cases hz : z₀ = 0
    · subst hz
      have hcont : ContinuousAt g 0 := by
        rw [continuousAt_iff_punctured_nhds]
        have hsl := hasDerivAt_iff_tendsto_slope.mp (hf 0).hasDerivAt
        have hg0 : g 0 = deriv f 0 := by simp [g]
        rw [hg0]
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
        dsimp only [g]
        split_ifs with h
        · exact absurd h hw'
        · rw [slope_def_field, hf0, sub_zero, sub_zero]
      have hdiff_on : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1 \ {0}) := by
        intro w hw
        have hne : w ≠ 0 := hw.2
        have hnhds : {u : ℂ | u ≠ 0} ∈ 𝓝 w := isOpen_ne.mem_nhds hne
        have hrat : DifferentiableAt ℂ (fun u => f u / u) w :=
          (hf w).div differentiableAt_id hne
        have heq : g =ᶠ[𝓝 w] fun u => f u / u := by
          filter_upwards [hnhds] with u hu; simp [g, hu]
        exact (hrat.congr_of_eventuallyEq heq).differentiableWithinAt
      have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).mp
        ⟨hdiff_on, hcont⟩).differentiableAt hball
    · have hnhds : {u : ℂ | u ≠ 0} ∈ 𝓝 z₀ := isOpen_ne.mem_nhds hz
      have hrat : DifferentiableAt ℂ (fun u => f u / u) z₀ :=
        (hf z₀).div differentiableAt_id hz
      have heq : g =ᶠ[𝓝 z₀] fun u => f u / u := by
        filter_upwards [hnhds] with u hu; simp [g, hu]
      exact hrat.congr_of_eventuallyEq heq
  · intro z
    by_cases hz : z = 0
    · subst hz; simp [hf0]
    · simp [g, hz, mul_div_cancel₀]

private noncomputable def localSlope (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  if z = a then deriv f a else (f z - f a) / (z - a)

private lemma localSlope_self (f : ℂ → ℂ) (a : ℂ) :
    localSlope f a a = deriv f a := by
  unfold localSlope; split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma localSlope_ne (f : ℂ → ℂ) {a z : ℂ} (hz : z ≠ a) :
    localSlope f a z = (f z - f a) / (z - a) := by
  unfold localSlope; split_ifs with h
  · exact absurd h hz
  · rfl

private lemma localSlope_differentiableAt {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball a r)) :
    DifferentiableAt ℂ (localSlope f a) a := by
  have hfa : DifferentiableAt ℂ f a := hf.differentiableAt (Metric.ball_mem_nhds a hr)
  have hcont : ContinuousAt (localSlope f a) a := by
    rw [continuousAt_iff_punctured_nhds]
    have hsl := hasDerivAt_iff_tendsto_slope.mp hfa.hasDerivAt
    have h0 : localSlope f a a = deriv f a := localSlope_self f a
    rw [h0]
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ a := Set.mem_compl_singleton_iff.mp hw
    rw [slope_def_field, localSlope_ne f hw']
  have hdiff_on : DifferentiableOn ℂ (localSlope f a) (Metric.ball a r \ {a}) := by
    intro w hw
    have hne : w ≠ a := hw.2
    have hfw : DifferentiableAt ℂ f w := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1)
    have hnhds : {u : ℂ | u ≠ a} ∈ 𝓝 w := isOpen_ne.mem_nhds hne
    have hrat : DifferentiableAt ℂ (fun u => (f u - f a) / (u - a)) w :=
      (hfw.sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hne)
    have heq : localSlope f a =ᶠ[𝓝 w] fun u => (f u - f a) / (u - a) := by
      filter_upwards [hnhds] with u hu; simp [localSlope, hu]
    exact (hrat.congr_of_eventuallyEq heq).differentiableWithinAt
  have hball : Metric.ball a r ∈ 𝓝 a := Metric.ball_mem_nhds a hr
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).mp
    ⟨hdiff_on, hcont⟩).differentiableAt hball

private lemma tendsto_div_sub_residue {F G : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball z₀ r))
    (hG : DifferentiableOn ℂ G (Metric.ball z₀ r))
    (hG0 : G z₀ = 0) (hdG : deriv G z₀ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun z => F z / G z - (F z₀ / deriv G z₀) * (z - z₀)⁻¹)
      (𝓝[≠] z₀) (𝓝 L) := by
  let F₁ := localSlope F z₀
  let G₁ := localSlope G z₀
  let G₂ := localSlope G₁ z₀
  have hF₁_diff : DifferentiableAt ℂ F₁ z₀ := localSlope_differentiableAt hr hF
  have hG₁_diff : DifferentiableAt ℂ G₁ z₀ := localSlope_differentiableAt hr hG
  have hG₁_0 : G₁ z₀ = deriv G z₀ := by simp [G₁, localSlope]
  have hG₂_cont : ContinuousAt G₂ z₀ := by
    rw [continuousAt_iff_punctured_nhds]
    have hsl := hasDerivAt_iff_tendsto_slope.mp hG₁_diff.hasDerivAt
    have h0 : G₂ z₀ = deriv G₁ z₀ := localSlope_self G₁ z₀
    rw [h0]
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ z₀ := Set.mem_compl_singleton_iff.mp hw
    rw [slope_def_field]; exact (localSlope_ne G₁ hw').symm
  have hG₁_ne_ev : ∀ᶠ z in 𝓝[≠] z₀, G₁ z ≠ 0 :=
    (hG₁_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_ne.mem_nhds (by rw [hG₁_0]; exact hdG))
  refine ⟨(deriv G z₀ * F₁ z₀ - F z₀ * G₂ z₀) / (deriv G z₀ * G₁ z₀), ?_⟩
  have hnum : Tendsto (fun z => deriv G z₀ * F₁ z - F z₀ * G₂ z) (𝓝[≠] z₀)
      (𝓝 (deriv G z₀ * F₁ z₀ - F z₀ * G₂ z₀)) :=
    ((hF₁_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (deriv G z₀)).sub
      ((hG₂_cont.tendsto.mono_left nhdsWithin_le_nhds).const_mul (F z₀))
  have hden : Tendsto (fun z => deriv G z₀ * G₁ z) (𝓝[≠] z₀)
      (𝓝 (deriv G z₀ * G₁ z₀)) :=
    (hG₁_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (deriv G z₀)
  have hden_ne : deriv G z₀ * G₁ z₀ ≠ 0 := by rw [hG₁_0]; exact mul_ne_zero hdG hdG
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hG₁_ne_ev] with z hz hG₁z
  have hz' : z ≠ z₀ := Set.mem_compl_singleton_iff.mp hz
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz'
  have hFz : F z = F z₀ + (z - z₀) * F₁ z := by
    change F z = F z₀ + (z - z₀) * localSlope F z₀ z
    rw [localSlope_ne F hz']; field_simp [hsub]; ring
  have hGz : G z = (z - z₀) * G₁ z := by
    change G z = (z - z₀) * localSlope G z₀ z
    rw [localSlope_ne G hz', hG0, sub_zero]; field_simp [hsub]
  have hG₁z_eq : G₁ z = deriv G z₀ + (z - z₀) * G₂ z := by
    change G₁ z = deriv G z₀ + (z - z₀) * localSlope G₁ z₀ z
    rw [localSlope_ne G₁ hz', hG₁_0]; field_simp [hsub]; ring
  dsimp only [Pi.div_apply]
  rw [hFz, hGz]
  field_simp [hsub, hG₁z, hdG]
  linear_combination F z₀ * hG₁z_eq

private lemma exists_tendsto_of_diff_at_simple_pole
    {F₁ G₁ F₂ G₂ : ℂ → ℂ} {z₀ c : ℂ} {r : ℝ} (hr : 0 < r)
    (hF₁ : DifferentiableOn ℂ F₁ (Metric.ball z₀ r))
    (hG₁ : DifferentiableOn ℂ G₁ (Metric.ball z₀ r))
    (hF₂ : DifferentiableOn ℂ F₂ (Metric.ball z₀ r))
    (hG₂ : DifferentiableOn ℂ G₂ (Metric.ball z₀ r))
    (hG₁0 : G₁ z₀ = 0) (hdG₁ : deriv G₁ z₀ ≠ 0)
    (hG₂0 : G₂ z₀ = 0) (hdG₂ : deriv G₂ z₀ ≠ 0)
    (hc₁ : F₁ z₀ / deriv G₁ z₀ = c) (hc₂ : F₂ z₀ / deriv G₂ z₀ = c) :
    ∃ L : ℂ, Tendsto (fun z => F₁ z / G₁ z - F₂ z / G₂ z) (𝓝[≠] z₀) (𝓝 L) := by
  obtain ⟨L₁, hL₁⟩ := tendsto_div_sub_residue hr hF₁ hG₁ hG₁0 hdG₁
  obtain ⟨L₂, hL₂⟩ := tendsto_div_sub_residue hr hF₂ hG₂ hG₂0 hdG₂
  rw [hc₁] at hL₁
  rw [hc₂] at hL₂
  exact ⟨L₁ - L₂, (hL₁.sub hL₂).congr fun z => by ring⟩

private lemma tendsto_shift_of_periodic {f : ℂ → ℂ} {z ω L : ℂ}
    (hper : ∀ u, f (u + ω) = f u) (hL : Tendsto f (𝓝[≠] z) (𝓝 L)) :
    Tendsto f (𝓝[≠] (z + ω)) (𝓝 L) := by
  have ht : Tendsto (fun u : ℂ => u - ω) (𝓝[≠] (z + ω)) (𝓝[≠] z) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun u : ℂ => u - ω) (𝓝[≠] (z + ω)) (𝓝 ((z + ω) - ω)) :=
        ((continuous_id.sub continuous_const).tendsto (z + ω)).mono_left nhdsWithin_le_nhds
      rwa [add_sub_cancel_right] at h
    · filter_upwards [self_mem_nhdsWithin] with u hu
      intro hsub
      rw [Set.mem_singleton_iff] at hsub
      exact Set.mem_compl_singleton_iff.mp hu (by linear_combination hsub)
  refine (hL.comp ht).congr fun u => ?_
  have h := hper (u - ω)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma sigma_even_factorization {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, g (-z) = g z) ∧
      (∀ z, sigmaNormProd q z = z + z ^ 3 * g z) ∧
      g 0 = deriv (deriv (deriv (sigmaNormProd q))) 0 / 6 := by
  have hσ : Differentiable ℂ (sigmaNormProd q) := differentiable_sigmaNormProd hq
  obtain ⟨g₁, hg₁_diff, hg₁_eq, hg₁_0⟩ := exists_entire_eq_mul_id hσ (sigmaNormProd_zero q)
  have hg₁_zero : g₁ 0 = 1 := hg₁_0.trans (deriv_sigmaNormProd_zero hq)
  have hg₁_even : ∀ z, g₁ (-z) = g₁ z := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · have h1 := sigmaNormProd_neg q z
      rw [hg₁_eq (-z), hg₁_eq z] at h1
      exact mul_left_cancel₀ hz (by linear_combination -h1)
  have hdg₁_0 : deriv g₁ 0 = 0 := by
    have hL : HasDerivAt (fun z => g₁ (-z)) (-deriv g₁ 0) 0 := by
      have h0 : HasDerivAt g₁ (deriv g₁ (-(0 : ℂ))) (-(0 : ℂ)) := by
        rw [neg_zero]; exact (hg₁_diff 0).hasDerivAt
      have hc := h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
      simpa only [Function.comp_def, neg_zero, mul_neg_one] using hc
    rw [show (fun z => g₁ (-z)) = g₁ from funext hg₁_even] at hL
    linear_combination -(hL.unique (hg₁_diff 0).hasDerivAt) / 2
  obtain ⟨g₂, hg₂_diff, hg₂_eq, hg₂_0⟩ :=
    exists_entire_eq_mul_id (hg₁_diff.sub_const 1) (by simp [hg₁_zero])
  have hg₂_zero : g₂ 0 = 0 := by
    rw [hg₂_0]
    exact ((hg₁_diff 0).hasDerivAt.sub_const 1).deriv.trans hdg₁_0
  obtain ⟨g, hg_diff, hg_eq, _⟩ := exists_entire_eq_mul_id hg₂_diff hg₂_zero
  have hσ_eq : ∀ z, sigmaNormProd q z = z + z ^ 3 * g z := fun z => by
    calc sigmaNormProd q z = z * g₁ z := hg₁_eq z
      _ = z * (1 + (g₁ z - 1)) := by ring
      _ = z * (1 + z * g₂ z) := by rw [hg₂_eq z]
      _ = z * (1 + z * (z * g z)) := by rw [hg_eq z]
      _ = z + z ^ 3 * g z := by ring
  have hg_even : ∀ z, g (-z) = g z := fun z => by
    by_cases hz : z = 0
    · subst hz; simp
    · have h1 := sigmaNormProd_neg q z
      rw [hσ_eq (-z), hσ_eq z] at h1
      exact mul_left_cancel₀ (pow_ne_zero 3 hz) (by linear_combination -h1)
  have hg1_diff : Differentiable ℂ (deriv g) := differentiable_deriv_of_differentiable hg_diff
  have hg2_diff : Differentiable ℂ (deriv (deriv g)) := differentiable_deriv_of_differentiable hg1_diff
  have hσ1 : ∀ z, deriv (sigmaNormProd q) z = 1 + 3 * z ^ 2 * g z + z ^ 3 * deriv g z := fun z => by
    have h : HasDerivAt (fun w : ℂ => w + w ^ 3 * g w)
        (1 + (3 * z ^ 2 * g z + z ^ 3 * deriv g z)) z := by
      have hp : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
      exact (hasDerivAt_id z).add (hp.mul (hg_diff z).hasDerivAt)
    rw [show sigmaNormProd q = fun w : ℂ => w + w ^ 3 * g w from funext hσ_eq, h.deriv]; ring
  have hσ2 : ∀ z, deriv (deriv (sigmaNormProd q)) z =
      6 * z * g z + 6 * z ^ 2 * deriv g z + z ^ 3 * deriv (deriv g) z := fun z => by
    have h : HasDerivAt (fun w : ℂ => 1 + 3 * w ^ 2 * g w + w ^ 3 * deriv g w)
        (6 * z * g z + 6 * z ^ 2 * deriv g z + z ^ 3 * deriv (deriv g) z) z := by
      have h2p : HasDerivAt (fun w : ℂ => 3 * w ^ 2) (6 * z) z := by
        convert (hasDerivAt_pow 2 z).const_mul 3 using 1; ring
      have h3p : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
      convert ((hasDerivAt_const z (1 : ℂ)).add (h2p.mul (hg_diff z).hasDerivAt)).add
        (h3p.mul (hg1_diff z).hasDerivAt) using 1
      ring
    rw [show deriv (sigmaNormProd q) = fun w : ℂ => 1 + 3 * w ^ 2 * g w + w ^ 3 * deriv g w
      from funext hσ1, h.deriv]
  have hσ3_0 : deriv (deriv (deriv (sigmaNormProd q))) 0 = 6 * g 0 := by
    have ht1 : HasDerivAt (fun w : ℂ => 6 * w * g w) (6 * g 0) 0 := by
      have hl : HasDerivAt (fun w : ℂ => 6 * w) 6 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul 6
      convert hl.mul (hg_diff 0).hasDerivAt using 1; simp
    have ht2 : HasDerivAt (fun w : ℂ => 6 * w ^ 2 * deriv g w) 0 0 := by
      have hp : HasDerivAt (fun w : ℂ => 6 * w ^ 2) 0 0 := by
        convert (hasDerivAt_pow 2 (0 : ℂ)).const_mul 6 using 1; simp
      convert hp.mul (hg1_diff 0).hasDerivAt using 1; simp
    have ht3 : HasDerivAt (fun w : ℂ => w ^ 3 * deriv (deriv g) w) 0 0 := by
      have hp : HasDerivAt (fun w : ℂ => w ^ 3) 0 0 := by
        convert hasDerivAt_pow 3 (0 : ℂ) using 1; simp
      convert hp.mul (hg2_diff 0).hasDerivAt using 1; simp
    have hsum : HasDerivAt
        (fun w : ℂ => 6 * w * g w + 6 * w ^ 2 * deriv g w + w ^ 3 * deriv (deriv g) w)
        (6 * g 0) 0 := by
      convert (ht1.add ht2).add ht3 using 1; ring
    rw [show deriv (deriv (sigmaNormProd q)) =
        fun w : ℂ => 6 * w * g w + 6 * w ^ 2 * deriv g w + w ^ 3 * deriv (deriv g) w
      from funext hσ2, hsum.deriv]
  exact ⟨g, hg_diff, hg_even, hσ_eq, by linear_combination -hσ3_0 / 6⟩

/-! ## 3. Self-contained Weierstrass `℘`-function `sigmaP q` from `sigmaNormProd q` -/

/-- The Weierstrass `℘`-function constructed directly from `sigmaNormProd q`:
`sigmaP q z = (σ'(z)² - σ(z) σ''(z)) / σ(z)² + σ'''(0) / 3`. -/
noncomputable def sigmaP (q z : ℂ) : ℂ :=
  (deriv (sigmaNormProd q) z ^ 2 -
      sigmaNormProd q z * deriv (deriv (sigmaNormProd q)) z) /
    sigmaNormProd q z ^ 2 +
  deriv (deriv (deriv (sigmaNormProd q))) 0 / 3

/-- The negative half-derivative `y(z) = -(1/2) * (sigmaP q)'(z)`, matching
`P = ⟨℘(z), -(1/2) ℘'(z), ...⟩`. -/
noncomputable def sigmaY (q z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * deriv (sigmaP q) z

private lemma sigmaNormProd_deriv_neg {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    deriv (sigmaNormProd q) (-z) = deriv (sigmaNormProd q) z := by
  have hσ := differentiable_sigmaNormProd hq
  have hL : HasDerivAt (fun w => sigmaNormProd q (-w)) (-deriv (sigmaNormProd q) (-z)) z := by
    have hc := (hσ (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    simpa [Function.comp_def] using hc
  rw [show (fun w => sigmaNormProd q (-w)) = fun w => -sigmaNormProd q w
    from funext (sigmaNormProd_neg q)] at hL
  exact neg_injective (hL.unique (hσ z).hasDerivAt.neg)

private lemma sigmaNormProd_deriv2_neg {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    deriv (deriv (sigmaNormProd q)) (-z) = -deriv (deriv (sigmaNormProd q)) z := by
  have hσ1 := differentiable_deriv_of_differentiable (differentiable_sigmaNormProd hq)
  have hL : HasDerivAt (fun w => deriv (sigmaNormProd q) (-w))
      (-deriv (deriv (sigmaNormProd q)) (-z)) z := by
    have hc := (hσ1 (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    simpa [Function.comp_def] using hc
  rw [show (fun w => deriv (sigmaNormProd q) (-w)) = deriv (sigmaNormProd q)
    from funext (sigmaNormProd_deriv_neg hq)] at hL
  linear_combination -(hL.unique (hσ1 z).hasDerivAt)

theorem sigmaP_neg {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    sigmaP q (-z) = sigmaP q z := by
  simp only [sigmaP, sigmaNormProd_neg, sigmaNormProd_deriv_neg hq,
    sigmaNormProd_deriv2_neg hq]
  ring

private lemma neg_log_deriv_shift {s : ℂ → ℂ} {a b ω : ℂ}
    (hs : Differentiable ℂ s)
    (hfac : ∀ z, s (z + ω) = Complex.exp (a * z + b) * s z) (z : ℂ) :
    (deriv s (z + ω) ^ 2 - s (z + ω) * deriv (deriv s) (z + ω)) / s (z + ω) ^ 2 =
      (deriv s z ^ 2 - s z * deriv (deriv s) z) / s z ^ 2 := by
  have hs1 : Differentiable ℂ (deriv s) := differentiable_deriv_of_differentiable hs
  have hE_diff : ∀ w, HasDerivAt (fun u => Complex.exp (a * u + b))
      (a * Complex.exp (a * w + b)) w := fun w => by
    have hl : HasDerivAt (fun u => a * u + b) a w := by
      simpa using ((hasDerivAt_id w).const_mul a).add_const b
    exact ((Complex.hasDerivAt_exp (a * w + b)).comp w hl).congr_deriv (mul_comm _ _)
  have hd1 : ∀ w, deriv s (w + ω) =
      Complex.exp (a * w + b) * (a * s w + deriv s w) := fun w => by
    have hL : HasDerivAt (fun u => s (u + ω)) (deriv s (w + ω)) w := by
      have hc := (hs (w + ω)).hasDerivAt.comp w ((hasDerivAt_id w).add_const ω)
      simpa [Function.comp_def] using hc
    have hR := (hE_diff w).mul (hs w).hasDerivAt
    rw [show (fun u => s (u + ω)) =
        fun u => Complex.exp (a * u + b) * s u from funext hfac] at hL
    rw [hL.unique hR]; ring
  have hd2 : deriv (deriv s) (z + ω) =
      Complex.exp (a * z + b) *
        (a ^ 2 * s z + 2 * a * deriv s z + deriv (deriv s) z) := by
    have hL : HasDerivAt (fun u => deriv s (u + ω)) (deriv (deriv s) (z + ω)) z := by
      have hc := (hs1 (z + ω)).hasDerivAt.comp z ((hasDerivAt_id z).add_const ω)
      simpa [Function.comp_def] using hc
    have hR := (hE_diff z).mul (((hs z).hasDerivAt.const_mul a).add (hs1 z).hasDerivAt)
    rw [show (fun u => deriv s (u + ω)) =
        fun u => Complex.exp (a * u + b) * (a * s u + deriv s u) from funext hd1] at hL
    rw [hL.unique hR]; dsimp only [Pi.add_apply]; ring
  rw [hfac z, hd1 z, hd2]
  have hE : Complex.exp (a * z + b) ≠ 0 := Complex.exp_ne_zero _
  have hnum : (Complex.exp (a * z + b) * (a * s z + deriv s z)) ^ 2 -
        (Complex.exp (a * z + b) * s z) * (Complex.exp (a * z + b) *
          (a ^ 2 * s z + 2 * a * deriv s z + deriv (deriv s) z)) =
      Complex.exp (a * z + b) ^ 2 * (deriv s z ^ 2 - s z * deriv (deriv s) z) := by ring
  have hden : (Complex.exp (a * z + b) * s z) ^ 2 =
      Complex.exp (a * z + b) ^ 2 * s z ^ 2 := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hE)]

private lemma sigmaP_add_of_quasi {q a b : ℂ} (hq : ‖q‖ < 1) (ω : ℂ)
    (hfac : ∀ z, sigmaNormProd q (z + ω) = Complex.exp (a * z + b) * sigmaNormProd q z) (z : ℂ) :
    sigmaP q (z + ω) = sigmaP q z := by
  unfold sigmaP
  rw [neg_log_deriv_shift (differentiable_sigmaNormProd hq) hfac z]

theorem sigmaP_add_one {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    sigmaP q (z + 1) = sigmaP q z :=
  sigmaP_add_of_quasi (a := 0) (b := (Real.pi : ℂ) * Complex.I) hq 1 (fun w => by
    rw [sigmaNormProd_add_one, zero_mul, zero_add, Complex.exp_pi_mul_I]; ring) z

theorem sigmaP_add_tau {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (z : ℂ) :
    sigmaP q (z + τ) = sigmaP q z :=
  sigmaP_add_of_quasi
    (a := -2 * (Real.pi : ℂ) * Complex.I)
    (b := (Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I * τ)
    (norm_q_lt_one hτ hq_eq) τ (fun w => by
      rw [sigmaNormProd_add_tau hτ hq_eq]
      have heq : -2 * (Real.pi : ℂ) * Complex.I * w +
          ((Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I * τ) =
          (Real.pi : ℂ) * Complex.I +
          (-2 * (Real.pi : ℂ) * Complex.I * w - (Real.pi : ℂ) * Complex.I * τ) := by ring
      rw [heq, Complex.exp_add, Complex.exp_pi_mul_I]; ring) z

theorem sigmaP_differentiableAt {τ q z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hz : ¬ InLattice τ z) :
    DifferentiableAt ℂ (sigmaP q) z := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have hσ := differentiable_sigmaNormProd hq
  have hσ1 := differentiable_deriv_of_differentiable hσ
  have hσ2 := differentiable_deriv_of_differentiable hσ1
  have hne : sigmaNormProd q z ≠ 0 := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hz
  unfold sigmaP
  exact ((((hσ1 z).pow 2).sub ((hσ z).mul (hσ2 z))).div ((hσ z).pow 2)
    (pow_ne_zero 2 hne)).add (differentiableAt_const _)

theorem deriv_sigmaP_neg {q : ℂ} (hq : ‖q‖ < 1) {z : ℂ}
    (hdiff : DifferentiableAt ℂ (sigmaP q) (-z)) :
    deriv (sigmaP q) (-z) = -deriv (sigmaP q) z := by
  have hL : HasDerivAt (fun w => sigmaP q (-w)) (-deriv (sigmaP q) (-z)) z := by
    have hc := hdiff.hasDerivAt.comp z (hasDerivAt_neg z)
    simpa [Function.comp_def] using hc
  rw [show (fun w => sigmaP q (-w)) = sigmaP q from funext (sigmaP_neg hq)] at hL
  linear_combination hL.deriv

theorem sigmaY_neg {q : ℂ} (hq : ‖q‖ < 1) {z : ℂ}
    (hdiff : DifferentiableAt ℂ (sigmaP q) (-z)) :
    sigmaY q (-z) = -sigmaY q z := by
  simp only [sigmaY, deriv_sigmaP_neg hq hdiff]; ring

theorem deriv_sigmaP_add_one {q : ℂ} (hq : ‖q‖ < 1) {z : ℂ}
    (hdiff : DifferentiableAt ℂ (sigmaP q) (z + 1)) :
    deriv (sigmaP q) (z + 1) = deriv (sigmaP q) z := by
  have hL : HasDerivAt (fun w => sigmaP q (w + 1)) (deriv (sigmaP q) (z + 1)) z := by
    have hc := hdiff.hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
    simpa [Function.comp_def] using hc
  rw [show (fun w => sigmaP q (w + 1)) = sigmaP q from funext (sigmaP_add_one hq)] at hL
  exact hL.deriv.symm

theorem deriv_sigmaP_add_tau {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) {z : ℂ}
    (hdiff : DifferentiableAt ℂ (sigmaP q) (z + τ)) :
    deriv (sigmaP q) (z + τ) = deriv (sigmaP q) z := by
  have hL : HasDerivAt (fun w => sigmaP q (w + τ)) (deriv (sigmaP q) (z + τ)) z := by
    have hc := hdiff.hasDerivAt.comp z ((hasDerivAt_id z).add_const τ)
    simpa [Function.comp_def] using hc
  rw [show (fun w => sigmaP q (w + τ)) = sigmaP q from funext (sigmaP_add_tau hτ hq_eq)] at hL
  exact hL.deriv.symm

theorem sigmaY_add_one {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (z : ℂ)
    (hz : ¬ InLattice τ z) :
    sigmaY q (z + 1) = sigmaY q z := by
  simp only [sigmaY, deriv_sigmaP_add_one (norm_q_lt_one hτ hq_eq)
    (sigmaP_differentiableAt hτ hq_eq (by rwa [InLattice.add_one_iff]))]

theorem sigmaY_add_tau {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (z : ℂ)
    (hz : ¬ InLattice τ z) :
    sigmaY q (z + τ) = sigmaY q z := by
  simp only [sigmaY, deriv_sigmaP_add_tau hτ hq_eq
    (sigmaP_differentiableAt hτ hq_eq (by rwa [InLattice.add_tau_iff]))]

theorem sigmaP_differentiableAt_deriv {τ q z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hz : ¬ InLattice τ z) :
    DifferentiableAt ℂ (deriv (sigmaP q)) z := by
  have hopen : IsOpen {w : ℂ | ¬ InLattice τ w} := isOpen_not_inLattice hτ hq_eq
  have hdiff_on : DifferentiableOn ℂ (sigmaP q) {w : ℂ | ¬ InLattice τ w} :=
    fun w hw => (sigmaP_differentiableAt hτ hq_eq hw).differentiableWithinAt
  exact (hdiff_on.deriv hopen).differentiableAt (hopen.mem_nhds hz)

theorem sigmaY_differentiableAt {τ q z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hz : ¬ InLattice τ z) :
    DifferentiableAt ℂ (sigmaY q) z :=
  (sigmaP_differentiableAt_deriv hτ hq_eq hz).const_mul (-(1 / 2 : ℂ))

/-- Exact Laurent decomposition of `sigmaP q` at `0`: there exist `ρ > 0` and an even
function `r` holomorphic on `ball 0 ρ` with `r 0 = 0`, `deriv r 0 = 0`, and
`sigmaP q z = (z ^ 2)⁻¹ + r z` whenever `sigmaNormProd q z ≠ 0`. -/
private lemma sigmaP_laurent_at_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ (r : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ r (Metric.ball (0 : ℂ) ρ) ∧
      r 0 = 0 ∧ deriv r 0 = 0 ∧
      ∀ z : ℂ, sigmaNormProd q z ≠ 0 → sigmaP q z = (z ^ 2)⁻¹ + r z := by
  obtain ⟨g, hg_diff, hg_even, hσ_eq, hg0⟩ := sigma_even_factorization hq
  have hg1_diff : Differentiable ℂ (deriv g) := differentiable_deriv_of_differentiable hg_diff
  have hg2_diff : Differentiable ℂ (deriv (deriv g)) := differentiable_deriv_of_differentiable hg1_diff
  let c : ℂ := deriv (deriv (deriv (sigmaNormProd q))) 0 / 3
  have hc_eq : c = 2 * g 0 := by simp only [c]; linear_combination -2 * hg0
  have hg1_odd : ∀ z, deriv g (-z) = -deriv g z := fun z => by
    have hL : HasDerivAt (fun w => g (-w)) (-deriv g (-z)) z := by
      have hc := (hg_diff (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
      simpa [Function.comp_def] using hc
    rw [show (fun w => g (-w)) = g from funext hg_even] at hL
    linear_combination -(hL.unique (hg_diff z).hasDerivAt)
  have hg2_even : ∀ z, deriv (deriv g) (-z) = deriv (deriv g) z := fun z => by
    have hL : HasDerivAt (fun w => deriv g (-w)) (-deriv (deriv g) (-z)) z := by
      have hc := (hg1_diff (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
      simpa [Function.comp_def] using hc
    rw [show (fun w => deriv g (-w)) = fun w => -deriv g w from funext hg1_odd] at hL
    exact neg_injective (hL.unique (hg1_diff z).hasDerivAt.neg)
  let num : ℂ → ℂ := fun z =>
    c - 2 * g z - 4 * deriv g z * z +
      z ^ 2 * (2 * c * g z + 2 * g z ^ 2 - deriv (deriv g) z) +
      z ^ 4 * (c * g z ^ 2 - g z * deriv (deriv g) z + deriv g z ^ 2)
  let den : ℂ → ℂ := fun z => (1 + z ^ 2 * g z) ^ 2
  let r : ℂ → ℂ := fun z => num z / den z
  have hden_diff : Differentiable ℂ den :=
    ((differentiable_const (1 : ℂ)).add ((differentiable_id.pow 2).mul hg_diff)).pow 2
  have hnum_diff : Differentiable ℂ num :=
    ((((differentiable_const c).sub (hg_diff.const_mul 2)).sub
      ((hg1_diff.const_mul 4).mul differentiable_id)).add
      ((differentiable_id.pow 2).mul
        (((hg_diff.const_mul (2 * c)).add ((hg_diff.pow 2).const_mul 2)).sub hg2_diff))).add
      ((differentiable_id.pow 4).mul
        ((((hg_diff.pow 2).const_mul c).sub (hg_diff.mul hg2_diff)).add (hg1_diff.pow 2)))
  have hopen_den : IsOpen {z : ℂ | den z ≠ 0} := isOpen_ne.preimage hden_diff.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen_den 0 (by simp [den])
  have hr_diffOn : DifferentiableOn ℂ r (Metric.ball (0 : ℂ) ρ) :=
    fun w hw => ((hnum_diff w).div (hden_diff w) (hball hw)).differentiableWithinAt
  have hr_diff0 : DifferentiableAt ℂ r 0 := hr_diffOn.differentiableAt (Metric.ball_mem_nhds 0 hρ)
  have hr0 : r 0 = 0 := by simp [r, num, den, hc_eq]
  have hr_even : ∀ z, r (-z) = r z := fun z => by
    simp only [r, num, den, hg_even, hg1_odd, hg2_even]; ring
  have hdr0 : deriv r 0 = 0 := by
    have hL : HasDerivAt (fun w => r (-w)) (-deriv r 0) 0 := by
      have h0 : HasDerivAt r (deriv r (-(0 : ℂ))) (-(0 : ℂ)) := by
        rw [neg_zero]; exact hr_diff0.hasDerivAt
      have hc := h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
      simpa only [Function.comp_def, neg_zero, mul_neg_one] using hc
    rw [show (fun w => r (-w)) = r from funext hr_even] at hL
    linear_combination -(hL.unique hr_diff0.hasDerivAt) / 2
  have hσ1 : ∀ z, deriv (sigmaNormProd q) z = 1 + 3 * z ^ 2 * g z + z ^ 3 * deriv g z := fun z => by
    have h : HasDerivAt (fun w : ℂ => w + w ^ 3 * g w)
        (1 + (3 * z ^ 2 * g z + z ^ 3 * deriv g z)) z := by
      have hp : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
      exact (hasDerivAt_id z).add (hp.mul (hg_diff z).hasDerivAt)
    rw [show sigmaNormProd q = fun w : ℂ => w + w ^ 3 * g w from funext hσ_eq, h.deriv]; ring
  have hσ2 : ∀ z, deriv (deriv (sigmaNormProd q)) z =
      6 * z * g z + 6 * z ^ 2 * deriv g z + z ^ 3 * deriv (deriv g) z := fun z => by
    have h : HasDerivAt (fun w : ℂ => 1 + 3 * w ^ 2 * g w + w ^ 3 * deriv g w)
        (6 * z * g z + 6 * z ^ 2 * deriv g z + z ^ 3 * deriv (deriv g) z) z := by
      have h2p : HasDerivAt (fun w : ℂ => 3 * w ^ 2) (6 * z) z := by
        convert (hasDerivAt_pow 2 z).const_mul 3 using 1; ring
      have h3p : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
      convert ((hasDerivAt_const z (1 : ℂ)).add (h2p.mul (hg_diff z).hasDerivAt)).add
        (h3p.mul (hg1_diff z).hasDerivAt) using 1
      ring
    rw [show deriv (sigmaNormProd q) = fun w : ℂ => 1 + 3 * w ^ 2 * g w + w ^ 3 * deriv g w
      from funext hσ1, h.deriv]
  refine ⟨r, ρ, hρ, hr_diffOn, hr0, hdr0, fun z hnz => ?_⟩
  have hz_fac : sigmaNormProd q z = z * (1 + z ^ 2 * g z) := by rw [hσ_eq z]; ring
  have hz_ne : z ≠ 0 := fun hz0 => hnz (by rw [hz_fac, hz0, zero_mul])
  have hu_ne : 1 + z ^ 2 * g z ≠ 0 := fun hu0 => hnz (by rw [hz_fac, hu0, mul_zero])
  simp only [sigmaP, r, num, den]
  change (deriv (sigmaNormProd q) z ^ 2 -
      sigmaNormProd q z * deriv (deriv (sigmaNormProd q)) z) /
      sigmaNormProd q z ^ 2 + c = (z ^ 2)⁻¹ + _
  rw [hσ_eq z, hσ1 z, hσ2 z]
  rw [show (z + z ^ 3 * g z) ^ 2 = z ^ 2 * (1 + z ^ 2 * g z) ^ 2 by ring]
  field_simp [hz_ne, hu_ne]
  ring

theorem tendsto_sigmaP_sub_inv_sq {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    Tendsto (fun z => sigmaP q z - (z ^ 2)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  obtain ⟨r, ρ, hρ, hr_diffOn, hr0, _, hr_eq⟩ := sigmaP_laurent_at_zero hq
  have hr_cont : ContinuousAt r 0 := (hr_diffOn.differentiableAt (Metric.ball_mem_nhds 0 hρ)).continuousAt
  have ht : Tendsto r (𝓝[≠] 0) (𝓝 0) := by
    have hlim : Tendsto r (𝓝[≠] 0) (𝓝 (r 0)) := hr_cont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hr0] at hlim
  refine ht.congr' ?_
  filter_upwards [sigmaNormProd_ne_zero_eventually hτ hq_eq 0] with z hz
  rw [hr_eq z hz]; ring

theorem tendsto_z_sq_mul_sigmaP {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    Tendsto (fun z => z ^ 2 * sigmaP q z) (𝓝[≠] 0) (𝓝 1) := by
  have h1 := tendsto_sigmaP_sub_inv_sq hτ hq_eq
  have h2 : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  refine (by simpa using tendsto_const_nhds.add (h2.mul h1) :
    Tendsto (fun z : ℂ => 1 + z ^ 2 * (sigmaP q z - (z ^ 2)⁻¹)) (𝓝[≠] 0) (𝓝 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  field_simp [hz']; ring

theorem tendsto_deriv_sigmaP_add_two_inv_cube {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    Tendsto (fun z => deriv (sigmaP q) z + 2 * (z ^ 3)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  obtain ⟨r, ρ, hρ, hr_diffOn, _, hdr0, hr_eq⟩ := sigmaP_laurent_at_zero hq
  have hdr_diff0 : DifferentiableAt ℂ (deriv r) 0 :=
    (hr_diffOn.deriv Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds 0 hρ)
  have ht : Tendsto (deriv r) (𝓝[≠] 0) (𝓝 0) := by
    have hlim : Tendsto (deriv r) (𝓝[≠] 0) (𝓝 (deriv r 0)) :=
      hdr_diff0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hdr0] at hlim
  refine ht.congr' ?_
  have hball_ev : ∀ᶠ z in 𝓝[≠] 0, z ∈ Metric.ball (0 : ℂ) ρ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hρ)
  filter_upwards [hball_ev, sigmaNormProd_ne_zero_eventually hτ hq_eq 0, self_mem_nhdsWithin]
    with z hz_ball hσz hz_ne
  have hz_ne' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz_ne
  have hopen_σ : IsOpen {w : ℂ | sigmaNormProd q w ≠ 0} :=
    isOpen_ne.preimage (differentiable_sigmaNormProd hq).continuous
  have heq_ev : sigmaP q =ᶠ[𝓝 z] fun w => (w ^ 2)⁻¹ + r w := by
    filter_upwards [hopen_σ.mem_nhds hσz] with w hw; exact hr_eq w hw
  have hrz : DifferentiableAt ℂ r z := hr_diffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)
  have hinv_d : HasDerivAt (fun w : ℂ => (w ^ 2)⁻¹) (-2 * (z ^ 3)⁻¹) z := by
    have hp : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    convert hp.inv (pow_ne_zero 2 hz_ne') using 1
    field_simp [hz_ne']
  have hsum_d : HasDerivAt (fun w : ℂ => (w ^ 2)⁻¹ + r w) (-2 * (z ^ 3)⁻¹ + deriv r z) z :=
    hinv_d.add hrz.hasDerivAt
  rw [heq_ev.deriv_eq, hsum_d.deriv]; ring

theorem tendsto_z_cube_mul_sigmaY {τ q : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    Tendsto (fun z => z ^ 3 * sigmaY q z) (𝓝[≠] 0) (𝓝 1) := by
  have h1 := tendsto_deriv_sigmaP_add_two_inv_cube hτ hq_eq
  have h2 : Tendsto (fun z : ℂ => z ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 3).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  refine (by simpa using tendsto_const_nhds.add ((h2.mul h1).const_mul (-(1 / 2 : ℂ))) :
    Tendsto (fun z : ℂ => 1 + (-(1 / 2 : ℂ)) * (z ^ 3 * (deriv (sigmaP q) z + 2 * (z ^ 3)⁻¹)))
      (𝓝[≠] 0) (𝓝 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [sigmaY]
  have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  field_simp [hz']; ring

/-! ## 4. Pair identity `sigma_pair_eq_sigmaP_sub` -/

/-- **Pair identity for `sigmaP q`**: for all `z, w ∉ Λ_τ`,
`σ(z - w) σ(z + w) / (σ(z)² σ(w)²) = sigmaP q w - sigmaP q z`. -/
theorem sigma_pair_eq_sigmaP_sub {τ q z w : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hz : ¬ InLattice τ z) (hw : ¬ InLattice τ w) :
    sigmaNormProd q (z - w) * sigmaNormProd q (z + w) /
        (sigmaNormProd q z ^ 2 * sigmaNormProd q w ^ 2) =
      sigmaP q w - sigmaP q z := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have hσ := differentiable_sigmaNormProd hq
  have hσw_ne : sigmaNormProd q w ≠ 0 := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hw
  let pair : ℂ → ℂ := fun u =>
    sigmaNormProd q (u - w) * sigmaNormProd q (u + w) /
      (sigmaNormProd q u ^ 2 * sigmaNormProd q w ^ 2)
  let F : ℂ → ℂ := fun u => pair u + sigmaP q u
  have hpair_1 : ∀ u, pair (u + 1) = pair u := fun u => by
    simp only [pair]
    rw [show u + 1 - w = (u - w) + 1 by ring, show u + 1 + w = (u + w) + 1 by ring,
      sigmaNormProd_add_one, sigmaNormProd_add_one, sigmaNormProd_add_one]
    ring
  have hpair_τ : ∀ u, pair (u + τ) = pair u := fun u => by
    simp only [pair]
    rw [show u + τ - w = (u - w) + τ by ring, show u + τ + w = (u + w) + τ by ring,
      sigmaNormProd_add_tau hτ hq_eq, sigmaNormProd_add_tau hτ hq_eq, sigmaNormProd_add_tau hτ hq_eq]
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u - w) -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u + w) -
          (Real.pi : ℂ) * Complex.I * τ) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * u -
          (Real.pi : ℂ) * Complex.I * τ) ^ 2 := by
      rw [sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hE : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * u -
        (Real.pi : ℂ) * Complex.I * τ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
    have hnum : (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u - w) -
            (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (u - w)) *
          (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u + w) -
            (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (u + w)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * u -
            (Real.pi : ℂ) * Complex.I * τ) ^ 2 *
          (sigmaNormProd q (u - w) * sigmaNormProd q (u + w)) := by
      linear_combination (sigmaNormProd q (u - w) * sigmaNormProd q (u + w)) * hexp
    have hden : (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * u -
            (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q u) ^ 2 *
          sigmaNormProd q w ^ 2 =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * u -
            (Real.pi : ℂ) * Complex.I * τ) ^ 2 *
          (sigmaNormProd q u ^ 2 * sigmaNormProd q w ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hE]
  have hF_1 : ∀ u, F (u + 1) = F u := fun u => by simp only [F, hpair_1, sigmaP_add_one hq]
  have hF_τ : ∀ u, F (u + τ) = F u := fun u => by simp only [F, hpair_τ, sigmaP_add_tau hτ hq_eq]
  obtain ⟨g, hg_diff, _, hσ_eq, _⟩ := sigma_even_factorization hq
  let N : ℂ → ℂ := fun u =>
    sigmaNormProd q (u - w) * sigmaNormProd q (u + w) +
      sigmaNormProd q w ^ 2 * (1 + u ^ 2 * g u) ^ 2
  have hN_diff : Differentiable ℂ N :=
    ((hσ.comp (differentiable_id.sub_const w)).mul (hσ.comp (differentiable_id.add_const w))).add
      ((differentiable_const (sigmaNormProd q w ^ 2)).mul
        (((differentiable_const (1 : ℂ)).add ((differentiable_id.pow 2).mul hg_diff)).pow 2))
  have hN0 : N 0 = 0 := by
    simp only [N, zero_sub, zero_add, sigmaNormProd_neg, zero_pow two_ne_zero, zero_mul, add_zero]
    ring
  have hdN0 : deriv N 0 = 0 := by
    have h1 : HasDerivAt (fun u => sigmaNormProd q (u - w)) (deriv (sigmaNormProd q) (-w)) 0 := by
      have h0 : HasDerivAt (sigmaNormProd q) (deriv (sigmaNormProd q) (0 - w)) (0 - w) :=
        (hσ (0 - w)).hasDerivAt
      have hc := h0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).sub_const w)
      simpa only [Function.comp_def, id_eq, zero_sub, mul_one] using hc
    have h2 : HasDerivAt (fun u => sigmaNormProd q (u + w)) (deriv (sigmaNormProd q) w) 0 := by
      have h0 : HasDerivAt (sigmaNormProd q) (deriv (sigmaNormProd q) (0 + w)) (0 + w) :=
        (hσ (0 + w)).hasDerivAt
      have hc := h0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const w)
      simpa only [Function.comp_def, id_eq, zero_add, mul_one] using hc
    have h3 : HasDerivAt (fun u => 1 + u ^ 2 * g u) 0 0 := by
      have hp : HasDerivAt (fun u : ℂ => u ^ 2) 0 0 := by
        convert hasDerivAt_pow 2 (0 : ℂ) using 1; simp
      convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add (hp.mul (hg_diff 0).hasDerivAt) using 1; simp
    have h4 : HasDerivAt (fun u => sigmaNormProd q w ^ 2 * (1 + u ^ 2 * g u) ^ 2) 0 0 := by
      have hsq : HasDerivAt (fun u => (1 + u ^ 2 * g u) ^ 2) 0 0 := by
        have hm := h3.mul h3
        have hfn : ((fun u => 1 + u ^ 2 * g u) * (fun u => 1 + u ^ 2 * g u)) =
            fun u => (1 + u ^ 2 * g u) ^ 2 := by funext u; simp [pow_two]
        rw [hfn] at hm
        simpa using hm
      convert hsq.const_mul (sigmaNormProd q w ^ 2) using 1; simp
    have hd : HasDerivAt N
        ((deriv (sigmaNormProd q) (-w) * sigmaNormProd q (0 + w) +
          sigmaNormProd q (0 - w) * deriv (sigmaNormProd q) w) + 0) 0 :=
      (h1.mul h2).add h4
    rw [hd.deriv, zero_sub, zero_add, sigmaNormProd_neg, sigmaNormProd_deriv_neg hq]
    ring
  obtain ⟨N₁, hN₁_diff, hN₁_eq, hN₁_0⟩ := exists_entire_eq_mul_id hN_diff hN0
  obtain ⟨M, hM_diff, hM_eq, _⟩ := exists_entire_eq_mul_id hN₁_diff (hN₁_0.trans hdN0)
  let c₀ : ℂ := M 0 / sigmaNormProd q w ^ 2
  have hpair_lim : Tendsto (fun u => pair u + (u ^ 2)⁻¹) (𝓝[≠] 0) (𝓝 c₀) := by
    have hnum : Tendsto M (𝓝[≠] 0) (𝓝 (M 0)) :=
      (hM_diff 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun u => (1 + u ^ 2 * g u) ^ 2 * sigmaNormProd q w ^ 2) (𝓝[≠] 0)
        (𝓝 (sigmaNormProd q w ^ 2)) := by
      have hc : Continuous (fun u => (1 + u ^ 2 * g u) ^ 2 * sigmaNormProd q w ^ 2) :=
        (((continuous_const.add ((continuous_pow 2).mul hg_diff.continuous)).pow 2).mul
          continuous_const)
      simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    refine (hnum.div hden (pow_ne_zero 2 hσw_ne)).congr' ?_
    filter_upwards [sigmaNormProd_ne_zero_eventually hτ hq_eq 0, self_mem_nhdsWithin] with u hσu hu
    have hfac : sigmaNormProd q u = u * (1 + u ^ 2 * g u) := by rw [hσ_eq u]; ring
    have hu_ne : 1 + u ^ 2 * g u ≠ 0 := fun h0 => hσu (by rw [hfac, h0, mul_zero])
    have hNu : N u = u ^ 2 * M u := by rw [hN₁_eq u, hM_eq u]; ring
    have hu' : u ≠ 0 := Set.mem_compl_singleton_iff.mp hu
    simp only [pair]; rw [hfac]
    have hgoal : (sigmaNormProd q (u - w) * sigmaNormProd q (u + w)) /
          ((u * (1 + u ^ 2 * g u)) ^ 2 * sigmaNormProd q w ^ 2) + (u ^ 2)⁻¹ =
        N u / (u ^ 2 * ((1 + u ^ 2 * g u) ^ 2 * sigmaNormProd q w ^ 2)) := by
      simp only [N]; field_simp [hu', hu_ne, hσw_ne]
    dsimp only [Pi.div_apply]
    rw [hgoal, hNu]; field_simp [hu', hu_ne, hσw_ne]
  have hF_lim0 : Tendsto F (𝓝[≠] 0) (𝓝 c₀) := by
    simpa [add_zero] using (hpair_lim.add (tendsto_sigmaP_sub_inv_sq hτ hq_eq)).congr
      fun u => by simp only [F]; ring
  classical
  let H : ℂ → ℂ := fun u => if InLattice τ u then c₀ else F u
  have hH_pos : ∀ {u}, InLattice τ u → H u = c₀ := fun hu => by simp [H, hu]
  have hH_neg : ∀ {u}, ¬ InLattice τ u → H u = F u := fun hu => by simp [H, hu]
  have hH_1 : ∀ u, H (u + 1) = H u := fun u => by
    by_cases hu : InLattice τ u
    · rw [hH_pos (InLattice.add_one_iff.mpr hu), hH_pos hu]
    · rw [hH_neg (mt InLattice.add_one_iff.mp hu), hH_neg hu, hF_1 u]
  have hH_τ : ∀ u, H (u + τ) = H u := fun u => by
    by_cases hu : InLattice τ u
    · rw [hH_pos (InLattice.add_tau_iff.mpr hu), hH_pos hu]
    · rw [hH_neg (mt InLattice.add_tau_iff.mp hu), hH_neg hu, hF_τ u]
  have hF_diffAt : ∀ u, ¬ InLattice τ u → DifferentiableAt ℂ F u := fun u hnot => by
    have hσu := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hnot
    exact (((hσ.comp (differentiable_id.sub_const w) u).mul
      (hσ.comp (differentiable_id.add_const w) u)).div
      (((hσ u).pow 2).mul (differentiableAt_const _))
      (mul_ne_zero (pow_ne_zero 2 hσu) (pow_ne_zero 2 hσw_ne))).add
      (sigmaP_differentiableAt hτ hq_eq hnot)
  have hH_diff : Differentiable ℂ H := by
    intro u₀
    by_cases hu₀ : InLattice τ u₀
    · rcases hu₀ with ⟨m, n, hmn⟩
      have hlat_ev : ∀ᶠ u in 𝓝[≠] u₀, ¬ InLattice τ u := by
        simpa using not_inLattice_shift_eventually hτ hq_eq 0 u₀
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hlat_ev
      have hcont : ContinuousAt H u₀ := by
        rw [continuousAt_iff_punctured_nhds, hH_pos ⟨m, n, hmn⟩]
        have htend : Tendsto (fun u => u - ((m : ℂ) + (n : ℂ) * τ)) (𝓝[≠] u₀) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h : Tendsto (fun u : ℂ => u - ((m : ℂ) + (n : ℂ) * τ)) (𝓝[≠] u₀)
                (𝓝 (u₀ - ((m : ℂ) + (n : ℂ) * τ))) :=
              ((continuous_id.sub continuous_const).tendsto u₀).mono_left nhdsWithin_le_nhds
            have h0 : u₀ - ((m : ℂ) + (n : ℂ) * τ) = 0 := by rw [hmn, sub_self]
            rwa [h0] at h
          · filter_upwards [self_mem_nhdsWithin] with u hu
            intro hsub
            rw [Set.mem_singleton_iff] at hsub
            exact Set.mem_compl_singleton_iff.mp hu (by linear_combination hsub - hmn)
        refine (hF_lim0.comp htend).congr' ?_
        filter_upwards [hlat_ev] with u hu
        dsimp only [Function.comp_def]
        rw [hH_neg hu,
          ← periodic_add_lattice hF_1 hF_τ m n (u - ((m : ℂ) + (n : ℂ) * τ)), sub_add_cancel]
      have hdiff_on : DifferentiableOn ℂ H (Metric.ball u₀ ρ \ {u₀}) := by
        intro u hu
        have hnot : ¬ InLattice τ u := hball ⟨hu.1, hu.2⟩
        have heq : H =ᶠ[𝓝 u] F :=
          Filter.eventually_of_mem ((isOpen_not_inLattice hτ hq_eq).mem_nhds hnot)
            fun _ hv => hH_neg hv
        exact ((hF_diffAt u hnot).congr_of_eventuallyEq heq).differentiableWithinAt
      have hbn : Metric.ball u₀ ρ ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ hρ
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hbn).mp
        ⟨hdiff_on, hcont⟩).differentiableAt hbn
    · have heq : H =ᶠ[𝓝 u₀] F :=
        Filter.eventually_of_mem ((isOpen_not_inLattice hτ hq_eq).mem_nhds hu₀)
          fun _ hv => hH_neg hv
      exact (hF_diffAt u₀ hu₀).congr_of_eventuallyEq heq
  have heq : H z = H w := eq_const_of_doubly_periodic hτ hH_diff hH_1 hH_τ z w
  rw [hH_neg hz, hH_neg hw] at heq
  have hpw : pair w = 0 := by simp [pair, sub_self, sigmaNormProd_zero]
  simp only [F, hpw, zero_add] at heq
  linear_combination heq

/-! ## 5. Duplication-ratio identity `two_P`: `σ(2z) / σ(z)⁴ = -deriv (sigmaP q) z` -/

theorem sigma_two_eq_neg_deriv_sigmaP {τ q z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hz : ¬ InLattice τ z) :
    sigmaNormProd q (2 * z) / sigmaNormProd q z ^ 4 = -deriv (sigmaP q) z := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have hσ := differentiable_sigmaNormProd hq
  have hσz : sigmaNormProd q z ≠ 0 := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hz
  have hopen : IsOpen {w : ℂ | ¬ InLattice τ w} := isOpen_not_inLattice hτ hq_eq
  let lhs : ℂ → ℂ := fun w =>
    sigmaNormProd q (z - w) * sigmaNormProd q (z + w) /
      (sigmaNormProd q z ^ 2 * sigmaNormProd q w ^ 2)
  let rhs : ℂ → ℂ := fun w => sigmaP q w - sigmaP q z
  have heq_ev : lhs =ᶠ[𝓝 z] rhs := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact sigma_pair_eq_sigmaP_sub hτ hq_eq hz hw
  have hL : HasDerivAt lhs (-(sigmaNormProd q (2 * z) / sigmaNormProd q z ^ 4)) z := by
    have h1 : HasDerivAt (fun w => sigmaNormProd q (z - w)) (-1) z := by
      have h0 : HasDerivAt (sigmaNormProd q) (deriv (sigmaNormProd q) (z - z)) (z - z) :=
        (hσ (z - z)).hasDerivAt
      have hc : HasDerivAt (fun w => sigmaNormProd q (z - w))
          (deriv (sigmaNormProd q) (z - z) * (0 - 1)) z :=
        h0.comp z ((hasDerivAt_const z z).sub (hasDerivAt_id z))
      have hd : deriv (sigmaNormProd q) (z - z) = 1 := by rw [sub_self, deriv_sigmaNormProd_zero hq]
      rw [hd] at hc
      simpa only [one_mul, zero_sub] using hc
    have h2 : HasDerivAt (fun w => sigmaNormProd q (z + w)) (deriv (sigmaNormProd q) (2 * z)) z := by
      have h0 : HasDerivAt (sigmaNormProd q) (deriv (sigmaNormProd q) (z + z)) (z + z) :=
        (hσ (z + z)).hasDerivAt
      have hc : HasDerivAt (fun w => sigmaNormProd q (z + w))
          (deriv (sigmaNormProd q) (z + z) * 1) z :=
        h0.comp z ((hasDerivAt_id z).const_add z)
      simpa only [two_mul, mul_one] using hc
    have hnum : HasDerivAt (fun w => sigmaNormProd q (z - w) * sigmaNormProd q (z + w))
        (-sigmaNormProd q (2 * z)) z := by
      convert h1.mul h2 using 1; simp [sub_self, sigmaNormProd_zero, two_mul]
    have hden : HasDerivAt (fun w => sigmaNormProd q z ^ 2 * sigmaNormProd q w ^ 2)
        (sigmaNormProd q z ^ 2 * (2 * sigmaNormProd q z * deriv (sigmaNormProd q) z)) z := by
      have hp : HasDerivAt (fun w => sigmaNormProd q w ^ 2)
          (2 * sigmaNormProd q z * deriv (sigmaNormProd q) z) z := by
        convert (hσ z).hasDerivAt.pow 2 using 1; ring
      exact hp.const_mul (sigmaNormProd q z ^ 2)
    have hdiv := hnum.div hden (mul_ne_zero (pow_ne_zero 2 hσz) (pow_ne_zero 2 hσz))
    convert hdiv using 1
    simp only [sub_self, sigmaNormProd_zero, zero_mul]
    field_simp [hσz]; ring
  have hR : HasDerivAt rhs (deriv (sigmaP q) z) z :=
    (sigmaP_differentiableAt hτ hq_eq hz).hasDerivAt.sub_const (sigmaP q z)
  have hunq := (hL.congr_of_eventuallyEq heq_ev.symm).unique hR
  linear_combination -hunq

theorem sigma_two_eq_two_sigmaY {τ q z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hz : ¬ InLattice τ z) :
    sigmaNormProd q (2 * z) / sigmaNormProd q z ^ 4 = 2 * sigmaY q z := by
  rw [sigma_two_eq_neg_deriv_sigmaP hτ hq_eq hz, sigmaY]; ring

/-! ## 6. Three-point Frobenius–Stickelberger identity via Liouville in `zZ` -/

private lemma sigma_three_point_generic_pole {τ q zP zQ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hP : ¬ InLattice τ zP) (hQ : ¬ InLattice τ zQ)
    (hPQ : ¬ InLattice τ (zP + zQ)) (hPmQ : ¬ InLattice τ (zP - zQ))
    (h2P : ¬ InLattice τ (2 * zP)) :
    let x := sigmaP q
    let y := sigmaY q
    let L : ℂ → ℂ := fun z =>
      sigmaNormProd q (zP + zQ + z) * sigmaNormProd q zP *
        sigmaNormProd q zQ * sigmaNormProd q z /
      (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) * sigmaNormProd q (zQ + z))
    let R : ℂ → ℂ := fun z =>
      ((x zQ - x zP) * (y z - y zP) - (x z - x zP) * (y zQ - y zP)) /
      ((x zQ - x zP) * (x z - x zP) * (x z - x zQ))
    (∃ l₁, Tendsto (fun z => R z - L z) (𝓝[≠] zP) (𝓝 l₁)) ∧
    (∃ l₂, Tendsto (fun z => R z - L z) (𝓝[≠] (-zP)) (𝓝 l₂)) := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have hσ := differentiable_sigmaNormProd hq
  have hσP := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hP
  have hσQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hQ
  have hσPQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hPQ
  have hσPmQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hPmQ
  have hσ2P := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr h2P
  have hQmP_ne : sigmaP q zQ - sigmaP q zP ≠ 0 := by
    rw [← sigma_pair_eq_sigmaP_sub hτ hq_eq hP hQ]
    exact div_ne_zero (mul_ne_zero hσPmQ hσPQ) (mul_ne_zero (pow_ne_zero 2 hσP) (pow_ne_zero 2 hσQ))
  have hyP_ne : sigmaY q zP ≠ 0 := by
    have h2 := sigma_two_eq_two_sigmaY hτ hq_eq hP
    intro hy0; rw [hy0, mul_zero] at h2
    exact div_ne_zero hσ2P (pow_ne_zero 4 hσP) h2
  have hdxP_ne : deriv (sigmaP q) zP ≠ 0 := by
    have : deriv (sigmaP q) zP = -2 * sigmaY q zP := by simp only [sigmaY]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hyP_ne
  have hmP : ¬ InLattice τ (-zP) := fun h => hP (InLattice.neg_iff.mp h)
  have hPmP_eq : sigmaP q (-zP) = sigmaP q zP := sigmaP_neg hq zP
  have hymP_eq : sigmaY q (-zP) = -sigmaY q zP :=
    sigmaY_neg hq (sigmaP_differentiableAt hτ hq_eq hmP)
  have hdxmP : deriv (sigmaP q) (-zP) = 2 * sigmaY q zP := by
    rw [deriv_sigmaP_neg hq (sigmaP_differentiableAt hτ hq_eq hmP)]; simp only [sigmaY]; ring
  have hdxmP_ne : deriv (sigmaP q) (-zP) ≠ 0 := by
    rw [hdxmP]; exact mul_ne_zero (by norm_num) hyP_ne
  dsimp only
  constructor
  · -- Removable singularity at z = zP
    have hL_cont : ContinuousAt (fun z =>
        sigmaNormProd q (zP + zQ + z) * sigmaNormProd q zP *
          sigmaNormProd q zQ * sigmaNormProd q z /
        (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) * sigmaNormProd q (zQ + z))) zP := by
      have hden_ne : sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + zP) *
          sigmaNormProd q (zQ + zP) ≠ 0 := by
        rw [show zP + zP = 2 * zP by ring, show zQ + zP = zP + zQ by ring]
        exact mul_ne_zero (mul_ne_zero hσPQ hσ2P) hσPQ
      exact ((((hσ.continuous.comp (continuous_const.add continuous_id)).mul continuous_const).mul
        continuous_const).mul hσ.continuous).continuousAt.div
        (((continuous_const.mul (hσ.continuous.comp (continuous_const.add continuous_id))).mul
          (hσ.continuous.comp (continuous_const.add continuous_id))).continuousAt) hden_ne
    have h1 : Tendsto (fun z => slope (sigmaY q) zP z /
        (slope (sigmaP q) zP z * (sigmaP q z - sigmaP q zQ))) (𝓝[≠] zP)
        (𝓝 (deriv (sigmaY q) zP / (deriv (sigmaP q) zP * (sigmaP q zP - sigmaP q zQ)))) :=
      (hasDerivAt_iff_tendsto_slope.mp (sigmaY_differentiableAt hτ hq_eq hP).hasDerivAt).div
        ((hasDerivAt_iff_tendsto_slope.mp (sigmaP_differentiableAt hτ hq_eq hP).hasDerivAt).mul
          (((sigmaP_differentiableAt hτ hq_eq hP).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := sigmaP q zQ))))
        (mul_ne_zero hdxP_ne (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hQmP_ne))))
    have h2 : Tendsto (fun z => (sigmaY q zQ - sigmaY q zP) /
        ((sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zQ))) (𝓝[≠] zP)
        (𝓝 ((sigmaY q zQ - sigmaY q zP) /
          ((sigmaP q zQ - sigmaP q zP) * (sigmaP q zP - sigmaP q zQ)))) :=
      (tendsto_const_nhds (x := sigmaY q zQ - sigmaY q zP)).div
        ((tendsto_const_nhds (x := sigmaP q zQ - sigmaP q zP)).mul
          (((sigmaP_differentiableAt hτ hq_eq hP).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := sigmaP q zQ))))
        (mul_ne_zero hQmP_ne (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hQmP_ne))))
    have hR_lim : Tendsto (fun z =>
        ((sigmaP q zQ - sigmaP q zP) * (sigmaY q z - sigmaY q zP) -
          (sigmaP q z - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP)) /
        ((sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
          (sigmaP q z - sigmaP q zQ))) (𝓝[≠] zP)
        (𝓝 (deriv (sigmaY q) zP / (deriv (sigmaP q) zP * (sigmaP q zP - sigmaP q zQ)) -
          (sigmaY q zQ - sigmaY q zP) /
            ((sigmaP q zQ - sigmaP q zP) * (sigmaP q zP - sigmaP q zQ)))) := by
      refine (h1.sub h2).congr' ?_
      have hP_ev : ∀ᶠ z in 𝓝[≠] zP, ¬ InLattice τ (z - zP) := by
        simpa [sub_eq_add_neg] using not_inLattice_shift_eventually hτ hq_eq (-zP) zP
      have hQ_ev : ∀ᶠ z in 𝓝[≠] zP, ¬ InLattice τ (z - zQ) := by
        simpa [sub_eq_add_neg] using not_inLattice_shift_eventually hτ hq_eq (-zQ) zP
      have hPP_ev : ∀ᶠ z in 𝓝[≠] zP, ¬ InLattice τ (z + zP) :=
        not_inLattice_shift_eventually hτ hq_eq zP zP
      have hQP_ev : ∀ᶠ z in 𝓝[≠] zP, ¬ InLattice τ (z + zQ) :=
        not_inLattice_shift_eventually hτ hq_eq zQ zP
      have hnot_ev : ∀ᶠ z in 𝓝[≠] zP, ¬ InLattice τ z :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_not_inLattice hτ hq_eq).mem_nhds hP)
      filter_upwards [self_mem_nhdsWithin, hnot_ev, hP_ev, hPP_ev, hQ_ev, hQP_ev]
        with z hz hnz hzmP hzpP hzmQ hzpQ
      have hxP_ne : sigmaP q z - sigmaP q zP ≠ 0 := by
        rw [show sigmaP q z - sigmaP q zP = -(sigmaP q zP - sigmaP q z) by ring,
          ← sigma_pair_eq_sigmaP_sub hτ hq_eq hnz hP]
        exact neg_ne_zero.mpr (div_ne_zero
          (mul_ne_zero ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzmP)
            ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzpP))
          (mul_ne_zero (pow_ne_zero 2 ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hnz))
            (pow_ne_zero 2 hσP)))
      have hxQ_ne : sigmaP q z - sigmaP q zQ ≠ 0 := by
        rw [show sigmaP q z - sigmaP q zQ = -(sigmaP q zQ - sigmaP q z) by ring,
          ← sigma_pair_eq_sigmaP_sub hτ hq_eq hnz hQ]
        exact neg_ne_zero.mpr (div_ne_zero
          (mul_ne_zero ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzmQ)
            ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzpQ))
          (mul_ne_zero (pow_ne_zero 2 ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hnz))
            (pow_ne_zero 2 hσQ)))
      have hsub : z - zP ≠ 0 := sub_ne_zero.mpr hz
      rw [slope_def_field, slope_def_field]
      field_simp [hsub, hxP_ne, hxQ_ne, hQmP_ne]
    exact ⟨_, hR_lim.sub (hL_cont.tendsto.mono_left nhdsWithin_le_nhds)⟩
  · -- Matching simple-pole residues at z = -zP
    have hopen : IsOpen {w : ℂ | ¬ InLattice τ w} := isOpen_not_inLattice hτ hq_eq
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (-zP) hmP
    have hFR_on : DifferentiableOn ℂ (fun z =>
        (sigmaP q zQ - sigmaP q zP) * (sigmaY q z - sigmaY q zP) -
        (sigmaP q z - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP)) (Metric.ball (-zP) r) :=
      fun w hw => (((differentiableAt_const _).mul
        ((sigmaY_differentiableAt hτ hq_eq (hball hw)).sub (differentiableAt_const _))).sub
        (((sigmaP_differentiableAt hτ hq_eq (hball hw)).sub (differentiableAt_const _)).mul
          (differentiableAt_const _))).differentiableWithinAt
    have hGR_on : DifferentiableOn ℂ (fun z =>
        (sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
        (sigmaP q z - sigmaP q zQ)) (Metric.ball (-zP) r) :=
      fun w hw => (((differentiableAt_const _).mul
        ((sigmaP_differentiableAt hτ hq_eq (hball hw)).sub (differentiableAt_const _))).mul
        ((sigmaP_differentiableAt hτ hq_eq (hball hw)).sub
          (differentiableAt_const _))).differentiableWithinAt
    have hFL_on : DifferentiableOn ℂ (fun z =>
        sigmaNormProd q (zP + zQ + z) * sigmaNormProd q zP *
          sigmaNormProd q zQ * sigmaNormProd q z) (Metric.ball (-zP) r) :=
      fun w _ => (((((hσ.comp (differentiable_id.const_add (zP + zQ)) w).mul
        (differentiableAt_const _)).mul (differentiableAt_const _)).mul (hσ w))).differentiableWithinAt
    have hGL_on : DifferentiableOn ℂ (fun z =>
        sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) *
          sigmaNormProd q (zQ + z)) (Metric.ball (-zP) r) :=
      fun w _ => (((differentiableAt_const _).mul
        (hσ.comp (differentiable_id.const_add zP) w)).mul
        (hσ.comp (differentiable_id.const_add zQ) w)).differentiableWithinAt
    have hGR0 : (sigmaP q zQ - sigmaP q zP) * (sigmaP q (-zP) - sigmaP q zP) *
        (sigmaP q (-zP) - sigmaP q zQ) = 0 := by simp [hPmP_eq]
    have hdGR : deriv (fun z =>
        (sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
        (sigmaP q z - sigmaP q zQ)) (-zP) =
        (sigmaP q zQ - sigmaP q zP) * (2 * sigmaY q zP) * (sigmaP q zP - sigmaP q zQ) := by
      have hp := (sigmaP_differentiableAt hτ hq_eq hmP).hasDerivAt
      have hd : HasDerivAt (fun z =>
          (sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
          (sigmaP q z - sigmaP q zQ))
          ((sigmaP q zQ - sigmaP q zP) * deriv (sigmaP q) (-zP) *
            (sigmaP q (-zP) - sigmaP q zQ) +
            (sigmaP q zQ - sigmaP q zP) * (sigmaP q (-zP) - sigmaP q zP) *
            deriv (sigmaP q) (-zP)) (-zP) :=
        ((hp.sub_const (sigmaP q zP)).const_mul (sigmaP q zQ - sigmaP q zP)).mul
          (hp.sub_const (sigmaP q zQ))
      rw [hd.deriv, hPmP_eq, hdxmP]; ring
    have hdGR_ne : deriv (fun z =>
        (sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
        (sigmaP q z - sigmaP q zQ)) (-zP) ≠ 0 := by
      rw [hdGR]
      exact mul_ne_zero (mul_ne_zero hQmP_ne (mul_ne_zero (by norm_num) hyP_ne))
        (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hQmP_ne)))
    have hGL0 : sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + -zP) *
        sigmaNormProd q (zQ + -zP) = 0 := by simp [sigmaNormProd_zero]
    have hdGL : deriv (fun z =>
        sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) *
          sigmaNormProd q (zQ + z)) (-zP) =
        -(sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP - zQ)) := by
      have h1 : HasDerivAt (fun z => sigmaNormProd q (zP + z)) 1 (-zP) := by
        have h0 : HasDerivAt (sigmaNormProd q) (deriv (sigmaNormProd q) (zP + -zP)) (zP + -zP) :=
          (hσ (zP + -zP)).hasDerivAt
        have hc : HasDerivAt (fun z => sigmaNormProd q (zP + z))
            (deriv (sigmaNormProd q) (zP + -zP) * 1) (-zP) :=
          h0.comp (-zP) ((hasDerivAt_id (-zP)).const_add zP)
        simpa only [add_neg_cancel, deriv_sigmaNormProd_zero hq, mul_one] using hc
      have h2 : HasDerivAt (fun z => sigmaNormProd q (zQ + z))
          (deriv (sigmaNormProd q) (zQ + -zP)) (-zP) := by
        have h0 : HasDerivAt (sigmaNormProd q) (deriv (sigmaNormProd q) (zQ + -zP)) (zQ + -zP) :=
          (hσ (zQ + -zP)).hasDerivAt
        have hc : HasDerivAt (fun z => sigmaNormProd q (zQ + z))
            (deriv (sigmaNormProd q) (zQ + -zP) * 1) (-zP) :=
          h0.comp (-zP) ((hasDerivAt_id (-zP)).const_add zQ)
        simpa only [mul_one] using hc
      have hd : HasDerivAt (fun z =>
          sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) *
          sigmaNormProd q (zQ + z))
          (sigmaNormProd q (zP + zQ) * 1 * sigmaNormProd q (zQ + -zP) +
            sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + -zP) *
            deriv (sigmaNormProd q) (zQ + -zP)) (-zP) :=
        (h1.const_mul (sigmaNormProd q (zP + zQ))).mul h2
      rw [hd.deriv]
      rw [show zP + -zP = 0 by ring, sigmaNormProd_zero,
        show zQ + -zP = -(zP - zQ) by ring, sigmaNormProd_neg]
      ring
    have hdGL_ne : deriv (fun z =>
        sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) *
          sigmaNormProd q (zQ + z)) (-zP) ≠ 0 := by
      rw [hdGL]; exact neg_ne_zero.mpr (mul_ne_zero hσPQ hσPmQ)
    have hcR : ((sigmaP q zQ - sigmaP q zP) * (sigmaY q (-zP) - sigmaY q zP) -
        (sigmaP q (-zP) - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP)) /
        deriv (fun z => (sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
          (sigmaP q z - sigmaP q zQ)) (-zP) = (sigmaP q zQ - sigmaP q zP)⁻¹ := by
      rw [hdGR, hPmP_eq, hymP_eq]
      have hPmQ_ne : sigmaP q zP - sigmaP q zQ ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hQmP_ne))
      field_simp [hQmP_ne, hPmQ_ne, hyP_ne]; ring
    have hcL : (sigmaNormProd q (zP + zQ + -zP) * sigmaNormProd q zP *
        sigmaNormProd q zQ * sigmaNormProd q (-zP)) /
        deriv (fun z => sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) *
          sigmaNormProd q (zQ + z)) (-zP) = (sigmaP q zQ - sigmaP q zP)⁻¹ := by
      rw [hdGL, show zP + zQ + -zP = zQ by ring, sigmaNormProd_neg,
        ← sigma_pair_eq_sigmaP_sub hτ hq_eq hP hQ]
      field_simp [hσP, hσQ, hσPQ, hσPmQ]
    exact exists_tendsto_of_diff_at_simple_pole hr hFR_on hGR_on hFL_on hGL_on
      hGR0 hdGR_ne hGL0 hdGL_ne hcR hcL

/-- **Three-point Frobenius–Stickelberger identity** for `sigmaP q` and `sigmaY q`. -/
theorem sigma_three_point_eq {τ q zP zQ zZ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hP : ¬ InLattice τ zP) (hQ : ¬ InLattice τ zQ) (hZ : ¬ InLattice τ zZ)
    (hPQ : ¬ InLattice τ (zP + zQ)) (hPmQ : ¬ InLattice τ (zP - zQ))
    (hPZ : ¬ InLattice τ (zP + zZ)) (hPmZ : ¬ InLattice τ (zP - zZ))
    (hQZ : ¬ InLattice τ (zQ + zZ)) (hQmZ : ¬ InLattice τ (zQ - zZ))
    (h2P : ¬ InLattice τ (2 * zP)) (h2Q : ¬ InLattice τ (2 * zQ)) :
    sigmaNormProd q (zP + zQ + zZ) * sigmaNormProd q zP *
      sigmaNormProd q zQ * sigmaNormProd q zZ /
      (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + zZ) *
        sigmaNormProd q (zQ + zZ)) =
      ((sigmaP q zQ - sigmaP q zP) * (sigmaY q zZ - sigmaY q zP) -
        (sigmaP q zZ - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP)) /
      ((sigmaP q zQ - sigmaP q zP) * (sigmaP q zZ - sigmaP q zP) *
        (sigmaP q zZ - sigmaP q zQ)) := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have hσ := differentiable_sigmaNormProd hq
  have hσP := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hP
  have hσQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hQ
  have hσPQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hPQ
  have hσPmQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hPmQ
  have hQmP_ne : sigmaP q zQ - sigmaP q zP ≠ 0 := by
    rw [← sigma_pair_eq_sigmaP_sub hτ hq_eq hP hQ]
    exact div_ne_zero (mul_ne_zero hσPmQ hσPQ) (mul_ne_zero (pow_ne_zero 2 hσP) (pow_ne_zero 2 hσQ))
  let L : ℂ → ℂ := fun z =>
    sigmaNormProd q (zP + zQ + z) * sigmaNormProd q zP *
      sigmaNormProd q zQ * sigmaNormProd q z /
    (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) * sigmaNormProd q (zQ + z))
  let R : ℂ → ℂ := fun z =>
    ((sigmaP q zQ - sigmaP q zP) * (sigmaY q z - sigmaY q zP) -
      (sigmaP q z - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP)) /
    ((sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
      (sigmaP q z - sigmaP q zQ))
  let raw : ℂ → ℂ := fun z => R z - L z
  let bad : ℂ → Prop := fun z =>
    InLattice τ z ∨ InLattice τ (z + zP) ∨ InLattice τ (z - zP) ∨
      InLattice τ (z + zQ) ∨ InLattice τ (z - zQ)
  have hbad_1 : ∀ z, bad (z + 1) ↔ bad z := fun z => by
    simp only [bad, show z + 1 + zP = (z + zP) + 1 by ring,
      show z + 1 - zP = (z - zP) + 1 by ring, show z + 1 + zQ = (z + zQ) + 1 by ring,
      show z + 1 - zQ = (z - zQ) + 1 by ring, InLattice.add_one_iff]
  have hbad_τ : ∀ z, bad (z + τ) ↔ bad z := fun z => by
    simp only [bad, show z + τ + zP = (z + zP) + τ by ring,
      show z + τ - zP = (z - zP) + τ by ring, show z + τ + zQ = (z + zQ) + τ by ring,
      show z + τ - zQ = (z - zQ) + τ by ring, InLattice.add_tau_iff]
  have hL_1 : ∀ z, L (z + 1) = L z := fun z => by
    simp only [L, show zP + zQ + (z + 1) = (zP + zQ + z) + 1 by ring,
      show zP + (z + 1) = (zP + z) + 1 by ring, show zQ + (z + 1) = (zQ + z) + 1 by ring,
      sigmaNormProd_add_one]
    ring
  have hL_τ : ∀ z, L (z + τ) = L z := fun z => by
    simp only [L, show zP + zQ + (z + τ) = (zP + zQ + z) + τ by ring,
      show zP + (z + τ) = (zP + z) + τ by ring, show zQ + (z + τ) = (zQ + z) + τ by ring,
      sigmaNormProd_add_tau hτ hq_eq]
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zP + zQ + z) -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zP + z) -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zQ + z) -
          (Real.pi : ℂ) * Complex.I * τ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hE : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zP + z) -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zQ + z) -
          (Real.pi : ℂ) * Complex.I * τ) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hnum : (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zP + zQ + z) -
            (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (zP + zQ + z)) *
          sigmaNormProd q zP * sigmaNormProd q zQ *
          (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
            (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q z) =
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zP + z) -
            (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zQ + z) -
            (Real.pi : ℂ) * Complex.I * τ)) *
          (sigmaNormProd q (zP + zQ + z) * sigmaNormProd q zP *
            sigmaNormProd q zQ * sigmaNormProd q z) := by
      linear_combination (sigmaNormProd q (zP + zQ + z) * sigmaNormProd q zP *
        sigmaNormProd q zQ * sigmaNormProd q z) * hexp
    have hden : sigmaNormProd q (zP + zQ) *
          (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zP + z) -
            (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (zP + z)) *
          (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zQ + z) -
            (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (zQ + z)) =
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zP + z) -
            (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (zQ + z) -
            (Real.pi : ℂ) * Complex.I * τ)) *
          (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + z) *
            sigmaNormProd q (zQ + z)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hE]
  have hraw_1 : ∀ z, ¬ bad z → raw (z + 1) = raw z := fun z hnb => by
    have hnz : ¬ InLattice τ z := fun h => hnb (Or.inl h)
    simp only [raw, R, sigmaP_add_one hq, sigmaY_add_one hτ hq_eq z hnz, hL_1]
  have hraw_τ : ∀ z, ¬ bad z → raw (z + τ) = raw z := fun z hnb => by
    have hnz : ¬ InLattice τ z := fun h => hnb (Or.inl h)
    simp only [raw, R, sigmaP_add_tau hτ hq_eq, sigmaY_add_tau hτ hq_eq z hnz, hL_τ]
  have hraw_diff : ∀ z, ¬ bad z → DifferentiableAt ℂ raw z := fun z hnb => by
    have hnz : ¬ InLattice τ z := fun h => hnb (Or.inl h)
    have hzpP : ¬ InLattice τ (z + zP) := fun h => hnb (Or.inr (Or.inl h))
    have hzmP : ¬ InLattice τ (z - zP) := fun h => hnb (Or.inr (Or.inr (Or.inl h)))
    have hzpQ : ¬ InLattice τ (z + zQ) := fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hzmQ : ¬ InLattice τ (z - zQ) := fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hσz := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hnz
    have hxP_ne : sigmaP q z - sigmaP q zP ≠ 0 := by
      rw [show sigmaP q z - sigmaP q zP = -(sigmaP q zP - sigmaP q z) by ring,
        ← sigma_pair_eq_sigmaP_sub hτ hq_eq hnz hP]
      exact neg_ne_zero.mpr (div_ne_zero
        (mul_ne_zero ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzmP)
          ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzpP))
        (mul_ne_zero (pow_ne_zero 2 hσz) (pow_ne_zero 2 hσP)))
    have hxQ_ne : sigmaP q z - sigmaP q zQ ≠ 0 := by
      rw [show sigmaP q z - sigmaP q zQ = -(sigmaP q zQ - sigmaP q z) by ring,
        ← sigma_pair_eq_sigmaP_sub hτ hq_eq hnz hQ]
      exact neg_ne_zero.mpr (div_ne_zero
        (mul_ne_zero ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzmQ)
          ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hzpQ))
        (mul_ne_zero (pow_ne_zero 2 hσz) (pow_ne_zero 2 hσQ)))
    have hR_d : DifferentiableAt ℂ R z :=
      (((differentiableAt_const _).mul
        ((sigmaY_differentiableAt hτ hq_eq hnz).sub (differentiableAt_const _))).sub
        (((sigmaP_differentiableAt hτ hq_eq hnz).sub (differentiableAt_const _)).mul
          (differentiableAt_const _))).div
        (((differentiableAt_const _).mul
          ((sigmaP_differentiableAt hτ hq_eq hnz).sub (differentiableAt_const _))).mul
          ((sigmaP_differentiableAt hτ hq_eq hnz).sub (differentiableAt_const _)))
        (mul_ne_zero (mul_ne_zero hQmP_ne hxP_ne) hxQ_ne)
    have hL_d : DifferentiableAt ℂ L z :=
      (((((hσ.comp (differentiable_id.const_add (zP + zQ)) z).mul
        (differentiableAt_const _)).mul (differentiableAt_const _)).mul (hσ z))).div
        (((differentiableAt_const _).mul (hσ.comp (differentiable_id.const_add zP) z)).mul
          (hσ.comp (differentiable_id.const_add zQ) z))
        (mul_ne_zero
          (mul_ne_zero hσPQ ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr (by rwa [add_comm])))
          ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr (by rwa [add_comm])))
    exact hR_d.sub hL_d
  have hnb_ev : ∀ z₀, ∀ᶠ z in 𝓝[≠] z₀, ¬ bad z := fun z₀ => by
    filter_upwards [
      (by simpa using not_inLattice_shift_eventually hτ hq_eq 0 z₀ : ∀ᶠ z in 𝓝[≠] z₀, ¬ InLattice τ z),
      not_inLattice_shift_eventually hτ hq_eq zP z₀,
      (by simpa [sub_eq_add_neg] using not_inLattice_shift_eventually hτ hq_eq (-zP) z₀ :
        ∀ᶠ z in 𝓝[≠] z₀, ¬ InLattice τ (z - zP)),
      not_inLattice_shift_eventually hτ hq_eq zQ z₀,
      (by simpa [sub_eq_add_neg] using not_inLattice_shift_eventually hτ hq_eq (-zQ) z₀ :
        ∀ᶠ z in 𝓝[≠] z₀, ¬ InLattice τ (z - zQ))]
      with z h1 h2 h3 h4 h5
    rintro (h | h | h | h | h) <;> contradiction
  have hopen_nb : IsOpen {z : ℂ | ¬ bad z} := by
    have h1 := isOpen_not_inLattice hτ hq_eq
    have h2 : IsOpen {z : ℂ | ¬ InLattice τ (z + zP)} :=
      h1.preimage (continuous_id.add continuous_const)
    have h3 : IsOpen {z : ℂ | ¬ InLattice τ (z - zP)} :=
      h1.preimage (continuous_id.sub continuous_const)
    have h4 : IsOpen {z : ℂ | ¬ InLattice τ (z + zQ)} :=
      h1.preimage (continuous_id.add continuous_const)
    have h5 : IsOpen {z : ℂ | ¬ InLattice τ (z - zQ)} :=
      h1.preimage (continuous_id.sub continuous_const)
    convert h1.inter (h2.inter (h3.inter (h4.inter h5))) using 1
    ext z; simp [bad, not_or]
  have hraw_lim0 : Tendsto raw (𝓝[≠] 0) (𝓝 0) := by
    have hL0 : Tendsto L (𝓝[≠] 0) (𝓝 0) := by
      have hden_ne : sigmaNormProd q (zP + zQ) * sigmaNormProd q zP * sigmaNormProd q zQ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hσPQ hσP) hσQ
      have hc : ContinuousAt L 0 :=
        ((((hσ.continuous.comp (continuous_const.add continuous_id)).mul continuous_const).mul
          continuous_const).mul hσ.continuous).continuousAt.div
          (((continuous_const.mul (hσ.continuous.comp (continuous_const.add continuous_id))).mul
            (hσ.continuous.comp (continuous_const.add continuous_id))).continuousAt)
          (by simpa using hden_ne)
      have h0 : L 0 = 0 := by simp [L, sigmaNormProd_zero]
      have hlim : Tendsto L (𝓝[≠] 0) (𝓝 (L 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at hlim
    have hR0 : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
      have hz0 : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hx := tendsto_z_sq_mul_sigmaP hτ hq_eq
      have hy := tendsto_z_cube_mul_sigmaY hτ hq_eq
      have hnum : Tendsto (fun z : ℂ =>
          (sigmaP q zQ - sigmaP q zP) * (z * (z ^ 3 * sigmaY q z) - z ^ 4 * sigmaY q zP) -
          (z ^ 2 * (z ^ 2 * sigmaP q z) - z ^ 4 * sigmaP q zP) * (sigmaY q zQ - sigmaY q zP))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul ((hz0.mul hy).sub ((hz0.pow 4).mul tendsto_const_nhds))).sub
          ((((hz0.pow 2).mul hx).sub ((hz0.pow 4).mul tendsto_const_nhds)).mul tendsto_const_nhds)
      have hden : Tendsto (fun z : ℂ =>
          (sigmaP q zQ - sigmaP q zP) * (z ^ 2 * sigmaP q z - z ^ 2 * sigmaP q zP) *
          (z ^ 2 * sigmaP q z - z ^ 2 * sigmaP q zQ))
          (𝓝[≠] 0) (𝓝 (sigmaP q zQ - sigmaP q zP)) := by
        simpa using (tendsto_const_nhds.mul (hx.sub ((hz0.pow 2).mul tendsto_const_nhds))).mul
          (hx.sub ((hz0.pow 2).mul tendsto_const_nhds))
      have hd := hnum.div hden hQmP_ne
      rw [zero_div] at hd
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
      dsimp only [R, Pi.div_apply]
      rw [show (sigmaP q zQ - sigmaP q zP) * (z * (z ^ 3 * sigmaY q z) - z ^ 4 * sigmaY q zP) -
            (z ^ 2 * (z ^ 2 * sigmaP q z) - z ^ 4 * sigmaP q zP) * (sigmaY q zQ - sigmaY q zP) =
            z ^ 4 * ((sigmaP q zQ - sigmaP q zP) * (sigmaY q z - sigmaY q zP) -
              (sigmaP q z - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP)) by ring,
          show (sigmaP q zQ - sigmaP q zP) * (z ^ 2 * sigmaP q z - z ^ 2 * sigmaP q zP) *
            (z ^ 2 * sigmaP q z - z ^ 2 * sigmaP q zQ) =
            z ^ 4 * ((sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
              (sigmaP q z - sigmaP q zQ)) by ring,
          mul_div_mul_left _ _ (pow_ne_zero 4 hz')]
    simpa using hR0.sub hL0
  have hp_PQ := sigma_three_point_generic_pole hτ hq_eq hP hQ hPQ hPmQ h2P
  have hp_QP := sigma_three_point_generic_pole hτ hq_eq hQ hP
    (by rwa [add_comm])
    (by intro h; exact hPmQ (by rw [show zP - zQ = -(zQ - zP) by ring]; exact InLattice.neg h)) h2Q
  have hraw_swap : ∀ z, ((sigmaP q zP - sigmaP q zQ) * (sigmaY q z - sigmaY q zQ) -
      (sigmaP q z - sigmaP q zQ) * (sigmaY q zP - sigmaY q zQ)) /
      ((sigmaP q zP - sigmaP q zQ) * (sigmaP q z - sigmaP q zQ) * (sigmaP q z - sigmaP q zP)) -
      sigmaNormProd q (zQ + zP + z) * sigmaNormProd q zQ *
        sigmaNormProd q zP * sigmaNormProd q z /
      (sigmaNormProd q (zQ + zP) * sigmaNormProd q (zQ + z) * sigmaNormProd q (zP + z)) = raw z := by
    intro z; simp only [raw, R, L]
    refine congrArg₂ (· - ·) ?_ ?_
    · have hnum : (sigmaP q zP - sigmaP q zQ) * (sigmaY q z - sigmaY q zQ) -
          (sigmaP q z - sigmaP q zQ) * (sigmaY q zP - sigmaY q zQ) =
          -((sigmaP q zQ - sigmaP q zP) * (sigmaY q z - sigmaY q zP) -
            (sigmaP q z - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP)) := by ring
      have hden : (sigmaP q zP - sigmaP q zQ) * (sigmaP q z - sigmaP q zQ) *
          (sigmaP q z - sigmaP q zP) =
          -((sigmaP q zQ - sigmaP q zP) * (sigmaP q z - sigmaP q zP) *
            (sigmaP q z - sigmaP q zQ)) := by ring
      rw [hnum, hden, neg_div_neg_eq]
    · refine congrArg₂ (· / ·) ?_ ?_
      · rw [show zQ + zP + z = zP + zQ + z by ring]; ring
      · rw [show zQ + zP = zP + zQ by ring]; ring
  have hnb_1 : ∀ z, ¬ bad (z + 1) ↔ ¬ bad z := fun z => not_congr (hbad_1 z)
  have hnb_τ : ∀ z, ¬ bad (z + τ) ↔ ¬ bad z := fun z => not_congr (hbad_τ z)
  have hlim_shift : ∀ {a : ℂ}, (∃ l, Tendsto raw (𝓝[≠] a) (𝓝 l)) →
      ∀ (m n : ℤ), ∃ l, Tendsto raw (𝓝[≠] (a + ((m : ℂ) + (n : ℂ) * τ))) (𝓝 l) := by
    intro a ⟨l, hl⟩ m n
    refine ⟨l, ?_⟩
    have ht : Tendsto (fun u : ℂ => u - ((m : ℂ) + (n : ℂ) * τ))
        (𝓝[≠] (a + ((m : ℂ) + (n : ℂ) * τ))) (𝓝[≠] a) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℂ => u - ((m : ℂ) + (n : ℂ) * τ))
            (𝓝[≠] (a + ((m : ℂ) + (n : ℂ) * τ)))
            (𝓝 (a + ((m : ℂ) + (n : ℂ) * τ) - ((m : ℂ) + (n : ℂ) * τ))) :=
          ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
        rwa [add_sub_cancel_right] at h
      filter_upwards [self_mem_nhdsWithin] with u hu
      intro hsub
      rw [Set.mem_singleton_iff] at hsub
      exact Set.mem_compl_singleton_iff.mp hu (by linear_combination hsub)
    refine (hl.comp ht).congr' ?_
    filter_upwards [hnb_ev (a + ((m : ℂ) + (n : ℂ) * τ))] with u hu
    dsimp only [Function.comp_def]
    rw [show u - ((m : ℂ) + (n : ℂ) * τ) =
        u + (((-m : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * τ) by push_cast; ring]
    exact (periodic_add_lattice_on hnb_1 hnb_τ hraw_1 hraw_τ (-m) (-n) hu).2
  have hex_lim : ∀ z₀ : ℂ, ∃ l : ℂ, Tendsto raw (𝓝[≠] z₀) (𝓝 l) := by
    intro z₀
    by_cases hbad : bad z₀
    · rcases hbad with ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩
      · rw [show z₀ = 0 + ((m : ℂ) + (n : ℂ) * τ) by linear_combination hmn]
        exact hlim_shift ⟨0, hraw_lim0⟩ m n
      · rw [show z₀ = -zP + ((m : ℂ) + (n : ℂ) * τ) by linear_combination hmn]
        exact hlim_shift hp_PQ.2 m n
      · rw [show z₀ = zP + ((m : ℂ) + (n : ℂ) * τ) by linear_combination hmn]
        exact hlim_shift hp_PQ.1 m n
      · rw [show z₀ = -zQ + ((m : ℂ) + (n : ℂ) * τ) by linear_combination hmn]
        obtain ⟨l, hl⟩ := hp_QP.2
        exact hlim_shift ⟨l, hl.congr hraw_swap⟩ m n
      · rw [show z₀ = zQ + ((m : ℂ) + (n : ℂ) * τ) by linear_combination hmn]
        obtain ⟨l, hl⟩ := hp_QP.1
        exact hlim_shift ⟨l, hl.congr hraw_swap⟩ m n
    · exact ⟨raw z₀, (hraw_diff z₀ hbad).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  let H : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) raw
  have hH_eq_of_tendsto : ∀ {z l : ℂ}, Tendsto raw (𝓝[≠] z) (𝓝 l) → H z = l :=
    fun h => h.limUnder_eq
  have hH_eq_raw : ∀ z, ¬ bad z → H z = raw z := fun z hnb =>
    hH_eq_of_tendsto ((hraw_diff z hnb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hH_diff : Differentiable ℂ H := by
    intro z₀
    obtain ⟨l, hl⟩ := hex_lim z₀
    have hHz₀ : H z₀ = l := hH_eq_of_tendsto hl
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hnb_ev z₀)
    have hHeq_ev : ∀ᶠ z in 𝓝[≠] z₀, H z = raw z :=
      (hnb_ev z₀).mono fun z hz => hH_eq_raw z hz
    have hcont : ContinuousAt H z₀ := by
      rw [continuousAt_iff_punctured_nhds, hHz₀]
      exact hl.congr' (hHeq_ev.mono fun _ h => h.symm)
    have hdiff_on : DifferentiableOn ℂ H (Metric.ball z₀ ρ \ {z₀}) := by
      intro z hz
      have hnb : ¬ bad z := hball ⟨hz.1, hz.2⟩
      have heq : H =ᶠ[𝓝 z] raw :=
        Filter.eventually_of_mem (hopen_nb.mem_nhds hnb) fun w hw => hH_eq_raw w hw
      exact ((hraw_diff z hnb).congr_of_eventuallyEq heq).differentiableWithinAt
    have hbn : Metric.ball z₀ ρ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hρ
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hbn).mp
      ⟨hdiff_on, hcont⟩).differentiableAt hbn
  have hH_1 : ∀ z, H (z + 1) = H z := fun z => by
    obtain ⟨l, hl⟩ := hex_lim z
    have h1 : Tendsto raw (𝓝[≠] (z + 1)) (𝓝 l) := by
      have ht : Tendsto (fun u : ℂ => u - 1) (𝓝[≠] (z + 1)) (𝓝[≠] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h : Tendsto (fun u : ℂ => u - 1) (𝓝[≠] (z + 1)) (𝓝 (z + 1 - 1)) :=
            ((continuous_id.sub continuous_const).tendsto (z + 1)).mono_left nhdsWithin_le_nhds
          rwa [add_sub_cancel_right] at h
        filter_upwards [self_mem_nhdsWithin] with u hu
        intro hsub
        rw [Set.mem_singleton_iff] at hsub
        exact Set.mem_compl_singleton_iff.mp hu (by linear_combination hsub)
      refine (hl.comp ht).congr' ?_
      filter_upwards [hnb_ev (z + 1)] with u hu
      dsimp only [Function.comp_def]
      have hnb' : ¬ bad (u - 1) := by
        intro hb; exact hu (by simpa [sub_add_cancel] using (hbad_1 (u - 1)).mpr hb)
      have h := hraw_1 (u - 1) hnb'; rw [sub_add_cancel] at h; exact h.symm
    rw [hH_eq_of_tendsto h1, hH_eq_of_tendsto hl]
  have hH_τ : ∀ z, H (z + τ) = H z := fun z => by
    obtain ⟨l, hl⟩ := hex_lim z
    have h1 : Tendsto raw (𝓝[≠] (z + τ)) (𝓝 l) := by
      have ht : Tendsto (fun u : ℂ => u - τ) (𝓝[≠] (z + τ)) (𝓝[≠] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h : Tendsto (fun u : ℂ => u - τ) (𝓝[≠] (z + τ)) (𝓝 (z + τ - τ)) :=
            ((continuous_id.sub continuous_const).tendsto (z + τ)).mono_left nhdsWithin_le_nhds
          rwa [add_sub_cancel_right] at h
        filter_upwards [self_mem_nhdsWithin] with u hu
        intro hsub
        rw [Set.mem_singleton_iff] at hsub
        exact Set.mem_compl_singleton_iff.mp hu (by linear_combination hsub)
      refine (hl.comp ht).congr' ?_
      filter_upwards [hnb_ev (z + τ)] with u hu
      dsimp only [Function.comp_def]
      have hnb' : ¬ bad (u - τ) := by
        intro hb; exact hu (by simpa [sub_add_cancel] using (hbad_τ (u - τ)).mpr hb)
      have h := hraw_τ (u - τ) hnb'; rw [sub_add_cancel] at h; exact h.symm
    rw [hH_eq_of_tendsto h1, hH_eq_of_tendsto hl]
  have hconst := eq_const_of_doubly_periodic hτ hH_diff hH_1 hH_τ zZ 0
  have hnbZ : ¬ bad zZ := by
    rintro (h | h | h | h | h)
    · exact hZ h
    · exact hPZ (by rwa [add_comm] at h)
    · exact hPmZ (by rw [show zP - zZ = -(zZ - zP) by ring]; exact InLattice.neg h)
    · exact hQZ (by rwa [add_comm] at h)
    · exact hQmZ (by rw [show zQ - zZ = -(zZ - zQ) by ring]; exact InLattice.neg h)
  rw [hH_eq_raw zZ hnbZ, hH_eq_of_tendsto hraw_lim0] at hconst
  exact (sub_eq_zero.mp hconst).symm

/-! ## 7. Addition theorem and chord identities -/

/-- Addition formula for `sigmaP q` deduced directly from `sigma_three_point_eq`
evaluated at `zZ = -(zP + zQ)`. -/
theorem sigmaP_add_eq_chordX {τ q A B zP zQ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ z, ¬ InLattice τ z → sigmaY q z ^ 2 = sigmaP q z ^ 3 + A * sigmaP q z + B)
    (hP : ¬ InLattice τ zP) (hQ : ¬ InLattice τ zQ)
    (hPQ : ¬ InLattice τ (zP + zQ)) (hPmQ : ¬ InLattice τ (zP - zQ))
    (h2P : ¬ InLattice τ (2 * zP)) (h2Q : ¬ InLattice τ (2 * zQ))
    (h2PQ : ¬ InLattice τ (2 * zP + zQ)) (hP2Q : ¬ InLattice τ (zP + 2 * zQ)) :
    sigmaP q (zP + zQ) =
      ((sigmaY q zQ - sigmaY q zP) / (sigmaP q zQ - sigmaP q zP)) ^ 2 -
        sigmaP q zP - sigmaP q zQ := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have hmPQ : ¬ InLattice τ (-(zP + zQ)) := fun h => hPQ (InLattice.neg_iff.mp h)
  have h3 := sigma_three_point_eq hτ hq_eq hP hQ hmPQ hPQ hPmQ
    (by rwa [show zP + -(zP + zQ) = -zQ by ring, InLattice.neg_iff])
    (by rwa [show zP - -(zP + zQ) = 2 * zP + zQ by ring])
    (by rwa [show zQ + -(zP + zQ) = -zP by ring, InLattice.neg_iff])
    (by rwa [show zQ - -(zP + zQ) = zP + 2 * zQ by ring])
    h2P h2Q
  have hσP := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hP
  have hσQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hQ
  have hσPQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hPQ
  have hσPmQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hPmQ
  have hσ2PQ := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr h2PQ
  have hσP2Q := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hP2Q
  have hLHS : sigmaNormProd q (zP + zQ + -(zP + zQ)) * sigmaNormProd q zP *
      sigmaNormProd q zQ * sigmaNormProd q (-(zP + zQ)) /
      (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + -(zP + zQ)) *
        sigmaNormProd q (zQ + -(zP + zQ))) = 0 := by
    simp [add_neg_cancel, sigmaNormProd_zero]
  rw [hLHS] at h3
  have hxQ_ne : sigmaP q zQ - sigmaP q zP ≠ 0 := by
    rw [← sigma_pair_eq_sigmaP_sub hτ hq_eq hP hQ]
    exact div_ne_zero (mul_ne_zero hσPmQ hσPQ) (mul_ne_zero (pow_ne_zero 2 hσP) (pow_ne_zero 2 hσQ))
  have hxS_P_ne : sigmaP q (zP + zQ) - sigmaP q zP ≠ 0 := by
    rw [show sigmaP q (zP + zQ) - sigmaP q zP = -(sigmaP q zP - sigmaP q (zP + zQ)) by ring,
      ← sigma_pair_eq_sigmaP_sub hτ hq_eq hPQ hP]
    rw [show zP + zQ - zP = zQ by ring, show zP + zQ + zP = 2 * zP + zQ by ring]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hσQ hσ2PQ)
      (mul_ne_zero (pow_ne_zero 2 hσPQ) (pow_ne_zero 2 hσP)))
  have hxS_Q_ne : sigmaP q (zP + zQ) - sigmaP q zQ ≠ 0 := by
    rw [show sigmaP q (zP + zQ) - sigmaP q zQ = -(sigmaP q zQ - sigmaP q (zP + zQ)) by ring,
      ← sigma_pair_eq_sigmaP_sub hτ hq_eq hPQ hQ]
    rw [show zP + zQ - zQ = zP by ring, show zP + zQ + zQ = zP + 2 * zQ by ring]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hσP hσP2Q)
      (mul_ne_zero (pow_ne_zero 2 hσPQ) (pow_ne_zero 2 hσQ)))
  have hx_neg : sigmaP q (-(zP + zQ)) = sigmaP q (zP + zQ) := sigmaP_neg hq (zP + zQ)
  have hy_neg : sigmaY q (-(zP + zQ)) = -sigmaY q (zP + zQ) :=
    sigmaY_neg hq (sigmaP_differentiableAt hτ hq_eq hmPQ)
  rw [hx_neg, hy_neg] at h3
  have hden_ne : (sigmaP q zQ - sigmaP q zP) * (sigmaP q (zP + zQ) - sigmaP q zP) *
      (sigmaP q (zP + zQ) - sigmaP q zQ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hxQ_ne hxS_P_ne) hxS_Q_ne
  have hcol : (sigmaP q zQ - sigmaP q zP) * (-sigmaY q (zP + zQ) - sigmaY q zP) -
      (sigmaP q (zP + zQ) - sigmaP q zP) * (sigmaY q zQ - sigmaY q zP) = 0 :=
    (div_eq_zero_iff.mp h3.symm).resolve_right hden_ne
  set xP := sigmaP q zP
  set yP := sigmaY q zP
  set xQ := sigmaP q zQ
  set yQ := sigmaY q zQ
  set xS := sigmaP q (zP + zQ)
  set yS := sigmaY q (zP + zQ)
  set m := (yQ - yP) / (xQ - xP)
  have hyS_eq : yS = -(yP + m * (xS - xP)) := by
    simp only [m]; field_simp [hxQ_ne]; linear_combination -hcol
  have hcP : yP ^ 2 = xP ^ 3 + A * xP + B := hcurve zP hP
  have hcQ : yQ ^ 2 = xQ ^ 3 + A * xQ + B := hcurve zQ hQ
  have hcS : yS ^ 2 = xS ^ 3 + A * xS + B := hcurve (zP + zQ) hPQ
  have hm : m * (xQ - xP) = yQ - yP := by simp only [m]; exact div_mul_cancel₀ _ hxQ_ne
  have hA_mul : A * (xQ - xP) = yQ ^ 2 - yP ^ 2 - (xQ ^ 3 - xP ^ 3) := by
    linear_combination hcP - hcQ
  have hB_eq : B = yP ^ 2 - xP ^ 3 - A * xP := by linear_combination -hcP
  have hpoly : (xS - xP) * (xS - xQ) * (xS - (m ^ 2 - xP - xQ)) = 0 := by
    have h1 : (yP + m * (xS - xP)) ^ 2 = xS ^ 3 + A * xS + B := by
      rw [← neg_sq, ← hyS_eq, hcS]
    have h2 : (xS - xP) * (xS - xQ) * (xS - (m ^ 2 - xP - xQ)) * (xQ - xP) = 0 := by
      linear_combination (xQ - xP) * (-h1 - hB_eq) - (xS - xP) * hA_mul +
        (xS - xP) * (2 * yP + m * (xQ - xP) + (yQ - yP)) * hm
    exact (mul_eq_zero.mp h2).resolve_right hxQ_ne
  rcases mul_eq_zero.mp hpoly with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact absurd h1 hxS_P_ne
    · exact absurd h2 hxS_Q_ne
  · exact sub_eq_zero.mp h3'

theorem sigma_chord_PQ {τ q A B zP zQ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ z, ¬ InLattice τ z → sigmaY q z ^ 2 = sigmaP q z ^ 3 + A * sigmaP q z + B)
    (hP : ¬ InLattice τ zP) (hQ : ¬ InLattice τ zQ)
    (hPQ : ¬ InLattice τ (zP + zQ)) (hPmQ : ¬ InLattice τ (zP - zQ))
    (h2P : ¬ InLattice τ (2 * zP)) (h2Q : ¬ InLattice τ (2 * zQ))
    (h2PQ : ¬ InLattice τ (2 * zP + zQ)) (hP2Q : ¬ InLattice τ (zP + 2 * zQ)) :
    sigmaNormProd q (2 * zP + zQ) * sigmaNormProd q zQ /
        (sigmaNormProd q zP ^ 2 * sigmaNormProd q (zP + zQ) ^ 2) =
      sigmaP q zP - ((sigmaY q zQ - sigmaY q zP) / (sigmaP q zQ - sigmaP q zP)) ^ 2 +
        sigmaP q zP + sigmaP q zQ := by
  have h := sigma_pair_eq_sigmaP_sub hτ hq_eq hPQ hP
  rw [show zP + zQ - zP = zQ by ring, show zP + zQ + zP = 2 * zP + zQ by ring,
    mul_comm (sigmaNormProd q zQ), mul_comm (sigmaNormProd q (zP + zQ) ^ 2)] at h
  rw [h, sigmaP_add_eq_chordX hτ hq_eq hcurve hP hQ hPQ hPmQ h2P h2Q h2PQ hP2Q]
  ring

theorem sigma_chord_QP {τ q A B zP zQ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ z, ¬ InLattice τ z → sigmaY q z ^ 2 = sigmaP q z ^ 3 + A * sigmaP q z + B)
    (hP : ¬ InLattice τ zP) (hQ : ¬ InLattice τ zQ)
    (hPQ : ¬ InLattice τ (zP + zQ)) (hPmQ : ¬ InLattice τ (zP - zQ))
    (h2P : ¬ InLattice τ (2 * zP)) (h2Q : ¬ InLattice τ (2 * zQ))
    (h2PQ : ¬ InLattice τ (2 * zP + zQ)) (hP2Q : ¬ InLattice τ (zP + 2 * zQ)) :
    sigmaNormProd q (zP + 2 * zQ) * sigmaNormProd q zP /
        (sigmaNormProd q zQ ^ 2 * sigmaNormProd q (zP + zQ) ^ 2) =
      sigmaP q zQ - ((sigmaY q zQ - sigmaY q zP) / (sigmaP q zQ - sigmaP q zP)) ^ 2 +
        sigmaP q zP + sigmaP q zQ := by
  have h := sigma_pair_eq_sigmaP_sub hτ hq_eq hPQ hQ
  rw [show zP + zQ - zQ = zP by ring, show zP + zQ + zQ = zP + 2 * zQ by ring,
    mul_comm (sigmaNormProd q zP), mul_comm (sigmaNormProd q (zP + zQ) ^ 2)] at h
  rw [h, sigmaP_add_eq_chordX hτ hq_eq hcurve hP hQ hPQ hPmQ h2P h2Q h2PQ hP2Q]
  ring

/-! ## 8. Duplication formulas and division polynomials `psi3`, `psi4` -/

private lemma deriv_sigmaY_eq {τ q A B z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ u, ¬ InLattice τ u → sigmaY q u ^ 2 = sigmaP q u ^ 3 + A * sigmaP q u + B)
    (hz : ¬ InLattice τ z) (h2z : ¬ InLattice τ (2 * z)) :
    deriv (sigmaY q) z = -(3 * sigmaP q z ^ 2 + A) := by
  have hopen := isOpen_not_inLattice hτ hq_eq
  have hL : HasDerivAt (fun u => sigmaY q u ^ 2) (2 * sigmaY q z * deriv (sigmaY q) z) z := by
    convert (sigmaY_differentiableAt hτ hq_eq hz).hasDerivAt.pow 2 using 1; ring
  have hR : HasDerivAt (fun u => sigmaP q u ^ 3 + A * sigmaP q u + B)
      ((3 * sigmaP q z ^ 2 + A) * deriv (sigmaP q) z) z := by
    have hp := (sigmaP_differentiableAt hτ hq_eq hz).hasDerivAt
    convert ((hp.pow 3).add (hp.const_mul A)).add_const B using 1; ring
  have heq : (fun u => sigmaY q u ^ 2) =ᶠ[𝓝 z]
      fun u => sigmaP q u ^ 3 + A * sigmaP q u + B :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) fun u hu => hcurve u hu
  have hunq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hy_ne : sigmaY q z ≠ 0 := by
    have h2 := sigma_two_eq_two_sigmaY hτ hq_eq hz
    intro hy0; rw [hy0, mul_zero] at h2
    exact div_ne_zero ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr h2z)
      (pow_ne_zero 4 ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hz)) h2
  have hdx : deriv (sigmaP q) z = -2 * sigmaY q z := by simp only [sigmaY]; ring
  rw [hdx] at hunq
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hy_ne)
    (by linear_combination hunq)

theorem sigmaP_double_x_eq {τ q A B z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ u, ¬ InLattice τ u → sigmaY q u ^ 2 = sigmaP q u ^ 3 + A * sigmaP q u + B)
    (hz : ¬ InLattice τ z) (h2z : ¬ InLattice τ (2 * z)) :
    sigmaP q (2 * z) = ((3 * sigmaP q z ^ 2 + A) / (2 * sigmaY q z)) ^ 2 - 2 * sigmaP q z := by
  have hy_ne : sigmaY q z ≠ 0 := by
    have h2 := sigma_two_eq_two_sigmaY hτ hq_eq hz
    intro hy0; rw [hy0, mul_zero] at h2
    exact div_ne_zero ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr h2z)
      (pow_ne_zero 4 ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hz)) h2
  have hdx : deriv (sigmaP q) z = -2 * sigmaY q z := by simp only [sigmaY]; ring
  have hdx_ne : deriv (sigmaP q) z ≠ 0 := by rw [hdx]; exact mul_ne_zero (by norm_num) hy_ne
  have hdy := deriv_sigmaY_eq hτ hq_eq hcurve hz h2z
  have htL : Tendsto (fun w => sigmaP q (z + w)) (𝓝[≠] z) (𝓝 (sigmaP q (2 * z))) := by
    have hc : ContinuousAt (fun w => sigmaP q (z + w)) z :=
      (sigmaP_differentiableAt hτ hq_eq (by rwa [← two_mul])).continuousAt.comp
        (continuous_const.add continuous_id).continuousAt
    simpa [two_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htR : Tendsto (fun w =>
      ((sigmaY q w - sigmaY q z) / (sigmaP q w - sigmaP q z)) ^ 2 -
        sigmaP q z - sigmaP q w) (𝓝[≠] z)
      (𝓝 (((3 * sigmaP q z ^ 2 + A) / (2 * sigmaY q z)) ^ 2 - 2 * sigmaP q z)) := by
    have hsY := hasDerivAt_iff_tendsto_slope.mp (sigmaY_differentiableAt hτ hq_eq hz).hasDerivAt
    have hsX := hasDerivAt_iff_tendsto_slope.mp (sigmaP_differentiableAt hτ hq_eq hz).hasDerivAt
    have hq_lim := (((hsY.div hsX hdx_ne).pow 2).sub (tendsto_const_nhds (x := sigmaP q z))).sub
      ((sigmaP_differentiableAt hτ hq_eq hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hval : (deriv (sigmaY q) z / deriv (sigmaP q) z) ^ 2 - sigmaP q z - sigmaP q z =
        ((3 * sigmaP q z ^ 2 + A) / (2 * sigmaY q z)) ^ 2 - 2 * sigmaP q z := by
      rw [hdy, hdx]; field_simp [hy_ne]; ring
    rw [hval] at hq_lim
    refine hq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hsub : w - z ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hw)
    simp only [Pi.div_apply, slope_def_field]
    rw [div_div_div_cancel_right₀ hsub]
  have ht2 : Tendsto (fun w : ℂ => 2 * w) (𝓝[≠] z) (𝓝[≠] (2 * z)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro heq
    exact Set.mem_compl_singleton_iff.mp hw (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) heq)
  have h1_ev : ∀ᶠ w in 𝓝[≠] z, ¬ InLattice τ w :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_not_inLattice hτ hq_eq).mem_nhds hz)
  have h2_ev : ∀ᶠ w in 𝓝[≠] z, ¬ InLattice τ (z + w) := by
    simpa [add_comm] using not_inLattice_shift_eventually hτ hq_eq z z
  have h3_ev : ∀ᶠ w in 𝓝[≠] z, ¬ InLattice τ (z - w) := by
    filter_upwards [not_inLattice_shift_eventually hτ hq_eq (-z) z] with w hw h
    exact hw (by rw [show w + -z = -(z - w) by ring]; exact InLattice.neg h)
  have h4_ev : ∀ᶠ w in 𝓝[≠] z, ¬ InLattice τ (2 * w) := by
    filter_upwards [ht2.eventually (by simpa using not_inLattice_shift_eventually hτ hq_eq 0 (2 * z))]
      with w hw; exact hw
  have h5_ev : ∀ᶠ w in 𝓝[≠] z, ¬ InLattice τ (2 * z + w) := by
    simpa [add_comm] using not_inLattice_shift_eventually hτ hq_eq (2 * z) z
  have h6_ev : ∀ᶠ w in 𝓝[≠] z, ¬ InLattice τ (z + 2 * w) := by
    filter_upwards [ht2.eventually (not_inLattice_shift_eventually hτ hq_eq z (2 * z))]
      with w hw; rwa [add_comm] at hw
  have heq_ev : (fun w => sigmaP q (z + w)) =ᶠ[𝓝[≠] z] fun w =>
      ((sigmaY q w - sigmaY q z) / (sigmaP q w - sigmaP q z)) ^ 2 -
        sigmaP q z - sigmaP q w := by
    filter_upwards [h1_ev, h2_ev, h3_ev, h4_ev, h5_ev, h6_ev] with w h1 h2 h3 h4 h5 h6
    exact sigmaP_add_eq_chordX hτ hq_eq hcurve hz h1 h2 h3 h2z h4 h5 h6
  exact tendsto_nhds_unique htL (htR.congr' heq_ev.symm)

theorem sigmaP_double_y_eq {τ q A B z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ u, ¬ InLattice τ u → sigmaY q u ^ 2 = sigmaP q u ^ 3 + A * sigmaP q u + B)
    (hz : ¬ InLattice τ z) (h2z : ¬ InLattice τ (2 * z)) :
    sigmaY q (2 * z) = -sigmaY q z -
      ((3 * sigmaP q z ^ 2 + A) / (2 * sigmaY q z)) * (sigmaP q (2 * z) - sigmaP q z) := by
  have hy_ne : sigmaY q z ≠ 0 := by
    have h2 := sigma_two_eq_two_sigmaY hτ hq_eq hz
    intro hy0; rw [hy0, mul_zero] at h2
    exact div_ne_zero ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr h2z)
      (pow_ne_zero 4 ((sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hz)) h2
  have hopen := isOpen_not_inLattice hτ hq_eq
  have hnhds : {u : ℂ | ¬ InLattice τ u ∧ ¬ InLattice τ (2 * u)} ∈ 𝓝 z :=
    (hopen.inter (hopen.preimage (continuous_const.mul continuous_id))).mem_nhds ⟨hz, h2z⟩
  have heq_ev : (fun u => sigmaP q (2 * u)) =ᶠ[𝓝 z] fun u =>
      ((3 * sigmaP q u ^ 2 + A) / (2 * sigmaY q u)) ^ 2 - 2 * sigmaP q u :=
    Filter.eventually_of_mem hnhds fun u ⟨hu1, hu2⟩ => sigmaP_double_x_eq hτ hq_eq hcurve hu1 hu2
  have hL : HasDerivAt (fun u => sigmaP q (2 * u)) (-4 * sigmaY q (2 * z)) z := by
    have h0 : HasDerivAt (sigmaP q) (deriv (sigmaP q) (2 * z)) (2 * z) :=
      (sigmaP_differentiableAt hτ hq_eq h2z).hasDerivAt
    have hc : HasDerivAt (fun u => sigmaP q (2 * u)) (deriv (sigmaP q) (2 * z) * 2) z := by
      have hcomp := h0.comp z ((hasDerivAt_id z).const_mul (2 : ℂ))
      simpa only [Function.comp_def, mul_one] using hcomp
    have hd : deriv (sigmaP q) (2 * z) * 2 = -4 * sigmaY q (2 * z) := by
      dsimp only [sigmaY]; ring
    rwa [hd] at hc
  have hx_d := (sigmaP_differentiableAt hτ hq_eq hz).hasDerivAt
  have hy_d := (sigmaY_differentiableAt hτ hq_eq hz).hasDerivAt
  have hlam_d := (((hx_d.pow 2).const_mul 3).add_const A).div
    (hy_d.const_mul 2) (mul_ne_zero (by norm_num) hy_ne)
  have hR := (hlam_d.pow 2).sub (hx_d.const_mul 2)
  have hunq := (hL.congr_of_eventuallyEq heq_ev.symm).unique hR
  have hdx : deriv (sigmaP q) z = -2 * sigmaY q z := by simp only [sigmaY]; ring
  have hdy : deriv (sigmaY q) z = -(3 * sigmaP q z ^ 2 + A) :=
    deriv_sigmaY_eq hτ hq_eq hcurve hz h2z
  have hcx : sigmaP q (2 * z) = ((3 * sigmaP q z ^ 2 + A) / (2 * sigmaY q z)) ^ 2 - 2 * sigmaP q z :=
    sigmaP_double_x_eq hτ hq_eq hcurve hz h2z
  dsimp only [Pi.div_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hunq
  simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by rfl, pow_one] at hunq
  rw [hdx, hdy] at hunq
  rw [hcx]
  set x := sigmaP q z
  set y := sigmaY q z
  set lam := (3 * x ^ 2 + A) / (2 * y)
  have h2y_ne : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy_ne
  have hlam : lam * (2 * y) = 3 * x ^ 2 + A := div_mul_cancel₀ _ h2y_ne
  have hmul : (-4 * sigmaY q (2 * z)) * (2 * y) ^ 3 =
      (-4 * (-y - lam * (lam ^ 2 - 2 * x - x))) * (2 * y) ^ 3 := by
    have hunq' : -4 * sigmaY q (2 * z) =
        2 * lam * (((6 * x * (-2 * y)) * (2 * y) -
          (3 * x ^ 2 + A) * (2 * -(3 * x ^ 2 + A))) / (2 * y) ^ 2) - 2 * (-2 * y) := by
      rw [hunq]; field_simp [h2y_ne]; ring
    rw [hunq']
    have hL : (2 * lam * (((6 * x * (-2 * y)) * (2 * y) -
        (3 * x ^ 2 + A) * (2 * -(3 * x ^ 2 + A))) / (2 * y) ^ 2) - 2 * (-2 * y)) *
        (2 * y) ^ 3 =
        (2 * (lam * (2 * y))) * ((6 * x * (-2 * y)) * (2 * y) -
          (3 * x ^ 2 + A) * (2 * -(3 * x ^ 2 + A))) -
        2 * (-2 * y) * (2 * y) ^ 3 := by
      field_simp [h2y_ne]
    rw [hL, hlam]
    linear_combination
      -4 * (lam ^ 2 * (2 * y) ^ 2 + lam * (2 * y) * (3 * x ^ 2 + A) +
        (3 * x ^ 2 + A) ^ 2 - 3 * x * (2 * y) ^ 2) * hlam
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) (pow_ne_zero 3 h2y_ne))
    (by linear_combination hmul)

theorem sigma_three_eq_psi3 {τ q A B z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ u, ¬ InLattice τ u → sigmaY q u ^ 2 = sigmaP q u ^ 3 + A * sigmaP q u + B)
    (hz : ¬ InLattice τ z) (h2z : ¬ InLattice τ (2 * z)) :
    let P : ShortWeierstrassPoint A B := ⟨sigmaP q z, sigmaY q z, hcurve z hz⟩
    sigmaNormProd q (3 * z) / sigmaNormProd q z ^ 9 = psi3 A B P := by
  dsimp only [psi3]
  have hσz := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hz
  have hσ2z := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr h2z
  have hpair := sigma_pair_eq_sigmaP_sub hτ hq_eq h2z hz
  rw [show 2 * z - z = z by ring, show 2 * z + z = 3 * z by ring] at hpair
  have htwo := sigma_two_eq_two_sigmaY hτ hq_eq hz
  have hy_ne : sigmaY q z ≠ 0 := by
    intro hy0; rw [hy0, mul_zero] at htwo
    exact div_ne_zero hσ2z (pow_ne_zero 4 hσz) htwo
  have hdx := sigmaP_double_x_eq hτ hq_eq hcurve hz h2z
  have hcz := hcurve z hz
  have hprod : sigmaNormProd q (3 * z) / sigmaNormProd q z ^ 9 =
      (sigmaNormProd q z * sigmaNormProd q (3 * z) /
        (sigmaNormProd q (2 * z) ^ 2 * sigmaNormProd q z ^ 2)) *
      (sigmaNormProd q (2 * z) / sigmaNormProd q z ^ 4) ^ 2 := by
    set s1 := sigmaNormProd q z
    set s2 := sigmaNormProd q (2 * z)
    set s3 := sigmaNormProd q (3 * z)
    field_simp [hσz, hσ2z]
  rw [hprod, hpair, htwo, hdx]
  set x := sigmaP q z
  set y := sigmaY q z
  have hsq : ((3 * x ^ 2 + A) / (2 * y)) ^ 2 * (2 * y) ^ 2 = (3 * x ^ 2 + A) ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hy_ne)]
  linear_combination -hsq + 12 * x * hcz

theorem sigma_four_eq_psi4 {τ q A B z : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ u, ¬ InLattice τ u → sigmaY q u ^ 2 = sigmaP q u ^ 3 + A * sigmaP q u + B)
    (hz : ¬ InLattice τ z) (h2z : ¬ InLattice τ (2 * z)) :
    let P : ShortWeierstrassPoint A B := ⟨sigmaP q z, sigmaY q z, hcurve z hz⟩
    sigmaNormProd q (4 * z) / sigmaNormProd q z ^ 16 = psi4 A B P := by
  dsimp only [psi4]
  have hσz := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr hz
  have hσ2z := (sigmaNormProd_ne_zero_iff_not_inLattice hτ hq_eq).mpr h2z
  have htwo := sigma_two_eq_two_sigmaY hτ hq_eq hz
  have htwo2 := sigma_two_eq_two_sigmaY hτ hq_eq h2z
  rw [show 2 * (2 * z) = 4 * z by ring] at htwo2
  have hy_ne : sigmaY q z ≠ 0 := by
    intro hy0; rw [hy0, mul_zero] at htwo
    exact div_ne_zero hσ2z (pow_ne_zero 4 hσz) htwo
  have hdx := sigmaP_double_x_eq hτ hq_eq hcurve hz h2z
  have hdy := sigmaP_double_y_eq hτ hq_eq hcurve hz h2z
  have hcz := hcurve z hz
  have hprod : sigmaNormProd q (4 * z) / sigmaNormProd q z ^ 16 =
      (sigmaNormProd q (4 * z) / sigmaNormProd q (2 * z) ^ 4) *
      (sigmaNormProd q (2 * z) / sigmaNormProd q z ^ 4) ^ 4 := by
    set s1 := sigmaNormProd q z
    set s2 := sigmaNormProd q (2 * z)
    set s4 := sigmaNormProd q (4 * z)
    field_simp [hσz, hσ2z]
  rw [hprod, htwo2, htwo, hdy, hdx]
  set x := sigmaP q z
  set y := sigmaY q z
  set lam := (3 * x ^ 2 + A) / (2 * y)
  have hlam : lam * (2 * y) = 3 * x ^ 2 + A :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hy_ne)
  linear_combination
    (-2 * (2 * y) * (lam ^ 2 * (2 * y) ^ 2 + lam * (2 * y) * (3 * x ^ 2 + A) +
        (3 * x ^ 2 + A) ^ 2) + 6 * x * (2 * y) ^ 3) * hlam +
    16 * y * (A * x - 2 * B + 7 * x ^ 3 - 2 * y ^ 2) * hcz

/-! ## 9. Packaging all 15 fields of `UniformizesTriple` -/

/-- All 15 fields of `UniformizesTriple` hold unconditionally for `(sigmaP q, sigmaY q)`
under pure lattice non-membership `hlin`. -/
theorem uniformizesTriple_sigmaP {τ q A B zP zQ zZ : ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hcurve : ∀ u, ¬ InLattice τ u → sigmaY q u ^ 2 = sigmaP q u ^ 3 + A * sigmaP q u + B)
    (hlin : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬ InLattice τ ((a : ℂ) * zP + (b : ℂ) * zQ + (c : ℂ) * zZ)) :
    let hP : ¬ InLattice τ zP := by simpa using hlin 1 0 0 (by norm_num)
    let hQ : ¬ InLattice τ zQ := by simpa using hlin 0 1 0 (by norm_num)
    let hZ : ¬ InLattice τ zZ := by simpa using hlin 0 0 1 (by norm_num)
    let P : ShortWeierstrassPoint A B := ⟨sigmaP q zP, sigmaY q zP, hcurve zP hP⟩
    let Q : ShortWeierstrassPoint A B := ⟨sigmaP q zQ, sigmaY q zQ, hcurve zQ hQ⟩
    let Z : ShortWeierstrassPoint A B := ⟨sigmaP q zZ, sigmaY q zZ, hcurve zZ hZ⟩
    UniformizesTriple q A B zP zQ zZ P Q Z := by
  have hP : ¬ InLattice τ zP := by simpa using hlin 1 0 0 (by norm_num)
  have hQ : ¬ InLattice τ zQ := by simpa using hlin 0 1 0 (by norm_num)
  have hZ : ¬ InLattice τ zZ := by simpa using hlin 0 0 1 (by norm_num)
  have h2P : ¬ InLattice τ (2 * zP) := by simpa using hlin 2 0 0 (by norm_num)
  have h2Q : ¬ InLattice τ (2 * zQ) := by simpa using hlin 0 2 0 (by norm_num)
  have h2Z : ¬ InLattice τ (2 * zZ) := by simpa using hlin 0 0 2 (by norm_num)
  have hPQ : ¬ InLattice τ (zP + zQ) := by simpa using hlin 1 1 0 (by norm_num)
  have hPmQ : ¬ InLattice τ (zP - zQ) := by
    have h := hlin 1 (-1) 0 (by norm_num)
    rwa [show ((1 : ℤ) : ℂ) * zP + ((-1 : ℤ) : ℂ) * zQ + ((0 : ℤ) : ℂ) * zZ = zP - zQ
      by push_cast; ring] at h
  have hPZ : ¬ InLattice τ (zP + zZ) := by simpa using hlin 1 0 1 (by norm_num)
  have hPmZ : ¬ InLattice τ (zP - zZ) := by
    have h := hlin 1 0 (-1) (by norm_num)
    rwa [show ((1 : ℤ) : ℂ) * zP + ((0 : ℤ) : ℂ) * zQ + ((-1 : ℤ) : ℂ) * zZ = zP - zZ
      by push_cast; ring] at h
  have hQZ : ¬ InLattice τ (zQ + zZ) := by simpa using hlin 0 1 1 (by norm_num)
  have hQmZ : ¬ InLattice τ (zQ - zZ) := by
    have h := hlin 0 1 (-1) (by norm_num)
    rwa [show ((0 : ℤ) : ℂ) * zP + ((1 : ℤ) : ℂ) * zQ + ((-1 : ℤ) : ℂ) * zZ = zQ - zZ
      by push_cast; ring] at h
  have h2PQ : ¬ InLattice τ (2 * zP + zQ) := by
    have h := hlin 2 1 0 (by norm_num)
    rwa [show ((2 : ℤ) : ℂ) * zP + ((1 : ℤ) : ℂ) * zQ + ((0 : ℤ) : ℂ) * zZ = 2 * zP + zQ
      by push_cast; ring] at h
  have hP2Q : ¬ InLattice τ (zP + 2 * zQ) := by
    have h := hlin 1 2 0 (by norm_num)
    rwa [show ((1 : ℤ) : ℂ) * zP + ((2 : ℤ) : ℂ) * zQ + ((0 : ℤ) : ℂ) * zZ = zP + 2 * zQ
      by push_cast; ring] at h
  refine {
    two_P := sigma_two_eq_two_sigmaY hτ hq_eq hP
    two_Q := sigma_two_eq_two_sigmaY hτ hq_eq hQ
    two_Z := sigma_two_eq_two_sigmaY hτ hq_eq hZ
    three_P := sigma_three_eq_psi3 hτ hq_eq hcurve hP h2P
    three_Q := sigma_three_eq_psi3 hτ hq_eq hcurve hQ h2Q
    three_Z := sigma_three_eq_psi3 hτ hq_eq hcurve hZ h2Z
    four_P := sigma_four_eq_psi4 hτ hq_eq hcurve hP h2P
    four_Q := sigma_four_eq_psi4 hτ hq_eq hcurve hQ h2Q
    four_Z := sigma_four_eq_psi4 hτ hq_eq hcurve hZ h2Z
    pair_PQ := sigma_pair_eq_sigmaP_sub hτ hq_eq hP hQ
    pair_PZ := sigma_pair_eq_sigmaP_sub hτ hq_eq hP hZ
    pair_QZ := sigma_pair_eq_sigmaP_sub hτ hq_eq hQ hZ
    chord_PQ := by
      simp only [chordX]
      have h := sigma_chord_PQ hτ hq_eq hcurve hP hQ hPQ hPmQ h2P h2Q h2PQ hP2Q
      linear_combination h
    chord_QP := by
      simp only [chordX]
      have h := sigma_chord_QP hτ hq_eq hcurve hP hQ hPQ hPmQ h2P h2Q h2PQ hP2Q
      linear_combination h
    three_point := sigma_three_point_eq hτ hq_eq hP hQ hZ hPQ hPmQ hPZ hPmZ hQZ hQmZ h2P h2Q
  }

/-- Transfer `UniformizesTriple` from `sigmaP q` to any function `p` agreeing with
`sigmaP q` off `Λ_τ`. -/
theorem uniformizesTriple_of_eq_sigmaP {τ q A B zP zQ zZ : ℂ} {p : ℂ → ℂ} (hτ : 0 < τ.im)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hp_eq : ∀ z, ¬ InLattice τ z → p z = sigmaP q z)
    (hp_curve : ∀ z, ¬ InLattice τ z →
      (-(1 / 2 : ℂ) * deriv p z) ^ 2 = p z ^ 3 + A * p z + B)
    (hlin : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬ InLattice τ ((a : ℂ) * zP + (b : ℂ) * zQ + (c : ℂ) * zZ)) :
    let hP : ¬ InLattice τ zP := by simpa using hlin 1 0 0 (by norm_num)
    let hQ : ¬ InLattice τ zQ := by simpa using hlin 0 1 0 (by norm_num)
    let hZ : ¬ InLattice τ zZ := by simpa using hlin 0 0 1 (by norm_num)
    let P : ShortWeierstrassPoint A B := ⟨p zP, -(1 / 2 : ℂ) * deriv p zP, hp_curve zP hP⟩
    let Q : ShortWeierstrassPoint A B := ⟨p zQ, -(1 / 2 : ℂ) * deriv p zQ, hp_curve zQ hQ⟩
    let Z : ShortWeierstrassPoint A B := ⟨p zZ, -(1 / 2 : ℂ) * deriv p zZ, hp_curve zZ hZ⟩
    UniformizesTriple q A B zP zQ zZ P Q Z := by
  have hdp_eq : ∀ z, ¬ InLattice τ z → deriv p z = deriv (sigmaP q) z := fun z hz => by
    have hev : p =ᶠ[𝓝 z] sigmaP q :=
      Filter.eventually_of_mem ((isOpen_not_inLattice hτ hq_eq).mem_nhds hz) fun w hw => hp_eq w hw
    exact hev.deriv_eq
  have hcurve : ∀ z, ¬ InLattice τ z →
      sigmaY q z ^ 2 = sigmaP q z ^ 3 + A * sigmaP q z + B := fun z hz => by
    have h := hp_curve z hz
    rw [hp_eq z hz, hdp_eq z hz] at h
    simpa [sigmaY] using h
  have hP : ¬ InLattice τ zP := by simpa using hlin 1 0 0 (by norm_num)
  have hQ : ¬ InLattice τ zQ := by simpa using hlin 0 1 0 (by norm_num)
  have hZ : ¬ InLattice τ zZ := by simpa using hlin 0 0 1 (by norm_num)
  have hU := uniformizesTriple_sigmaP hτ hq_eq hcurve hlin
  dsimp only at hU ⊢
  have hP_x : p zP = sigmaP q zP := hp_eq zP hP
  have hQ_x : p zQ = sigmaP q zQ := hp_eq zQ hQ
  have hZ_x : p zZ = sigmaP q zZ := hp_eq zZ hZ
  have hP_y : -(1 / 2 : ℂ) * deriv p zP = sigmaY q zP := by rw [hdp_eq zP hP]; rfl
  have hQ_y : -(1 / 2 : ℂ) * deriv p zQ = sigmaY q zQ := by rw [hdp_eq zQ hQ]; rfl
  have hZ_y : -(1 / 2 : ℂ) * deriv p zZ = sigmaY q zZ := by rw [hdp_eq zZ hZ]; rfl
  exact {
    two_P := by dsimp only [psi2] at hU ⊢; rw [hP_y]; exact hU.two_P
    two_Q := by dsimp only [psi2] at hU ⊢; rw [hQ_y]; exact hU.two_Q
    two_Z := by dsimp only [psi2] at hU ⊢; rw [hZ_y]; exact hU.two_Z
    three_P := by dsimp only [psi3] at hU ⊢; rw [hP_x]; exact hU.three_P
    three_Q := by dsimp only [psi3] at hU ⊢; rw [hQ_x]; exact hU.three_Q
    three_Z := by dsimp only [psi3] at hU ⊢; rw [hZ_x]; exact hU.three_Z
    four_P := by dsimp only [psi4] at hU ⊢; rw [hP_x, hP_y]; exact hU.four_P
    four_Q := by dsimp only [psi4] at hU ⊢; rw [hQ_x, hQ_y]; exact hU.four_Q
    four_Z := by dsimp only [psi4] at hU ⊢; rw [hZ_x, hZ_y]; exact hU.four_Z
    pair_PQ := by dsimp only at hU ⊢; rw [hP_x, hQ_x]; exact hU.pair_PQ
    pair_PZ := by dsimp only at hU ⊢; rw [hP_x, hZ_x]; exact hU.pair_PZ
    pair_QZ := by dsimp only at hU ⊢; rw [hQ_x, hZ_x]; exact hU.pair_QZ
    chord_PQ := by dsimp only [chordX] at hU ⊢; rw [hP_x, hQ_x, hP_y, hQ_y]; exact hU.chord_PQ
    chord_QP := by dsimp only [chordX] at hU ⊢; rw [hP_x, hQ_x, hP_y, hQ_y]; exact hU.chord_QP
    three_point := by
      dsimp only [fsDet, fsVandermonde] at hU ⊢
      rw [hP_x, hQ_x, hZ_x, hP_y, hQ_y, hZ_y]
      exact hU.three_point
  }

/-! ## 10. `PeriodPair` bridge: eliminating BOTH `SigmaAllNonzero` and `UniformizesTriple`

This thin bridge section concentrates all calls to Mathlib's `PeriodPair` API:
- Already verified via `WeierstrassPUniformization.lean`:
  `L.lattice`, `L.g₂`, `L.g₃`, `L.weierstrassP`, `L.derivWeierstrassP`,
  `PeriodPair.derivWeierstrassP_sq`, `PeriodPair.weierstrassP_add_coe`,
  `PeriodPair.derivWeierstrassP_add_coe`, `PeriodPair.weierstrassP_neg`,
  `PeriodPair.derivWeierstrassP_neg`, `WeierstrassPUniformization.weierstrassP_map_neg_sign`.
- Additional Mathlib v4.36.0 `PeriodPair` lemmas used below:
  `L.ω₁`, `L.ω₂`, `PeriodPair.mem_lattice`, `PeriodPair.deriv_weierstrassP`,
  `PeriodPair.differentiableOn_weierstrassP`, `PeriodPair.weierstrassPExcept_def`,
  `PeriodPair.weierstrassPExcept_zero`, `PeriodPair.analyticAt_weierstrassPExcept`. -/

section PeriodPairBridge

/-- When `L.ω₁ = 1` and `L.ω₂ = τ`, membership in `L.lattice` coincides with `InLattice τ`. -/
theorem mem_lattice_iff_inLattice (L : PeriodPair) {τ : ℂ}
    (hω₁ : L.ω₁ = 1) (hω₂ : L.ω₂ = τ) (z : ℂ) :
    z ∈ L.lattice ↔ InLattice τ z := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, hmn⟩
    exact ⟨m, n, by rw [← hmn, hω₁, hω₂, mul_one]⟩
  · rintro ⟨m, n, hmn⟩
    exact ⟨m, n, by rw [hmn, hω₁, hω₂, mul_one]⟩

/-- Exact identification `L.weierstrassP z = sigmaP q z` off the lattice `Λ_τ`
(proved via removable singularity at `0` + doubly-periodic Liouville). -/
theorem weierstrassP_eq_sigmaP (L : PeriodPair) {τ q : ℂ} (hτ : 0 < τ.im)
    (hω₁ : L.ω₁ = 1) (hω₂ : L.ω₂ = τ)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    {z : ℂ} (hz : ¬ InLattice τ z) :
    L.weierstrassP z = sigmaP q z := by
  have hq : ‖q‖ < 1 := norm_q_lt_one hτ hq_eq
  have hlat_iff := mem_lattice_iff_inLattice L hω₁ hω₂
  have h1_mem : (1 : ℂ) ∈ L.lattice := (hlat_iff 1).mpr (InLattice.one τ)
  have hτ_mem : τ ∈ L.lattice := (hlat_iff τ).mpr (InLattice.tau τ)
  have hP_1 : ∀ u, L.weierstrassP (u + 1) = L.weierstrassP u :=
    fun u => PeriodPair.weierstrassP_add_coe L u ⟨1, h1_mem⟩
  have hP_τ : ∀ u, L.weierstrassP (u + τ) = L.weierstrassP u :=
    fun u => PeriodPair.weierstrassP_add_coe L u ⟨τ, hτ_mem⟩
  let F : ℂ → ℂ := fun u => L.weierstrassP u - sigmaP q u
  have hF_1 : ∀ u, F (u + 1) = F u := fun u => by simp only [F, hP_1, sigmaP_add_one hq]
  have hF_τ : ∀ u, F (u + τ) = F u := fun u => by simp only [F, hP_τ, sigmaP_add_tau hτ hq_eq]
  have hlat_open : IsOpen ((L.lattice : Set ℂ)ᶜ) := by
    have heq : ((L.lattice : Set ℂ)ᶜ) = {w : ℂ | ¬ InLattice τ w} := by
      ext w; simp [hlat_iff w]
    rw [heq]
    exact isOpen_not_inLattice hτ hq_eq
  have hF_diff : ∀ u, ¬ InLattice τ u → DifferentiableAt ℂ F u := fun u hu =>
    (L.differentiableOn_weierstrassP.differentiableAt
      (hlat_open.mem_nhds (mt (hlat_iff u).mp hu))).sub
      (sigmaP_differentiableAt hτ hq_eq hu)
  have hL_lim : Tendsto (fun u => L.weierstrassP u - (u ^ 2)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (L.weierstrassPExcept 0) 0 :=
      (L.analyticAt_weierstrassPExcept 0).continuousAt
    have ht : Tendsto (L.weierstrassPExcept 0) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : L.weierstrassPExcept 0 0 = 0 := L.weierstrassPExcept_zero 0
      have hlim : Tendsto (L.weierstrassPExcept 0) (𝓝[≠] 0) (𝓝 (L.weierstrassPExcept 0 0)) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at hlim
    refine ht.congr fun u => ?_
    have hdef := L.weierstrassPExcept_def (0 : L.lattice) u
    simpa [one_div, sub_eq_add_neg] using hdef
  have hF_lim0 : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hL_lim.sub (tendsto_sigmaP_sub_inv_sq hτ hq_eq)).congr
      fun u => by simp only [F]; ring
  classical
  let H : ℂ → ℂ := fun u => if InLattice τ u then 0 else F u
  have hH_pos : ∀ {u}, InLattice τ u → H u = 0 := fun hu => by simp [H, hu]
  have hH_neg : ∀ {u}, ¬ InLattice τ u → H u = F u := fun hu => by simp [H, hu]
  have hH_1 : ∀ u, H (u + 1) = H u := fun u => by
    by_cases hu : InLattice τ u
    · rw [hH_pos (InLattice.add_one_iff.mpr hu), hH_pos hu]
    · rw [hH_neg (mt InLattice.add_one_iff.mp hu), hH_neg hu, hF_1 u]
  have hH_τ : ∀ u, H (u + τ) = H u := fun u => by
    by_cases hu : InLattice τ u
    · rw [hH_pos (InLattice.add_tau_iff.mpr hu), hH_pos hu]
    · rw [hH_neg (mt InLattice.add_tau_iff.mp hu), hH_neg hu, hF_τ u]
  have hH_diff : Differentiable ℂ H := by
    intro u₀
    by_cases hu₀ : InLattice τ u₀
    · rcases hu₀ with ⟨m, n, hmn⟩
      have hlat_ev : ∀ᶠ u in 𝓝[≠] u₀, ¬ InLattice τ u := by
        simpa using not_inLattice_shift_eventually hτ hq_eq 0 u₀
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hlat_ev
      have hcont : ContinuousAt H u₀ := by
        rw [continuousAt_iff_punctured_nhds, hH_pos ⟨m, n, hmn⟩]
        have htend : Tendsto (fun u => u - ((m : ℂ) + (n : ℂ) * τ)) (𝓝[≠] u₀) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h : Tendsto (fun u : ℂ => u - ((m : ℂ) + (n : ℂ) * τ)) (𝓝[≠] u₀)
                (𝓝 (u₀ - ((m : ℂ) + (n : ℂ) * τ))) :=
              ((continuous_id.sub continuous_const).tendsto u₀).mono_left nhdsWithin_le_nhds
            have h0 : u₀ - ((m : ℂ) + (n : ℂ) * τ) = 0 := by rw [hmn, sub_self]
            rwa [h0] at h
          · filter_upwards [self_mem_nhdsWithin] with u hu
            intro hsub
            rw [Set.mem_singleton_iff] at hsub
            exact Set.mem_compl_singleton_iff.mp hu (by linear_combination hsub - hmn)
        refine (hF_lim0.comp htend).congr' ?_
        filter_upwards [hlat_ev] with u hu
        dsimp only [Function.comp_def]
        rw [hH_neg hu,
          ← periodic_add_lattice hF_1 hF_τ m n (u - ((m : ℂ) + (n : ℂ) * τ)), sub_add_cancel]
      have hdiff_on : DifferentiableOn ℂ H (Metric.ball u₀ ρ \ {u₀}) := by
        intro u hu
        have hnot : ¬ InLattice τ u := hball ⟨hu.1, hu.2⟩
        have heq : H =ᶠ[𝓝 u] F :=
          Filter.eventually_of_mem ((isOpen_not_inLattice hτ hq_eq).mem_nhds hnot)
            fun _ hv => hH_neg hv
        exact ((hF_diff u hnot).congr_of_eventuallyEq heq).differentiableWithinAt
      have hbn : Metric.ball u₀ ρ ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ hρ
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hbn).mp
        ⟨hdiff_on, hcont⟩).differentiableAt hbn
    · have heq : H =ᶠ[𝓝 u₀] F :=
        Filter.eventually_of_mem ((isOpen_not_inLattice hτ hq_eq).mem_nhds hu₀)
          fun _ hv => hH_neg hv
      exact (hF_diff u₀ hu₀).congr_of_eventuallyEq heq
  have hconst := eq_const_of_doubly_periodic hτ hH_diff hH_1 hH_τ z 0
  rw [hH_neg hz, hH_pos (InLattice.zero τ)] at hconst
  exact sub_eq_zero.mp hconst

/-- Step 2: `sigma_pair_eq_weierstrassP_sub` for `L : PeriodPair` with `L.ω₁ = 1`, `L.ω₂ = τ`. -/
theorem sigma_pair_eq_weierstrassP_sub (L : PeriodPair) {τ q z w : ℂ} (hτ : 0 < τ.im)
    (hω₁ : L.ω₁ = 1) (hω₂ : L.ω₂ = τ)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    sigmaNormProd q (z - w) * sigmaNormProd q (z + w) /
        (sigmaNormProd q z ^ 2 * sigmaNormProd q w ^ 2) =
      L.weierstrassP w - L.weierstrassP z := by
  have hz' : ¬ InLattice τ z := mt (mem_lattice_iff_inLattice L hω₁ hω₂ z).mpr hz
  have hw' : ¬ InLattice τ w := mt (mem_lattice_iff_inLattice L hω₁ hω₂ w).mpr hw
  rw [sigma_pair_eq_sigmaP_sub hτ hq_eq hz' hw',
    weierstrassP_eq_sigmaP L hτ hω₁ hω₂ hq_eq hw',
    weierstrassP_eq_sigmaP L hτ hω₁ hω₂ hq_eq hz']

/-- Step 3: All 15 fields of `UniformizesTriple` for `L : PeriodPair` with ZERO
analytic uniformization assumptions beyond pure lattice non-membership. -/
theorem uniformizesTriple_of_periodPair (L : PeriodPair) {τ q zP zQ zZ : ℂ} (hτ : 0 < τ.im)
    (hω₁ : L.ω₁ = 1) (hω₂ : L.ω₂ = τ)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hlin : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬ InLattice τ ((a : ℂ) * zP + (b : ℂ) * zQ + (c : ℂ) * zZ)) :
    let hlat := mem_lattice_iff_inLattice L hω₁ hω₂
    let hP : zP ∉ L.lattice := mt (hlat zP).mp (by simpa using hlin 1 0 0 (by norm_num))
    let hQ : zQ ∉ L.lattice := mt (hlat zQ).mp (by simpa using hlin 0 1 0 (by norm_num))
    let hZ : zZ ∉ L.lattice := mt (hlat zZ).mp (by simpa using hlin 0 0 1 (by norm_num))
    let P : ShortWeierstrassPoint (-L.g₂ / 4) (-L.g₃ / 4) :=
      ⟨L.weierstrassP zP, (-1 / 2 : ℂ) * L.derivWeierstrassP zP,
        weierstrassP_map_neg_sign L zP hP⟩
    let Q : ShortWeierstrassPoint (-L.g₂ / 4) (-L.g₃ / 4) :=
      ⟨L.weierstrassP zQ, (-1 / 2 : ℂ) * L.derivWeierstrassP zQ,
        weierstrassP_map_neg_sign L zQ hQ⟩
    let Z : ShortWeierstrassPoint (-L.g₂ / 4) (-L.g₃ / 4) :=
      ⟨L.weierstrassP zZ, (-1 / 2 : ℂ) * L.derivWeierstrassP zZ,
        weierstrassP_map_neg_sign L zZ hZ⟩
    UniformizesTriple q (-L.g₂ / 4) (-L.g₃ / 4) zP zQ zZ P Q Z := by
  have hlat := mem_lattice_iff_inLattice L hω₁ hω₂
  have hderiv_eq : ∀ z, ¬ InLattice τ z → deriv L.weierstrassP z = L.derivWeierstrassP z :=
    fun z _ => congrFun L.deriv_weierstrassP z
  have hp_curve : ∀ z, ¬ InLattice τ z →
      (-(1 / 2 : ℂ) * deriv L.weierstrassP z) ^ 2 =
        L.weierstrassP z ^ 3 + (-L.g₂ / 4) * L.weierstrassP z + (-L.g₃ / 4) := fun z hz => by
    rw [hderiv_eq z hz, show -(1 / 2 : ℂ) = (-1 / 2 : ℂ) by ring]
    exact weierstrassP_map_neg_sign L z (mt (hlat z).mp hz)
  have hU := uniformizesTriple_of_eq_sigmaP hτ hq_eq
    (fun z hz => weierstrassP_eq_sigmaP L hτ hω₁ hω₂ hq_eq hz) hp_curve hlin
  have hP : ¬ InLattice τ zP := by simpa using hlin 1 0 0 (by norm_num)
  have hQ : ¬ InLattice τ zQ := by simpa using hlin 0 1 0 (by norm_num)
  have hZ : ¬ InLattice τ zZ := by simpa using hlin 0 0 1 (by norm_num)
  dsimp only at hU ⊢
  have hP_y : -(1 / 2 : ℂ) * deriv L.weierstrassP zP = (-1 / 2 : ℂ) * L.derivWeierstrassP zP := by
    rw [hderiv_eq zP hP]; ring
  have hQ_y : -(1 / 2 : ℂ) * deriv L.weierstrassP zQ = (-1 / 2 : ℂ) * L.derivWeierstrassP zQ := by
    rw [hderiv_eq zQ hQ]; ring
  have hZ_y : -(1 / 2 : ℂ) * deriv L.weierstrassP zZ = (-1 / 2 : ℂ) * L.derivWeierstrassP zZ := by
    rw [hderiv_eq zZ hZ]; ring
  exact {
    two_P := by dsimp only [psi2] at hU ⊢; rw [← hP_y]; exact hU.two_P
    two_Q := by dsimp only [psi2] at hU ⊢; rw [← hQ_y]; exact hU.two_Q
    two_Z := by dsimp only [psi2] at hU ⊢; rw [← hZ_y]; exact hU.two_Z
    three_P := by dsimp only [psi3] at hU ⊢; exact hU.three_P
    three_Q := by dsimp only [psi3] at hU ⊢; exact hU.three_Q
    three_Z := by dsimp only [psi3] at hU ⊢; exact hU.three_Z
    four_P := by dsimp only [psi4] at hU ⊢; rw [← hP_y]; exact hU.four_P
    four_Q := by dsimp only [psi4] at hU ⊢; rw [← hQ_y]; exact hU.four_Q
    four_Z := by dsimp only [psi4] at hU ⊢; rw [← hZ_y]; exact hU.four_Z
    pair_PQ := by dsimp only at hU ⊢; exact hU.pair_PQ
    pair_PZ := by dsimp only at hU ⊢; exact hU.pair_PZ
    pair_QZ := by dsimp only at hU ⊢; exact hU.pair_QZ
    chord_PQ := by dsimp only [chordX] at hU ⊢; rw [← hP_y, ← hQ_y]; exact hU.chord_PQ
    chord_QP := by dsimp only [chordX] at hU ⊢; rw [← hP_y, ← hQ_y]; exact hU.chord_QP
    three_point := by
      dsimp only [fsDet, fsVandermonde] at hU ⊢
      rw [← hP_y, ← hQ_y, ← hZ_y]
      exact hU.three_point
  }

/-- Step 4: Unconditional `IsAlgebraicRank3Net` for `sigma3Net q zP zQ zZ` attached to
`L : PeriodPair` — ZERO `SigmaAllNonzero` and ZERO `UniformizesTriple` hypotheses. -/
theorem isAlgebraicRank3Net_of_periodPair (L : PeriodPair) {τ q zP zQ zZ : ℂ} (hτ : 0 < τ.im)
    (hω₁ : L.ω₁ = 1) (hω₂ : L.ω₂ = τ)
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (hlin : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬ InLattice τ ((a : ℂ) * zP + (b : ℂ) * zQ + (c : ℂ) * zZ)) :
    let hlat := mem_lattice_iff_inLattice L hω₁ hω₂
    let hP : zP ∉ L.lattice := mt (hlat zP).mp (by simpa using hlin 1 0 0 (by norm_num))
    let hQ : zQ ∉ L.lattice := mt (hlat zQ).mp (by simpa using hlin 0 1 0 (by norm_num))
    let hZ : zZ ∉ L.lattice := mt (hlat zZ).mp (by simpa using hlin 0 0 1 (by norm_num))
    let P : ShortWeierstrassPoint (-L.g₂ / 4) (-L.g₃ / 4) :=
      ⟨L.weierstrassP zP, (-1 / 2 : ℂ) * L.derivWeierstrassP zP,
        weierstrassP_map_neg_sign L zP hP⟩
    let Q : ShortWeierstrassPoint (-L.g₂ / 4) (-L.g₃ / 4) :=
      ⟨L.weierstrassP zQ, (-1 / 2 : ℂ) * L.derivWeierstrassP zQ,
        weierstrassP_map_neg_sign L zQ hQ⟩
    let Z : ShortWeierstrassPoint (-L.g₂ / 4) (-L.g₃ / 4) :=
      ⟨L.weierstrassP zZ, (-1 / 2 : ℂ) * L.derivWeierstrassP zZ,
        weierstrassP_map_neg_sign L zZ hZ⟩
    IsAlgebraicRank3Net (-L.g₂ / 4) (-L.g₃ / 4) P Q Z (sigma3Net q zP zQ zZ) :=
  isAlgebraicRank3Net_sigma3Net
    (q_mem_ball hτ hq_eq)
    (uniformizesTriple_of_periodPair L hτ hω₁ hω₂ hq_eq hlin)
    (slice1Nonvanishing_of_not_inLattice hτ hq_eq hlin)

end PeriodPairBridge

end ClassicalEllipticModular.Rank3UniformizationProved

#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigmaAllNonzero_of_not_inLattice
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.slice1Nonvanishing_of_not_inLattice
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigma_pair_eq_sigmaP_sub
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigma_two_eq_neg_deriv_sigmaP
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigma_three_point_eq
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigmaP_add_eq_chordX
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigma_three_eq_psi3
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigma_four_eq_psi4
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.uniformizesTriple_sigmaP
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.sigma_pair_eq_weierstrassP_sub
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.uniformizesTriple_of_periodPair
#print axioms ClassicalEllipticModular.Rank3UniformizationProved.isAlgebraicRank3Net_of_periodPair
