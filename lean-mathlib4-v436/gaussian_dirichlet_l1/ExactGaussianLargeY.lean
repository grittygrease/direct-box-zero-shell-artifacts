import Mathlib

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace ExactGaussianLargeY

/-! ## Elementary calculus helpers -/

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} (_hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hsign : ∀ x ∈ Ioo a b, 0 ≤ g x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    exact (hderiv x hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    rw [(hderiv x hx').deriv]
    exact hsign x hx'

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {a b : ℝ} (_hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hsign : ∀ x ∈ Ioo a b, g x ≤ 0) : AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    exact (hderiv x hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    rw [(hderiv x hx').deriv]
    exact hsign x hx'

private lemma antitoneOn_Ioo_of_hasDerivAt_nonpos {a b : ℝ}
    {f g : ℝ → ℝ} (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hsign : ∀ x ∈ Ioo a b, g x ≤ 0) : AntitoneOn f (Ioo a b) := by
  have hcont : ContinuousOn f (Ioo a b) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ioo a b)) := by
    intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Ioo] using hx
    exact (hderiv x hx').differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo a b) hcont hdiff
  intro x hx
  have hx' : x ∈ Ioo a b := by simpa [interior_Ioo] using hx
  rw [(hderiv x hx').deriv]
  exact hsign x hx'

/-! ## Sharp eighth-order Taylor upper bound for cosine -/

private lemma hasDerivAt_poly4 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-x + x ^ 3 / 6) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)
    convert h using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x := by
    have h := (hasDerivAt_pow 4 x).div_const 24
    convert h using 1
    ring
  have h := h1.add h2
  convert h using 1

private lemma hasDerivAt_odd5 (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120) (1 - x ^ 2 / 2 + x ^ 4 / 24) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
    have h := (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
    convert h using 1
    · funext y
      simp only [id_eq, Pi.sub_apply, div_eq_mul_inv]
    · ring
  have h2 : HasDerivAt (fun y : ℝ => y ^ 5 / 120) (x ^ 4 / 24) x := by
    have h := (hasDerivAt_pow 5 x).div_const 120
    convert h using 1
    ring
  have h := h1.add h2
  convert h using 1

private lemma hasDerivAt_poly6 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
      (-x + x ^ 3 / 6 - x ^ 5 / 120) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24)
      (-x + x ^ 3 / 6) x := hasDerivAt_poly4 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 6 / 720) (x ^ 5 / 120) x := by
    have h := (hasDerivAt_pow 6 x).div_const 720
    convert h using 1
    ring
  have h := h1.sub h2
  convert h using 1

private lemma hasDerivAt_odd7 (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120)
      (1 - x ^ 2 / 2 + x ^ 4 / 24) x := hasDerivAt_odd5 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 7 / 5040) (x ^ 6 / 720) x := by
    have h := (hasDerivAt_pow 7 x).div_const 5040
    convert h using 1
    ring
  have h := h1.sub h2
  convert h using 1

private lemma hasDerivAt_poly8 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320)
      (-x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
      (-x + x ^ 3 / 6 - x ^ 5 / 120) x := hasDerivAt_poly6 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 8 / 40320) (x ^ 7 / 5040) x := by
    have h := (hasDerivAt_pow 8 x).div_const 40320
    convert h using 1
    ring
  have h := h1.add h2
  convert h using 1

private lemma cos_le_poly8 {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ π) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have hpi : 0 < π := Real.pi_pos
  have h4 : ∀ u ∈ Icc (0 : ℝ) π,
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    intro u hu
    let f : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
    have hmono : MonotoneOn f (Icc 0 π) := by
      apply monotoneOn_Icc_of_hasDerivAt_nonneg hpi.le
      · dsimp [f]
        fun_prop
      · intro x hx
        have h := (hasDerivAt_poly4 x).sub (Real.hasDerivAt_cos x)
        convert h using 1
      · intro x hx
        have hsin : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube (le_of_lt hx.1)
        linarith
    have h0 : f 0 = 0 := by dsimp [f]; norm_num
    have hle : f 0 ≤ f u := hmono ⟨le_rfl, hpi.le⟩ hu hu.1
    rw [h0] at hle
    dsimp [f] at hle
    linarith
  have h5 : ∀ u ∈ Icc (0 : ℝ) π,
      u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u ≥ 0 := by
    intro u hu
    let f : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x
    have hmono : MonotoneOn f (Icc 0 π) := by
      apply monotoneOn_Icc_of_hasDerivAt_nonneg hpi.le
      · dsimp [f]
        fun_prop
      · intro x hx
        have h := (hasDerivAt_odd5 x).sub (Real.hasDerivAt_sin x)
        convert h using 1
      · intro x hx
        have hc := h4 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        linarith
    have h0 : f 0 = 0 := by dsimp [f]; norm_num
    have hle : f 0 ≤ f u := hmono ⟨le_rfl, hpi.le⟩ hu hu.1
    rw [h0] at hle
    dsimp [f] at hle
    linarith
  have h6 : ∀ u ∈ Icc (0 : ℝ) π,
      Real.cos u ≥ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 := by
    intro u hu
    let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
    have hmono : MonotoneOn f (Icc 0 π) := by
      apply monotoneOn_Icc_of_hasDerivAt_nonneg hpi.le
      · dsimp [f]
        fun_prop
      · intro x hx
        have h := (Real.hasDerivAt_cos x).sub (hasDerivAt_poly6 x)
        convert h using 1
      · intro x hx
        have h5x := h5 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        linarith
    have h0 : f 0 = 0 := by dsimp [f]; norm_num
    have hle : f 0 ≤ f u := hmono ⟨le_rfl, hpi.le⟩ hu hu.1
    rw [h0] at hle
    dsimp [f] at hle
    linarith
  have h7 : ∀ u ∈ Icc (0 : ℝ) π,
      u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ Real.sin u := by
    intro u hu
    let f : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 - Real.sin x
    have hanti : AntitoneOn f (Icc 0 π) := by
      apply antitoneOn_Icc_of_hasDerivAt_nonpos hpi.le
      · dsimp [f]
        fun_prop
      · intro x hx
        have h := (hasDerivAt_odd7 x).sub (Real.hasDerivAt_sin x)
        convert h using 1
      · intro x hx
        have h6x := h6 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        linarith
    have h0 : f 0 = 0 := by dsimp [f]; norm_num
    have hle : f u ≤ f 0 := hanti ⟨le_rfl, hpi.le⟩ hu hu.1
    rw [h0] at hle
    dsimp [f] at hle
    linarith
  let f : ℝ → ℝ := fun x =>
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x
  have hmono : MonotoneOn f (Icc 0 π) := by
    apply monotoneOn_Icc_of_hasDerivAt_nonneg hpi.le
    · dsimp [f]
      fun_prop
    · intro x hx
      have h := (hasDerivAt_poly8 x).sub (Real.hasDerivAt_cos x)
      convert h using 1
    · intro x hx
      have h7x := h7 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      linarith
  have h0 : f 0 = 0 := by dsimp [f]; norm_num
  have hle : f 0 ≤ f t := hmono ⟨le_rfl, hpi.le⟩ ⟨ht0, htpi⟩ ht0
  rw [h0] at hle
  dsimp [f] at hle
  linarith

private lemma sin_sq_lower_taylor {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ π / 2) :
    u ^ 2 * (1 - u ^ 2 / 3 + 2 / 45 * u ^ 4 - (1 / 315 : ℝ) * u ^ 6) ≤
      Real.sin u ^ 2 := by
  have hcos := cos_le_poly8 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu0)
    (by linarith [hu, Real.pi_pos])
  rw [Real.sin_sq_eq_half_sub]
  have hpoly :
      1 / 2 - (1 - (2 * u) ^ 2 / 2 + (2 * u) ^ 4 / 24 - (2 * u) ^ 6 / 720 +
        (2 * u) ^ 8 / 40320) / 2 =
      u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - (1 / 315 : ℝ) * u ^ 8 := by
    ring
  have hbound :
      u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - (1 / 315 : ℝ) * u ^ 8 ≤
        1 / 2 - Real.cos (2 * u) / 2 := by
    nlinarith [hcos, hpoly]
  have hleft :
      u ^ 2 * (1 - u ^ 2 / 3 + 2 / 45 * u ^ 4 - (1 / 315 : ℝ) * u ^ 6) =
        u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - (1 / 315 : ℝ) * u ^ 8 := by
    ring
  linarith

private lemma inv_sin_sq_sub_inv_sq_le {u : ℝ} (hu0 : 0 < u) (hu : u ≤ π / 2) :
    1 / Real.sin u ^ 2 - 1 / u ^ 2 ≤ (1 / 3 : ℝ) + u ^ 2 / 9 := by
  set w : ℝ := u ^ 2 with hwdef
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hwlt : w < 2.468 := by
    dsimp [w]
    nlinarith [Real.pi_pos, Real.pi_lt_d4, hu]
  let A : ℝ := 1 - u ^ 2 / 3 + 2 / 45 * u ^ 4 - (1 / 315 : ℝ) * u ^ 6
  let Aw : ℝ := 1 - w / 3 + 2 / 45 * w ^ 2 - (1 / 315 : ℝ) * w ^ 3
  have hAw : A = Aw := by
    dsimp [A, Aw, w]
    ring
  have hAwpos : 0 < Aw := by
    have h1 : 0 < 1 - w / 3 := by linarith
    have h2 : 0 ≤ w ^ 2 * (2 / 45 - w / 315) := by
      apply mul_nonneg (sq_nonneg w)
      nlinarith
    have hAeq : Aw = (1 - w / 3) + w ^ 2 * (2 / 45 - w / 315) := by
      dsimp [Aw]; ring
    linarith
  have hApos : 0 < A := by rwa [hAw]
  have hsin_lower : u ^ 2 * A ≤ Real.sin u ^ 2 := by
    dsimp [A]
    exact sin_sq_lower_taylor hu0.le hu
  have hUpos : 0 < u ^ 2 * A := mul_pos (sq_pos_of_pos hu0) hApos
  have hinv : 1 / Real.sin u ^ 2 ≤ 1 / (u ^ 2 * A) :=
    one_div_le_one_div_of_le hUpos hsin_lower
  have hpoly_nonneg : 0 ≤ 126 - 72 * w + 11 * w ^ 2 - w ^ 3 := by
    have hquad : 0 ≤ w ^ 2 - (853 / 100 : ℝ) * w + 5093 / 100 := by
      nlinarith [sq_nonneg (w - 853 / 200)]
    have hlin : 0 ≤ (247 / 100 : ℝ) - w := by linarith
    have hconst : 0 ≤ (2029 / 10000 : ℝ) - (9 / 10000 : ℝ) * w := by linarith
    have hprod : 0 ≤ ((247 / 100 : ℝ) - w) *
        (w ^ 2 - (853 / 100 : ℝ) * w + 5093 / 100) :=
      mul_nonneg hlin hquad
    have hid : 126 - 72 * w + 11 * w ^ 2 - w ^ 3 =
        ((247 / 100 : ℝ) - w) * (w ^ 2 - (853 / 100 : ℝ) * w + 5093 / 100) +
          ((2029 / 10000 : ℝ) - (9 / 10000 : ℝ) * w) := by
      ring
    linarith
  have hAB : A * (1 + w / 3 + w ^ 2 / 9) - 1 =
      w ^ 2 * (126 - 72 * w + 11 * w ^ 2 - w ^ 3) / 2835 := by
    rw [hAw]
    dsimp [Aw]
    field_simp
    ring
  have hprod : 1 ≤ A * (1 + w / 3 + w ^ 2 / 9) := by
    have hw2 : 0 ≤ w ^ 2 * (126 - 72 * w + 11 * w ^ 2 - w ^ 3) / 2835 := by
      positivity
    linarith
  have hratio : (1 - A) / A ≤ w / 3 + w ^ 2 / 9 := by
    rw [div_le_iff₀ hApos]
    have := hprod
    nlinarith
  have hcalc : 1 / (u ^ 2 * A) - 1 / u ^ 2 = (1 - A) / A / w := by
    dsimp [w]
    field_simp [hu0.ne', hApos.ne']
  have hdiv : (1 - A) / A / w ≤ (1 / 3 : ℝ) + u ^ 2 / 9 := by
    rw [div_le_iff₀ hwpos]
    have hrew : ((1 / 3 : ℝ) + u ^ 2 / 9) * w = w / 3 + w ^ 2 / 9 := by
      dsimp [w]; ring
    rw [hrew]
    exact hratio
  calc
    1 / Real.sin u ^ 2 - 1 / u ^ 2
        ≤ 1 / (u ^ 2 * A) - 1 / u ^ 2 := by linarith
    _ = (1 - A) / A / w := hcalc
    _ ≤ (1 / 3 : ℝ) + u ^ 2 / 9 := hdiv

/-! ## The auxiliary one-variable secondary bound -/

private def gammaA : ℝ := 369 / 100
private def gammaB : ℝ := 108241 / 10000

private def gBound (x : ℝ) : ℝ :=
  gammaA + gammaB * x ^ 2 - 1 / (1 - x) ^ 2 - 1 / (2 - x) ^ 2 - 1 / x

private def gBoundDeriv (x : ℝ) : ℝ :=
  2 * gammaB * x - 2 / (1 - x) ^ 3 - 2 / (2 - x) ^ 3 + 1 / x ^ 2

private def gBoundDeriv2 (x : ℝ) : ℝ :=
  2 * gammaB - 6 / (1 - x) ^ 4 - 6 / (2 - x) ^ 4 - 2 / x ^ 3

private lemma hasDerivAt_const_div_sq_sub (a c x : ℝ) (hx : a - x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / (a - y) ^ 2) (2 * c / (a - x) ^ 3) x := by
  have hlin : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub a
  have hden : HasDerivAt (fun y : ℝ => (a - y) ^ 2) (-(2 * (a - x))) x := by
    have h := hlin.pow 2
    convert h using 1
    ring
  have hdiv := (hasDerivAt_const x c).div hden (pow_ne_zero 2 hx)
  convert hdiv using 1
  field_simp [hx]
  ring

private lemma hasDerivAt_const_div_cube_sub (a c x : ℝ) (hx : a - x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / (a - y) ^ 3) (3 * c / (a - x) ^ 4) x := by
  have hlin : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub a
  have hden : HasDerivAt (fun y : ℝ => (a - y) ^ 3) (-(3 * (a - x) ^ 2)) x := by
    have h := hlin.pow 3
    convert h using 1
    ring
  have hdiv := (hasDerivAt_const x c).div hden (pow_ne_zero 3 hx)
  convert hdiv using 1
  field_simp [hx]
  ring

private lemma hasDerivAt_gBound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gBound (gBoundDeriv x) x := by
  have hq : HasDerivAt (fun y : ℝ => gammaB * y ^ 2) (2 * gammaB * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul gammaB
    convert h using 1
    ring
  have hbase : HasDerivAt (fun y : ℝ => gammaA + gammaB * y ^ 2) (2 * gammaB * x) x := by
    have h := (hasDerivAt_const x gammaA).add hq
    convert h using 1
    ring
  have h1 : HasDerivAt (fun y : ℝ => 1 / (1 - y) ^ 2) (2 / (1 - x) ^ 3) x := by
    have h := hasDerivAt_const_div_sq_sub 1 1 x (by linarith)
    convert h using 1
    norm_num
  have h2 : HasDerivAt (fun y : ℝ => 1 / (2 - y) ^ 2) (2 / (2 - x) ^ 3) x := by
    have h := hasDerivAt_const_div_sq_sub 2 1 x (by linarith)
    convert h using 1
    norm_num
  have hxinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv (ne_of_gt hx0)
  have h3 : HasDerivAt (fun y : ℝ => - y⁻¹) ((x ^ 2)⁻¹) x := by
    convert hxinv.neg using 1
    ring
  have h := (((hbase.sub h1).sub h2).add h3)
  convert h using 1
  · funext y
    dsimp [gBound]
    ring
  · dsimp [gBoundDeriv]
    ring

private lemma hasDerivAt_gBoundDeriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gBoundDeriv (gBoundDeriv2 x) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * gammaB * y) (2 * gammaB) x := by
    have h := (hasDerivAt_id x).const_mul (2 * gammaB)
    convert h using 1
    · funext y
      simp only [id_eq]
    · ring
  have h1 : HasDerivAt (fun y : ℝ => -2 / (1 - y) ^ 3) (-6 / (1 - x) ^ 4) x := by
    have h := hasDerivAt_const_div_cube_sub 1 (-2) x (by linarith)
    convert h using 1
    norm_num
  have h2 : HasDerivAt (fun y : ℝ => -2 / (2 - y) ^ 3) (-6 / (2 - x) ^ 4) x := by
    have h := hasDerivAt_const_div_cube_sub 2 (-2) x (by linarith)
    convert h using 1
    norm_num
  have h3 : HasDerivAt (fun y : ℝ => 1 / y ^ 2) (-2 / x ^ 3) x := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      have h := hasDerivAt_pow 2 x
      convert h using 1
      ring
    have hinv := hpow.inv (pow_ne_zero 2 (ne_of_gt hx0))
    convert hinv using 1
    · funext y
      simp [one_div]
    · field_simp [ne_of_gt hx0]
  have h := ((hlin.add h1).add h2).add h3
  convert h using 1
  · funext y
    dsimp [gBoundDeriv]
    ring
  · dsimp [gBoundDeriv2]
    ring

private lemma continuousOn_gBound {a b : ℝ} (ha : (1 / 4 : ℝ) ≤ a) (hb : b ≤ 1 / 2) :
    ContinuousOn gBound (Icc a b) := by
  have hbase : ContinuousOn (fun x : ℝ => gammaA + gammaB * x ^ 2) (Icc a b) := by
    fun_prop
  have h1 : ContinuousOn (fun x : ℝ => 1 / (1 - x) ^ 2) (Icc a b) := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.sub continuousOn_id).pow 2
    · intro x hx
      have hxle : x ≤ 1 / 2 := le_trans hx.2 hb
      have hne : 1 - x ≠ 0 := by linarith
      exact pow_ne_zero 2 hne
  have h2 : ContinuousOn (fun x : ℝ => 1 / (2 - x) ^ 2) (Icc a b) := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.sub continuousOn_id).pow 2
    · intro x hx
      have hxle : x ≤ 1 / 2 := le_trans hx.2 hb
      have hne : 2 - x ≠ 0 := by linarith
      exact pow_ne_zero 2 hne
  have h3 : ContinuousOn (fun x : ℝ => 1 / x) (Icc a b) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id
    · intro x hx
      have hxge : 1 / 4 ≤ x := le_trans ha hx.1
      linarith
  have h := ((hbase.sub h1).sub h2).sub h3
  unfold gBound
  convert h using 1

private lemma gBoundDeriv2_nonpos {x : ℝ} (hx0 : 1 / 4 < x) (hx1 : x < 1 / 2) :
    gBoundDeriv2 x ≤ 0 := by
  have hxpos : 0 < x := by linarith
  have hxlt : x < 1 := by linarith
  have hden1pos : 0 < (1 - x) ^ 4 := pow_pos (by linarith) 4
  have hden1le : (1 - x) ^ 4 ≤ (3 / 4) ^ 4 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hterm1 : (512 / 27 : ℝ) ≤ 6 / (1 - x) ^ 4 := by
    rw [le_div_iff₀ hden1pos]
    nlinarith [hden1le]
  have hx3pos : 0 < x ^ 3 := pow_pos hxpos 3
  have hx3le : x ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hxpos.le hx1.le 3
  have hterm3 : (16 : ℝ) ≤ 2 / x ^ 3 := by
    rw [le_div_iff₀ hx3pos]
    nlinarith [hx3le]
  have hden2nonneg : 0 ≤ 6 / (2 - x) ^ 4 := by positivity
  have hval : gBoundDeriv2 x ≤ 108241 / 5000 - 512 / 27 - 16 := by
    dsimp [gBoundDeriv2, gammaB]
    linarith
  have hneg : (108241 / 5000 : ℝ) - 512 / 27 - 16 < 0 := by norm_num
  linarith

private lemma gBound_nonpos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) : gBound x ≤ 0 := by
  by_cases hsmall : x ≤ 1 / 4
  · have hB : gammaB * x ^ 2 ≤ gammaB * (1 / 4) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [gammaB]; norm_num)
      exact pow_le_pow_left₀ hx0.le hsmall 2
    have hden1pos : 0 < (1 - x) ^ 2 := pow_pos (by linarith) 2
    have hden1le : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have h1 : 1 ≤ 1 / (1 - x) ^ 2 := by
      rw [le_div_iff₀ hden1pos]
      nlinarith
    have hden2pos : 0 < (2 - x) ^ 2 := pow_pos (by linarith) 2
    have hden2le : (2 - x) ^ 2 ≤ 4 := by nlinarith
    have h2 : (1 / 4 : ℝ) ≤ 1 / (2 - x) ^ 2 := by
      simpa [one_div] using (one_div_le_one_div_of_le hden2pos hden2le)
    have h3 : (4 : ℝ) ≤ 1 / x := by
      rw [le_div_iff₀ hx0]
      linarith
    have hbound : gammaA + gammaB * (1 / 4) ^ 2 - 1 - 1 / 4 - 4 ≤ 0 := by
      dsimp [gammaA, gammaB]
      norm_num
    dsimp [gBound]
    linarith
  · have hxge : (1 / 4 : ℝ) ≤ x := le_of_not_ge hsmall
    have hxgt_quarter : (1 / 4 : ℝ) < x := lt_of_le_of_ne hxge (by
      intro h
      have hx : x = 1 / 4 := h.symm
      subst x
      norm_num at hsmall)
    have hanti : AntitoneOn gBoundDeriv (Ioo (1 / 4) (1 / 2)) := by
      apply antitoneOn_Ioo_of_hasDerivAt_nonpos
      · intro t ht
        exact hasDerivAt_gBoundDeriv (by linarith [ht.1]) (by linarith [ht.2])
      · intro t ht
        exact gBoundDeriv2_nonpos ht.1 ht.2
    have htan : gBound x ≤ gBound (12 / 25) + gBoundDeriv (12 / 25) * (x - 12 / 25) := by
      by_cases hxc : x < 12 / 25
      · have hcont : ContinuousOn gBound (Icc x (12 / 25)) :=
          continuousOn_gBound (le_trans hxge (by norm_num)) (by norm_num)
        have hderiv : ∀ t ∈ Ioo x (12 / 25), HasDerivAt gBound (gBoundDeriv t) t := by
          intro t ht
          exact hasDerivAt_gBound (by linarith [ht.1, hx0]) (by linarith [ht.2])
        obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope (f := gBound) (f' := gBoundDeriv)
          hxc hcont hderiv
        have hc_mem : c ∈ Ioo (1 / 4) (1 / 2) := by
          exact ⟨lt_trans hxgt_quarter hc.1, lt_trans hc.2 (by norm_num)⟩
        have hc_le : gBoundDeriv (12 / 25) ≤ gBoundDeriv c :=
          hanti hc_mem ⟨by norm_num, by norm_num⟩ (le_of_lt hc.2)
        have hden : 0 < 12 / 25 - x := by linarith
        have hle : gBoundDeriv (12 / 25) ≤ (gBound (12 / 25) - gBound x) / (12 / 25 - x) := by
          rwa [← hcslope]
        have hmul := (le_div_iff₀ hden).mp hle
        nlinarith
      · have hxle : 12 / 25 ≤ x := le_of_not_gt hxc
        by_cases hxe : x = 12 / 25
        · subst x; linarith
        · have hxlt : 12 / 25 < x := lt_of_le_of_ne hxle (Ne.symm hxe)
          have hcont : ContinuousOn gBound (Icc (12 / 25) x) :=
            continuousOn_gBound (by norm_num) hx1
          have hderiv : ∀ t ∈ Ioo (12 / 25) x, HasDerivAt gBound (gBoundDeriv t) t := by
            intro t ht
            exact hasDerivAt_gBound (by linarith [ht.1]) (by linarith [ht.2, hxlt, hx1])
          obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope (f := gBound) (f' := gBoundDeriv)
            hxlt hcont hderiv
          have hc_mem : c ∈ Ioo (1 / 4) (1 / 2) := by
            exact ⟨by linarith [hc.1], by linarith [hc.2, hx1]⟩
          have hc_ge : gBoundDeriv c ≤ gBoundDeriv (12 / 25) :=
            hanti ⟨by norm_num, by norm_num⟩ hc_mem (le_of_lt hc.1)
          have hden : 0 < x - 12 / 25 := by linarith
          have hle : (gBound x - gBound (12 / 25)) / (x - 12 / 25) ≤ gBoundDeriv (12 / 25) := by
            rwa [← hcslope]
          have hmul := (div_le_iff₀ hden).mp hle
          nlinarith
    have hg0 : gBound (12 / 25) ≤ -3 / 100 := by
      dsimp [gBound, gammaA, gammaB]
      norm_num
    have hgd0_lo : (-1 / 10 : ℝ) ≤ gBoundDeriv (12 / 25) := by
      dsimp [gBoundDeriv, gammaB]
      norm_num
    have hgd0_hi : gBoundDeriv (12 / 25) ≤ 0 := by
      dsimp [gBoundDeriv, gammaB]
      norm_num
    by_cases hxc : x ≤ 12 / 25
    · have hdelta0 : 0 ≤ 12 / 25 - x := by linarith
      have hdelta1 : 12 / 25 - x ≤ 23 / 100 := by linarith
      have hnegd : 0 ≤ -gBoundDeriv (12 / 25) := by linarith
      have hnegd_hi : -gBoundDeriv (12 / 25) ≤ (1 / 10 : ℝ) := by linarith
      have hprod : gBoundDeriv (12 / 25) * (x - 12 / 25) ≤ 23 / 1000 := by
        have heq : gBoundDeriv (12 / 25) * (x - 12 / 25) =
            (-gBoundDeriv (12 / 25)) * (12 / 25 - x) := by ring
        rw [heq]
        have hstep1 : (-gBoundDeriv (12 / 25)) * (12 / 25 - x) ≤
            (1 / 10 : ℝ) * (12 / 25 - x) :=
          mul_le_mul_of_nonneg_right hnegd_hi hdelta0
        have hstep2 : (1 / 10 : ℝ) * (12 / 25 - x) ≤ (1 / 10 : ℝ) * (23 / 100) :=
          mul_le_mul_of_nonneg_left hdelta1 (by norm_num)
        nlinarith
      linarith
    · have hxgt : 12 / 25 < x := lt_of_not_ge hxc
      have hprod : gBoundDeriv (12 / 25) * (x - 12 / 25) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg hgd0_hi
        linarith
      linarith

/-! ## Lower bound for the Gamma factor -/

private def gammaQ (x : ℝ) : ℝ :=
  Real.log (Real.pi * x / Real.sin (Real.pi * x)) + Real.log (1 - x) +
    Real.log (2 - x) - x * Real.log (Real.pi * x / 2) -
    2 * x * Real.log (3 * Real.sqrt Real.pi / 4) -
    (1 - 2 * x) * Real.log 2 - (1 / 10 : ℝ) * x * (1 - 2 * x)

private def gammaQDeriv (x : ℝ) : ℝ :=
  1 / x + (-Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x))) +
    (-1 / (1 - x)) + (-1 / (2 - x)) + (-Real.log (Real.pi * x / 2)) +
    (-1) + (-2 * Real.log (3 * Real.sqrt Real.pi / 4)) + (2 * Real.log 2) +
    (-((1 / 10 : ℝ) * (1 - 4 * x)))

private def gammaQDeriv2 (x : ℝ) : ℝ :=
  Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) +
    (-1 / (1 - x) ^ 2) + (-1 / (2 - x) ^ 2) + (-1 / x) + (2 / 5)

private lemma hasDerivAt_neg_one_div_sub (a x : ℝ) (hx : a - x ≠ 0) :
    HasDerivAt (fun y : ℝ => -1 / (a - y)) (-1 / (a - x) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub a
  have h := (hasDerivAt_const x (-1 : ℝ)).div hlin hx
  have hder : (0 * (a - x) - (-1) * (-1)) / (a - x) ^ 2 = -1 / (a - x) ^ 2 := by
    ring
  rw [hder] at h
  exact h

private lemma hasDerivAt_gammaQ {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt gammaQ (gammaQDeriv x) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hpi, hx1])
  have hnum : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    have h := (hasDerivAt_id x).const_mul Real.pi
    convert h using 1
    · funext y
      simp
    · ring
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x := by
    simpa [mul_comm] using hnum.sin
  have hquot : HasDerivAt (fun y : ℝ => Real.pi * y / Real.sin (Real.pi * y))
      ((Real.pi * Real.sin (Real.pi * x) -
        Real.pi * x * (Real.cos (Real.pi * x) * Real.pi)) /
        Real.sin (Real.pi * x) ^ 2) x :=
    hnum.div hsin hsinpos.ne'
  have hlog1 : HasDerivAt (fun y : ℝ => Real.log (Real.pi * y / Real.sin (Real.pi * y)))
      (1 / x - Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x))) x := by
    have hnonzero : Real.pi * x / Real.sin (Real.pi * x) ≠ 0 :=
      div_ne_zero (mul_ne_zero hpi.ne' hx0.ne') hsinpos.ne'
    have h := hquot.log hnonzero
    have hxpi : x * Real.pi ≠ 0 := mul_ne_zero hx0.ne' Real.pi_ne_zero
    have hsin' : Real.sin (x * Real.pi) ≠ 0 := by
      rw [mul_comm]
      exact hsinpos.ne'
    convert h using 1
    field_simp [hx0.ne', Real.pi_ne_zero, hxpi, hsin']
  have hlin1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hlog2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    have h := hlin1.log (by linarith : 1 - x ≠ 0)
    convert h using 1
  have hlin2 : HasDerivAt (fun y : ℝ => 2 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 2
  have hlog3 : HasDerivAt (fun y : ℝ => Real.log (2 - y)) (-1 / (2 - x)) x := by
    have h := hlin2.log (by linarith : 2 - x ≠ 0)
    convert h using 1
  have hlinhalf : HasDerivAt (fun y : ℝ => Real.pi * y / 2) (Real.pi / 2) x := by
    have h := (hasDerivAt_id x).const_mul (Real.pi / 2)
    convert h using 1
    · funext y
      simp only [id_eq]
      ring
    · ring
  have hloglin : HasDerivAt (fun y : ℝ => Real.log (Real.pi * y / 2)) (1 / x) x := by
    have h := hlinhalf.log (by positivity : Real.pi * x / 2 ≠ 0)
    convert h using 1
    field_simp [hx0.ne', hpi.ne']
  have hterm4 : HasDerivAt (fun y : ℝ => y * Real.log (Real.pi * y / 2))
      (Real.log (Real.pi * x / 2) + 1) x := by
    have h := (hasDerivAt_id x).mul hloglin
    convert h using 1
    · funext y
      rfl
    · simp only [id_eq]
      field_simp [hx0.ne']
  have hterm5 : HasDerivAt (fun y : ℝ => 2 * y * Real.log (3 * Real.sqrt Real.pi / 4))
      (2 * Real.log (3 * Real.sqrt Real.pi / 4)) x := by
    have h := (hasDerivAt_id x).const_mul (2 * Real.log (3 * Real.sqrt Real.pi / 4))
    convert h using 1
    · funext y
      simp only [id_eq]
      ring
    · ring
  have hlin2x : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
    have h := (hasDerivAt_id x).const_mul 2
    have h2 := (hasDerivAt_const x (1 : ℝ)).sub h
    convert h2 using 1
    · funext y
      simp [mul_comm]
    · ring
  have hterm6 : HasDerivAt (fun y : ℝ => (1 - 2 * y) * Real.log 2) (-2 * Real.log 2) x := by
    have h := hlin2x.mul_const (Real.log 2)
    exact h
  have hlin3 : HasDerivAt (fun y : ℝ => (1 / 10 : ℝ) * y) (1 / 10) x := by
    have h := (hasDerivAt_id x).const_mul (1 / 10 : ℝ)
    convert h using 1
    · funext y
      simp
    · ring
  have hterm7 : HasDerivAt (fun y : ℝ => (1 / 10 : ℝ) * y * (1 - 2 * y))
      ((1 / 10 : ℝ) * (1 - 4 * x)) x := by
    have h := hlin3.mul hlin2x
    convert h using 1
    ring_nf
  have h := ((((((hlog1.add hlog2).add hlog3).sub hterm4).sub hterm5).sub hterm6).sub hterm7)
  convert h using 1
  · funext y
    dsimp [gammaQ]
  · dsimp [gammaQDeriv]
    ring

private lemma hasDerivAt_gammaQDeriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt gammaQDeriv (gammaQDeriv2 x) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hpi, hx1])
  have h1x : HasDerivAt (fun y : ℝ => 1 / y) (-1 / x ^ 2) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx0.ne'
    convert h using 1
    · funext y
      simp
    · simp only [id_eq]
      field_simp [hx0.ne']
      ring
  have hnum : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    have h := (hasDerivAt_id x).const_mul Real.pi
    convert h using 1
    · funext y
      simp
    · ring
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x := hnum.cos
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x := hnum.sin
  have hquot : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y) / Real.sin (Real.pi * y))
      (((-Real.sin (Real.pi * x) * Real.pi) * Real.sin (Real.pi * x) -
        Real.cos (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)) /
        Real.sin (Real.pi * x) ^ 2) x :=
    hcos.div hsin hsinpos.ne'
  have hterm2 : HasDerivAt
      (fun y : ℝ => -Real.pi * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y)))
      (Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2) x := by
    have h := hquot.const_mul (-Real.pi)
    convert h using 1
    field_simp [hsinpos.ne']
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  have hterm3a : HasDerivAt (fun y : ℝ => -1 / (1 - y)) (-1 / (1 - x) ^ 2) x :=
    hasDerivAt_neg_one_div_sub 1 x (by linarith)
  have hterm3b : HasDerivAt (fun y : ℝ => -1 / (2 - y)) (-1 / (2 - x) ^ 2) x :=
    hasDerivAt_neg_one_div_sub 2 x (by linarith)
  have hlinhalf : HasDerivAt (fun y : ℝ => Real.pi * y / 2) (Real.pi / 2) x := by
    have h := (hasDerivAt_id x).const_mul (Real.pi / 2)
    convert h using 1
    · funext y
      simp only [id_eq]
      ring
    · ring
  have hloglin : HasDerivAt (fun y : ℝ => Real.log (Real.pi * y / 2)) (1 / x) x := by
    have h := hlinhalf.log (by positivity : Real.pi * x / 2 ≠ 0)
    convert h using 1
    field_simp [hx0.ne', hpi.ne']
  have hterm4 : HasDerivAt (fun y : ℝ => -Real.log (Real.pi * y / 2)) (-1 / x) x := by
    have h := hloglin.neg
    convert h using 1
    ring
  have hconst1 : HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 x := hasDerivAt_const x _
  have hconst2 : HasDerivAt (fun _ : ℝ => -2 * Real.log (3 * Real.sqrt Real.pi / 4)) 0 x :=
    hasDerivAt_const x _
  have hconst3 : HasDerivAt (fun _ : ℝ => 2 * Real.log 2) 0 x := hasDerivAt_const x _
  have hlin4 : HasDerivAt (fun y : ℝ => 1 - 4 * y) (-4) x := by
    have h := (hasDerivAt_id x).const_mul 4
    have h2 := (hasDerivAt_const x (1 : ℝ)).sub h
    convert h2 using 1
    · funext y
      simp [mul_comm]
    · ring
  have hterm6 : HasDerivAt (fun y : ℝ => -((1 / 10 : ℝ) * (1 - 4 * y))) (2 / 5) x := by
    have h := (hlin4.const_mul (1 / 10 : ℝ)).neg
    convert h using 1
    norm_num
  have h := ((((((((h1x.add hterm2).add hterm3a).add hterm3b).add hterm4).add hconst1).add
    hconst2).add hconst3).add hterm6)
  convert h using 1
  · funext y
    dsimp [gammaQDeriv]
  · dsimp [gammaQDeriv2]
    ring

private lemma continuousAt_gammaQ {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    ContinuousAt gammaQ x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hpi, hx0, hx1])
  have hlog1 : ContinuousAt (fun y : ℝ => Real.log (Real.pi * y / Real.sin (Real.pi * y))) x := by
    have hnum : ContinuousAt (fun y : ℝ => Real.pi * y) x := by fun_prop
    have hden : ContinuousAt (fun y : ℝ => Real.sin (Real.pi * y)) x := by fun_prop
    have hquot : ContinuousAt (fun y : ℝ => Real.pi * y / Real.sin (Real.pi * y)) x :=
      hnum.div hden hsinpos.ne'
    exact hquot.log (div_ne_zero (by positivity) hsinpos.ne')
  have hlog2 : ContinuousAt (fun y : ℝ => Real.log (1 - y)) x := by
    have h : ContinuousAt (fun y : ℝ => 1 - y) x := by fun_prop
    exact h.log (by linarith)
  have hlog3 : ContinuousAt (fun y : ℝ => Real.log (2 - y)) x := by
    have h : ContinuousAt (fun y : ℝ => 2 - y) x := by fun_prop
    exact h.log (by linarith)
  have hloglin : ContinuousAt (fun y : ℝ => Real.log (Real.pi * y / 2)) x := by
    have h : ContinuousAt (fun y : ℝ => Real.pi * y / 2) x := by fun_prop
    exact h.log (by positivity : Real.pi * x / 2 ≠ 0)
  have hterm4 : ContinuousAt (fun y : ℝ => y * Real.log (Real.pi * y / 2)) x :=
    continuousAt_id.mul hloglin
  have hterm5 : ContinuousAt (fun y : ℝ => 2 * y * Real.log (3 * Real.sqrt Real.pi / 4)) x := by
    fun_prop
  have hterm6 : ContinuousAt (fun y : ℝ => (1 - 2 * y) * Real.log 2) x := by
    fun_prop
  have hterm7 : ContinuousAt (fun y : ℝ => (1 / 10 : ℝ) * y * (1 - 2 * y)) x := by
    fun_prop
  have hcomb : ContinuousAt (fun y : ℝ =>
      Real.log (Real.pi * y / Real.sin (Real.pi * y)) + Real.log (1 - y) +
        Real.log (2 - y) - y * Real.log (Real.pi * y / 2) -
        2 * y * Real.log (3 * Real.sqrt Real.pi / 4) -
        (1 - 2 * y) * Real.log 2 - (1 / 10 : ℝ) * y * (1 - 2 * y)) x := by
    exact ((((((hlog1.add hlog2).add hlog3).sub hterm4).sub hterm5).sub hterm6).sub hterm7)
  unfold gammaQ
  exact hcomb

private lemma gammaQDeriv2_nonpos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    gammaQDeriv2 x ≤ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < (987 / 100 : ℝ) := by
    have hsq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
    have hnum : (3.1416 : ℝ) ^ 2 < 987 / 100 := by norm_num
    linarith
  have hpi4 : Real.pi ^ 4 < (987 / 100 : ℝ) ^ 2 := by
    have hpi2_nonneg : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    have h := pow_lt_pow_left₀ hpi2 hpi2_nonneg (by norm_num : (2 : ℕ) ≠ 0)
    rwa [show (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 by ring] at h
  have hux : Real.pi * x ≤ Real.pi / 2 := by nlinarith [hpi, hx1]
  have hsin := inv_sin_sq_sub_inv_sq_le (mul_pos hpi hx0) hux
  have hmul := mul_le_mul_of_nonneg_left hsin (sq_nonneg Real.pi)
  have hleft : Real.pi ^ 2 * (1 / Real.sin (Real.pi * x) ^ 2 - 1 / (Real.pi * x) ^ 2) =
      Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) := by
    field_simp [hx0.ne', hpi.ne']
    ring
  have hright : Real.pi ^ 2 * ((1 / 3 : ℝ) + (Real.pi * x) ^ 2 / 9) =
      Real.pi ^ 2 / 3 + Real.pi ^ 4 * x ^ 2 / 9 := by
    ring
  rw [hleft, hright] at hmul
  have hcoef1 : Real.pi ^ 2 / 3 ≤ (329 / 100 : ℝ) := by linarith [hpi2]
  have hcoef2 : Real.pi ^ 4 / 9 ≤ (108241 / 10000 : ℝ) := by
    have hnum : (987 / 100 : ℝ) ^ 2 / 9 = 108241 / 10000 := by norm_num
    linarith [hpi4, hnum]
  have hterm : Real.pi ^ 4 * x ^ 2 / 9 ≤ (108241 / 10000 : ℝ) * x ^ 2 := by
    calc Real.pi ^ 4 * x ^ 2 / 9 = (Real.pi ^ 4 / 9) * x ^ 2 := by ring
      _ ≤ (108241 / 10000 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg x)
  have hmain : Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) ≤
      (329 / 100 : ℝ) + (108241 / 10000 : ℝ) * x ^ 2 := by linarith
  have hgb := gBound_nonpos hx0 hx1.le
  have hneg1 : (-1 / (1 - x) ^ 2) = -(1 / (1 - x) ^ 2) := by ring
  have hneg2 : (-1 / (2 - x) ^ 2) = -(1 / (2 - x) ^ 2) := by ring
  have hneg3 : (-1 / x) = -(1 / x) := by ring
  have hgb' : gammaA + gammaB * x ^ 2 + (-1 / (1 - x) ^ 2) + (-1 / (2 - x) ^ 2) +
      (-1 / x) ≤ 0 := by
    unfold gBound at hgb
    linarith [hgb, hneg1, hneg2, hneg3]
  have hmain' : Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 + (-1 / x ^ 2) + (2 / 5) ≤
      gammaA + gammaB * x ^ 2 := by
    dsimp [gammaA, gammaB]
    linarith [hmain]
  dsimp [gammaQDeriv2]
  linarith [hmain', hgb']

private lemma gammaQ_half : gammaQ (1 / 2) = 0 := by
  dsimp [gammaQ]
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]
  rw [Real.log_div hpi.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.log_div hpi.ne' (by norm_num : (4 : ℝ) ≠ 0)]
  rw [Real.log_div (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hsqrt.ne')
    (by norm_num : (4 : ℝ) ≠ 0)]
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hsqrt.ne']
  rw [Real.log_sqrt hpi.le]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  ring

private lemma tendsto_gammaQ_zero : Tendsto gammaQ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hconst1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have hconst2 : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 2) := tendsto_const_nhds
  have hconstpi : Tendsto (fun _ : ℝ => Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) :=
    tendsto_const_nhds
  have harg_nhdsNE : Tendsto (fun x : ℝ => Real.pi * x) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.pi * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hconstpi.mul hid
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun x : ℝ => Real.pi * x) h0 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero hpi.ne' (ne_of_gt hx)
  have hsin_div : Tendsto (fun x : ℝ => Real.sin (Real.pi * x) / (Real.pi * x))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def] using Real.tendsto_sin_div_nhdsNE_zero.comp harg_nhdsNE
  have hinv : Tendsto (fun x : ℝ => (Real.sin (Real.pi * x) / (Real.pi * x))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hsin_div.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa using h
  have hratio : Tendsto (fun x : ℝ => Real.pi * x / Real.sin (Real.pi * x))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine Tendsto.congr' ?_ hinv
    have hlt : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 := by
      have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)
      exact nhdsWithin_le_nhds hmem
    filter_upwards [self_mem_nhdsWithin, hlt] with x hx0 hx1
    have hx0pos : (0 : ℝ) < x := by simpa using hx0
    have hsinpos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hpi, hx0pos, hx1])
    field_simp [hx0pos.ne', hsinpos.ne', hpi.ne']
  have hlog1 : Tendsto (fun x : ℝ => Real.log (Real.pi * x / Real.sin (Real.pi * x)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    simpa [Function.comp_def] using h
  have hlin2 : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hconst1.sub hid
    simpa using h
  have hlog2 : Tendsto (fun x : ℝ => Real.log (1 - x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hlin2
    simpa [Function.comp_def] using h
  have hlin3 : Tendsto (fun x : ℝ => 2 - x) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h := hconst2.sub hid
    simpa using h
  have hlog3 : Tendsto (fun x : ℝ => Real.log (2 - x)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 2)) := by
    have h := (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hlin3
    simpa only [Function.comp_def] using h
  have hxlog : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) (by norm_num)
    simpa [Real.rpow_one, mul_comm] using h
  have hxconst : Tendsto (fun x : ℝ => x * Real.log (Real.pi / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hid.mul_const (Real.log (Real.pi / 2))
    simpa using h
  have hsum4 : Tendsto (fun x : ℝ => x * Real.log x + x * Real.log (Real.pi / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hxlog.add hxconst
  have hterm4 : Tendsto (fun x : ℝ => x * Real.log (Real.pi * x / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Tendsto.congr' ?_ hsum4
    filter_upwards [self_mem_nhdsWithin] with x hx0
    have harg : Real.pi * x / 2 = x * (Real.pi / 2) := by ring
    rw [harg, Real.log_mul (ne_of_gt hx0) (by positivity : Real.pi / 2 ≠ 0)]
    ring
  have hterm5 : Tendsto (fun x : ℝ => 2 * x * Real.log (3 * Real.sqrt Real.pi / 4))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hid.const_mul (Real.log (3 * Real.sqrt Real.pi / 4))).const_mul 2
    have hfun : (fun x : ℝ => 2 * (Real.log (3 * Real.sqrt Real.pi / 4) * x)) =
        (fun x : ℝ => 2 * x * Real.log (3 * Real.sqrt Real.pi / 4)) := by
      funext x
      ring
    rw [hfun] at h
    simpa using h
  have hlin6 : Tendsto (fun x : ℝ => 1 - 2 * x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h2 : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hid.const_mul 2
    have h := hconst1.sub h2
    simpa using h
  have hterm6 : Tendsto (fun x : ℝ => (1 - 2 * x) * Real.log 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 2)) := by
    have h := hlin6.mul_const (Real.log 2)
    simpa using h
  have hterm7 : Tendsto (fun x : ℝ => (1 / 10 : ℝ) * x * (1 - 2 * x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hid.mul hlin6).const_mul (1 / 10 : ℝ)
    have hfun : (fun x : ℝ => (1 / 10 : ℝ) * (x * (1 - 2 * x))) =
        (fun x : ℝ => (1 / 10 : ℝ) * x * (1 - 2 * x)) := by
      funext x
      ring
    rw [hfun] at h
    simpa using h
  have htotal : Tendsto (fun x : ℝ =>
      Real.log (Real.pi * x / Real.sin (Real.pi * x)) + Real.log (1 - x) +
        Real.log (2 - x) - x * Real.log (Real.pi * x / 2) -
        2 * x * Real.log (3 * Real.sqrt Real.pi / 4) -
        (1 - 2 * x) * Real.log 2 - (1 / 10 : ℝ) * x * (1 - 2 * x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((((((hlog1.add hlog2).add hlog3).sub hterm4).sub hterm5).sub hterm6).sub hterm7)
    simpa using h
  unfold gammaQ
  exact htotal

private lemma gammaQ_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) : 0 ≤ gammaQ x := by
  by_contra hnot
  have hneg : gammaQ x < 0 := lt_of_not_ge hnot
  have hlim := tendsto_gammaQ_zero
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < x := by
    have hmem : Set.Iio x ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hx0
    exact nhdsWithin_le_nhds hmem
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), gammaQ x < gammaQ a := by
    have hmem : Set.Ioi (gammaQ x) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds hneg
    exact hlim.eventually hmem
  have h3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), (0 : ℝ) < a := self_mem_nhdsWithin
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < x ∧ gammaQ x < gammaQ a := by
    filter_upwards [h3, h1, h2] with a ha0 hax hqa
    exact ⟨ha0, hax, hqa⟩
  obtain ⟨a, ha0, hax, hqa⟩ := hev.exists
  have hcont1 : ContinuousOn gammaQ (Icc a x) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t ≤ 1 / 2 := le_of_lt (lt_of_le_of_lt ht.2 hx1)
    exact (continuousAt_gammaQ ht0 ht1).continuousWithinAt
  have hderiv1 : ∀ t ∈ Ioo a x, HasDerivAt gammaQ (gammaQDeriv t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 (le_of_lt ht.1)
    have ht1 : t < 1 / 2 := lt_of_lt_of_le ht.2 hx1.le
    exact hasDerivAt_gammaQ ht0 ht1
  obtain ⟨c1, hc1_mem, hc1_slope⟩ :=
    exists_hasDerivAt_eq_slope gammaQ gammaQDeriv hax hcont1 hderiv1
  have hc1_neg : gammaQDeriv c1 < 0 := by
    rw [hc1_slope]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hcont2 : ContinuousOn gammaQ (Icc x (1 / 2)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    exact (continuousAt_gammaQ ht0 ht.2).continuousWithinAt
  have hderiv2 : ∀ t ∈ Ioo x (1 / 2), HasDerivAt gammaQ (gammaQDeriv t) t := by
    intro t ht
    exact hasDerivAt_gammaQ (lt_trans hx0 ht.1) ht.2
  obtain ⟨c2, hc2_mem, hc2_slope⟩ :=
    exists_hasDerivAt_eq_slope gammaQ gammaQDeriv hx1 hcont2 hderiv2
  have hc2_pos : 0 < gammaQDeriv c2 := by
    rw [hc2_slope, gammaQ_half]
    exact div_pos (by linarith) (by linarith)
  have hanti : AntitoneOn gammaQDeriv (Ioo (0 : ℝ) (1 / 2)) :=
    antitoneOn_Ioo_of_hasDerivAt_nonpos
      (fun t ht => hasDerivAt_gammaQDeriv ht.1 ht.2)
      (fun t ht => gammaQDeriv2_nonpos ht.1 ht.2)
  have hc1_in : c1 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_trans ha0 hc1_mem.1, lt_trans hc1_mem.2 hx1⟩
  have hc2_in : c2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_trans hx0 hc2_mem.1, hc2_mem.2⟩
  have hc12 : c1 < c2 := lt_trans hc1_mem.2 hc2_mem.1
  have hle : gammaQDeriv c2 ≤ gammaQDeriv c1 := hanti hc1_in hc2_in hc12.le
  linarith

private lemma Gamma_three_halves : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  norm_num at h
  rw [hhalf] at h
  linarith

private lemma Gamma_five_halves : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  have h32 := Gamma_three_halves
  norm_num at h
  rw [h32] at h
  linarith

private lemma Gamma_three : Real.Gamma 3 = 2 := by
  have h := Real.Gamma_add_one (s := (2 : ℝ)) (by norm_num)
  rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.Gamma_two] at h
  calc Real.Gamma 3 = 2 * 1 := h
    _ = 2 := by norm_num

private lemma gammaQ_log_chain {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    gammaQ x + x * Real.log (Real.pi * x / 2) - Real.log x +
      (1 / 10 : ℝ) * x * (1 - 2 * x) ≤ Real.log (Real.Gamma x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinpos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hpi, hx1])
  have hconv : (Real.log ∘ Real.Gamma) (2 * x * (5 / 2) + (1 - 2 * x) * 3) ≤
      2 * x * (Real.log ∘ Real.Gamma) (5 / 2) + (1 - 2 * x) * (Real.log ∘ Real.Gamma) 3 := by
    exact Real.convexOn_log_Gamma.2 (show (5 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (3 : ℝ) ∈ Ioi 0 by norm_num) (by linarith) (by linarith) (by ring)
  have harg : 2 * x * (5 / 2) + (1 - 2 * x) * 3 = 3 - x := by ring
  simp only [Function.comp_apply] at hconv
  rw [harg, Gamma_five_halves, Gamma_three] at hconv
  have hG1 : Real.Gamma (2 - x) = (1 - x) * Real.Gamma (1 - x) := by
    have h := Real.Gamma_add_one (s := (1 - x)) (by linarith)
    rw [show (1 - x) + 1 = 2 - x by ring] at h
    exact h
  have hG2 : Real.Gamma (3 - x) = (2 - x) * Real.Gamma (2 - x) := by
    have h := Real.Gamma_add_one (s := (2 - x)) (by linarith)
    rw [show (2 - x) + 1 = 3 - x by ring] at h
    exact h
  have hGsub : Real.Gamma (3 - x) = (2 - x) * (1 - x) * Real.Gamma (1 - x) := by
    rw [hG2, hG1]
    ring
  have hlogGsub : Real.log (Real.Gamma (3 - x)) =
      Real.log (2 - x) + Real.log (1 - x) + Real.log (Real.Gamma (1 - x)) := by
    rw [hGsub]
    have h1x : 0 < 1 - x := by linarith
    have h2x : 0 < 2 - x := by linarith
    have hG : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos h1x
    rw [Real.log_mul (mul_ne_zero h2x.ne' h1x.ne') hG.ne']
    rw [Real.log_mul h2x.ne' h1x.ne']
  rw [hlogGsub] at hconv
  have hlog_refl : Real.log (Real.Gamma x) + Real.log (Real.Gamma (1 - x)) =
      Real.log (Real.pi / Real.sin (Real.pi * x)) := by
    have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    have hG1x : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos (by linarith)
    have h := congrArg Real.log (Real.Gamma_mul_Gamma_one_sub x)
    rw [Real.log_mul hGx.ne' hG1x.ne'] at h
    exact h
  have hloglin : Real.log (Real.pi * x / Real.sin (Real.pi * x)) =
      Real.log (Real.pi / Real.sin (Real.pi * x)) + Real.log x := by
    have harg2 : Real.pi * x / Real.sin (Real.pi * x) =
        (Real.pi / Real.sin (Real.pi * x)) * x := by ring
    rw [harg2, Real.log_mul (div_pos hpi hsinpos).ne' hx0.ne']
  have hlog_gamma5 : Real.log ((3 / 4 : ℝ) * Real.sqrt Real.pi) =
      Real.log (3 * Real.sqrt Real.pi / 4) := by
    congr 1
    ring
  rw [hlog_gamma5] at hconv
  dsimp [gammaQ]
  rw [hloglin]
  linarith [hconv, hlog_refl]

theorem gamma_lower_two_rpow_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 : ℝ) ^ (1 - p) / p * (1 + (1 / 20 : ℝ) * p * (1 - p)) ≤
      Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
  let x : ℝ := p / 2
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 / 2 := by dsimp [x]; linarith
  have hq : 0 ≤ gammaQ x := gammaQ_nonneg hx0 hx1
  have hchain := gammaQ_log_chain hx0 hx1
  have ht_nonneg : 0 ≤ (1 / 10 : ℝ) * x * (1 - 2 * x) := by
    have h1 : 0 ≤ 1 - 2 * x := by linarith
    positivity
  have hlogGamma : x * Real.log (Real.pi * x / 2) + (1 / 10 : ℝ) * x * (1 - 2 * x) ≤
      Real.log (Real.Gamma (1 + x)) := by
    have hGx_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    have hlogG1x : Real.log (Real.Gamma (1 + x)) =
        Real.log x + Real.log (Real.Gamma x) := by
      have h := Real.Gamma_add_one (s := x) hx0.ne'
      rw [show x + 1 = 1 + x by ring] at h
      rw [h, Real.log_mul hx0.ne' hGx_pos.ne']
    rw [hlogG1x]
    linarith
  have hbase_pos : 0 < Real.pi * x / 2 := by positivity
  have hbase_rpow_pos : 0 < (Real.pi * x / 2) ^ x := Real.rpow_pos_of_pos hbase_pos x
  have h1t_pos : 0 < 1 + (1 / 10 : ℝ) * x * (1 - 2 * x) := by linarith
  have hlog_prod : Real.log ((Real.pi * x / 2) ^ x *
        (1 + (1 / 10 : ℝ) * x * (1 - 2 * x))) ≤ Real.log (Real.Gamma (1 + x)) := by
    have hlog1 : Real.log ((Real.pi * x / 2) ^ x) = x * Real.log (Real.pi * x / 2) :=
      Real.log_rpow hbase_pos x
    have hlog2 : Real.log (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) ≤
        (1 / 10 : ℝ) * x * (1 - 2 * x) := by
      have h := Real.log_le_sub_one_of_pos h1t_pos
      linarith
    rw [Real.log_mul hbase_rpow_pos.ne' h1t_pos.ne', hlog1]
    linarith
  have hprod_pos : 0 < (Real.pi * x / 2) ^ x * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) :=
    mul_pos hbase_rpow_pos h1t_pos
  have hGamma1x_pos : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hprod_le : (Real.pi * x / 2) ^ x * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) ≤
      Real.Gamma (1 + x) :=
    (Real.log_le_log_iff hprod_pos hGamma1x_pos).mp hlog_prod
  have hG1x : Real.Gamma (1 + x) = x * Real.Gamma x := by
    have h := Real.Gamma_add_one (s := x) hx0.ne'
    rw [show x + 1 = 1 + x by ring] at h
    exact h
  rw [hG1x] at hprod_le
  have hpow_id : (2 : ℝ) ^ (1 - 2 * x) * (2 * Real.pi * x) ^ x =
      2 * (Real.pi * x / 2) ^ x := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hpix : 0 ≤ Real.pi * x := by positivity
    have h1 : (2 * Real.pi * x) ^ x = (2 : ℝ) ^ x * (Real.pi * x) ^ x := by
      have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
      rw [harg, Real.mul_rpow h2 hpix]
    have h2' : (Real.pi * x / 2) ^ x = (Real.pi * x) ^ x / (2 : ℝ) ^ x :=
      Real.div_rpow hpix h2 x
    rw [h1, h2']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have hpow : (2 : ℝ) ^ (1 - 2 * x) * (2 : ℝ) ^ x = (2 : ℝ) ^ (1 - x) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hpow2 : 2 * ((Real.pi * x) ^ x / (2 : ℝ) ^ x) =
        (2 : ℝ) ^ (1 - x) * (Real.pi * x) ^ x := by
      have h2x : (2 : ℝ) ^ (1 - x) = 2 * ((2 : ℝ) ^ x)⁻¹ := by
        rw [show (1 - x : ℝ) = 1 + (-x) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [Real.rpow_one, Real.rpow_neg (by norm_num)]
      rw [h2x]
      field_simp [h2pos.ne']
    calc (2 : ℝ) ^ (1 - 2 * x) * ((2 : ℝ) ^ x * (Real.pi * x) ^ x)
        = ((2 : ℝ) ^ (1 - 2 * x) * (2 : ℝ) ^ x) * (Real.pi * x) ^ x := by ring
      _ = (2 : ℝ) ^ (1 - x) * (Real.pi * x) ^ x := by rw [hpow]
      _ = 2 * ((Real.pi * x) ^ x / (2 : ℝ) ^ x) := hpow2.symm
  have hkey_x : (2 : ℝ) ^ (1 - 2 * x) / (2 * x) *
        (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) ≤
      Real.Gamma x / (2 * Real.pi * x) ^ x := by
    have hx2pos : 0 < 2 * x := by positivity
    have hdenpos : 0 < (2 * Real.pi * x) ^ x := Real.rpow_pos_of_pos (by positivity) x
    have hLHS : (2 : ℝ) ^ (1 - 2 * x) / (2 * x) *
          (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) =
        (2 : ℝ) ^ (1 - 2 * x) * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) / (2 * x) := by
      ring
    rw [hLHS, div_le_div_iff₀ hx2pos hdenpos]
    have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hprod_le h2nonneg
    have hL : (2 : ℝ) ^ (1 - 2 * x) * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) *
        (2 * Real.pi * x) ^ x =
        2 * ((Real.pi * x / 2) ^ x * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x))) := by
      calc (2 : ℝ) ^ (1 - 2 * x) * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) *
            (2 * Real.pi * x) ^ x
          = ((2 : ℝ) ^ (1 - 2 * x) * (2 * Real.pi * x) ^ x) *
              (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) := by ring
        _ = (2 * (Real.pi * x / 2) ^ x) *
              (1 + (1 / 10 : ℝ) * x * (1 - 2 * x)) := by rw [hpow_id]
        _ = 2 * ((Real.pi * x / 2) ^ x * (1 + (1 / 10 : ℝ) * x * (1 - 2 * x))) := by ring
    rw [hL]
    linarith
  have hkeyp : (2 : ℝ) ^ (1 - p) / p * (1 + (1 / 20 : ℝ) * p * (1 - p)) ≤
      Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
    have h := hkey_x
    have ht : (1 / 10 : ℝ) * x * (1 - 2 * x) = (1 / 20 : ℝ) * p * (1 - p) := by
      dsimp [x]
      ring
    have h1p : 1 - 2 * x = 1 - p := by dsimp [x]; ring
    have h2x : 2 * x = p := by dsimp [x]; ring
    have hpi_eq : 2 * Real.pi * x = Real.pi * p := by dsimp [x]; ring
    have hxdef : x = p / 2 := by dsimp [x]
    rw [ht, h1p, h2x, hpi_eq, hxdef, mul_comm Real.pi p] at h
    exact h
  exact hkeyp

/-! ## Cosine moment bound -/

private lemma intervalIntegrable_abs_rpow_of_nonneg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 a := by
  have hpow : IntervalIntegrable (fun x : ℝ => x ^ s) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hs
  refine hpow.congr_uIoo ?_
  intro x hx
  have hxpos : 0 < x := by
    have h := hx.1
    rwa [min_eq_left ha] at h
  change x ^ s = |x| ^ s
  rw [abs_of_pos hxpos]

private lemma intervalIntegrable_abs_rpow_neg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) 0 := by
  have h0a := intervalIntegrable_abs_rpow_of_nonneg (s := s) (a := a) hs ha
  have href : IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 (-a) := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => |x| ^ s)
      (a := 0) (b := a)).mp h0a
    simpa using h
  exact IntervalIntegrable.symm_iff.mp href

private lemma intervalIntegrable_abs_rpow_symm {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) a := by
  exact (intervalIntegrable_abs_rpow_neg hs ha).trans
    (intervalIntegrable_abs_rpow_of_nonneg hs ha)

private lemma integral_abs_rpow_Icc_symm (p a : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    ∫ θ in Set.Icc (-a) a, |θ| ^ (p - 1) = 2 * a ^ p / p := by
  have hs : -1 < p - 1 := by linarith
  have hIntNeg : IntervalIntegrable (fun x : ℝ => |x| ^ (p - 1)) volume (-a) 0 :=
    intervalIntegrable_abs_rpow_neg hs ha
  have hIntPos : IntervalIntegrable (fun x : ℝ => |x| ^ (p - 1)) volume 0 a :=
    intervalIntegrable_abs_rpow_of_nonneg hs ha
  have hsymm : ∫ x in (-a)..0, |x| ^ (p - 1) = ∫ x in 0..a, |x| ^ (p - 1) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := a)
      (f := fun x : ℝ => |x| ^ (p - 1))
    simpa [abs_neg] using hcomp.symm
  have hsplit : ∫ x in (-a)..a, |x| ^ (p - 1) =
      (∫ x in (-a)..0, |x| ^ (p - 1)) + ∫ x in 0..a, |x| ^ (p - 1) := by
    exact (intervalIntegral.integral_add_adjacent_intervals hIntNeg hIntPos).symm
  have hinterval : ∫ x in (-a)..a, |x| ^ (p - 1) = 2 * ∫ x in 0..a, |x| ^ (p - 1) := by
    rw [hsplit, hsymm]
    ring
  have h0a_eq : ∫ x in 0..a, |x| ^ (p - 1) = ∫ x in 0..a, x ^ (p - 1) := by
    refine intervalIntegral.integral_congr_Ioo_of_le ha ?_
    intro x hx
    change |x| ^ (p - 1) = x ^ (p - 1)
    rw [abs_of_pos hx.1]
  have hrpow : ∫ x in 0..a, x ^ (p - 1) = a ^ p / p := by
    have h := integral_rpow (a := (0 : ℝ)) (b := a) (r := p - 1) (Or.inl hs)
    have hsub : p - 1 + 1 = p := by ring
    rw [hsub] at h
    have hzero : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
    rw [hzero] at h
    simpa [sub_eq_add_neg, div_eq_mul_inv] using h
  have hset : ∫ θ in Set.Icc (-a) a, |θ| ^ (p - 1) =
      ∫ x in (-a)..a, |x| ^ (p - 1) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le]
    linarith
  rw [hset, hinterval, h0a_eq, hrpow]
  ring

private lemma integral_rpow_abs_sub_one_Icc (p : ℝ) (hp : 0 < p) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |θ| ^ (p - 1) = (2 : ℝ) ^ (1 - p) / p := by
  have h := integral_abs_rpow_Icc_symm p (1 / 2) hp (by norm_num)
  rw [h]
  have hpow : (2 : ℝ) ^ (1 - p) = 2 * (1 / 2 : ℝ) ^ p := by
    have hhalf : (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-p) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [hhalf, show (1 : ℝ) - p = 1 + (-p) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hpow]

private lemma integral_symm_of_even {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hint : IntervalIntegrable g volume (-a) a) (heven : ∀ x, g (-x) = g x) :
    ∫ x in (-a)..a, g x = 2 * ∫ x in (0 : ℝ)..a, g x := by
  have hNeg : IntervalIntegrable g volume (-a) 0 := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by linarith : -a ≤ 0), Set.uIcc_of_le (by linarith : -a ≤ a)]
    intro x hx
    exact ⟨hx.1, le_trans hx.2 ha⟩
  have hPos : IntervalIntegrable g volume 0 a := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ a), Set.uIcc_of_le (by linarith : -a ≤ a)]
    intro x hx
    exact ⟨le_trans (neg_nonpos.mpr ha) hx.1, hx.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hNeg hPos
  have hsymm : ∫ x in (-a)..0, g x = ∫ x in (0 : ℝ)..a, g x := by
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := a)
    rw [neg_zero] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x _
    exact heven x
  rw [← hsplit, hsymm]
  ring

private lemma intervalIntegrable_trig_abs_rpow {p : ℝ} (hp0 : 0 < p)
    (trig : ℝ → ℝ) (htrig_meas : Measurable trig) (htrig_bd : ∀ x, |trig x| ≤ 1) :
    IntervalIntegrable (fun θ : ℝ => trig θ * |θ| ^ (p - 1)) volume (-(1 / 2 : ℝ)) (1 / 2) := by
  have hs : -1 < p - 1 := by linarith
  have hpow := intervalIntegrable_abs_rpow_symm (s := p - 1) (a := (1 / 2 : ℝ)) hs (by norm_num)
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => trig θ * |θ| ^ (p - 1))
      (volume.restrict (Set.uIoc (-(1 / 2 : ℝ)) (1 / 2))) := by
    apply Measurable.aestronglyMeasurable
    exact htrig_meas.mul ((by fun_prop : Continuous fun θ : ℝ => |θ|).measurable.pow_const (p - 1))
  have hle : (fun θ : ℝ => ‖trig θ * |θ| ^ (p - 1)‖)
      ≤ᵐ[volume.restrict (Set.uIoc (-(1 / 2 : ℝ)) (1 / 2))]
      fun θ : ℝ => |θ| ^ (p - 1) := by
    filter_upwards with θ
    have hnn : 0 ≤ |θ| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg θ) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    calc |trig θ| * |θ| ^ (p - 1) ≤ 1 * |θ| ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (htrig_bd θ) hnn
      _ = |θ| ^ (p - 1) := one_mul _
  exact hpow.mono_fun' hmeas hle

private lemma tendsto_intervalIntegral_nhdsGT_zero {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg_meas : Measurable g) (hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) b) volume) :
    Tendsto (fun ε : ℝ => ∫ x in ε..b, g x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Set.Ioc (0 : ℝ) b, g x)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) b)
  let F : ℝ → ℝ → ℝ := fun ε x => (Set.Ioc ε b).indicator g x
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) μ := by
    filter_upwards with ε
    exact (hg_meas.indicator measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖F ε x‖ ≤ ‖g x‖ := by
    filter_upwards with ε
    filter_upwards with x
    dsimp [F]
    by_cases hx : x ∈ Set.Ioc ε b
    · simp [hx]
    · simp [hx]
  have hbound_int : Integrable (fun x => ‖g x‖) μ := hg_int.norm
  have h_lim : ∀ᵐ x ∂μ, Tendsto (fun ε : ℝ => F ε x) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < x := by
      have hmem : Set.Iio x ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hx0
      exact nhdsWithin_le_nhds hmem
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with ε hε
    have hxmem : x ∈ Set.Ioc ε b := ⟨hε, hx.2⟩
    simp [F, hxmem]
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0 : ℝ)) (F := F) (f := g) (bound := fun x => ‖g x‖)
    hF_meas h_bound hbound_int h_lim
  refine Tendsto.congr' ?_ h
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < b := by
    have hmem : Set.Iio b ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hb
    exact nhdsWithin_le_nhds hmem
  filter_upwards [hev_pos, hev_lt] with ε hε0 hεb
  change (∫ x, F ε x ∂μ) = ∫ x in ε..b, g x
  have h1 : ∫ x, F ε x ∂μ = ∫ x in Set.Ioc (0 : ℝ) b, (Set.Ioc ε b).indicator g x := rfl
  rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ) b ∩ Set.Ioc ε b = Set.Ioc ε b := by
    ext x
    constructor
    · intro hx; exact hx.2
    · intro hx; exact ⟨⟨lt_trans hε0 hx.1, hx.2⟩, hx⟩
  rw [hinter, ← intervalIntegral.integral_of_le hεb.le]

private lemma tendsto_sin_mul_rpow_zero {p : ℝ} (hp0 : 0 < p) :
    Tendsto (fun ε : ℝ => Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpow : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hp0.ne'] at h
  have h_abs : Tendsto (fun ε : ℝ => |Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1)|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hpow
    · filter_upwards with ε
      exact abs_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := by simpa using hε
      have hεp : 0 ≤ ε ^ (p - 1) := Real.rpow_nonneg hε0.le _
      have hsin : |Real.sin (Real.pi * ε)| ≤ Real.pi * ε := by
        have h := Real.abs_sin_le_abs (x := Real.pi * ε)
        rwa [abs_of_nonneg (mul_nonneg Real.pi_pos.le hε0.le)] at h
      have hεpow : ε * ε ^ (p - 1) = ε ^ p := by
        calc ε * ε ^ (p - 1) = ε ^ 1 * ε ^ (p - 1) := by rw [Real.rpow_one]
          _ = ε ^ (1 + (p - 1)) := (Real.rpow_add hε0 1 (p - 1)).symm
          _ = ε ^ p := by congr 1; ring
      rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_nonneg hεp]
      calc |Real.sin (Real.pi * ε)| / Real.pi * ε ^ (p - 1)
          ≤ (Real.pi * ε) / Real.pi * ε ^ (p - 1) := by
            apply mul_le_mul_of_nonneg_right _ hεp
            exact div_le_div_of_nonneg_right hsin Real.pi_pos.le
        _ = ε * ε ^ (p - 1) := by field_simp [Real.pi_ne_zero]
        _ = ε ^ p := hεpow
  exact (tendsto_zero_iff_abs_tendsto_zero
    (f := fun ε : ℝ => Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1))).mpr (by
      simpa [Function.comp_def] using h_abs)

private lemma integrableOn_cos_pi_mul_rpow {p : ℝ} (hp0 : 0 < p) :
    IntegrableOn (fun θ : ℝ => Real.cos (Real.pi * θ) * θ ^ (p - 1)) (Set.Ioc (0 : ℝ) 1) volume := by
  have hs : -1 < p - 1 := by linarith
  have hpow : IntervalIntegrable (fun θ : ℝ => θ ^ (p - 1)) volume (0 : ℝ) 1 :=
    intervalIntegral.intervalIntegrable_rpow' hs
  have hpowI : IntegrableOn (fun θ : ℝ => θ ^ (p - 1)) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hpow
  refine Integrable.mono' hpowI ?_ ?_
  · exact (((by fun_prop : Continuous fun θ : ℝ => Real.cos (Real.pi * θ)).measurable).mul
      (measurable_id.pow_const (p - 1))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hnn : 0 ≤ θ ^ (p - 1) := Real.rpow_nonneg hθ.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    calc |Real.cos (Real.pi * θ)| * θ ^ (p - 1) ≤ 1 * θ ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hnn
      _ = θ ^ (p - 1) := one_mul _

private lemma integrableOn_sin_pi_mul_rpow {p : ℝ} (hp0 : 0 < p) :
    IntegrableOn (fun θ : ℝ => Real.sin (Real.pi * θ) * θ ^ (p - 2)) (Set.Ioc (0 : ℝ) 1) volume := by
  have hs : -1 < p - 1 := by linarith
  have hpow : IntegrableOn (fun θ : ℝ => Real.pi * θ ^ (p - 1)) (Set.Ioc (0 : ℝ) 1) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (a := (0 : ℝ)) (b := 1) hs
    have hI : IntegrableOn (fun θ : ℝ => θ ^ (p - 1)) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h
    exact hI.const_mul Real.pi
  refine Integrable.mono' hpow ?_ ?_
  · exact (((by fun_prop : Continuous fun θ : ℝ => Real.sin (Real.pi * θ)).measurable).mul
      (measurable_id.pow_const (p - 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hnn : 0 ≤ θ ^ (p - 2) := Real.rpow_nonneg hθ0.le _
    have hsin : |Real.sin (Real.pi * θ)| ≤ Real.pi * θ := by
      have h := Real.abs_sin_le_abs (x := Real.pi * θ)
      rwa [abs_of_nonneg (mul_nonneg Real.pi_pos.le hθ0.le)] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    calc |Real.sin (Real.pi * θ)| * θ ^ (p - 2)
        ≤ (Real.pi * θ) * θ ^ (p - 2) := mul_le_mul_of_nonneg_right hsin hnn
      _ = Real.pi * (θ * θ ^ (p - 2)) := by ring
      _ = Real.pi * θ ^ (p - 1) := by
            congr 1
            calc θ * θ ^ (p - 2) = θ ^ 1 * θ ^ (p - 2) := by rw [Real.rpow_one]
              _ = θ ^ (1 + (p - 2)) := (Real.rpow_add hθ0 1 (p - 2)).symm
              _ = θ ^ (p - 1) := by congr 1; ring

private lemma cos0_ibp_eps {p : ℝ} (_hp0 : 0 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ θ in ε..1, Real.cos (Real.pi * θ) * θ ^ (p - 1) =
      - (Real.sin (Real.pi * ε) / Real.pi) * ε ^ (p - 1) +
        ((1 - p) / Real.pi) *
          ∫ θ in ε..1, Real.sin (Real.pi * θ) * θ ^ (p - 2) := by
  have hderU : ∀ t ∈ Set.uIcc ε 1,
      HasDerivAt (fun s : ℝ => s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hε1] at ht
    have htpos : 0 < t := lt_of_lt_of_le hε0 ht.1
    have h := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl htpos.ne')
    have hder : (p - 1) * t ^ (p - 1 - 1) = (p - 1) * t ^ (p - 2) := by
      rw [show p - 1 - 1 = p - 2 by ring]
    exact h.congr_deriv hder
  have hderV : ∀ t ∈ Set.uIcc ε 1,
      HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * t)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      have h := (hasDerivAt_id t).const_mul Real.pi
      convert h using 1
      · funext s; simp
      · ring
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s))
        (Real.cos (Real.pi * t) * Real.pi) t := by simpa [mul_comm] using hlin.sin
    have hdiv := hsin.div_const Real.pi
    have hder : (Real.cos (Real.pi * t) * Real.pi) / Real.pi = Real.cos (Real.pi * t) := by
      field_simp [Real.pi_ne_zero]
    exact hdiv.congr_deriv hder
  have hu' : IntervalIntegrable (fun t : ℝ => (p - 1) * t ^ (p - 2)) volume ε 1 := by
    have hcont : ContinuousOn (fun t : ℝ => (p - 1) * t ^ (p - 2)) (Set.Icc ε 1) := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hε0 ht.1
      have hc : ContinuousAt (fun s : ℝ => s ^ (p - 2)) t :=
        Real.continuousAt_rpow_const t (p - 2) (Or.inl htpos.ne')
      exact (continuousAt_const.mul hc).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hε1
  have hv' : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t)) volume ε 1 := by
    have hcont : Continuous (fun t : ℝ => Real.cos (Real.pi * t)) := by fun_prop
    exact hcont.continuousOn.intervalIntegrable_of_Icc hε1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := ε) (b := 1)
    hderU hderV hu' hv'
  have hv1 : Real.sin (Real.pi * 1) / Real.pi = 0 := by
    rw [mul_one, Real.sin_pi]
    simp
  rw [hv1, mul_zero, zero_sub] at hibp
  have hu'v : ∫ t in ε..1, ((p - 1) * t ^ (p - 2)) * (Real.sin (Real.pi * t) / Real.pi) =
      ((p - 1) / Real.pi) * ∫ t in ε..1, Real.sin (Real.pi * t) * t ^ (p - 2) := by
    have hfun : ∀ t : ℝ, ((p - 1) * t ^ (p - 2)) * (Real.sin (Real.pi * t) / Real.pi) =
        ((p - 1) / Real.pi) * (Real.sin (Real.pi * t) * t ^ (p - 2)) := by
      intro t
      ring
    rw [intervalIntegral.integral_congr (fun t _ => hfun t)]
    rw [intervalIntegral.integral_const_mul]
  have hcomm : ∫ t in ε..1, Real.cos (Real.pi * t) * t ^ (p - 1) =
      ∫ t in ε..1, t ^ (p - 1) * Real.cos (Real.pi * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hcomm, hibp, hu'v]
  ring

private lemma cos0_integral_eq {p : ℝ} (hp0 : 0 < p) :
    ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * u) * u ^ (p - 1) =
      ((1 - p) / Real.pi) * ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * u ^ (p - 2) := by
  have hmeas_cos : Measurable
      (fun θ : ℝ => Real.cos (Real.pi * θ) * θ ^ (p - 1)) :=
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos (Real.pi * θ)).measurable).mul
      (measurable_id.pow_const (p - 1))
  have hmeas_sin : Measurable
      (fun θ : ℝ => Real.sin (Real.pi * θ) * θ ^ (p - 2)) :=
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin (Real.pi * θ)).measurable).mul
      (measurable_id.pow_const (p - 2))
  have hint_cos := integrableOn_cos_pi_mul_rpow (p := p) hp0
  have hint_sin := integrableOn_sin_pi_mul_rpow (p := p) hp0
  have hL := tendsto_intervalIntegral_nhdsGT_zero (g := fun θ : ℝ => Real.cos (Real.pi * θ) * θ ^ (p - 1))
    (b := 1) (by norm_num) hmeas_cos hint_cos
  have hS := tendsto_intervalIntegral_nhdsGT_zero (g := fun θ : ℝ => Real.sin (Real.pi * θ) * θ ^ (p - 2))
    (b := 1) (by norm_num) hmeas_sin hint_sin
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hL
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hS
  have hB := tendsto_sin_mul_rpow_zero (p := p) hp0
  have hBneg : Tendsto (fun ε : ℝ => - (Real.sin (Real.pi * ε) / Real.pi) * ε ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hneg : Tendsto (fun ε : ℝ => -(Real.sin (Real.pi * ε) / Real.pi * ε ^ (p - 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hB.neg
    refine Tendsto.congr ?_ hneg
    intro ε
    ring
  have hR := hBneg.add (hS.const_mul ((1 - p) / Real.pi))
  have hlt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := by
    have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)
    exact nhdsWithin_le_nhds hmem
  have hEqLim : Tendsto (fun ε : ℝ => ∫ θ in ε..1, Real.cos (Real.pi * θ) * θ ^ (p - 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (0 + ((1 - p) / Real.pi) * ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * u ^ (p - 2))) := by
    refine Tendsto.congr' ?_ hR
    filter_upwards [self_mem_nhdsWithin, hlt1] with ε hε0 hε1
    have hε0pos : 0 < ε := by simpa using hε0
    exact (cos0_ibp_eps hp0 hε0pos hε1.le).symm
  have huniq := tendsto_nhds_unique hL hEqLim
  simpa using huniq

private def altC (p : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2)

private def altL (p : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * u) * (u + (k : ℝ)) ^ (p - 1)

private lemma intervalIntegrable_sin_add_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    IntervalIntegrable (fun u : ℝ => Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2))
      volume (0 : ℝ) 1 := by
  have hs : -1 < p - 1 := by linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hbound : IntervalIntegrable (fun u : ℝ => Real.pi * u ^ (p - 1)) volume (0 : ℝ) 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hs).const_mul Real.pi
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    apply Measurable.aestronglyMeasurable
    exact (((by fun_prop : Continuous fun u : ℝ => Real.sin (Real.pi * u)).measurable).mul
      (((by fun_prop : Continuous fun u : ℝ => u + (k : ℝ)).measurable).pow_const (p - 2)))
  have hle : (fun u : ℝ => ‖Real.sin (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2)‖)
      ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] fun u : ℝ => Real.pi * u ^ (p - 1) := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hnn : 0 ≤ (u + (k : ℝ)) ^ (p - 2) :=
      Real.rpow_nonneg (by linarith [hk, hu0.le]) _
    have hsin : |Real.sin (Real.pi * u)| ≤ Real.pi * u := by
      have h := Real.abs_sin_le_abs (x := Real.pi * u)
      rwa [abs_of_nonneg (mul_nonneg Real.pi_pos.le hu0.le)] at h
    have hbase_le : (u + (k : ℝ)) ^ (p - 2) ≤ u ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hu0 (by linarith [hk, hu0.le])
        (by linarith : p - 2 ≤ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    calc |Real.sin (Real.pi * u)| * (u + (k : ℝ)) ^ (p - 2)
        ≤ (Real.pi * u) * (u + (k : ℝ)) ^ (p - 2) := mul_le_mul_of_nonneg_right hsin hnn
      _ ≤ (Real.pi * u) * u ^ (p - 2) :=
          mul_le_mul_of_nonneg_left hbase_le (mul_nonneg Real.pi_pos.le hu0.le)
      _ = Real.pi * (u * u ^ (p - 2)) := by ring
      _ = Real.pi * u ^ (p - 1) := by
            congr 1
            calc u * u ^ (p - 2) = u ^ 1 * u ^ (p - 2) := by rw [Real.rpow_one]
              _ = u ^ (1 + (p - 2)) := (Real.rpow_add hu0 1 (p - 2)).symm
              _ = u ^ (p - 1) := by congr 1; ring
  exact hbound.mono_fun' hmeas hle

private lemma altC_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    0 ≤ altC p k := by
  unfold altC
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro u hu
  have hsin : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hu.1)
      (by nlinarith [Real.pi_pos, hu.2])
  have hbase : 0 ≤ (u + (k : ℝ)) ^ (p - 2) :=
    Real.rpow_nonneg (by
      have hu0 : 0 ≤ u := hu.1
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith) _
  exact mul_nonneg hsin hbase

private lemma altC_antitone {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Antitone (altC p) := by
  intro i j hij
  have hleft : IntegrableOn
      (fun u : ℝ => Real.sin (Real.pi * u) * (u + (i : ℝ)) ^ (p - 2))
      (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegrable_sin_add_rpow hp0 hp1 i)
  have hright : IntegrableOn
      (fun u : ℝ => Real.sin (Real.pi * u) * (u + (j : ℝ)) ^ (p - 2))
      (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegrable_sin_add_rpow hp0 hp1 j)
  unfold altC
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.integral_mono_ae hright hleft ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 : 0 < u := hu.1
  have hsin : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hu0.le)
      (by nlinarith [Real.pi_pos, hu.2, hu0])
  have hbase : 0 < u + (i : ℝ) := by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hle : (u + (j : ℝ)) ^ (p - 2) ≤ (u + (i : ℝ)) ^ (p - 2) :=
    Real.rpow_le_rpow_of_nonpos hbase (by linarith) (by linarith : p - 2 ≤ 0)
  exact mul_le_mul_of_nonneg_left hle hsin

private lemma altC_zero_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    altC p 0 ≤ Real.pi / p := by
  have hIntL' : IntervalIntegrable
      (fun u : ℝ => Real.sin (Real.pi * u) * u ^ (p - 2)) volume (0 : ℝ) 1 := by
    simpa using intervalIntegrable_sin_add_rpow hp0 hp1 0
  have hIntR : IntervalIntegrable (fun u : ℝ => Real.pi * u ^ (p - 1)) volume (0 : ℝ) 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul Real.pi
  have hmono : (∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) * u ^ (p - 2)) ≤
      ∫ u in (0 : ℝ)..1, Real.pi * u ^ (p - 1) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hIntL' hIntR ?_
    intro u hu
    have hsin_le : Real.sin (Real.pi * u) ≤ Real.pi * u := by
      have h := Real.sin_le (x := Real.pi * u) (mul_nonneg Real.pi_pos.le hu.1)
      exact h
    have hbase_nn : 0 ≤ u ^ (p - 2) := Real.rpow_nonneg hu.1 _
    have hcalc : u * u ^ (p - 2) = u ^ (p - 1) := by
      by_cases hu0 : u = 0
      · subst u
        rw [Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero,
          Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        calc u * u ^ (p - 2) = u ^ 1 * u ^ (p - 2) := by rw [Real.rpow_one]
          _ = u ^ (1 + (p - 2)) := (Real.rpow_add hupos 1 (p - 2)).symm
          _ = u ^ (p - 1) := by congr 1; ring
    calc Real.sin (Real.pi * u) * u ^ (p - 2)
        ≤ (Real.pi * u) * u ^ (p - 2) := mul_le_mul_of_nonneg_right hsin_le hbase_nn
      _ = Real.pi * (u * u ^ (p - 2)) := by ring
      _ = Real.pi * u ^ (p - 1) := by rw [hcalc]
  have hEval : ∫ u in (0 : ℝ)..1, Real.pi * u ^ (p - 1) = Real.pi / p := by
    rw [intervalIntegral.integral_const_mul]
    have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := p - 1) (Or.inl (by linarith : -1 < p - 1))
    rw [show p - 1 + 1 = p by ring, Real.one_rpow, Real.zero_rpow hp0.ne', sub_zero] at h
    rw [h]
    field_simp [hp0.ne']
  unfold altC
  simp only [Nat.cast_zero, add_zero]
  linarith

private lemma alternating_sum_bounds {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (hanonneg : ∀ k, 0 ≤ a k) (haanti : Antitone a) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  let S : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k
  have hpair : ∀ m : ℕ,
      0 ≤ S (2 * m) ∧ S (2 * m) ≤ a 0 - a (2 * m) ∧
        0 ≤ S (2 * m + 1) ∧ S (2 * m + 1) ≤ a 0 := by
    intro m
    induction m with
    | zero =>
      have hS0 : S 0 = 0 := by simp [S]
      have hS1 : S 1 = a 0 := by simp [S]
      rw [hS0, hS1]
      refine ⟨by norm_num, ?_, ha0, le_rfl⟩
      norm_num
    | succ m ih =>
      rcases ih with ⟨ih_e0, ih_eu, ih_o0, ih_ou⟩
      have hS2 : S (2 * m + 2) = S (2 * m) + a (2 * m) - a (2 * m + 1) := by
        dsimp [S]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        rw [h1, h2]
        ring
      have hS3 : S (2 * m + 3) = S (2 * m + 2) + a (2 * m + 2) := by
        dsimp [S]
        rw [Finset.sum_range_succ]
        have h3 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
        rw [h3]
        ring
      have hanti1 : a (2 * m + 1) ≤ a (2 * m) := haanti (by omega)
      have hanti2 : a (2 * m + 2) ≤ a (2 * m + 1) := haanti (by omega)
      have hnn2 : 0 ≤ a (2 * m) := hanonneg _
      have hS2_nonneg : 0 ≤ S (2 * m + 2) := by rw [hS2]; linarith
      have hS2_ub : S (2 * m + 2) ≤ a 0 - a (2 * m + 2) := by
        rw [hS2]
        linarith
      have hS3_nonneg : 0 ≤ S (2 * m + 3) := by
        rw [hS3]; linarith [hanonneg (2 * m + 2)]
      have hS3_ub : S (2 * m + 3) ≤ a 0 := by
        rw [hS3]; linarith
      have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [h2m]
      have h2m1 : 2 * m + 2 + 1 = 2 * m + 3 := by ring
      rw [h2m1]
      exact ⟨hS2_nonneg, hS2_ub, hS3_nonneg, hS3_ub⟩
  have hdivmod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hmod with h0 | h1
  · have hneq : n = 2 * (n / 2) := by omega
    rw [hneq]
    rcases hpair (n / 2) with ⟨hp0, hp1, _, _⟩
    refine ⟨hp0, le_trans hp1 ?_⟩
    linarith [hanonneg (2 * (n / 2))]
  · have hneq : n = 2 * (n / 2) + 1 := by omega
    rw [hneq]
    rcases hpair (n / 2) with ⟨_, _, hp2, hp3⟩
    exact ⟨hp2, hp3⟩

private lemma intervalIntegrable_cos_pi_mul_rpow {p : ℝ} (hp0 : 0 < p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1)) volume a b := by
  have hs : -1 < p - 1 := by linarith
  have hpow := intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (a := a) (b := b) hs
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1))
      (volume.restrict (Set.uIoc a b)) := by
    apply Measurable.aestronglyMeasurable
    exact (((by fun_prop : Continuous fun t : ℝ => Real.cos (Real.pi * t)).measurable).mul
      (measurable_id.pow_const (p - 1)))
  have hle : (fun t : ℝ => ‖Real.cos (Real.pi * t) * t ^ (p - 1)‖)
      ≤ᵐ[volume.restrict (Set.uIoc a b)] fun t : ℝ => t ^ (p - 1) := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
    have hnn : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    calc |Real.cos (Real.pi * t)| * t ^ (p - 1) ≤ 1 * t ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hnn
      _ = t ^ (p - 1) := one_mul _
  exact hpow.mono_fun' hmeas hle

private lemma cos_shift_unit {p : ℝ} (k : ℕ) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1) =
      (-1 : ℝ) ^ k * altL p k := by
  unfold altL
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1))
    (a := (0 : ℝ)) (b := 1) (d := (k : ℝ))
  rw [zero_add, add_comm (1 : ℝ) (k : ℝ)] at hshift
  have hend : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hend] at hshift
  rw [← hshift]
  have hcongr : ∀ u : ℝ,
      Real.cos (Real.pi * (u + (k : ℝ))) * (u + (k : ℝ)) ^ (p - 1) =
        (-1 : ℝ) ^ k * (Real.cos (Real.pi * u) * (u + (k : ℝ)) ^ (p - 1)) := by
    intro u
    have harg : Real.pi * (u + (k : ℝ)) = Real.pi * u + (k : ℝ) * Real.pi := by ring
    rw [harg, Real.cos_add_nat_mul_pi]
    ring
  rw [intervalIntegral.integral_congr (fun u _ => hcongr u)]
  rw [intervalIntegral.integral_const_mul]

private lemma altL_eq_altC_of_pos {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) :
    altL p k = ((1 - p) / Real.pi) * altC p k := by
  unfold altL altC
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase_pos : ∀ t : ℝ, 0 ≤ t → 0 < t + (k : ℝ) := by
    intro t ht
    linarith
  have hderU : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s + (k : ℝ)) ^ (p - 1)) ((p - 1) * (t + (k : ℝ)) ^ (p - 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpos : 0 < t + (k : ℝ) := hbase_pos t ht.1
    have hlin : HasDerivAt (fun s : ℝ => s + (k : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).add_const (k : ℝ)
    have h := hlin.rpow_const (p := p - 1) (Or.inl hpos.ne')
    have hder : 1 * (p - 1) * (t + (k : ℝ)) ^ (p - 1 - 1) =
        (p - 1) * (t + (k : ℝ)) ^ (p - 2) := by
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    exact h.congr_deriv hder
  have hderV : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * t)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      have h := (hasDerivAt_id t).const_mul Real.pi
      convert h using 1
      · funext s; simp
      · ring
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s))
        (Real.cos (Real.pi * t) * Real.pi) t := by simpa [mul_comm] using hlin.sin
    have hdiv := hsin.div_const Real.pi
    have hder : (Real.cos (Real.pi * t) * Real.pi) / Real.pi = Real.cos (Real.pi * t) := by
      field_simp [Real.pi_ne_zero]
    exact hdiv.congr_deriv hder
  have hu' : IntervalIntegrable (fun t : ℝ => (p - 1) * (t + (k : ℝ)) ^ (p - 2))
      volume (0 : ℝ) 1 := by
    have hcont : ContinuousOn (fun t : ℝ => (p - 1) * (t + (k : ℝ)) ^ (p - 2))
        (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have hpos : 0 < t + (k : ℝ) := hbase_pos t ht.1
      have hc : ContinuousAt (fun s : ℝ => s ^ (p - 2)) (t + (k : ℝ)) :=
        Real.continuousAt_rpow_const (t + (k : ℝ)) (p - 2) (Or.inl hpos.ne')
      have hadd : ContinuousAt (fun s : ℝ => s + (k : ℝ)) t := by fun_prop
      have hcomp : ContinuousAt (fun s : ℝ => (s + (k : ℝ)) ^ (p - 2)) t :=
        ContinuousAt.comp (f := fun s : ℝ => s + (k : ℝ))
          (g := fun s : ℝ => s ^ (p - 2)) hc hadd
      exact (continuousAt_const.mul hcomp).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hv' : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t)) volume (0 : ℝ) 1 := by
    have hcont : Continuous (fun t : ℝ => Real.cos (Real.pi * t)) := by fun_prop
    exact hcont.continuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    hderU hderV hu' hv'
  have hv1 : Real.sin (Real.pi * 1) / Real.pi = 0 := by
    rw [mul_one, Real.sin_pi]
    simp
  have hv0 : Real.sin (Real.pi * 0) / Real.pi = 0 := by simp
  rw [hv1, hv0] at hibp
  simp only [mul_zero, sub_zero, zero_sub] at hibp
  have hu'v : ∫ t in (0 : ℝ)..1,
        ((p - 1) * (t + (k : ℝ)) ^ (p - 2)) * (Real.sin (Real.pi * t) / Real.pi) =
      ((p - 1) / Real.pi) *
        ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * (t + (k : ℝ)) ^ (p - 2) := by
    have hfun : ∀ t : ℝ,
        ((p - 1) * (t + (k : ℝ)) ^ (p - 2)) * (Real.sin (Real.pi * t) / Real.pi) =
          ((p - 1) / Real.pi) * (Real.sin (Real.pi * t) * (t + (k : ℝ)) ^ (p - 2)) := by
      intro t
      ring
    rw [intervalIntegral.integral_congr (fun t _ => hfun t)]
    rw [intervalIntegral.integral_const_mul]
  have hcomm : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) * (t + (k : ℝ)) ^ (p - 1) =
      ∫ t in (0 : ℝ)..1, (t + (k : ℝ)) ^ (p - 1) * Real.cos (Real.pi * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hcomm, hibp, hu'v]
  ring

private lemma altL_zero_eq {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) :
    altL p 0 = ((1 - p) / Real.pi) * altC p 0 := by
  have h := cos0_integral_eq hp0
  simpa [altL, altC] using h

private lemma cos_integral_scaling {p : ℝ} (_hp0 : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) =
      (2 * (n : ℝ)) ^ (-p) *
        ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1) := by
  have hNpos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  let c : ℝ := 2 * (n : ℝ)
  have hcpos : 0 < c := by dsimp [c]; positivity
  let F : ℝ → ℝ := fun t => Real.cos (Real.pi * t) * (t / c) ^ (p - 1)
  have hmul := intervalIntegral.mul_integral_comp_mul_left (f := F)
    (a := (0 : ℝ)) (b := 1 / 2) (c := c)
  have hc1 : c * (1 / 2) = (n : ℝ) := by dsimp [c]; ring
  rw [mul_zero, hc1] at hmul
  have hF_eq : ∀ θ ∈ Set.uIcc (0 : ℝ) (1 / 2), F (c * θ) =
      Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hθ
    have hdiv : (c * θ) / c = θ := by field_simp [hcpos.ne']
    dsimp [F]
    rw [hdiv]
    have hcosarg : Real.pi * (c * θ) = 2 * Real.pi * (n : ℝ) * θ := by
      dsimp [c]
      ring
    rw [hcosarg]
  have hleft : ∫ θ in (0 : ℝ)..(1 / 2), F (c * θ) =
      ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact hF_eq θ hθ
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) (n : ℝ), F t =
      (Real.cos (Real.pi * t) * t ^ (p - 1)) * c ^ (-(p - 1)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    dsimp [F]
    rw [show t / c = t * c⁻¹ by ring,
      Real.mul_rpow ht0.le (by positivity : (0 : ℝ) ≤ c⁻¹),
      Real.inv_rpow hcpos.le, Real.rpow_neg hcpos.le]
    ring
  have hright : ∫ t in (0 : ℝ)..(n : ℝ), F t =
      (∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)) * c ^ (-(p - 1)) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hNpos.le hpoint]
    rw [intervalIntegral.integral_mul_const]
  have hstep : c * ∫ θ in (0 : ℝ)..(1 / 2),
        Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) =
      (∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)) *
        c ^ (-(p - 1)) := by
    rw [← hleft, hmul, hright]
  have hnegpow : c ^ (-p) = c ^ (-(p - 1)) * c⁻¹ := by
    rw [show -p = -(p - 1) + (-1 : ℝ) by ring, Real.rpow_add hcpos]
    have hinv : c ^ (-1 : ℝ) = c⁻¹ := by
      have h := Real.rpow_neg hcpos.le (1 : ℝ)
      rw [Real.rpow_one] at h
      simpa using h
    rw [hinv]
  calc ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1)
      = (c * ∫ θ in (0 : ℝ)..(1 / 2),
          Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1)) / c := by
          field_simp [hcpos.ne']
    _ = ((∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)) *
          c ^ (-(p - 1))) / c := by rw [hstep]
    _ = (∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)) *
          (c ^ (-(p - 1)) / c) := by ring
    _ = (∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)) *
          c ^ (-p) := by rw [hnegpow]; ring
    _ = c ^ (-p) *
          ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1) := by ring
    _ = (2 * (n : ℝ)) ^ (-p) *
          ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1) := by
          dsimp [c]

private lemma scaled_cos_integral_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) ∧
      ∫ θ in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) ≤
        (1 - p) / (p * (2 * (n : ℝ)) ^ p) := by
  have hNpos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  let K : ℝ := ∫ t in (0 : ℝ)..(n : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)
  let S : ℝ := ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * altC p k
  have hIntEach : ∀ k < n, IntervalIntegrable
      (fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact intervalIntegrable_cos_pi_mul_rpow hp0 hk0 hkle
  have hKsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ))
    (f := fun t : ℝ => Real.cos (Real.pi * t) * t ^ (p - 1)) (n := n) hIntEach
  have hKsplit' : (∑ k ∈ Finset.range n,
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)) = K := by
    dsimp [K]
    simpa using hKsplit
  have hK_eq_S : K = ((1 - p) / Real.pi) * S := by
    rw [← hKsplit']
    calc ∑ k ∈ Finset.range n,
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.cos (Real.pi * t) * t ^ (p - 1)
        = ∑ k ∈ Finset.range n, ((1 - p) / Real.pi) * ((-1 : ℝ) ^ k * altC p k) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hIk := cos_shift_unit (p := p) k
          rw [hIk]
          by_cases hk0 : k = 0
          · subst k
            rw [altL_zero_eq hp0 hp1]
            ring
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            rw [altL_eq_altC_of_pos hp0 hp1 hk1]
            ring
      _ = ((1 - p) / Real.pi) * S := by
          rw [← Finset.mul_sum]
  have hS_bounds := alternating_sum_bounds (a := altC p)
    (altC_nonneg hp0 hp1 0) (altC_nonneg hp0 hp1) (altC_antitone hp0 hp1) n
  have hC0 := altC_zero_bound hp0 hp1
  have hS_nonneg : 0 ≤ S := hS_bounds.1
  have hS_le : S ≤ Real.pi / p := le_trans hS_bounds.2 hC0
  have hcoef_nonneg : 0 ≤ (1 - p) / Real.pi :=
    div_nonneg (by linarith) Real.pi_pos.le
  have hK_nonneg : 0 ≤ K := by
    rw [hK_eq_S]
    exact mul_nonneg hcoef_nonneg hS_nonneg
  have hK_le : K ≤ (1 - p) / p := by
    rw [hK_eq_S]
    calc ((1 - p) / Real.pi) * S ≤ ((1 - p) / Real.pi) * (Real.pi / p) :=
          mul_le_mul_of_nonneg_left hS_le hcoef_nonneg
      _ = (1 - p) / p := by
          field_simp [Real.pi_ne_zero, hp0.ne']
  have hscale := cos_integral_scaling (p := p) hp0 hn
  have hcpos : 0 < 2 * (n : ℝ) := by positivity
  have hcpow_nonneg : 0 ≤ (2 * (n : ℝ)) ^ (-p) :=
    Real.rpow_nonneg hcpos.le _
  constructor
  · rw [hscale]
    exact mul_nonneg hcpow_nonneg hK_nonneg
  · rw [hscale]
    calc (2 * (n : ℝ)) ^ (-p) * K
        ≤ (2 * (n : ℝ)) ^ (-p) * ((1 - p) / p) :=
          mul_le_mul_of_nonneg_left hK_le hcpow_nonneg
      _ = (1 - p) / (p * (2 * (n : ℝ)) ^ p) := by
          have h2p : 0 < (2 * (n : ℝ)) ^ p := Real.rpow_pos_of_pos hcpos p
          rw [Real.rpow_neg hcpos.le p]
          field_simp [hp0.ne', h2p.ne']

private lemma two_mul_two_mul_rpow_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {N : ℝ} (hN : 1 ≤ N) :
    2 * ((1 - p) / (p * (2 * N) ^ p)) ≤ (1 - p) * (2 : ℝ) ^ (1 - p) / p := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have h2Np : (2 * N) ^ p = (2 : ℝ) ^ p * N ^ p :=
    Real.mul_rpow (by norm_num) hNpos.le
  have h2pow : (2 : ℝ) ^ (1 - p) = 2 * ((2 : ℝ) ^ p)⁻¹ := by
    rw [show (1 : ℝ) - p = 1 + (-p) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hNp_pos : 0 < N ^ p := Real.rpow_pos_of_pos hNpos p
  have hNp1 : (1 : ℝ) ≤ N ^ p := one_le_rpow hN hp0.le
  have hleft : 2 * ((1 - p) / (p * (2 * N) ^ p)) =
      (1 - p) * (2 * ((2 : ℝ) ^ p)⁻¹) / (p * N ^ p) := by
    rw [h2Np]
    field_simp [hp0.ne', h2p_pos.ne', hNp_pos.ne']
  rw [hleft, ← h2pow]
  have hcoef_nonneg : 0 ≤ (1 - p) * (2 : ℝ) ^ (1 - p) := by
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  have hden : p ≤ p * N ^ p := by
    simpa using mul_le_mul_of_nonneg_left hNp1 hp0.le
  rw [div_le_div_iff₀ (mul_pos hp0 hNp_pos) hp0]
  exact mul_le_mul_of_nonneg_left hden hcoef_nonneg

theorem integral_cos_rpow_abs_sub_one_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      Real.cos (2 * Real.pi * (n : ℝ) * (θ - ξ)) * |θ| ^ (p - 1) ≤
      (1 - p) * (2 : ℝ) ^ (1 - p) / p := by
  let gE : ℝ → ℝ := fun θ => Real.cos (2 * Real.pi * (n : ℝ) * θ) * |θ| ^ (p - 1)
  let gO : ℝ → ℝ := fun θ => Real.sin (2 * Real.pi * (n : ℝ) * θ) * |θ| ^ (p - 1)
  have hIntE : IntervalIntegrable gE volume (-(1 / 2 : ℝ)) (1 / 2) :=
    intervalIntegrable_trig_abs_rpow hp0
      (fun θ : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * θ))
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * θ)).measurable)
      (fun θ => Real.abs_cos_le_one _)
  have hIntO : IntervalIntegrable gO volume (-(1 / 2 : ℝ)) (1 / 2) :=
    intervalIntegrable_trig_abs_rpow hp0
      (fun θ : ℝ => Real.sin (2 * Real.pi * (n : ℝ) * θ))
      ((by fun_prop : Continuous fun θ : ℝ => Real.sin (2 * Real.pi * (n : ℝ) * θ)).measurable)
      (fun θ => Real.abs_sin_le_one _)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  have hcos_sub : ∀ θ : ℝ,
      Real.cos (2 * Real.pi * (n : ℝ) * (θ - ξ)) * |θ| ^ (p - 1) =
        Real.cos (2 * Real.pi * (n : ℝ) * ξ) * gE θ +
          Real.sin (2 * Real.pi * (n : ℝ) * ξ) * gO θ := by
    intro θ
    have harg : 2 * Real.pi * (n : ℝ) * (θ - ξ) =
        2 * Real.pi * (n : ℝ) * θ - 2 * Real.pi * (n : ℝ) * ξ := by ring
    rw [harg, Real.cos_sub]
    dsimp [gE, gO]
    ring
  rw [intervalIntegral.integral_congr (fun θ _ => hcos_sub θ)]
  rw [intervalIntegral.integral_add (hIntE.const_mul _) (hIntO.const_mul _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hOdd_zero : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), gO θ = 0 := by
    have hodd : ∀ θ : ℝ, gO (-θ) = - gO θ := by
      intro θ
      dsimp [gO]
      rw [mul_neg, Real.sin_neg, abs_neg]
      ring
    have hcomp := intervalIntegral.integral_comp_neg (f := gO)
      (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    have hneg : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), gO (-x) =
        - ∫ x in (-(1 / 2 : ℝ))..(1 / 2), gO x := by
      have hfun : (fun x : ℝ => gO (-x)) = fun x => - gO x := by
        funext x
        exact hodd x
      rw [hfun, intervalIntegral.integral_neg]
    rw [hneg] at hcomp
    linarith
  have hEven_two : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), gE θ =
      2 * ∫ θ in (0 : ℝ)..(1 / 2),
        Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) := by
    have heven : ∀ θ : ℝ, gE (-θ) = gE θ := by
      intro θ
      dsimp [gE]
      rw [mul_neg, Real.cos_neg, abs_neg]
    have hsym := integral_symm_of_even (g := gE) (a := (1 / 2 : ℝ)) (by norm_num) hIntE heven
    rw [hsym]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    intro θ hθ
    dsimp [gE]
    rw [abs_of_pos hθ.1]
  rw [hOdd_zero, hEven_two]
  have hJ := scaled_cos_integral_bounds (p := p) hp0 hp1 n hn
  have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcosle : Real.cos (2 * Real.pi * (n : ℝ) * ξ) ≤ 1 := Real.cos_le_one _
  have h2J_nonneg : 0 ≤ 2 * ∫ θ in (0 : ℝ)..(1 / 2),
      Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) := by linarith [hJ.1]
  have hstep1 : Real.cos (2 * Real.pi * (n : ℝ) * ξ) *
        (2 * ∫ θ in (0 : ℝ)..(1 / 2),
          Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1)) ≤
      2 * ∫ θ in (0 : ℝ)..(1 / 2),
        Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) := by
    calc Real.cos (2 * Real.pi * (n : ℝ) * ξ) *
          (2 * ∫ θ in (0 : ℝ)..(1 / 2),
            Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1))
        ≤ 1 * (2 * ∫ θ in (0 : ℝ)..(1 / 2),
            Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1)) :=
          mul_le_mul_of_nonneg_right hcosle h2J_nonneg
      _ = 2 * ∫ θ in (0 : ℝ)..(1 / 2),
            Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) := one_mul _
  have hstep2 : 2 * ∫ θ in (0 : ℝ)..(1 / 2),
        Real.cos (2 * Real.pi * (n : ℝ) * θ) * θ ^ (p - 1) ≤
      2 * ((1 - p) / (p * (2 * (n : ℝ)) ^ p)) := by
    linarith [hJ.2]
  have hstep3 := two_mul_two_mul_rpow_bound (p := p) hp0 hp1 hN1
  rw [mul_zero, add_zero] at *
  linarith [hstep1, hstep2, hstep3]

/-! ## Large-y periodic Gaussian weighted Lp bound -/

private lemma norm_exp_add_I_mul (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))‖ = Real.exp a := by
  rw [Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

private lemma re_exp_add_I_mul (a b : ℝ) :
    (Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))).re = Real.exp a * Real.cos b := by
  rw [Complex.exp_re]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

private lemma summable_exp_neg_sq_int {c : ℝ} (hc : c < 0) :
    Summable (fun n : ℤ => Real.exp (c * (n : ℝ) ^ 2)) := by
  have hnat_le : ∀ n : ℕ, (n : ℝ) ≤ ((n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one h1
      have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg hn0 (by linarith)
      nlinarith [hprod]
  have hpos : Summable (fun n : ℕ => Real.exp (c * (((n : ℤ) : ℝ) ^ 2))) := by
    have h := Real.summable_exp_nat_mul_of_ge (c := c) hc
      (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le
    simpa using h
  have hneg : Summable (fun n : ℕ => Real.exp (c * (((-(n : ℤ)) : ℝ) ^ 2))) := by
    simpa [Int.cast_neg, Int.cast_natCast, neg_sq] using
      (Real.summable_exp_nat_mul_of_ge (c := c) hc
        (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hpos, by simpa using hneg⟩

private noncomputable def pg (y s : ℝ) : ℝ :=
  ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (s + (m : ℝ)) ^ 2 / y)

private lemma pg_poisson_cos {y : ℝ} (hy : 0 < y) (s : ℝ) :
    pg y s =
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * s) := by
  dsimp [pg]
  let b : ℂ := -((s : ℂ) * Complex.I)
  have htheta := Complex.tsum_exp_neg_quadratic (a := (y : ℂ)) (by simpa using hy) b
  have hIb : Complex.I * b = (s : ℂ) := by
    dsimp [b]
    calc Complex.I * (-((s : ℂ) * Complex.I))
        = -((s : ℂ) * (Complex.I * Complex.I)) := by ring
      _ = -((s : ℂ) * (-1)) := by rw [Complex.I_mul_I]
      _ = (s : ℂ) := by ring
  have hterm : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
        = (Real.exp (-Real.pi * (s + (n : ℝ)) ^ 2 / y) : ℂ) := by
    intro n
    rw [hIb]
    have harg : -(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + (s : ℂ)) ^ 2
        = ((-Real.pi * (s + (n : ℝ)) ^ 2 / y : ℝ) : ℂ) := by
      push_cast
      field_simp [hy.ne']
      ring
    rw [harg]
    exact (Complex.ofReal_exp _).symm
  have hsqrt : (1 : ℂ) / (y : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt y : ℂ)⁻¹) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow hy.le, ← Real.sqrt_eq_rpow, one_div]
  have hmulcast : ((Real.sqrt y : ℂ)⁻¹) *
      ((∑' n : ℤ, Real.exp (-Real.pi * (s + (n : ℝ)) ^ 2 / y) : ℝ) : ℂ)
      = (((Real.sqrt y)⁻¹) * ∑' n : ℤ, Real.exp (-Real.pi * (s + (n : ℝ)) ^ 2 / y) : ℝ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
  have hper : ((Real.sqrt y)⁻¹) * (∑' n : ℤ, Real.exp (-Real.pi * (s + (n : ℝ)) ^ 2 / y))
      = ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (s + (m : ℝ)) ^ 2 / y) := by
    rw [tsum_mul_left]
  have hrhs : 1 / (y : ℂ) ^ (1 / 2 : ℂ) *
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
      = ((∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (s + (m : ℝ)) ^ 2 / y) : ℝ) : ℂ) := by
    rw [tsum_congr hterm, hsqrt, ← Complex.ofReal_tsum, hmulcast, hper]
  have hcast : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))) =
      ((∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (s + (m : ℝ)) ^ 2 / y) : ℝ) : ℂ) :=
    htheta.trans hrhs
  let f : ℤ → ℂ := fun n => Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))
  have hterm_eq : ∀ n : ℤ, f n = Complex.exp (((-Real.pi * y * (n : ℝ) ^ 2 : ℝ) : ℂ) +
      Complex.I * (((-2 * Real.pi * (n : ℝ) * s : ℝ)) : ℂ)) := by
    intro n
    dsimp [f, b]
    have h1 : -(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (-((s : ℂ) * Complex.I)) * (n : ℂ)
        = (((-Real.pi * y * (n : ℝ) ^ 2 : ℝ) : ℂ) +
          Complex.I * (((-2 * Real.pi * (n : ℝ) * s : ℝ)) : ℂ)) := by
      push_cast
      ring
    rw [h1]
  have hnorm : ∀ n : ℤ, ‖f n‖ = Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := by
    intro n
    rw [hterm_eq n, norm_exp_add_I_mul]
  have hsumm_g : Summable (fun n : ℤ => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int (c := -Real.pi * y)
      (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy)
  have hsumm : Summable f :=
    Summable.of_norm_bounded hsumm_g (fun n => le_of_eq (hnorm n))
  have hre : ∀ n : ℤ, (f n).re =
      Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * s) := by
    intro n
    rw [hterm_eq n, re_exp_add_I_mul]
    rw [show (-2 * Real.pi * (n : ℝ) * s) = -(2 * Real.pi * (n : ℝ) * s) by ring, Real.cos_neg]
  have htsum_re : (∑' n : ℤ, (f n).re) =
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * s) := by
    apply tsum_congr
    intro n
    exact hre n
  have hfinal : (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (s + (m : ℝ)) ^ 2 / y))
      = (∑' n : ℤ, (f n).re) := by
    have h := congrArg Complex.re hcast
    rw [Complex.re_tsum hsumm, Complex.ofReal_re] at h
    exact h.symm
  rw [hfinal, htsum_re]

private lemma summable_exp_neg_sq_nat_shift {c : ℝ} (hc : c < 0) :
    Summable (fun k : ℕ => Real.exp (c * ((k : ℝ) + 1) ^ 2)) := by
  have hle : ∀ n : ℕ, (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  have h := Real.summable_exp_nat_mul_of_ge (c := c) hc
    (f := fun n : ℕ => ((n : ℝ) + 1) ^ 2) hle
  simpa using h

private lemma summable_coeff {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
  have hc : -Real.pi * y < 0 := by nlinarith [Real.pi_pos, hy]
  have h := summable_exp_neg_sq_nat_shift (c := -Real.pi * y) hc
  have h' : Summable (fun k : ℕ => Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa [Nat.cast_add, Nat.cast_one, add_comm] using h
  simpa using h'.mul_left 2

private lemma pg_cos_series {y : ℝ} (hy : 0 < y) (s : ℝ) :
    pg y s = 1 + ∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s) := by
  let F : ℤ → ℝ := fun n =>
    Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * s)
  have hF_even : Function.Even F := by
    intro n
    dsimp [F]
    have hcast : ((-n : ℤ) : ℝ) = -(n : ℝ) := by push_cast; ring
    rw [hcast, neg_sq]
    have hcos : Real.cos (2 * Real.pi * (-(n : ℝ)) * s) =
        Real.cos (2 * Real.pi * (n : ℝ) * s) := by
      rw [show 2 * Real.pi * (-(n : ℝ)) * s = -(2 * Real.pi * (n : ℝ) * s) by ring, Real.cos_neg]
    rw [hcos]
  have hshift : Summable (fun k : ℕ => Real.exp (-Real.pi * y * ((k : ℝ) + 1) ^ 2)) := by
    have hc : -Real.pi * y < 0 := by nlinarith [Real.pi_pos, hy]
    exact summable_exp_neg_sq_nat_shift (c := -Real.pi * y) hc
  have hbound : ∀ k : ℕ, ‖F ((k : ℤ) + 1)‖ ≤
      Real.exp (-Real.pi * y * ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    dsimp [F]
    rw [hcast, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-Real.pi * y * ((k : ℝ) + 1) ^ 2) *
          |Real.cos (2 * Real.pi * ((k : ℝ) + 1) * s)|
        ≤ Real.exp (-Real.pi * y * ((k : ℝ) + 1) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-Real.pi * y * ((k : ℝ) + 1) ^ 2) := mul_one _
  have hF_pos : Summable (fun k : ℕ => F ((k : ℤ) + 1)) :=
    Summable.of_norm_bounded hshift hbound
  have hF_neg : Summable (fun k : ℕ => F (-((k : ℤ) + 1))) := by
    refine Summable.of_norm_bounded hshift (fun k => ?_)
    rw [Real.norm_eq_abs, hF_even ((k : ℤ) + 1)]
    exact hbound k
  have hsplit := tsum_of_add_one_of_neg_add_one hF_pos hF_neg
  have hF0 : F 0 = 1 := by dsimp [F]; simp
  have hneg_eq : (∑' k : ℕ, F (-((k : ℤ) + 1))) = ∑' k : ℕ, F ((k : ℤ) + 1) :=
    tsum_congr fun k => hF_even ((k : ℤ) + 1)
  calc pg y s = ∑' n : ℤ, F n := pg_poisson_cos hy s
    _ = (∑' k : ℕ, F ((k : ℤ) + 1)) + F 0 + (∑' k : ℕ, F (-((k : ℤ) + 1))) := hsplit
    _ = 1 + 2 * ∑' k : ℕ, F ((k : ℤ) + 1) := by rw [hF0, hneg_eq]; ring
    _ = 1 + ∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s) := by
        congr 1
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        dsimp [F]
        have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        ring

private lemma coeff_sum_le_one_twentieth {y : ℝ} (hy : (5 / 4 : ℝ) ≤ y) :
    (∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤ (1 / 20 : ℝ) := by
  let r : ℝ := Real.exp (-(5 * Real.pi / 4))
  have h5pi : (392 / 100 : ℝ) < 5 * Real.pi / 4 := by nlinarith [Real.pi_gt_d4]
  have h41 : (41 : ℝ) ≤ Real.exp (392 / 100 : ℝ) := by
    have hbase : (13 / 5 : ℝ) ≤ Real.exp (98 / 100 : ℝ) := by
      have hsum : (13 / 5 : ℝ) ≤
          ∑ i ∈ Finset.range 4, (98 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ]
      exact le_trans hsum (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 5) hbase 4
    have hExp : (Real.exp (98 / 100 : ℝ)) ^ 4 = Real.exp (392 / 100 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h413 : (41 : ℝ) ≤ (13 / 5 : ℝ) ^ 4 := by norm_num
    linarith
  have hr_le : r ≤ (1 / 41 : ℝ) := by
    have hExp1 : Real.exp (-(5 * Real.pi / 4)) ≤ Real.exp (-(392 / 100 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hneg : Real.exp (-(392 / 100 : ℝ)) = 1 / Real.exp (392 / 100 : ℝ) := by
      rw [Real.exp_neg]
      ring
    have hdiv : 1 / Real.exp (392 / 100 : ℝ) ≤ 1 / 41 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 41) h41
    calc r = Real.exp (-(5 * Real.pi / 4)) := rfl
      _ ≤ Real.exp (-(392 / 100 : ℝ)) := hExp1
      _ = 1 / Real.exp (392 / 100 : ℝ) := hneg
      _ ≤ 1 / 41 := hdiv
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hgeom0 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hgeom : Summable (fun k : ℕ => r ^ (k + 1)) := by
    have h := hgeom0.mul_left r
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h
  have hterms : ∀ k : ℕ,
      Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ r ^ (k + 1) := by
    intro k
    have hpiy : (5 * Real.pi / 4 : ℝ) ≤ Real.pi * y := by nlinarith [Real.pi_pos, hy]
    have hbase_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        exact_mod_cast this
      nlinarith
    have h1 : -Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        -Real.pi * y * ((k + 1 : ℕ) : ℝ) := by
      have hpiy0 : 0 ≤ Real.pi * y := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq hpiy0]
    have h2 : -Real.pi * y * ((k + 1 : ℕ) : ℝ) ≤
        -(5 * Real.pi / 4) * ((k + 1 : ℕ) : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hpiy hbase_nn]
    have hexp_le : Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(5 * Real.pi / 4) * ((k + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (le_trans h1 h2)
    have hpow : Real.exp (-(5 * Real.pi / 4) * ((k + 1 : ℕ) : ℝ)) = r ^ (k + 1) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    exact hexp_le.trans_eq hpow
  have hsum_exp := summable_coeff (by linarith : (0 : ℝ) < y)
  have hsum_geom : Summable (fun k : ℕ => 2 * r ^ (k + 1)) := by
    have h := hgeom.mul_left 2
    simpa using h
  have hsum_le : (∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      ∑' k : ℕ, 2 * r ^ (k + 1) :=
    Summable.tsum_le_tsum (fun k => by linarith [hterms k]) hsum_exp hsum_geom
  have hgeom_val : (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
    calc ∑' k : ℕ, r ^ (k + 1) = ∑' k : ℕ, r * r ^ k := by
          apply tsum_congr
          intro k
          rw [pow_succ']
      _ = r * ∑' k : ℕ, r ^ k := tsum_mul_left
      _ = r * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
      _ = r / (1 - r) := by rw [div_eq_mul_inv]
  have hrfrac : r / (1 - r) ≤ (1 / 40 : ℝ) := by
    have hden : 0 < 1 - r := by linarith [hr_le]
    rw [div_le_iff₀ hden]
    nlinarith [hr_le]
  calc (∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2))
      ≤ ∑' k : ℕ, 2 * r ^ (k + 1) := hsum_le
    _ = 2 * (∑' k : ℕ, r ^ (k + 1)) := by rw [← tsum_mul_left]
    _ = 2 * (r / (1 - r)) := by rw [hgeom_val]
    _ ≤ 1 / 20 := by linarith [hrfrac]

theorem periodicGaussian1D_weighted_lp_le_large_y {y p : ℝ} (hy : (5 / 4 : ℝ) ≤ y)
    (hp0 : 0 < p) (hp1 : p < 1) (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + m) ^ 2 / y)) ^ p *
        |θ| ^ (p - 1) ≤
      Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
  let I : Set ℝ := Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
  let w : ℝ → ℝ := fun θ => |θ| ^ (p - 1)
  let s : ℝ → ℝ := fun θ => pg y (θ - ξ)
  let A : ℕ → ℝ → ℝ := fun k θ =>
    2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ))
  let C : ℝ := (1 - p) * (2 : ℝ) ^ (1 - p) / p
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hAbsInt : IntegrableOn w I volume := by
    have h := intervalIntegrable_abs_rpow_symm (s := p - 1) (a := (1 / 2 : ℝ))
      (by linarith : -1 < p - 1) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)).mp h
  have hAbs_eq : ∫ θ in I, w θ = (2 : ℝ) ^ (1 - p) / p := by
    have h := integral_rpow_abs_sub_one_Icc p hp0
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc] at h
    exact h
  have hs_meas : Measurable (fun θ : ℝ => s θ) := by
    dsimp [s, pg]
    apply Measurable.tsum
    intro m
    exact (by fun_prop : Continuous fun θ : ℝ =>
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y)).measurable
  have hw_meas : Measurable (fun θ : ℝ => w θ) := by
    dsimp [w]
    exact ((by fun_prop : Continuous fun θ : ℝ => |θ|).measurable).pow_const (p - 1)
  have hcoeff_summ := summable_coeff hy0
  have hseries : ∀ θ : ℝ, s θ = 1 + ∑' k : ℕ, A k θ := by
    intro θ
    have h := pg_cos_series (y := y) hy0 (θ - ξ)
    dsimp [s, A]
    simpa using h
  have hA_bound : ∀ k : ℕ, ∀ θ : ℝ,
      |A k θ| ≤ 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k θ
    dsimp [A]
    have hexp_nn : 0 ≤ 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
    rw [abs_mul, abs_of_nonneg hexp_nn]
    calc (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) *
          |Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ))|
        ≤ (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hexp_nn
      _ = 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) := mul_one _
  have hA_summ : ∀ θ : ℝ, Summable (fun k : ℕ => A k θ) := by
    intro θ
    refine Summable.of_norm_bounded hcoeff_summ (fun k => ?_)
    rw [Real.norm_eq_abs]
    exact hA_bound k θ
  have hs_bound : ∀ θ : ℝ, |s θ - 1| ≤ (1 / 20 : ℝ) := by
    intro θ
    have hsub : s θ - 1 = ∑' k : ℕ, A k θ := by rw [hseries θ]; ring
    rw [hsub]
    have hnorm_summ : Summable (fun k : ℕ => ‖A k θ‖) := by
      exact (hA_summ θ).norm
    have htsum_norm : ‖∑' k : ℕ, A k θ‖ ≤ ∑' k : ℕ, ‖A k θ‖ :=
      norm_tsum_le_tsum_norm hnorm_summ
    have hle : (∑' k : ℕ, ‖A k θ‖) ≤
        ∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2) :=
      Summable.tsum_le_tsum (fun k => by
        rw [Real.norm_eq_abs]
        exact hA_bound k θ) hnorm_summ hcoeff_summ
    have hcoeff := coeff_sum_le_one_twentieth hy
    have hfinal : ‖∑' k : ℕ, A k θ‖ ≤ (1 / 20 : ℝ) :=
      le_trans htsum_norm (le_trans hle hcoeff)
    simpa [Real.norm_eq_abs] using hfinal
  have hs_pos : ∀ θ : ℝ, 0 < s θ := by
    intro θ
    have h := abs_le.mp (hs_bound θ)
    linarith [h.1]
  have hs_upper : ∀ θ : ℝ, s θ ≤ 21 / 20 := by
    intro θ
    have h := abs_le.mp (hs_bound θ)
    linarith [h.2]
  have hs_nonneg : ∀ θ : ℝ, 0 ≤ s θ := fun θ => (hs_pos θ).le
  have hs_p_bound : ∀ θ : ℝ, s θ ^ p ≤ 1 + p * (s θ - 1) := by
    intro θ
    have h := rpow_one_add_le_one_add_mul_self (s := s θ - 1)
      (by linarith [hs_pos θ]) hp0.le hp1.le
    have harg : 1 + (s θ - 1) = s θ := by ring
    rwa [harg] at h
  have hIntS1 : IntegrableOn (fun θ : ℝ => (s θ - 1) * w θ) I volume := by
    have hmeas_s1 : AEStronglyMeasurable (fun θ : ℝ => (s θ - 1) * w θ) (volume.restrict I) :=
      ((hs_meas.sub measurable_const).mul hw_meas).aestronglyMeasurable
    have hbound : Integrable (fun θ : ℝ => (1 / 20 : ℝ) * w θ) (volume.restrict I) :=
      hAbsInt.const_mul (1 / 20 : ℝ)
    refine Integrable.mono' hbound hmeas_s1 ?_
    filter_upwards with θ
    have hw_nn : 0 ≤ w θ := Real.rpow_nonneg (abs_nonneg θ) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_right (hs_bound θ) hw_nn
  let F : ℕ → ℝ → ℝ := fun k θ => A k θ * w θ
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict I) := by
    intro k
    have hmeasF : AEStronglyMeasurable (F k) (volume.restrict I) := by
      have hcos_meas : Measurable (fun θ : ℝ =>
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ))) :=
        (by fun_prop : Continuous fun θ : ℝ =>
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ))).measurable
      have hFeq : F k = fun θ : ℝ =>
          (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) *
            (Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ)) * w θ) := by
        funext θ
        dsimp [F, A]
        ring
      rw [hFeq]
      exact (measurable_const.mul (hcos_meas.mul hw_meas)).aestronglyMeasurable
    have hbound : Integrable (fun θ : ℝ =>
        (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * w θ)
        (volume.restrict I) := hAbsInt.const_mul _
    refine Integrable.mono' hbound hmeasF ?_
    filter_upwards with θ
    have hw_nn : 0 ≤ w θ := Real.rpow_nonneg (abs_nonneg θ) _
    have hle := hA_bound k θ
    have hnorm : ‖F k θ‖ = |A k θ| * w θ := by
      dsimp [F]
      rw [abs_mul, abs_of_nonneg hw_nn]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right hle hw_nn
  have hF_bound_point : ∀ k : ℕ, ∀ θ : ℝ,
      ‖F k θ‖ ≤ (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * w θ := by
    intro k θ
    have hw_nn : 0 ≤ w θ := Real.rpow_nonneg (abs_nonneg θ) _
    have hnorm : ‖F k θ‖ = |A k θ| * w θ := by
      dsimp [F]
      rw [abs_mul, abs_of_nonneg hw_nn]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (hA_bound k θ) hw_nn
  have hF_norm_nonneg : ∀ k : ℕ, 0 ≤ ∫ θ in I, ‖F k θ‖ := by
    intro k
    have h0 : Integrable (fun _ : ℝ => (0 : ℝ)) (volume.restrict I) := integrable_zero _ _ _
    have hmono := MeasureTheory.integral_mono_ae h0 (hF_int k).norm
      (Filter.Eventually.of_forall (fun θ => norm_nonneg (F k θ)))
    simpa using hmono
  have hF_norm_le : ∀ k : ℕ, ∫ θ in I, ‖F k θ‖ ≤
      (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * ((2 : ℝ) ^ (1 - p) / p) := by
    intro k
    have hbound : Integrable (fun θ : ℝ =>
        (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * w θ)
        (volume.restrict I) := hAbsInt.const_mul _
    have hmono := MeasureTheory.integral_mono_ae (hF_int k).norm hbound
      (Filter.Eventually.of_forall (fun θ => hF_bound_point k θ))
    rw [MeasureTheory.integral_const_mul, hAbs_eq] at hmono
    exact hmono
  have hsum_bound : Summable (fun k : ℕ =>
      (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * ((2 : ℝ) ^ (1 - p) / p)) := by
    have h := hcoeff_summ.mul_left ((2 : ℝ) ^ (1 - p) / p)
    simpa [mul_comm] using h
  have hF_sum : Summable (fun k : ℕ => ∫ θ in I, ‖F k θ‖) :=
    Summable.of_nonneg_of_le hF_norm_nonneg hF_norm_le hsum_bound
  have hF_fun_eq : (fun θ : ℝ => (s θ - 1) * w θ) = fun θ => ∑' k : ℕ, F k θ := by
    funext θ
    dsimp [F]
    have hsub : s θ - 1 = ∑' k : ℕ, A k θ := by rw [hseries θ]; ring
    rw [hsub, mul_comm (∑' k : ℕ, A k θ) (w θ), ← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hIntS1_eq : ∫ θ in I, (s θ - 1) * w θ = ∑' k : ℕ, ∫ θ in I, F k θ := by
    rw [show (fun θ : ℝ => (s θ - 1) * w θ) = fun θ => ∑' k : ℕ, F k θ from hF_fun_eq]
    exact hint_tsum.symm
  have hG_int : ∀ k : ℕ, IntegrableOn (fun θ : ℝ =>
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ)) * |θ| ^ (p - 1)) I volume := by
    intro k
    have h := intervalIntegrable_trig_abs_rpow (p := p) hp0
      (fun θ : ℝ => Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ)))
      ((by fun_prop : Continuous fun θ : ℝ =>
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ))).measurable)
      (fun _ => Real.abs_cos_le_one _)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)).mp h
  have hF_int_eq : ∀ k : ℕ, ∫ θ in I, F k θ =
      (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) *
        ∫ θ in I, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ)) * |θ| ^ (p - 1) := by
    intro k
    have hFeq : F k = fun θ : ℝ =>
        (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) *
          (Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ)) * |θ| ^ (p - 1)) := by
      funext θ
      dsimp [F, A, w]
      ring
    rw [hFeq, MeasureTheory.integral_const_mul]
  have hJ_le : ∀ k : ℕ, ∫ θ in I,
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (θ - ξ)) * |θ| ^ (p - 1) ≤ C := by
    intro k
    have h := integral_cos_rpow_abs_sub_one_le hp0 hp1 (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)) ξ
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc] at h
    exact h
  have hIntF_le : ∀ k : ℕ, ∫ θ in I, F k θ ≤
      (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * C := by
    intro k
    rw [hF_int_eq k]
    exact mul_le_mul_of_nonneg_left (hJ_le k) (by positivity)
  have hsum_intF : Summable (fun k : ℕ => ∫ θ in I, F k θ) := by
    refine Summable.of_norm_bounded hF_sum ?_
    intro k
    exact MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict I) (F k)
  have hsum_rhs : Summable (fun k : ℕ =>
      (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * C) := by
    have h := hcoeff_summ.mul_left C
    simpa [mul_comm] using h
  have htsum_le : (∑' k : ℕ, ∫ θ in I, F k θ) ≤ (1 / 20) * C := by
    have hle := Summable.tsum_le_tsum (fun k => hIntF_le k) hsum_intF hsum_rhs
    refine le_trans hle ?_
    calc (∑' k : ℕ, (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * C)
        = C * (∑' k : ℕ, 2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [show (∑' k : ℕ,
              (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) * C) =
            ∑' k : ℕ, C * (2 * Real.exp (-Real.pi * y * ((k + 1 : ℕ) : ℝ) ^ 2)) by
              apply tsum_congr
              intro k
              ring]
          rw [← tsum_mul_left]
      _ ≤ C * (1 / 20) := by
          exact mul_le_mul_of_nonneg_left (coeff_sum_le_one_twentieth hy) hC_nonneg
      _ = (1 / 20) * C := by ring
  have hIntS1_bound : ∫ θ in I, (s θ - 1) * w θ ≤ (1 / 20) * C := by
    rw [hIntS1_eq]
    exact htsum_le
  have hS_p_int : IntegrableOn (fun θ : ℝ => s θ ^ p * w θ) I volume := by
    have hbound : Integrable (fun θ : ℝ => ((21 / 20 : ℝ) ^ p) * w θ) (volume.restrict I) :=
      hAbsInt.const_mul _
    refine Integrable.mono' hbound ?_ ?_
    · exact ((hs_meas.pow_const p).mul hw_meas).aestronglyMeasurable
    · filter_upwards with θ
      have hw_nn : 0 ≤ w θ := Real.rpow_nonneg (abs_nonneg θ) _
      have hsp_nn : 0 ≤ s θ ^ p := Real.rpow_nonneg (hs_nonneg θ) p
      have hsp_le : s θ ^ p ≤ (21 / 20 : ℝ) ^ p :=
        Real.rpow_le_rpow (hs_nonneg θ) (hs_upper θ) hp0.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsp_nn, abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_right hsp_le hw_nn
  have hIntR : Integrable (fun θ : ℝ => (1 + p * (s θ - 1)) * w θ) (volume.restrict I) := by
    have hEq : (fun θ : ℝ => (1 + p * (s θ - 1)) * w θ) =
        fun θ : ℝ => w θ + p * ((s θ - 1) * w θ) := by
      funext θ
      ring
    rw [hEq]
    exact hAbsInt.add (hIntS1.const_mul p)
  have hpoint_le : ∀ θ : ℝ, s θ ^ p * w θ ≤ (1 + p * (s θ - 1)) * w θ := by
    intro θ
    exact mul_le_mul_of_nonneg_right (hs_p_bound θ) (Real.rpow_nonneg (abs_nonneg θ) _)
  have hInt_le : ∫ θ in I, s θ ^ p * w θ ≤ ∫ θ in I, (1 + p * (s θ - 1)) * w θ :=
    MeasureTheory.integral_mono_ae hS_p_int hIntR (Filter.Eventually.of_forall hpoint_le)
  have hIntR_eq : ∫ θ in I, (1 + p * (s θ - 1)) * w θ =
      (∫ θ in I, w θ) + p * ∫ θ in I, (s θ - 1) * w θ := by
    have hEq : (fun θ : ℝ => (1 + p * (s θ - 1)) * w θ) =
        fun θ : ℝ => w θ + p * ((s θ - 1) * w θ) := by
      funext θ
      ring
    rw [hEq, MeasureTheory.integral_add hAbsInt (hIntS1.const_mul p),
      MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  change ∫ θ in I, s θ ^ p * w θ ≤ Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)
  calc ∫ θ in I, s θ ^ p * w θ
      ≤ ∫ θ in I, (1 + p * (s θ - 1)) * w θ := hInt_le
    _ = (∫ θ in I, w θ) + p * ∫ θ in I, (s θ - 1) * w θ := hIntR_eq
    _ ≤ (2 : ℝ) ^ (1 - p) / p + p * ((1 / 20) * C) := by
        rw [hAbs_eq]
        have hp_mul := mul_le_mul_of_nonneg_left hIntS1_bound hp0.le
        linarith
    _ = (2 : ℝ) ^ (1 - p) / p * (1 + (1 / 20 : ℝ) * p * (1 - p)) := by
        dsimp [C]
        field_simp [hp0.ne']
    _ ≤ Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := gamma_lower_two_rpow_mul hp0 hp1

end ExactGaussianLargeY
