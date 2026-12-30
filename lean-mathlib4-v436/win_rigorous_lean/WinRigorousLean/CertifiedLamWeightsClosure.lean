import Mathlib
import WinRigorousLean.Piece1And3Schedule
import WinRigorousLean.Piece2AndFiniteBW1
import WinRigorousLean.Piece3GLClosure
import WinRigorousLean.IntervalArith

/-!
# Audit and Closure of `CertifiedLamWeights`

## Audit Finding on Original `CertifiedLamWeights` (`Piece2AndFiniteBW1.lean:1982`)
The original structure `CertifiedLamWeights` quantifies universally over unconstrained
real variables `∀ Wc_exact : ℝ, Wc_exact ≤ kappa_c + C_c2 * ht ^ 2` and
`∀ Wf_exact : ℝ, Wf_exact ≤ kappa_f`, making it logically uninhabitable (`False`) for any
finite parameters (witnessed by `certifiedLamWeights_false_as_stated`).

## True Exact Quantities (`CertifiedLamWeightsExact`)
This module defines the genuine analytic quantities from `REPORT.md` Section 4:
- `WcExact lam ht := ∑' m : ℤ, ht * |H0Hat lam ((m : ℝ) * ht)|`
- `Qp3 lam θ := ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) * sin ((2 * k + 1) * π * θ)`
- `WfExact lam M := (8 / M) * ((∑ m ∈ Ico 1 (M / 2), |Qp3 lam (m / M)|) + (1 / 2) * |Qp3 lam (1 / 2)|)`

and closes `cW_le` and `hWf_le` (`WfExact 1 M ≤ 0.10238398` and
`WfExact (35/100) M ≤ 0.29115202` for ALL even `M ≥ 2`) unconditionally in the Lean
kernel (`decide`, zero `native_decide`, zero extra axioms) using:
- `concave_trapezoid_le_integral` (`Piece2AndFiniteBW1.lean:1832`),
- `periodic_strip_shift` (`Piece3GLClosure.lean`),
- symmetric fixed-point `GL-28`, `GL-20`, `GL-16` quadrature (`S = 10^22`),
- certified 20-digit `cNorm` enclosures from `erf_mul_sqrt_pi_{ge,le}_taylor`.
-/

namespace WinRigorousLean.CertifiedLamWeightsClosure

open MeasureTheory Set Real Filter
open scoped BigOperators Topology
open WinRigorousLean.Piece1And3Schedule
open WinRigorousLean.Piece2AndFiniteBW1
open WinRigorousLean.Piece3GLClosure
open WinRigorousLean.IntervalArith

/-! ## 1. Honest Exact Definitions and Audit Lemma on Original Structure -/

/-- Exact Piece-1 discrete `ℓ¹` weight sum `W_coarse^exact(h̃; λ)`. -/
noncomputable def WcExact (lam ht : ℝ) : ℝ :=
  ∑' m : ℤ, ht * |H0Hat lam ((m : ℝ) * ht)|

/-- Piece-3 sine series `Q(θ; λ) = ∑_{k=0}^∞ h(k + 1/2) sin((2k + 1) π θ)`. -/
noncomputable def Qp3 (lam theta : ℝ) : ℝ :=
  ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * theta)

/-- Exact Piece-3 discrete `ℓ¹` weight sum `W_fine^exact(M; λ)`. -/
noncomputable def WfExact (lam : ℝ) (M : ℕ) : ℝ :=
  (8 / (M : ℝ)) * ((∑ m ∈ Finset.Ico 1 (M / 2), |Qp3 lam ((m : ℝ) / (M : ℝ))|) +
    (1 / 2 : ℝ) * |Qp3 lam (1 / 2)|)

/-- Corrected non-vacuous certified weight-bound structure. -/
structure CertifiedLamWeightsExact (lam cW_ub kappa_c C_c2 kappa_f : ℝ) where
  hcW_le : cW lam ≤ cW_ub
  hC_c2_nn : 0 ≤ C_c2
  hkappa_c_nn : 0 ≤ kappa_c
  hkappa_f_nn : 0 ≤ kappa_f
  hWc_le : ∀ ht : ℝ, 0 < ht → ht ≤ 1 / 4 → WcExact lam ht ≤ kappa_c + C_c2 * ht ^ 2
  hWf_le : ∀ M : ℕ, 2 ≤ M → Even M → WfExact lam M ≤ kappa_f

/-- Audit witness: the original `CertifiedLamWeights` is uninhabitable due to its
unconstrained `∀ Wf_exact : ℝ, Wf_exact ≤ kappa_f` field. -/
theorem certifiedLamWeights_false_as_stated {lam cW_ub kappa_c C_c2 kappa_f : ℝ}
    (h : CertifiedLamWeights lam cW_ub kappa_c C_c2 kappa_f) : False := by
  have := h.hWf_le 2 le_rfl (by decide) (kappa_f + 1)
  linarith

/-! ## 2. Symmetric Chebyshev-Verified Quadrature Strip Bound -/

/-- General error bound for any symmetric finite quadrature rule `±v_j, w_j`
verified on even Chebyshev polynomials `T_{2m}` for `m < K`. -/
theorem symm_quad_strip_error_le {pairs : List (ℝ × ℝ)}
    (hv_mem : ∀ p ∈ pairs, p.1 ∈ Icc (-1 : ℝ) 1)
    (hw_nn : ∀ p ∈ pairs, 0 ≤ p.2)
    {Wtot epsLow : ℝ} (hWtot : (pairs.map fun p => 2 * p.2).sum ≤ Wtot)
    (hepsLow_nn : 0 ≤ epsLow)
    {K : ℕ} (hK : 1 ≤ K)
    (hexact : ∀ m : ℕ, m < K →
      |(∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval v) -
        (pairs.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval p.1).sum| ≤ epsLow)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (g v).im = 0)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hbd : ∀ θ : ℝ, ‖g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤ M) :
    |(∫ v in (-1 : ℝ)..1, (g v).re) -
      (pairs.map fun p => p.2 * ((g p.1).re + (g (-p.1)).re)).sum| ≤
      M * (2 * epsLow + 2 * (2 + Wtot) * Real.exp (-2 * (K : ℝ) * r)) / (1 - Real.exp (-2 * r)) := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let fC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => g (Complex.cos θ)),
      AddCircle.liftIoc_zero_continuous (by simp [Complex.cos_two_pi])
        (hg.continuous.comp (Complex.continuous_cos.comp Complex.continuous_ofReal)).continuousOn⟩
  have hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = g (Complex.cos θ) := by
    intro θ
    have hper : Function.Periodic (fun t : ℝ => g (Complex.cos t)) (2 * Real.pi) := fun t => by
      simp [Complex.cos_add_two_pi]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ - (k : ℝ) * (2 * Real.pi) ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨Int.ceil (θ / (2 * Real.pi)) - 1, ?_, ?_⟩
      · have := Int.ceil_lt_add_one (θ / (2 * Real.pi)); push_cast
        have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [div_mul_cancel₀ θ h2p.ne']
      · have := Int.le_ceil (θ / (2 * Real.pi)); push_cast
        have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [div_mul_cancel₀ θ h2p.ne']
    have hcoe : (θ : AddCircle (2 * Real.pi)) = ((θ - (k : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
      conv_lhs => rw [show θ = (θ - (k : ℝ) * (2 * Real.pi)) + k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring]
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    change AddCircle.liftIoc (2 * Real.pi) 0 (fun t => g (Complex.cos t)) (θ : AddCircle (2 * Real.pi)) = _
    rw [hcoe, AddCircle.liftIoc_zero_coe_apply hk]
    have hpk := hper.int_mul k (θ - (k : ℝ) * (2 * Real.pi))
    simpa [sub_add_cancel] using hpk.symm
  let c : ℕ → ℝ := fun k => (fourierCoeff fC (k : ℤ)).re
  have hcoeff_bd : ∀ k : ℕ, ‖fourierCoeff fC (k : ℤ)‖ ≤ M * Real.exp (-(k : ℝ) * r) := fun k => by
    have hf1 : fourierCoeff fC (k : ℤ) = (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)) *
            Complex.exp (-Complex.I * (k : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I)) := by
      rw [fourierCoeff_eq_intervalIntegral fC (k : ℤ) 0, zero_add, one_div, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]
      refine congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) ?_
      have hsh := periodic_strip_shift hg (k : ℤ) r
      push_cast at hsh
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans hsh
      rw [hfC_apply θ, fourier_coe_apply, smul_eq_mul, mul_comm]
      congr 2; push_cast; field_simp [Real.pi_ne_zero]
    rw [hf1, norm_mul, norm_div, norm_one, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [Complex.norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
    have hint_bd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (k : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤
        (M * Real.exp (-(k : ℝ) * r)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * (k : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I)).re = -(k : ℝ) * r := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre]; exact mul_le_mul_of_nonneg_right (hbd θ) (Real.exp_pos _).le
    rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hint_bd
    calc (1 / (2 * Real.pi)) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
        ≤ (1 / (2 * Real.pi)) * (M * Real.exp (-(k : ℝ) * r) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = M * Real.exp (-(k : ℝ) * r) := by field_simp [Real.pi_ne_zero]
  have hc_bd : ∀ k : ℕ, |c k| ≤ M * Real.exp (-(k : ℝ) * r) := fun k =>
    (Complex.abs_re_le_norm _).trans (hcoeff_bd k)
  have heven_f : ∀ m : ℤ, fourierCoeff fC (-m) = fourierCoeff fC m := fun m => by
    rw [fourierCoeff_eq_intervalIntegral fC (-m) 0, fourierCoeff_eq_intervalIntegral fC m 0]
    simp only [zero_add, one_div, Complex.real_smul]
    refine congrArg ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ·) ?_
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => fourier (-m) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi)))
      (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hfC_apply, hfC_apply, show ((2 * Real.pi - θ : ℝ) : ℂ) = 2 * Real.pi - (θ : ℂ) by push_cast; ring,
      Complex.cos_two_pi_sub]
    congr 1; rw [fourier_coe_apply, fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * (Real.pi : ℂ) * Complex.I * ((- -m : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hsum_coeff : Summable (fourierCoeff fC) := by
    have hg_s : Summable (fun k : ℕ => (Real.exp (-r)) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hdom : Summable (fun m : ℤ => M * (Real.exp (-r)) ^ m.natAbs) :=
      (Summable.of_nat_of_neg_add_one
        (hg_s.congr fun k => by change (Real.exp (-r)) ^ k = (Real.exp (-r)) ^ (k : ℤ).natAbs; rfl)
        ((hg_s.comp_injective Nat.succ_injective).congr fun k => by
          dsimp only [Function.comp_apply]
          rw [show (-(k + 1 : ℤ)).natAbs = k + 1 by omega])).mul_left M
    refine Summable.of_norm_bounded hdom fun m => ?_
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact (hcoeff_bd k).trans_eq (by
        change M * Real.exp (-(k : ℝ) * r) = M * (Real.exp (-r)) ^ k
        congr 1; rw [show -(k : ℝ) * r = (k : ℝ) * (-r) by ring, Real.exp_nat_mul])
    · rw [heven_f]; exact (hcoeff_bd k).trans_eq (by
        change M * Real.exp (-(k : ℝ) * r) = M * (Real.exp (-r)) ^ (-(k : ℤ)).natAbs
        rw [Int.natAbs_neg]; simp only [Int.natAbs_natCast]
        congr 1; rw [show -(k : ℝ) * r = (k : ℝ) * (-r) by ring, Real.exp_nat_mul])
  have him_zero : ∀ m : ℤ, (fourierCoeff fC m).im = 0 := fun m => by
    have hconj : star (fourierCoeff fC m) = fourierCoeff fC m := by
      rw [fourierCoeff_eq_intervalIntegral fC m 0, zero_add, one_div, Complex.real_smul, Complex.star_def,
        map_mul, Complex.conj_ofReal]
      refine congrArg ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ·) ?_
      simp only [smul_eq_mul]
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hc := Complex.conjCLE.integral_comp_comm
        (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
        (fun t : ℝ => fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi)))
      rw [show (starRingEnd ℂ) (∫ t in Ioc (0 : ℝ) (2 * Real.pi),
            fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi))) =
          Complex.conjCLE (∫ t in Ioc (0 : ℝ) (2 * Real.pi),
            fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi))) from rfl,
        ← hc]
      simp_rw [Complex.conjCLE_apply]
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => (starRingEnd ℂ) (fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi))))
        (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
      simp only [sub_zero, sub_self] at hsub; rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hfC_apply, hfC_apply, map_mul]
      have hgr : (starRingEnd ℂ) (g (Complex.cos ((2 * Real.pi - t : ℝ) : ℂ))) = g (Complex.cos (t : ℂ)) := by
        rw [show Complex.cos ((2 * Real.pi - t : ℝ) : ℂ) = Complex.cos (t : ℂ) by
          rw [show ((2 * Real.pi - t : ℝ) : ℂ) = 2 * Real.pi - (t : ℂ) by push_cast; ring, Complex.cos_two_pi_sub]]
        rw [← Complex.ofReal_cos]
        have him := hreal (Real.cos t) ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
        exact Complex.ext (by simp) (by simp only [Complex.conj_im, him, neg_zero])
      have hfr : (starRingEnd ℂ) (fourier (-m) ((2 * Real.pi - t : ℝ) : AddCircle (2 * Real.pi))) =
          fourier (-m) (t : AddCircle (2 * Real.pi)) := by
        rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
        rw [show (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) *
              ((2 * Real.pi - t : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
            ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
              2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) by
                simp [Complex.conj_I, map_ofNat]; field_simp [Real.pi_ne_zero]; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      rw [hfr, hgr]
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have hcsum : Summable (fun k : ℕ => |c k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => (hc_bd k).trans_eq (by
        congr 1; rw [show -(k : ℝ) * r = (k : ℝ) * (-r) by ring, Real.exp_nat_mul]))
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left M)
  have hrep : ∀ v ∈ Icc (-1 : ℝ) 1,
      (g v).re = c 0 + ∑' k : ℕ, (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v := by
    intro v hv
    set θ := Real.arccos v
    have hcos : Real.cos θ = v := Real.cos_arccos hv.1 hv.2
    have hpt_re := Complex.reCLM.hasSum (has_pointwise_sum_fourier_series_of_summable hsum_coeff (θ : AddCircle (2 * Real.pi)))
    simp only [Complex.reCLM_apply, hfC_apply θ] at hpt_re
    rw [show (g (Complex.cos θ)).re = (g v).re by rw [← Complex.ofReal_cos, hcos]] at hpt_re
    have hsimp_t : ∀ m : ℤ, (fourierCoeff fC m • fourier m (θ : AddCircle (2 * Real.pi))).re =
        (fourierCoeff fC m).re * Real.cos ((m : ℝ) * θ) := fun m => by
      rw [smul_eq_mul, fourier_coe_apply]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Real.pi_ne_zero]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, him_zero m]
      ring
    rw [← hpt_re.tsum_eq]
    have hsp := tsum_of_nat_of_neg_add_one
      (f := fun m : ℤ => (fourierCoeff fC m • fourier m (θ : AddCircle (2 * Real.pi))).re)
      (hpt_re.summable.comp_injective Nat.cast_injective)
      (hpt_re.summable.comp_injective fun a b h => by omega)
    rw [hsp]
    have hpos_sp := (hpt_re.summable.comp_injective Nat.cast_injective).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Function.comp_apply, Nat.cast_zero, hsimp_t,
      Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hpos_sp
    have hneg_eq : ∑' k : ℕ, (fourierCoeff fC (-(k + 1 : ℤ)) • fourier (-(k + 1 : ℤ)) (θ : AddCircle (2 * Real.pi))).re =
        ∑' k : ℕ, c (k + 1) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v :=
      tsum_congr fun k => by
        rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by omega, hsimp_t, heven_f ((k + 1 : ℕ) : ℤ),
          Int.cast_neg, neg_mul, Real.cos_neg, ← hcos, Polynomial.Chebyshev.T_real_cos]
    have hpos_eq : ∑' k : ℕ, (fourierCoeff fC ((k + 1 : ℕ) : ℤ) • fourier ((k + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi))).re =
        ∑' k : ℕ, c (k + 1) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v :=
      tsum_congr fun k => by
        rw [hsimp_t, ← hcos, Polynomial.Chebyshev.T_real_cos]
    have hpos_sp' : ∑' i : ℕ, (fourierCoeff fC (i : ℤ) • fourier (i : ℤ) (θ : AddCircle (2 * Real.pi))).re =
        (fourierCoeff fC 0).re + ∑' k : ℕ, (fourierCoeff fC ((k + 1 : ℕ) : ℤ) • fourier ((k + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi))).re := by
      simpa only [hsimp_t] using hpos_sp.symm
    rw [show ∑' k : ℕ, (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v =
        2 * ∑' k : ℕ, c (k + 1) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v by
          rw [← tsum_mul_left]; refine tsum_congr fun k => by ring]
    rw [hpos_sp', hpos_eq, hneg_eq]; dsimp [c]; ring
  -- Symmetric pair representation of the quadrature error
  have hT_even : ∀ m : ℕ, ∀ v : ℝ, (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval (-v) =
      (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval v := fun m v => by
    rw [Polynomial.Chebyshev.T_eval_neg]
    have : (((2 * m : ℕ) : ℤ)).negOnePow = 1 := by
      rw [Int.negOnePow_def, zpow_natCast]; exact (even_two_mul m).neg_one_pow
    rw [this]; simp
  have hT_odd : ∀ m : ℕ, ∀ v : ℝ, (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval (-v) =
      -(Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval v := fun m v => by
    rw [Polynomial.Chebyshev.T_eval_neg]
    have : (((2 * m + 1 : ℕ) : ℤ)).negOnePow = -1 := by
      rw [Int.negOnePow_def, zpow_natCast]; exact (odd_two_mul_add_one m).neg_one_pow
    rw [this]; simp
  have hT_bd : ∀ k : ℕ, ∀ v ∈ Icc (-1 : ℝ) 1, |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v| ≤ 1 := fun k v hv => by
    rw [← Real.cos_arccos hv.1 hv.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _
  let E : ℕ → ℝ := fun m =>
    (∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval v) -
      (pairs.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval p.1).sum
  have hsum_2c : Summable (fun k : ℕ => 2 * |c (k + 1)|) :=
    (hcsum.comp_injective Nat.succ_injective).mul_left 2
  have hint_eq : ∫ v in (-1 : ℝ)..1, (g v).re =
      c 0 * 2 + ∑' m : ℕ, (2 * c (2 * m + 2)) *
        ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v := by
    have hcongr : ∫ v in (-1 : ℝ)..1, (g v).re =
        ∫ v in (-1 : ℝ)..1, (c 0 + ∑' k : ℕ, (2 * c (k + 1)) *
          (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv; exact hrep v hv
    have hcont_s : ContinuousOn (fun v : ℝ => ∑' k : ℕ, (2 * c (k + 1)) *
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) (Icc (-1 : ℝ) 1) :=
      continuousOn_tsum (fun _ => (by fun_prop : Continuous _).continuousOn) hsum_2c
        fun k v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
          exact (mul_le_mul_of_nonneg_left (hT_bd (k + 1) v hv) (by positivity)).trans_eq (mul_one _)
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const (hcont_s.intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_const, smul_eq_mul]
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, mul_comm 2 (c 0)]; congr 1
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hts := MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Ioc (-1 : ℝ) 1))
      (F := fun k v => (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v)
      (fun k =>
        ((by fun_prop : Continuous fun v : ℝ =>
          (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun k => by
          calc ∫ v in Ioc (-1 : ℝ) 1, ‖(2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v‖
              ≤ ∫ _v in Ioc (-1 : ℝ) 1, 2 * |c (k + 1)| :=
                setIntegral_mono_on
                  ((((by fun_prop : Continuous fun v : ℝ =>
                    (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v).continuousOn.integrableOn_compact
                    isCompact_Icc).mono_set Ioc_subset_Icc_self).norm)
                  (continuousOn_const.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
                  measurableSet_Ioc fun v hv => by
                    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
                    exact (mul_le_mul_of_nonneg_left (hT_bd (k + 1) v ⟨hv.1.le, hv.2⟩) (by positivity)).trans_eq (mul_one _)
            _ = 2 * (2 * |c (k + 1)|) := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
                ring)
        (hsum_2c.mul_left 2))
    rw [← hts]
    let gI : ℕ → ℝ := fun k => (2 * c (k + 1)) *
      ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v
    have hs_all : Summable gI :=
      Summable.of_norm_bounded (hsum_2c.mul_right 2) fun k => by
        dsimp [gI]
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
        calc ∫ v in (-1 : ℝ)..1, |(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v|
            ≤ ∫ _v in (-1 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
                (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const (hT_bd (k + 1))
          _ = 2 := by norm_num
    have hrew : (∑' k : ℕ, ∫ v in Ioc (-1 : ℝ) 1, (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) =
        ∑' k : ℕ, gI k :=
      tsum_congr fun k => by
        dsimp [gI]
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), intervalIntegral.integral_const_mul]
    have hev_I : Summable (fun m : ℕ => gI (2 * m)) :=
      hs_all.comp_injective (show Function.Injective (fun m : ℕ => 2 * m) from fun _ _ h => by dsimp only at h; omega)
    have hodd_I : Summable (fun m : ℕ => gI (2 * m + 1)) :=
      hs_all.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun _ _ h => by dsimp only at h; omega)
    have hev_z : ∑' m : ℕ, gI (2 * m) = 0 := by
      have hz : ∀ m : ℕ, gI (2 * m) = 0 := fun m => by
        dsimp [gI]
        rw [show (2 : ℤ) * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl,
          integral_chebyshevT_odd ⟨m, rfl⟩, mul_zero]
      simp only [hz, tsum_zero]
    rw [hrew, ← tsum_even_add_odd hev_I hodd_I, hev_z, zero_add]
    exact tsum_congr fun m => by
      dsimp [gI]; rw [show (2 : ℤ) * (m : ℤ) + 1 + 1 = 2 * ((m : ℤ) + 1) by ring]
  have hQ_eq : (pairs.map fun p => p.2 * ((g p.1).re + (g (-p.1)).re)).sum =
      c 0 * (pairs.map fun p => 2 * p.2).sum + ∑' m : ℕ, (2 * c (2 * m + 2)) *
        (pairs.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1).sum := by
    have hpt_pair : ∀ p ∈ pairs, p.2 * ((g p.1).re + (g (-p.1)).re) =
        c 0 * (2 * p.2) + ∑' m : ℕ, (2 * c (2 * m + 2)) *
          (2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1) := by
      intro p hp
      have hm1 := hv_mem p hp
      have hm2 : -p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hm1.2], by linarith [hm1.1]⟩
      rw [hrep p.1 hm1, ← Complex.ofReal_neg, hrep (-p.1) hm2]
      have hs1 : Summable (fun k : ℕ => (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval p.1) :=
        Summable.of_norm_bounded hsum_2c fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
          exact (mul_le_mul_of_nonneg_left (hT_bd (k + 1) p.1 hm1) (by positivity)).trans_eq (mul_one _)
      have hs2 : Summable (fun k : ℕ => (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (-p.1)) :=
        Summable.of_norm_bounded hsum_2c fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
          exact (mul_le_mul_of_nonneg_left (hT_bd (k + 1) (-p.1) hm2) (by positivity)).trans_eq (mul_one _)
      have hadd := (hs1.tsum_add hs2).symm
      let s12 : ℕ → ℝ := fun k => (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval p.1 +
        (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (-p.1)
      have hs12 : Summable s12 := hs1.add hs2
      have hev12 : Summable (fun m : ℕ => s12 (2 * m)) :=
        hs12.comp_injective (show Function.Injective (fun m : ℕ => 2 * m) from fun _ _ h => by dsimp only at h; omega)
      have hodd12 : Summable (fun m : ℕ => s12 (2 * m + 1)) :=
        hs12.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun _ _ h => by dsimp only at h; omega)
      have hodd0 : ∑' m : ℕ, s12 (2 * m) = 0 := by
        have hz : ∀ m : ℕ, s12 (2 * m) = 0 := fun m => by
          have ho := hT_odd m p.1
          push_cast at ho
          dsimp [s12]; rw [ho]; ring
        simp only [hz, tsum_zero]
      have hev_eq : ∑' m : ℕ, s12 (2 * m + 1) =
          ∑' m : ℕ, 2 * ((2 * c (2 * m + 2)) * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1) :=
        tsum_congr fun m => by
          dsimp [s12]
          have he := hT_even (m + 1) p.1
          push_cast at he
          rw [show (2 : ℤ) * (m : ℤ) + 1 + 1 = 2 * ((m : ℤ) + 1) by ring, he]; ring
      rw [add_add_add_comm, ← two_mul, hadd, ← tsum_even_add_odd hev12 hodd12, hodd0, zero_add, hev_eq, mul_add, ← tsum_mul_left]
      congr 1; · ring
      · exact tsum_congr fun m => by ring
    have hsum_list : ∀ L : List (ℝ × ℝ),
        (∀ p ∈ L, p.1 ∈ Icc (-1 : ℝ) 1) → (∀ p ∈ L, 0 ≤ p.2) →
        (L.map fun p => c 0 * (2 * p.2) + ∑' m : ℕ, (2 * c (2 * m + 2)) *
          (2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1)).sum =
        c 0 * (L.map fun p => 2 * p.2).sum + ∑' m : ℕ, (2 * c (2 * m + 2)) *
          (L.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1).sum := by
      intro L; induction L with
      | nil => simp
      | cons p t ih =>
        intro hvm hwm
        simp only [List.map_cons, List.sum_cons]
        rw [ih (fun q hq => hvm q (List.mem_cons_of_mem _ hq)) (fun q hq => hwm q (List.mem_cons_of_mem _ hq))]
        have hsum_ev : Summable (fun m : ℕ => 2 * |c (2 * m + 2)|) :=
          hsum_2c.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun _ _ h => by dsimp only at h; omega)
        have hsp1 : Summable (fun m : ℕ => (2 * c (2 * m + 2)) *
            (2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1)) :=
          Summable.of_norm_bounded (hsum_ev.mul_right (2 * p.2)) fun m => by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
              abs_of_nonneg (hwm p List.mem_cons_self)]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left (hT_bd _ p.1 (hvm p List.mem_cons_self)) (mul_nonneg two_pos.le (hwm p List.mem_cons_self))).trans_eq (mul_one _))
              (by positivity)
        have hsp2 : Summable (fun m : ℕ => (2 * c (2 * m + 2)) *
            (t.map fun q => 2 * q.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval q.1).sum) :=
          Summable.of_norm_bounded (hsum_ev.mul_right (t.map fun q => 2 * q.2).sum) fun m => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have haux_t : ∀ L : List (ℝ × ℝ), (∀ a ∈ L, a.1 ∈ Icc (-1 : ℝ) 1) → (∀ a ∈ L, 0 ≤ a.2) →
                |(L.map fun q => 2 * q.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval q.1).sum| ≤
                  (L.map fun q => 2 * q.2).sum := by
              intro L; induction L with
              | nil => simp
              | cons q t' iht =>
                intro hvm' hwm'
                simp only [List.map_cons, List.sum_cons]
                refine (abs_add_le _ _).trans (add_le_add ?_ (iht (fun a ha => hvm' a (List.mem_cons_of_mem _ ha))
                  (fun a ha => hwm' a (List.mem_cons_of_mem _ ha))))
                rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (hwm' q List.mem_cons_self)]
                exact (mul_le_mul_of_nonneg_left (hT_bd _ q.1 (hvm' q List.mem_cons_self))
                  (mul_nonneg two_pos.le (hwm' q List.mem_cons_self))).trans_eq (mul_one _)
            exact haux_t t (fun a ha => hvm a (List.mem_cons_of_mem _ ha)) (fun a ha => hwm a (List.mem_cons_of_mem _ ha))
        rw [add_add_add_comm, ← mul_add, ← hsp1.tsum_add hsp2]
        congr 1; exact tsum_congr fun m => by ring
    rw [List.map_congr_left hpt_pair]
    exact hsum_list pairs hv_mem hw_nn
  have hQ_bd : ∀ k : ℕ, |(pairs.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval p.1).sum| ≤ Wtot := by
    intro k
    have haux : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, p.1 ∈ Icc (-1 : ℝ) 1) → (∀ p ∈ L, 0 ≤ p.2) →
        |(L.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval p.1).sum| ≤
          (L.map fun p => 2 * p.2).sum := by
      intro L; induction L with
      | nil => simp
      | cons p t ih =>
        intro hvm hwm; simp only [List.map_cons, List.sum_cons]
        refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun q hq => hvm q (by simp [hq])) (fun q hq => hwm q (by simp [hq]))))
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (hwm p (by simp))]
        exact (mul_le_mul_of_nonneg_left (hT_bd k p.1 (hvm p (by simp))) (mul_nonneg two_pos.le (hwm p (by simp)))).trans_eq (mul_one _)
    exact (haux pairs hv_mem hw_nn).trans hWtot
  have hI_bd : ∀ k : ℕ, |∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v| ≤ 2 := fun k => by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    calc ∫ v in (-1 : ℝ)..1, |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v|
        ≤ ∫ _v in (-1 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
            (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const (hT_bd k)
      _ = 2 := by norm_num
  have hsum_ev2 : Summable (fun m : ℕ => 2 * |c (2 * m + 2)|) :=
    hsum_2c.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun _ _ h => by dsimp only at h; omega)
  have hsI : Summable (fun m : ℕ => (2 * c (2 * m + 2)) *
      ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v) :=
    Summable.of_norm_bounded (hsum_ev2.mul_right 2) fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (hI_bd _) (by positivity)
  have hsQ : Summable (fun m : ℕ => (2 * c (2 * m + 2)) *
      (pairs.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1).sum) :=
    Summable.of_norm_bounded (hsum_ev2.mul_right Wtot) fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (hQ_bd _) (by positivity)
  have hdiff : (∫ v in (-1 : ℝ)..1, (g v).re) -
      (pairs.map fun p => p.2 * ((g p.1).re + (g (-p.1)).re)).sum =
      c 0 * E 0 + ∑' m : ℕ, (2 * c (2 * m + 2)) * E (m + 1) := by
    rw [hint_eq, hQ_eq]
    have hE0 : E 0 = 2 - (pairs.map fun p => 2 * p.2).sum := by
      dsimp [E]; simp [Polynomial.Chebyshev.T_zero]; norm_num
    rw [hE0]
    have hsub := hsI.tsum_sub hsQ
    rw [show (c 0 * 2 + ∑' m : ℕ, (2 * c (2 * m + 2)) *
          ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v) -
        (c 0 * (pairs.map fun p => 2 * p.2).sum + ∑' m : ℕ, (2 * c (2 * m + 2)) *
          (pairs.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1).sum) =
        c 0 * (2 - (pairs.map fun p => 2 * p.2).sum) +
          ((∑' m : ℕ, (2 * c (2 * m + 2)) *
            ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v) -
          (∑' m : ℕ, (2 * c (2 * m + 2)) *
            (pairs.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval p.1).sum)) by ring,
      ← hsub]
    exact congrArg (c 0 * (2 - (pairs.map fun p => 2 * p.2).sum) + ·) (tsum_congr fun m => by dsimp [E]; ring)
  rw [hdiff]
  have hq0 : 0 ≤ Real.exp (-2 * r) := (Real.exp_pos _).le
  have hq1 : Real.exp (-2 * r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-2 * r) := sub_pos.mpr hq1
  have hsE : Summable (fun m : ℕ => |(2 * c (2 * m + 2)) * E (m + 1)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun m => by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hI_bd _) (hQ_bd _))) (by positivity))
      ((hsum_2c.comp_injective fun _ _ h => by omega).mul_right (2 + Wtot))
  have hhead : |c 0 * E 0| + ∑ m ∈ Finset.range (K - 1), |(2 * c (2 * m + 2)) * E (m + 1)| ≤
      2 * M * epsLow / (1 - Real.exp (-2 * r)) := by
    have h0 : |c 0 * E 0| ≤ M * epsLow := by
      rw [abs_mul]; exact mul_le_mul (by simpa using hc_bd 0) (hexact 0 hK) (abs_nonneg _) hM
    have hsum_m : ∑ m ∈ Finset.range (K - 1), |(2 * c (2 * m + 2)) * E (m + 1)| ≤
        ∑ m ∈ Finset.range (K - 1), (2 * M * epsLow) * (Real.exp (-2 * r)) ^ (m + 1) :=
      Finset.sum_le_sum fun m hm => by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have hcm := hc_bd (2 * m + 2)
        have hEm := hexact (m + 1) (by rw [Finset.mem_range] at hm; omega)
        have hexp_eq : Real.exp (-((2 * m + 2 : ℕ) : ℝ) * r) = (Real.exp (-2 * r)) ^ (m + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc 2 * |c (2 * m + 2)| * |E (m + 1)|
            ≤ 2 * (M * Real.exp (-((2 * m + 2 : ℕ) : ℝ) * r)) * epsLow := by gcongr
          _ = (2 * M * epsLow) * (Real.exp (-2 * r)) ^ (m + 1) := by rw [hexp_eq]; ring
    have hgeo_le : 1 + ∑ m ∈ Finset.range (K - 1), (Real.exp (-2 * r)) ^ (m + 1) ≤
        1 / (1 - Real.exp (-2 * r)) := by
      have h1 : 1 + ∑ m ∈ Finset.range (K - 1), (Real.exp (-2 * r)) ^ (m + 1) =
          ∑ m ∈ Finset.range K, (Real.exp (-2 * r)) ^ m := by
        rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ']; simp [add_comm]
      rw [h1, one_div, ← tsum_geometric_of_lt_one hq0 hq1]
      exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range K) (fun _ _ => pow_nonneg hq0 _)
    rw [← Finset.mul_sum] at hsum_m
    calc |c 0 * E 0| + ∑ m ∈ Finset.range (K - 1), |(2 * c (2 * m + 2)) * E (m + 1)|
        ≤ (2 * M * epsLow) * (1 + ∑ m ∈ Finset.range (K - 1), (Real.exp (-2 * r)) ^ (m + 1)) := by
          nlinarith [mul_nonneg hM hepsLow_nn]
      _ ≤ (2 * M * epsLow) * (1 / (1 - Real.exp (-2 * r))) :=
          mul_le_mul_of_nonneg_left hgeo_le (by positivity)
      _ = 2 * M * epsLow / (1 - Real.exp (-2 * r)) := by ring
  have htail : ∑' j : ℕ, |(2 * c (2 * (j + (K - 1)) + 2)) * E (j + (K - 1) + 1)| ≤
      2 * (2 + Wtot) * M * Real.exp (-2 * (K : ℝ) * r) / (1 - Real.exp (-2 * r)) := by
    have hdom : Summable (fun j : ℕ => 2 * (2 + Wtot) * M * Real.exp (-2 * (K : ℝ) * r) * (Real.exp (-2 * r)) ^ j) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    refine ((summable_nat_add_iff (K - 1)).mpr hsE).tsum_le_tsum (fun j => ?_) hdom |>.trans_eq ?_
    · rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have hcj := hc_bd (2 * (j + (K - 1)) + 2)
      have hEj := (abs_sub _ _).trans (add_le_add (hI_bd (2 * (j + (K - 1) + 1))) (hQ_bd (2 * (j + (K - 1) + 1))))
      have hexp_eq : Real.exp (-((2 * (j + (K - 1)) + 2 : ℕ) : ℝ) * r) =
          Real.exp (-2 * (K : ℝ) * r) * (Real.exp (-2 * r)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        have : 2 * (j + (K - 1)) + 2 = 2 * K + 2 * j := by omega
        rw [this]; push_cast; ring
      have hW_nn : 0 ≤ Wtot := by
        have h1 : 0 ≤ (pairs.map fun p => 2 * p.2).sum :=
          List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact mul_nonneg two_pos.le (hw_nn p hp)
        linarith
      calc 2 * |c (2 * (j + (K - 1)) + 2)| * |E (j + (K - 1) + 1)|
          ≤ 2 * (M * Real.exp (-((2 * (j + (K - 1)) + 2 : ℕ) : ℝ) * r)) * (2 + Wtot) := by gcongr
        _ = 2 * (2 + Wtot) * M * Real.exp (-2 * (K : ℝ) * r) * (Real.exp (-2 * r)) ^ j := by
            rw [hexp_eq]; ring
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
  have hsp := hsE.sum_add_tsum_nat_add (K - 1)
  calc |c 0 * E 0 + ∑' m : ℕ, (2 * c (2 * m + 2)) * E (m + 1)|
      ≤ |c 0 * E 0| + |∑' m : ℕ, (2 * c (2 * m + 2)) * E (m + 1)| := abs_add_le _ _
    _ ≤ |c 0 * E 0| + ∑' m : ℕ, |(2 * c (2 * m + 2)) * E (m + 1)| :=
        add_le_add le_rfl (by
          have hsEn : Summable (fun m : ℕ => ‖(2 * c (2 * m + 2)) * E (m + 1)‖) := by
            simpa only [Real.norm_eq_abs] using hsE
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsEn)
    _ = (|c 0 * E 0| + ∑ m ∈ Finset.range (K - 1), |(2 * c (2 * m + 2)) * E (m + 1)|) +
          ∑' j : ℕ, |(2 * c (2 * (j + (K - 1)) + 2)) * E (j + (K - 1) + 1)| := by
        rw [← hsp]; ring
    _ ≤ 2 * M * epsLow / (1 - Real.exp (-2 * r)) +
          2 * (2 + Wtot) * M * Real.exp (-2 * (K : ℝ) * r) / (1 - Real.exp (-2 * r)) :=
        add_le_add hhead htail
    _ = M * (2 * epsLow + 2 * (2 + Wtot) * Real.exp (-2 * (K : ℝ) * r)) / (1 - Real.exp (-2 * r)) := by ring

/-! ## 3. Kernel-Checked `GL-28`, `GL-20`, `GL-16` Tables (`S = 10^22`) -/

def S22 : Nat := 10 ^ 22

def gl28Pairs : List (Int × Int) := [
  (550792898840342704265, 1100470130164751962824),
  (1645692821333807712815, 1087111922582941352536),
  (2720616276351780776768, 1060557659228464179104),
  (3762515160890787102214, 1021129675780607698142),
  (4758742249551182610344, 969306579979299158505),
  (5697204718114017193080, 905717443930328409422),
  (6566510940388649612199, 831134172289012183904),
  (7356108780136317720281, 746462142345687790239),
  (8056413709171791714479, 652729239669995957934),
  (8658925225743950489423, 551073456757167454315),
  (9156330263921320738697, 442729347590042278396),
  (9542592806289381972541, 329014277823043799776),
  (9813031653708727536946, 211321125927712597515),
  (9964424975739544499504, 91242825930945177388),
]

def gl20Pairs : List (Int × Int) := [
  (765265211334973337546, 1527533871307258506981),
  (2277858511416450780805, 1491729864726037467878),
  (3737060887154195606725, 1420961093183820513293),
  (5108670019508270980044, 1316886384491766268985),
  (6360536807265150254528, 1181945319615184173124),
  (7463319064601507926143, 1019301198172404350368),
  (8391169718222188233945, 832767415767047487248),
  (9122344282513259058678, 626720483341090635695),
  (9639719272779137912677, 406014298003869413310),
  (9931285991850949247861, 176140071391521183119),
]

def gl16Pairs : List (Int × Int) := [
  (950125098376374401853, 1894506104550684962854),
  (2816035507792589132305, 1826034150449235888668),
  (4580167776572273863424, 1691565193950025381893),
  (6178762444026437484467, 1495959888165767320815),
  (7554044083550030338951, 1246289712555338720525),
  (8656312023878317438805, 951585116824927848099),
  (9445750230732325760780, 622535239386478928628),
  (9894009349916499325962, 271524594117540948518),
]

/-- Interval Chebyshev recurrence for `T_k(v)`. -/
def ivlChebT (S : Nat) (v : Ivl) : Nat → Ivl
  | 0 => ⟨S, S⟩
  | 1 => v
  | k + 2 =>
    let rec go : Nat → Ivl → Ivl → Ivl
      | 0, _, t1 => t1
      | j + 1, t0, t1 => go j t1 (((Ivl.mul S v t1).mulInt 2).sub t0)
    go (k + 1) ⟨S, S⟩ v

lemma ivlChebT_sound {S : Nat} (hS : 0 < S) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    ∀ k : Nat, (ivlChebT S vI k).Mem S ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v)
  | 0 => by
    have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    simp [ivlChebT, Ivl.Mem, Polynomial.Chebyshev.T_zero, div_self hSR]
  | 1 => by simpa [ivlChebT, Polynomial.Chebyshev.T_one] using hv
  | k + 2 => by
    have hgo : ∀ j m : Nat, ∀ {t0 t1 : Ivl},
        t0.Mem S ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) →
        t1.Mem S ((Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval v) →
        (ivlChebT.go S vI j t0 t1).Mem S ((Polynomial.Chebyshev.T ℝ ((m + 1 + j : ℕ) : ℤ)).eval v) := by
      intro j
      induction j with
      | zero => intro m _ _ _ h1; simpa [ivlChebT.go] using h1
      | succ j ih =>
        intro m t0 t1 ht0 ht1
        simp only [ivlChebT.go]
        have hstep : (((Ivl.mul S vI t1).mulInt 2).sub t0).Mem S
            ((Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval v) := by
          have hrec := congrArg (fun p : Polynomial ℝ => p.eval v) (Polynomial.Chebyshev.T_add_two (R := ℝ) (m : ℤ))
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hrec
          rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, hrec]
          have h2 : ((Ivl.mul S vI t1).mulInt 2).Mem S
              (2 * (v * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval v)) := by
            simpa using Ivl.mem_mulInt (Ivl.mem_mul hS hv ht1) 2
          rw [show 2 * (v * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval v) =
              2 * v * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval v by ring,
            show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega] at h2
          exact Ivl.mem_sub h2 ht0
        have := ih (m + 1) ht1 hstep
        simpa [show m + 1 + 1 + j = m + 1 + (j + 1) by omega] using this
    have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    have h0 : (⟨S, S⟩ : Ivl).Mem S ((Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v) := by
      simp [Ivl.Mem, Polynomial.Chebyshev.T_zero, div_self hSR]
    have h1 : vI.Mem S ((Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval v) := by
      simpa [Polynomial.Chebyshev.T_one] using hv
    simpa [ivlChebT, show 1 + (k + 1) = k + 2 by omega] using hgo (k + 1) 0 h0 h1

/-- Boolean checker verifying `|I[T_{2m}] - Q[T_{2m}]| ≤ tol / S` for all `m < K`,
evaluating Chebyshev polynomials internally at lifted scale `S * 10^28` to avoid
interval-dependency blowup in the 3-term recurrence. -/
def checkSymmQuad (S : Nat) (pairs : List (Int × Int)) (K : Nat) (tol : Int) : Bool :=
  let F : Nat := 10 ^ 28
  let Sx : Nat := S * F
  pairs.all (fun p => 0 ≤ p.1 && p.1 ≤ S && 0 ≤ p.2) &&
  (let wsum := pairs.foldl (fun acc p => acc + 2 * p.2) 0; wsum ≤ 2 * S + tol) &&
  (List.range K).all fun m =>
    let deg := 2 * m
    let exact := if deg == 0 then Ivl.point 2 Sx else Ivl.ofRat Sx (-2) (deg * deg - 1)
    let qsum := pairs.foldl (fun acc p =>
      let tv := ivlChebT Sx ⟨p.1 * F, p.1 * F⟩ deg
      acc.add ((Ivl.mul Sx ⟨p.2 * F, p.2 * F⟩ tv).mulInt 2)) ⟨0, 0⟩
    let err := (exact.sub qsum).abs
    err.hi ≤ tol * F

lemma checkSymmQuad_sound {S K : Nat} (hS : 0 < S) {pairs : List (Int × Int)} {tol : Int}
    (htol : 0 ≤ tol) (hchk : checkSymmQuad S pairs K tol = true) :
    let rp := pairs.map fun p => ((p.1 : ℝ) / (S : ℝ), (p.2 : ℝ) / (S : ℝ))
    (∀ p ∈ rp, p.1 ∈ Icc (-1 : ℝ) 1) ∧
    (∀ p ∈ rp, 0 ≤ p.2) ∧
    (rp.map fun p => 2 * p.2).sum ≤ 2 + (tol : ℝ) / (S : ℝ) ∧
    (∀ m : ℕ, m < K →
      |(∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval v) -
        (rp.map fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval p.1).sum| ≤
        (tol : ℝ) / (S : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let F : Nat := 10 ^ 28
  let Sx : Nat := S * F
  have hF : 0 < F := by decide
  have hSx : 0 < Sx := Nat.mul_pos hS hF
  have hFR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  have hSxR : (0 : ℝ) < (Sx : ℝ) := by exact_mod_cast hSx
  have hSx_eq : (Sx : ℝ) = (S : ℝ) * (F : ℝ) := Nat.cast_mul S F
  unfold checkSymmQuad at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  obtain ⟨⟨hbounds, hwsum⟩, hex⟩ := hchk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hb := hbounds q hq
    constructor
    · linarith [div_nonneg (show (0 : ℝ) ≤ q.1 by exact_mod_cast hb.1.1) hSR.le]
    · exact (div_le_one hSR).mpr (by exact_mod_cast hb.1.2)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact div_nonneg (by exact_mod_cast (hbounds q hq).2) hSR.le
  · have hfold : ∀ (L : List (Int × Int)) (acc : Int),
        ((L.foldl (fun a p => a + 2 * p.2) acc : Int) : ℝ) =
        (acc : ℝ) + (((L.map fun p => (2 : Int) * p.2).sum : Int) : ℝ) := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons q t ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; push_cast; ring
    have hwR : (((pairs.map fun p => (2 : Int) * p.2).sum : Int) : ℝ) ≤ 2 * (S : ℝ) + (tol : ℝ) := by
      have h0 := hfold pairs 0; simp only [Int.cast_zero, zero_add] at h0
      have hcast : ((pairs.foldl (fun acc p => acc + 2 * p.2) 0 : Int) : ℝ) ≤ 2 * (S : ℝ) + (tol : ℝ) := by
        exact_mod_cast hwsum
      linarith
    have hmap : ((pairs.map fun p => ((p.1 : ℝ) / (S : ℝ), (p.2 : ℝ) / (S : ℝ))).map fun p => 2 * p.2).sum =
        (((pairs.map fun p => (2 : Int) * p.2).sum : Int) : ℝ) / (S : ℝ) := by
      clear hbounds hwsum hex hfold hwR
      induction pairs with
      | nil => simp
      | cons q t ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    rw [hmap]
    calc (((pairs.map fun p => (2 : Int) * p.2).sum : Int) : ℝ) / (S : ℝ)
        ≤ (2 * (S : ℝ) + (tol : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hwR hSR.le
      _ = 2 + (tol : ℝ) / (S : ℝ) := by field_simp [hSR.ne']
  · intro m hm
    have hbm := hex m hm
    set deg := 2 * m
    have hExact : (if deg == 0 then Ivl.point 2 Sx else Ivl.ofRat Sx (-2) (deg * deg - 1)).Mem Sx
        (∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (deg : ℤ)).eval v) := by
      cases m with
      | zero =>
        simp only [deg, mul_zero, beq_self_eq_true, ↓reduceIte, Nat.cast_zero,
          Polynomial.Chebyshev.T_zero, Polynomial.eval_one, intervalIntegral.integral_const, smul_eq_mul]
        norm_num; exact Ivl.mem_point hSx 2
      | succ j =>
        have hne : (deg == 0) = false := by simp [deg]
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hI := integral_chebyshevT_even (k := j + 1) (by omega)
        rw [show 2 * (j + 1) = deg by omega] at hI
        rw [hI]
        have hd_pos : 0 < deg * deg - 1 := Nat.sub_pos_of_lt (by dsimp [deg]; nlinarith)
        have h := Ivl.mem_ofRat hSx hd_pos (-2)
        convert h using 1
        push_cast [Nat.cast_sub (show 1 ≤ deg * deg by dsimp [deg]; nlinarith)]; ring
    have hfold_q : ∀ (L : List (Int × Int)) (accI : Ivl) (accR : ℝ),
        accI.Mem Sx accR →
        (L.foldl (fun acc p => acc.add ((Ivl.mul Sx ⟨p.2 * (F : Int), p.2 * (F : Int)⟩
          (ivlChebT Sx ⟨p.1 * (F : Int), p.1 * (F : Int)⟩ deg)).mulInt 2)) accI).Mem Sx
          (accR + ((L.map fun p => ((p.1 : ℝ) / (S : ℝ), (p.2 : ℝ) / (S : ℝ))).map
            fun p => 2 * p.2 * (Polynomial.Chebyshev.T ℝ (deg : ℤ)).eval p.1).sum) := by
      intro L; induction L with
      | nil => intro accI accR hacc; simpa using hacc
      | cons q t ih =>
        intro accI accR hacc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hq1 : ((q.1 * (F : Int) : Int) : ℝ) / (Sx : ℝ) = (q.1 : ℝ) / (S : ℝ) := by
          push_cast [hSx_eq]; field_simp [hSR.ne', hFR.ne']
        have hq2 : ((q.2 * (F : Int) : Int) : ℝ) / (Sx : ℝ) = (q.2 : ℝ) / (S : ℝ) := by
          push_cast [hSx_eq]; field_simp [hSR.ne', hFR.ne']
        have htv := ivlChebT_sound hSx (vI := ⟨q.1 * (F : Int), q.1 * (F : Int)⟩)
          (v := (q.1 : ℝ) / (S : ℝ)) ⟨hq1.le, hq1.ge⟩ deg
        have hwv : (⟨q.2 * (F : Int), q.2 * (F : Int)⟩ : Ivl).Mem Sx ((q.2 : ℝ) / (S : ℝ)) := ⟨hq2.le, hq2.ge⟩
        have hterm := Ivl.mem_mulInt (Ivl.mem_mul hSx hwv htv) 2
        have hna := Ivl.mem_add hacc (by simpa [mul_assoc] using hterm)
        have hrec := ih _ _ hna
        simpa [add_assoc, mul_assoc] using hrec
    have h0 : (⟨0, 0⟩ : Ivl).Mem Sx (0 : ℝ) := by simp [Ivl.Mem]
    have hQ := hfold_q pairs ⟨0, 0⟩ 0 h0
    rw [zero_add] at hQ
    have hErr := Ivl.mem_abs hSx (Ivl.mem_sub hExact hQ)
    have htol_eq : ((tol * (F : Int) : Int) : ℝ) / (Sx : ℝ) = (tol : ℝ) / (S : ℝ) := by
      push_cast [hSx_eq]; field_simp [hSR.ne', hFR.ne']
    exact (hErr.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hbm) hSxR.le)).trans_eq htol_eq

lemma gl28_verified : checkSymmQuad S22 gl28Pairs 28 (10 ^ 3) = true := by decide +kernel
lemma gl20_verified : checkSymmQuad S22 gl20Pairs 20 (10 ^ 3) = true := by decide +kernel
lemma gl16_verified : checkSymmQuad S22 gl16Pairs 16 (10 ^ 3) = true := by decide +kernel

/-! ## 4. Piece-3 Analytic Helpers and Exact `hWf_le` Closure -/

/-- `|sin((2k + 1) θ)| ≤ (2k + 1) * |sin θ|` for all `k : ℕ, θ : ℝ`. -/
lemma abs_sin_odd_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((2 * (k : ℝ) + 1) * θ)| ≤ (2 * (k : ℝ) + 1) * |Real.sin θ| := by
  have hall : ∀ n : ℕ, |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
    intro n; induction n with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc |Real.sin ((j : ℝ) * θ) * Real.cos θ + Real.cos ((j : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((j : ℝ) * θ) * Real.cos θ| + |Real.cos ((j : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
        _ = |Real.sin ((j : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((j : ℝ) * θ)| * |Real.sin θ| := by
            rw [abs_mul, abs_mul]
        _ ≤ |Real.sin ((j : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
            gcongr; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _
        _ ≤ (j : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
        _ = ((j : ℝ) + 1) * |Real.sin θ| := by ring
  simpa using hall (2 * k + 1)

/-- Tail bound `∑'_{k ≥ 4} (2k + 1)^p |hP3 lam (k + 1/2)|` for `p ∈ {0, 1, 3}`. -/
lemma tail_hP3_k4_le {lam : ℝ} (hlam : 0 < lam) (p : ℕ) (hp : p ≤ 3) :
    Summable (fun j : ℕ => ((2 * (j + 4 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam (((j + 4 : ℕ) : ℝ) + 1 / 2)|) ∧
    ∑' j : ℕ, ((2 * (j + 4 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam (((j + 4 : ℕ) : ℝ) + 1 / 2)| ≤
      cNorm lam * 10 ^ (-12 : ℤ) := by
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam
  have hpi := Real.pi_gt_d6
  have hexp_half : Real.exp (-Real.pi / 2) ≤ 0.2079 := by
    have h2 : Real.exp (Real.pi / 2) ≥ ∑ k ∈ Finset.range 10, (3.141592 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
      refine (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by linarith) k) (by positivity)).trans
        (taylor_sum_le_exp (by positivity) 10)
    have hnum : (4.8104 : ℝ) ≤ ∑ k ∈ Finset.range 10, (3.141592 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]; nlinarith
  have hpt : ∀ j : ℕ, ((2 * (j + 4 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam (((j + 4 : ℕ) : ℝ) + 1 / 2)| ≤
      cNorm lam * (2 * 10 ^ (-13 : ℤ) * (0.2079 : ℝ) ^ j) := by
    intro j
    set x : ℝ := ((j + 4 : ℕ) : ℝ) + 1 / 2
    have hx_eq : ((2 * (j + 4 : ℕ) + 1 : ℕ) : ℝ) = 2 * x := by dsimp [x]; push_cast; ring
    have hx_ge : (9 / 2 : ℝ) ≤ x := by dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx_pos : 0 < x := by linarith
    have hp_le : (2 * x) ^ p ≤ (2 * x) ^ 3 := pow_le_pow_right₀ (by linarith) hp
    have hb := abs_hP3_le hlam (ne_of_gt hx_pos)
    have hsq_ge : (20 : ℝ) + 9 * (j : ℝ) ≤ x ^ 2 := by
      dsimp [x]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hexp_j : Real.exp (-Real.pi * x ^ 2 / 2) ≤ (0.2079 : ℝ) ^ (20 + 9 * j) := by
      have h1 : Real.exp (-Real.pi * x ^ 2 / 2) ≤ (Real.exp (-Real.pi / 2)) ^ (20 + 9 * j) := by
        rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hsq_ge (div_nonneg Real.pi_pos.le two_pos.le)
        push_cast; ring_nf at this ⊢; linarith
      exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half _)
    have hlin : (4 : ℝ) * x ≤ 20 * (2 : ℝ) ^ j := by
      have h2j : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by induction n with | zero => simp | succ k ih => rw [pow_succ]; omega
      have h1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast h2j j
      dsimp [x]; push_cast; linarith
    have hpow_j : (0.2079 : ℝ) ^ (20 + 9 * j) * (2 : ℝ) ^ j ≤ (0.2079 : ℝ) ^ 20 * (0.2079 : ℝ) ^ j := by
      rw [pow_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (0.2079 : ℝ) ^ (9 * j) * (2 : ℝ) ^ j = ((0.2079 : ℝ) ^ 9 * 2) ^ j := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (0.2079 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) (by norm_num) j
    calc ((2 * (j + 4 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam x|
        ≤ (2 * x) ^ 3 * (cNorm lam / (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2 / 2)) := by
          rw [hx_eq]; gcongr
      _ = cNorm lam * ((4 * x) / Real.pi * Real.exp (-Real.pi * x ^ 2 / 2)) := by
          field_simp [Real.pi_ne_zero, hx_pos.ne']; ring
      _ ≤ cNorm lam * ((20 * (2 : ℝ) ^ j) / 3.141592 * (0.2079 : ℝ) ^ (20 + 9 * j)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
          exact mul_le_mul (div_le_div₀ (by positivity) hlin (by norm_num) hpi.le) hexp_j (Real.exp_pos _).le (by positivity)
      _ = cNorm lam * ((20 / 3.141592) * ((0.2079 : ℝ) ^ (20 + 9 * j) * (2 : ℝ) ^ j)) := by ring
      _ ≤ cNorm lam * ((20 / 3.141592) * ((0.2079 : ℝ) ^ 20 * (0.2079 : ℝ) ^ j)) := by gcongr
      _ ≤ cNorm lam * (2 * 10 ^ (-13 : ℤ) * (0.2079 : ℝ) ^ j) := by
          have : (20 / 3.141592 : ℝ) * (0.2079 : ℝ) ^ 20 ≤ 2 * 10 ^ (-13 : ℤ) := by norm_num
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.2079) j]
  have hdom := ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (0.2079 : ℝ) < 1)).mul_left (2 * 10 ^ (-13 : ℤ) : ℝ)).mul_left (cNorm lam)
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom).trans ?_⟩
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have : (2 * 10 ^ (-13 : ℤ) : ℝ) * (1 - 0.2079 : ℝ)⁻¹ ≤ 10 ^ (-12 : ℤ) := by norm_num
  nlinarith

private lemma hP3_summable {lam : ℝ} (hlam : 0 < lam) (p : ℕ) (hp : p ≤ 3) :
    Summable (fun k : ℕ => ((2 * (k : ℝ) + 1) ^ p) * |hP3 lam ((k : ℝ) + 1 / 2)|) := by
  have ht := (tail_hP3_k4_le hlam p hp).1
  exact (summable_nat_add_iff 4).mp (ht.congr fun j => by push_cast; ring_nf)

private lemma qp3_hasDeriv12 {lam : ℝ} (hlam : 0 < lam) (sgn0 : ℝ) :
    (∀ θ : ℝ, HasDerivAt (fun t => sgn0 * Qp3 lam t)
      (sgn0 * ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
        Real.cos ((2 * (k : ℝ) + 1) * Real.pi * θ)) θ) ∧
    (∀ θ : ℝ, HasDerivAt
      (fun t => sgn0 * ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
        Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t))
      (-(Real.pi ^ 2) * sgn0 * ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2) * hP3 lam ((k : ℝ) + 1 / 2) *
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)) θ) := by
  constructor
  · intro θ
    refine HasDerivAt.const_mul sgn0 ?_
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (t : ℝ) =>
        hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t))
      (g' := fun (k : ℕ) (t : ℝ) =>
        hP3 lam ((k : ℝ) + 1 / 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
          Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t))
      (u := fun k : ℕ => Real.pi * ((2 * (k : ℝ) + 1) ^ 1 * |hP3 lam ((k : ℝ) + 1 / 2)|))
      ((hP3_summable hlam 1 (by omega)).mul_left Real.pi)
      isOpen_univ isPreconnected_univ
      (fun k t _ => by
        have hl : HasDerivAt (fun s : ℝ => (2 * (k : ℝ) + 1) * Real.pi * s) ((2 * (k : ℝ) + 1) * Real.pi) t :=
          ((hasDerivAt_id t).const_mul _).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sin _).comp t hl).const_mul _ |>.congr_deriv (by ring))
      (fun k t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * (k : ℝ) + 1) * Real.pi)]
        simp only [pow_one]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (by ring))
      (Set.mem_univ 0)
      (summable_zero.congr fun k => by simp [Real.sin_zero])
      (Set.mem_univ θ)
  · intro θ
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (t : ℝ) =>
        hP3 lam ((k : ℝ) + 1 / 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
          Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t))
      (g' := fun (k : ℕ) (t : ℝ) =>
        -(Real.pi ^ 2) * (((2 * (k : ℝ) + 1) ^ 2) * hP3 lam ((k : ℝ) + 1 / 2) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t)))
      (u := fun k : ℕ => Real.pi ^ 2 * ((2 * (k : ℝ) + 1) ^ 2 * |hP3 lam ((k : ℝ) + 1 / 2)|))
      ((hP3_summable hlam 2 (by omega)).mul_left (Real.pi ^ 2))
      isOpen_univ isPreconnected_univ
      (fun k t _ => by
        have hl : HasDerivAt (fun s : ℝ => (2 * (k : ℝ) + 1) * Real.pi * s) ((2 * (k : ℝ) + 1) * Real.pi) t :=
          ((hasDerivAt_id t).const_mul _).congr_deriv (by ring)
        exact ((Real.hasDerivAt_cos _).comp t hl).const_mul _ |>.congr_deriv (by ring))
      (fun k t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos Real.pi_pos),
          abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (2 * (k : ℝ) + 1))]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
          (sq_nonneg Real.pi)).trans_eq (by ring))
      (Set.mem_univ 0)
      (Summable.of_norm_bounded ((hP3_summable hlam 1 (by omega)).mul_left Real.pi) fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * (k : ℝ) + 1) * Real.pi)]
        simp only [mul_zero, Real.cos_zero, abs_one, mul_one, pow_one]
        exact le_of_eq (by ring))
      (Set.mem_univ θ)
    exact (hd.const_mul sgn0).congr_deriv (by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun k => by ring)

private lemma qp3_integral_eq {lam : ℝ} (hlam : 0 < lam) (sgn0 : ℝ) :
    8 * ∫ θ in (0 : ℝ)..(1 / 2), (sgn0 * Qp3 lam θ) =
      (8 / Real.pi) * (sgn0 * ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) := by
  dsimp [Qp3]
  have hswap : ∑' k : ℕ, ∫ θ in Ioc (0 : ℝ) (1 / 2),
      hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) =
      ∫ θ in Ioc (0 : ℝ) (1 / 2), ∑' k : ℕ,
        hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) :=
    MeasureTheory.integral_tsum_of_summable_integral_norm
      (F := fun (k : ℕ) (θ : ℝ) => hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ))
      (fun k => ((by fun_prop : Continuous fun θ : ℝ =>
        hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun k => by
          calc ∫ θ in Ioc (0 : ℝ) (1 / 2), ‖hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)‖
              ≤ ∫ _θ in Ioc (0 : ℝ) (1 / 2), |hP3 lam ((k : ℝ) + 1 / 2)| :=
                setIntegral_mono_on ((((by fun_prop : Continuous fun θ : ℝ =>
                    hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)).continuousOn.integrableOn_compact
                    isCompact_Icc).mono_set Ioc_subset_Icc_self).norm)
                  (continuousOn_const.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
                  measurableSet_Ioc fun θ _ => by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
            _ = (1 / 2) * |hP3 lam ((k : ℝ) + 1 / 2)| := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring)
        (by simpa only [pow_zero, one_mul] using (hP3_summable hlam 0 (by omega)).mul_left (1 / 2)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), ← hswap]
  have hterm_int : ∀ k : ℕ, ∫ θ in Ioc (0 : ℝ) (1 / 2),
      hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) =
      (1 / Real.pi) * (hP3 lam ((k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), intervalIntegral.integral_const_mul]
    set ω : ℝ := (2 * (k : ℝ) + 1) * Real.pi
    have hω_pos : 0 < ω := by positivity
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ => -Real.cos (ω * t) / ω) (Real.sin (ω * θ)) θ :=
      fun θ _ => by
        have hl : HasDerivAt (fun t : ℝ => ω * t) ω θ := ((hasDerivAt_id θ).const_mul ω).congr_deriv (by ring)
        exact (((Real.hasDerivAt_cos (ω * θ)).comp θ hl).neg.div_const ω).congr_deriv
          (by rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hω_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcos_half : Real.cos (ω * (1 / 2)) = 0 := by
      dsimp [ω]; rw [show (2 * (k : ℝ) + 1) * Real.pi * (1 / 2) = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
        Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    rw [hcos_half, mul_zero, Real.cos_zero]
    dsimp [ω]; field_simp [Real.pi_ne_zero, (by positivity : (2 * (k : ℝ) + 1) ≠ 0)]; ring
  simp_rw [hterm_int, tsum_mul_left]; ring

private lemma hP3_sum_div_le {lam h0 h1 h2 h3 err0 err1 err2 err3 : ℝ} (hlam : 0 < lam)
    (hb0 : |hP3 lam (1 / 2) - h0| ≤ err0)
    (hb1 : |hP3 lam (3 / 2) - h1| ≤ err1)
    (hb2 : |hP3 lam (5 / 2) - h2| ≤ err2)
    (hb3 : |hP3 lam (7 / 2) - h3| ≤ err3) :
    |∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)| ≤
      |h0 + h1 / 3 + h2 / 5 + h3 / 7| + err0 + err1 / 3 + err2 / 5 + err3 / 7 + cNorm lam * 10 ^ (-12 : ℤ) := by
  have hs_div : Summable (fun k : ℕ => hP3 lam ((k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) :=
    Summable.of_norm_bounded
      (by simpa only [pow_zero, one_mul] using hP3_summable hlam 0 (by omega) : Summable fun k : ℕ => |hP3 lam ((k : ℝ) + 1 / 2)|)
      fun k => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) + 1)]
        exact div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsp := hs_div.sum_add_tsum_nat_add 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsp
  have hhead_eq : (hP3 lam ((0 : ℕ) + 1 / 2) / (2 * (0 : ℕ) + 1) + hP3 lam ((1 : ℕ) + 1 / 2) / (2 * (1 : ℕ) + 1) +
      hP3 lam ((2 : ℕ) + 1 / 2) / (2 * (2 : ℕ) + 1) + hP3 lam ((3 : ℕ) + 1 / 2) / (2 * (3 : ℕ) + 1)) =
      hP3 lam (1 / 2) + hP3 lam (3 / 2) / 3 + hP3 lam (5 / 2) / 5 + hP3 lam (7 / 2) / 7 := by norm_num
  rw [hhead_eq] at hsp
  rw [← hsp]
  have hhead : |(hP3 lam (1 / 2) + hP3 lam (3 / 2) / 3 + hP3 lam (5 / 2) / 5 + hP3 lam (7 / 2) / 7) -
      (h0 + h1 / 3 + h2 / 5 + h3 / 7)| ≤ err0 + err1 / 3 + err2 / 5 + err3 / 7 := by
    set d0 := hP3 lam (1 / 2) - h0
    set d1 := (hP3 lam (3 / 2) - h1) / 3
    set d2 := (hP3 lam (5 / 2) - h2) / 5
    set d3 := (hP3 lam (7 / 2) - h3) / 7
    have heq : (hP3 lam (1 / 2) + hP3 lam (3 / 2) / 3 + hP3 lam (5 / 2) / 5 + hP3 lam (7 / 2) / 7) -
        (h0 + h1 / 3 + h2 / 5 + h3 / 7) = ((d0 + d1) + d2) + d3 := by dsimp [d0, d1, d2, d3]; ring
    have hd1 : |d1| ≤ err1 / 3 := by dsimp [d1]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hb1]
    have hd2 : |d2| ≤ err2 / 5 := by dsimp [d2]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; linarith only [hb2]
    have hd3 : |d3| ≤ err3 / 7 := by dsimp [d3]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]; linarith only [hb3]
    rw [heq]
    linarith only [abs_add_le ((d0 + d1) + d2) d3, abs_add_le (d0 + d1) d2, abs_add_le d0 d1, hb0, hd1, hd2, hd3]
  have htail_d : |∑' j : ℕ, hP3 lam (((j + 4 : ℕ) : ℝ) + 1 / 2) / (2 * ((j + 4 : ℕ) : ℝ) + 1)| ≤
      cNorm lam * 10 ^ (-12 : ℤ) := by
    have ht := tail_hP3_k4_le hlam 0 (by omega)
    refine (norm_tsum_le_tsum_norm (((summable_nat_add_iff 4).mpr hs_div).norm)).trans ?_
    refine (((summable_nat_add_iff 4).mpr hs_div).norm).tsum_le_tsum (fun j => ?_) ht.1 |>.trans ht.2
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * ((j + 4 : ℕ) : ℝ) + 1), pow_zero, one_mul]
    exact div_le_self (abs_nonneg _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
  have htri := abs_add_le (hP3 lam (1 / 2) + hP3 lam (3 / 2) / 3 + hP3 lam (5 / 2) / 5 + hP3 lam (7 / 2) / 7)
      (∑' j : ℕ, hP3 lam (((j + 4 : ℕ) : ℝ) + 1 / 2) / (2 * ((j + 4 : ℕ) : ℝ) + 1))
  have htri2 := abs_sub_abs_le_abs_sub
    (hP3 lam (1 / 2) + hP3 lam (3 / 2) / 3 + hP3 lam (5 / 2) / 5 + hP3 lam (7 / 2) / 7)
    (h0 + h1 / 3 + h2 / 5 + h3 / 7)
  linarith only [htri, htri2, hhead, htail_d]

/-- Reduction of `WfExact lam M ≤ kappa_f` to certified bounds on `h(0.5), h(1.5), h(2.5), h(3.5)`. -/
theorem WfExact_le_of_h_bounds {lam kappa_f : ℝ} (hlam : 0 < lam)
    {h0 h1 h2 h3 err0 err1 err2 err3 : ℝ}
    (hb0 : |hP3 lam (1 / 2) - h0| ≤ err0)
    (hb1 : |hP3 lam (3 / 2) - h1| ≤ err1)
    (hb2 : |hP3 lam (5 / 2) - h2| ≤ err2)
    (hb3 : |hP3 lam (7 / 2) - h3| ≤ err3)
    (he0 : 0 ≤ err0) (he1 : 0 ≤ err1) (he2 : 0 ≤ err2) (he3 : 0 ≤ err3)
    (hconc : 27 * (|h1| + err1) + 125 * (|h2| + err2) + 343 * (|h3| + err3) +
      cNorm lam * 10 ^ (-12 : ℤ) ≤ |h0| - err0)
    (hval : (8 / Real.pi) * (|h0 + h1 / 3 + h2 / 5 + h3 / 7| +
      err0 + err1 / 3 + err2 / 5 + err3 / 7 + cNorm lam * 10 ^ (-12 : ℤ)) ≤ kappa_f) :
    ∀ M : ℕ, 2 ≤ M → Even M → WfExact lam M ≤ kappa_f := by
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam
  set sgn0 : ℝ := if 0 ≤ h0 then 1 else -1
  have hsgn_abs : |sgn0| = 1 := by dsimp [sgn0]; split_ifs <;> norm_num
  have hsh0 : |h0| - err0 ≤ sgn0 * hP3 lam (1 / 2) := by
    have h1 := (abs_le.mp hb0).1; have h2 := (abs_le.mp hb0).2
    dsimp [sgn0]; split_ifs with hp
    · rw [abs_of_nonneg hp]; linarith
    · rw [abs_of_neg (lt_of_not_ge hp)]; linarith
  have hsh0_nn : 0 ≤ sgn0 * hP3 lam (1 / 2) := by
    have : 0 ≤ 27 * (|h1| + err1) + 125 * (|h2| + err2) + 343 * (|h3| + err3) + cNorm lam * 10 ^ (-12 : ℤ) := by positivity
    linarith
  have hQ_pos : ∀ p : ℕ, p ≤ 3 →
      ∑' j : ℕ, ((2 * (j + 1 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2)| ≤
        sgn0 * hP3 lam (1 / 2) := by
    intro p hp
    have ht := tail_hP3_k4_le hlam p hp
    have htail_s : Summable (fun j : ℕ => ((2 * (j + 1 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2)|) :=
      (summable_nat_add_iff 3).mp (ht.1.congr fun j => by congr 2 <;> push_cast <;> ring)
    have hsp := htail_s.sum_add_tsum_nat_add 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsp
    rw [← hsp]
    have hpow_le : ∀ a : ℝ, 1 ≤ a → a ^ p ≤ a ^ 3 := fun a ha => pow_le_pow_right₀ ha hp
    have hh1 : |hP3 lam (3 / 2)| ≤ |h1| + err1 := by
      have := abs_sub_abs_le_abs_sub (hP3 lam (3 / 2)) h1; linarith
    have hh2 : |hP3 lam (5 / 2)| ≤ |h2| + err2 := by
      have := abs_sub_abs_le_abs_sub (hP3 lam (5 / 2)) h2; linarith
    have hh3 : |hP3 lam (7 / 2)| ≤ |h3| + err3 := by
      have := abs_sub_abs_le_abs_sub (hP3 lam (7 / 2)) h3; linarith
    have heq_t : ∑' j : ℕ, ((2 * (j + 3 + 1 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam (((j + 3 + 1 : ℕ) : ℝ) + 1 / 2)| =
        ∑' j : ℕ, ((2 * (j + 4 : ℕ) + 1 : ℕ) : ℝ) ^ p * |hP3 lam (((j + 4 : ℕ) : ℝ) + 1 / 2)| :=
      tsum_congr fun j => by congr 2 <;> omega
    rw [heq_t]
    have hp3 : (3 : ℝ) ^ p ≤ 27 := (hpow_le 3 (by norm_num)).trans_eq (by norm_num)
    have hp5 : (5 : ℝ) ^ p ≤ 125 := (hpow_le 5 (by norm_num)).trans_eq (by norm_num)
    have hp7 : (7 : ℝ) ^ p ≤ 343 := (hpow_le 7 (by norm_num)).trans_eq (by norm_num)
    norm_num at *
    linarith [ht.2, mul_le_mul hp3 hh1 (abs_nonneg _) (by norm_num),
      mul_le_mul hp5 hh2 (abs_nonneg _) (by norm_num),
      mul_le_mul hp7 hh3 (abs_nonneg _) (by norm_num)]
  let Q : ℝ → ℝ := fun θ => sgn0 * Qp3 lam θ
  have hQ_nn : ∀ θ ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ Q θ := by
    intro θ hθ
    have hsin0 : 0 ≤ Real.sin (Real.pi * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
    have hsQ : Summable (fun k : ℕ => hP3 lam ((k : ℝ) + 1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)) :=
      Summable.of_norm_bounded (hP3_summable hlam 0 (by omega)) fun k => by
        rw [Real.norm_eq_abs, abs_mul]; simp only [pow_zero, one_mul]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
    dsimp [Q, Qp3]
    have hsp := hsQ.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_mul] at hsp
    rw [← hsp, mul_add]
    have htail_bd : |∑' j : ℕ, hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2) * Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi * θ)| ≤
        Real.sin (Real.pi * θ) * ∑' j : ℕ, ((2 * (j + 1 : ℕ) + 1 : ℕ) : ℝ) ^ 1 * |hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2)| := by
      have hs_tail : Summable (fun j : ℕ => ((2 * (j + 1 : ℕ) + 1 : ℕ) : ℝ) ^ 1 * |hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2)|) :=
        ((summable_nat_add_iff 1).mpr (hP3_summable hlam 1 (by omega))).congr fun j => by push_cast; ring_nf
      refine (norm_tsum_le_tsum_norm ((hsQ.comp_injective Nat.succ_injective).norm)).trans ?_
      rw [← tsum_mul_left]
      refine ((hsQ.comp_injective Nat.succ_injective).norm).tsum_le_tsum (fun j => ?_) (hs_tail.mul_left _)
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, Nat.cast_succ]
      have hso := abs_sin_odd_mul_le (j + 1) (Real.pi * θ)
      rw [abs_of_nonneg hsin0] at hso
      rw [show (2 * ((j : ℝ) + 1) + 1) * Real.pi * θ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.pi * θ) by push_cast; ring]
      exact (mul_le_mul_of_nonneg_left hso (abs_nonneg _)).trans_eq (by push_cast; ring)
    have htail_s : |sgn0 * ∑' j : ℕ, hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2) * Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi * θ)| ≤
        sgn0 * hP3 lam (1 / 2) * Real.sin (Real.pi * θ) := by
      rw [abs_mul, hsgn_abs, one_mul]
      exact htail_bd.trans (by nlinarith [hQ_pos 1 (by omega)])
    linarith [(abs_le.mp htail_s).1, show sgn0 * (hP3 lam (1 / 2) * Real.sin (Real.pi * θ)) =
      sgn0 * hP3 lam (1 / 2) * Real.sin (Real.pi * θ) by ring]
  have hQ_eq_abs : ∀ θ ∈ Icc (0 : ℝ) (1 / 2), |Qp3 lam θ| = Q θ := fun θ hθ => by
    have : |Q θ| = |Qp3 lam θ| := by dsimp [Q]; rw [abs_mul, hsgn_abs, one_mul]
    rw [← this, abs_of_nonneg (hQ_nn θ hθ)]
  have hQ_cont : ContinuousOn Q (Icc (0 : ℝ) (1 / 2)) := by
    refine continuousOn_const.mul (continuousOn_tsum (fun k => (by fun_prop : Continuous _).continuousOn)
      (hP3_summable hlam 0 (by omega)) fun k θ _ => ?_)
    rw [Real.norm_eq_abs, abs_mul]; simp only [pow_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  obtain ⟨hQ_d1, hQ_d2⟩ := qp3_hasDeriv12 hlam sgn0
  have hQ_d2_np : ∀ θ ∈ Icc (0 : ℝ) (1 / 2),
      -(Real.pi ^ 2) * sgn0 * ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2) * hP3 lam ((k : ℝ) + 1 / 2) *
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) ≤ 0 := by
    intro θ hθ
    have hsin0 : 0 ≤ Real.sin (Real.pi * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
    have hs2 : Summable (fun k : ℕ => ((2 * (k : ℝ) + 1) ^ 2) * hP3 lam ((k : ℝ) + 1 / 2) *
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)) :=
      Summable.of_norm_bounded (hP3_summable hlam 2 (by omega)) fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
    have hsp := hs2.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul] at hsp
    have htail_bd : |∑' j : ℕ, ((2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2) * hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2) *
        Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi * θ)| ≤
        Real.sin (Real.pi * θ) * ∑' j : ℕ, ((2 * (j + 1 : ℕ) + 1 : ℕ) : ℝ) ^ 3 * |hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2)| := by
      have hs_t3 : Summable (fun j : ℕ => ((2 * (j + 1 : ℕ) + 1 : ℕ) : ℝ) ^ 3 * |hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2)|) :=
        ((summable_nat_add_iff 1).mpr (hP3_summable hlam 3 (by omega))).congr fun j => by push_cast; ring_nf
      refine (norm_tsum_le_tsum_norm ((hs2.comp_injective Nat.succ_injective).norm)).trans ?_
      rw [← tsum_mul_left]
      refine ((hs2.comp_injective Nat.succ_injective).norm).tsum_le_tsum (fun j => ?_) (hs_t3.mul_left _)
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, Nat.cast_succ]
      rw [abs_of_nonneg (sq_nonneg (2 * ((j : ℝ) + 1) + 1))]
      have hso := abs_sin_odd_mul_le (j + 1) (Real.pi * θ)
      rw [abs_of_nonneg hsin0] at hso
      rw [show (2 * ((j : ℝ) + 1) + 1) * Real.pi * θ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.pi * θ) by push_cast; ring]
      exact (mul_le_mul_of_nonneg_left hso (by positivity)).trans_eq (by push_cast; ring)
    have hinner_nn : 0 ≤ sgn0 * ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2) * hP3 lam ((k : ℝ) + 1 / 2) *
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ) := by
      rw [← hsp, mul_add]
      have ht_s : |sgn0 * ∑' j : ℕ, ((2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2) * hP3 lam (((j + 1 : ℕ) : ℝ) + 1 / 2) *
          Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi * θ)| ≤
          sgn0 * hP3 lam (1 / 2) * Real.sin (Real.pi * θ) := by
        rw [abs_mul, hsgn_abs, one_mul]; exact htail_bd.trans (by nlinarith [hQ_pos 3 (by omega)])
      linarith [(abs_le.mp ht_s).1, show sgn0 * (hP3 lam (1 / 2) * Real.sin (Real.pi * θ)) =
        sgn0 * hP3 lam (1 / 2) * Real.sin (Real.pi * θ) by ring]
    have : -(Real.pi ^ 2) * (sgn0 * ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2) * hP3 lam ((k : ℝ) + 1 / 2) *
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * θ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hinner_nn
    linarith
  have hconc_Q : ConcaveOn ℝ (Icc (0 : ℝ) (1 / 2)) Q :=
    concaveOn_of_deriv2_nonpos (convex_Icc _ _) hQ_cont
      (fun θ _ => (hQ_d1 θ).differentiableAt.differentiableWithinAt)
      (fun θ _ => ((hQ_d2 θ).congr_of_eventuallyEq (Eventually.of_forall fun t => (hQ_d1 t).deriv)).differentiableAt.differentiableWithinAt)
      (fun θ hθ => by
        change deriv (deriv Q) θ ≤ 0
        have : deriv (deriv Q) θ = deriv (fun t => sgn0 * ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) *
            ((2 * (k : ℝ) + 1) * Real.pi) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t)) θ := by
          congr 1; ext t; exact (hQ_d1 t).deriv
        rw [this, (hQ_d2 θ).deriv]; exact hQ_d2_np θ (interior_subset hθ))
  have hQ0 : Q 0 = 0 := by dsimp [Q, Qp3]; simp
  have hint_Q : 8 * ∫ θ in (0 : ℝ)..(1 / 2), Q θ =
      (8 / Real.pi) * (sgn0 * ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) :=
    qp3_integral_eq hlam sgn0
  have hsum_div := hP3_sum_div_le hlam hb0 hb1 hb2 hb3
  intro M hM hMeven
  unfold WfExact
  have hcongr_sum : (∑ m ∈ Finset.Ico 1 (M / 2), |Qp3 lam ((m : ℝ) / (M : ℝ))|) + (1 / 2 : ℝ) * |Qp3 lam (1 / 2)| =
      (∑ m ∈ Finset.Ico 1 (M / 2), Q ((m : ℝ) / (M : ℝ))) + (1 / 2 : ℝ) * Q (1 / 2) := by
    congr 1
    · refine Finset.sum_congr rfl fun m hm => hQ_eq_abs _ ⟨by positivity, by
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        rw [div_le_div_iff₀ hMpos (by norm_num)]
        have : 2 * m ≤ M := by have := (Finset.mem_Ico.mp hm).2; omega
        exact_mod_cast (by omega : m * 2 ≤ 1 * M)⟩
    · rw [hQ_eq_abs (1 / 2) ⟨by norm_num, le_rfl⟩]
  rw [hcongr_sum]
  calc (8 / (M : ℝ)) * ((∑ m ∈ Finset.Ico 1 (M / 2), Q ((m : ℝ) / (M : ℝ))) + (1 / 2 : ℝ) * Q (1 / 2))
      ≤ 8 * ∫ θ in (0 : ℝ)..(1 / 2), Q θ :=
        concave_trapezoid_le_integral hM hMeven hconc_Q hQ0 hQ_cont
    _ = (8 / Real.pi) * (sgn0 * ∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) := hint_Q
    _ ≤ (8 / Real.pi) * |∑' k : ℕ, hP3 lam ((k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (le_abs_self _).trans_eq (by rw [abs_mul, hsgn_abs, one_mul])
    _ ≤ (8 / Real.pi) * (|h0 + h1 / 3 + h2 / 5 + h3 / 7| +
          err0 + err1 / 3 + err2 / 5 + err3 / 7 + cNorm lam * 10 ^ (-12 : ℤ)) :=
        mul_le_mul_of_nonneg_left hsum_div (by positivity)
    _ ≤ kappa_f := hval

/-- Evaluate `∫_0^{tb} exp(-π x² e^{2t}) sin(2π λ x e^t) dt` via symmetric interval quadrature. -/
def ivlEvalH (S : Nat) (pairs : List (Int × Int)) (mExp nExp mSin nSin : Nat)
    (lamI xI tbI : Ivl) : Ivl :=
  let piI := ivlPi S
  let x2 := Ivl.sq S xI
  let tb2 := tbI.divNat 2
  let cExp := (Ivl.mul S piI x2).neg
  let cSin := (Ivl.mul S (Ivl.mul S piI lamI) xI).mulInt 2
  let twoPi := piI.mulInt 2
  let evalPt : Ivl → Ivl := fun vI =>
    let argExp := Ivl.mul S tb2 (vI.add (Ivl.point 1 S))
    let eT := ivlExpPos S mExp nExp argExp
    let e2T := Ivl.sq S eT
    let sinArg := Ivl.mul S cSin eT
    -- Range reduction mod 2π using integer quotient at midpoint
    let q : Int := ((sinArg.lo + sinArg.hi) / 2).ediv (twoPi.lo)
    let sinRed := sinArg.sub (twoPi.mulInt q)
    let sVal := (ivlSinCos S mSin nSin sinRed).1
    Ivl.mul S (ivlExpNeg S mExp nExp ((Ivl.mul S piI x2).mul S e2T)) sVal
  let sum := pairs.foldl (fun acc p =>
    let wI : Ivl := ⟨p.2, p.2⟩
    let vP : Ivl := ⟨p.1, p.1⟩
    let vN : Ivl := ⟨-p.1, -p.1⟩
    acc.add (Ivl.mul S wI ((evalPt vP).add (evalPt vN)))) ⟨0, 0⟩
  Ivl.mul S tb2 sum

private def taylorAltSumQ (b : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => taylorAltSumQ b n + (-b) ^ n / ((n.factorial : Rat) * (2 * n + 1 : Rat))

private lemma taylorAltSumQ_cast (b : Rat) : ∀ n : Nat,
    ((taylorAltSumQ b n : Rat) : ℝ) =
      ∑ k ∈ Finset.range n, (-(b : ℝ)) ^ k / ((k.factorial : ℝ) * (2 * (k : ℝ) + 1))
  | 0 => by simp [taylorAltSumQ]
  | n + 1 => by
    simp only [taylorAltSumQ, Finset.sum_range_succ, ← taylorAltSumQ_cast b n]
    push_cast; ring

/-- Certified enclosure of `cNorm 1` to ~12 digits via alternating Taylor series (`m = 15`). -/
lemma cNorm_one_tight :
    (322237602354 : ℝ) / 10 ^ 12 ≤ cNorm 1 ∧ cNorm 1 ≤ (322237602355 : ℝ) / 10 ^ 12 := by
  have hpi_lo : (3.141592653589793238 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; linarith
  have hpi_hi : Real.pi < (3.141592653589793239 : ℝ) := by
    have := Real.pi_lt_d20; linarith
  have hlo : (0.987811117815 : ℝ) ≤ erf (1 * Real.sqrt Real.pi) := by
    rw [erf_mul_sqrt_pi_eq]
    have hge_aux : ∀ (a b : ℝ), a ≤ b → 0 ≤ b →
        2 * ∑ k ∈ Finset.range 30, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤
          2 * ∫ t in (0 : ℝ)..1, Real.exp (-a * t ^ 2) := by
      intro a b hab hb
      have h1 : ∑ k ∈ Finset.range 30, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) =
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range 30, (-b * t ^ 2) ^ k / (k.factorial : ℝ) := by
        rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpt : ∀ t : ℝ, (-b * t ^ 2) ^ k / (k.factorial : ℝ) = ((-b) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) :=
          fun t => by rw [mul_pow, ← pow_mul]; ring
        simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; field_simp; ring
      rw [h1]; refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun t _ => ?_) (by norm_num)
      have ht := exp_neg_ge_odd_taylor (mul_nonneg hb (sq_nonneg t)) 15
      rw [show 2 * 15 = 30 by norm_num] at ht
      have hrew : ∀ k : ℕ, (-(b * t ^ 2)) ^ k / (k.factorial : ℝ) = (-b * t ^ 2) ^ k / (k.factorial : ℝ) :=
        fun k => by rw [neg_mul]
      simp_rw [hrew] at ht
      exact ht.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
    have hval := hge_aux Real.pi (3141592653589793239 / 10 ^ 18) (by norm_num at hpi_hi ⊢; linarith) (by norm_num)
    have hnum : (0.987811117815 : ℝ) ≤ 2 * ∑ k ∈ Finset.range 30,
        (-((3141592653589793239 : ℝ) / 10 ^ 18)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
      have hq : ((987811117815 : Rat) / 10 ^ 12) ≤ 2 * taylorAltSumQ (3141592653589793239 / 10 ^ 18) 30 := by
        decide +kernel
      have hR : (((987811117815 : Rat) / 10 ^ 12 : Rat) : ℝ) ≤
          ((2 * taylorAltSumQ (3141592653589793239 / 10 ^ 18) 30 : Rat) : ℝ) := by exact_mod_cast hq
      rw [Rat.cast_mul, Rat.cast_ofNat, taylorAltSumQ_cast] at hR
      norm_num only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hR ⊢
    have heq_i : 2 * 1 * ∫ u in (0 : ℝ)..1, Real.exp (-(1 ^ 2 * Real.pi) * u ^ 2) =
        2 * ∫ t in (0 : ℝ)..1, Real.exp (-Real.pi * t ^ 2) := by norm_num
    rw [heq_i]; linarith
  have hhi : erf (1 * Real.sqrt Real.pi) ≤ (0.987811117816 : ℝ) := by
    rw [erf_mul_sqrt_pi_eq]
    have hle_aux : ∀ (a b : ℝ), 0 ≤ b → b ≤ a →
        2 * ∫ t in (0 : ℝ)..1, Real.exp (-a * t ^ 2) ≤
          2 * ∑ k ∈ Finset.range 31, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
      intro a b hb hba
      have h1 : ∑ k ∈ Finset.range 31, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) =
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range 31, (-b * t ^ 2) ^ k / (k.factorial : ℝ) := by
        rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpt : ∀ t : ℝ, (-b * t ^ 2) ^ k / (k.factorial : ℝ) = ((-b) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) :=
          fun t => by rw [mul_pow, ← pow_mul]; ring
        simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; field_simp; ring
      rw [h1]; refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun t _ => ?_) (by norm_num)
      have ht := exp_neg_le_even_taylor (mul_nonneg hb (sq_nonneg t)) 15
      rw [show 2 * 15 + 1 = 31 by norm_num] at ht
      have hrew : ∀ k : ℕ, (-(b * t ^ 2)) ^ k / (k.factorial : ℝ) = (-b * t ^ 2) ^ k / (k.factorial : ℝ) :=
        fun k => by rw [neg_mul]
      simp_rw [hrew] at ht
      exact (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])).trans ht
    have hval := hle_aux Real.pi (3141592653589793238 / 10 ^ 18) (by norm_num) (by norm_num at hpi_lo ⊢; linarith)
    have hnum : 2 * ∑ k ∈ Finset.range 31,
        (-((3141592653589793238 : ℝ) / 10 ^ 18)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤ (0.987811117816 : ℝ) := by
      have hq : 2 * taylorAltSumQ (3141592653589793238 / 10 ^ 18) 31 ≤ ((987811117816 : Rat) / 10 ^ 12) := by
        decide +kernel
      have hR : ((2 * taylorAltSumQ (3141592653589793238 / 10 ^ 18) 31 : Rat) : ℝ) ≤
          (((987811117816 : Rat) / 10 ^ 12 : Rat) : ℝ) := by exact_mod_cast hq
      rw [Rat.cast_mul, Rat.cast_ofNat, taylorAltSumQ_cast] at hR
      norm_num only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hR ⊢
    have heq_i : 2 * 1 * ∫ u in (0 : ℝ)..1, Real.exp (-(1 ^ 2 * Real.pi) * u ^ 2) =
        2 * ∫ t in (0 : ℝ)..1, Real.exp (-Real.pi * t ^ 2) := by norm_num
    rw [heq_i]; linarith
  unfold cNorm
  constructor
  · rw [le_div_iff₀ (mul_pos Real.pi_pos (by linarith))]; nlinarith
  · rw [div_le_iff₀ (mul_pos Real.pi_pos (by linarith))]; nlinarith

/-- Certified enclosure of `cNorm (35/100)` to ~12 digits via alternating Taylor series (`m = 9`). -/
lemma cNorm_035_tight :
    (513662282990 : ℝ) / 10 ^ 12 ≤ cNorm (35 / 100) ∧ cNorm (35 / 100) ≤ (513662282992 : ℝ) / 10 ^ 12 := by
  have hpi_lo : (3.141592653589793238 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
  have hpi_hi : Real.pi < (3.141592653589793239 : ℝ) := by have := Real.pi_lt_d20; linarith
  have hlo : (0.619687091546 : ℝ) ≤ erf ((35 / 100) * Real.sqrt Real.pi) := by
    rw [erf_mul_sqrt_pi_eq]
    have hge_aux : ∀ (a b : ℝ), a ≤ b → 0 ≤ b →
        ∑ k ∈ Finset.range 18, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤
          ∫ t in (0 : ℝ)..1, Real.exp (-a * t ^ 2) := by
      intro a b hab hb
      have h1 : ∑ k ∈ Finset.range 18, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) =
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range 18, (-b * t ^ 2) ^ k / (k.factorial : ℝ) := by
        rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpt : ∀ t : ℝ, (-b * t ^ 2) ^ k / (k.factorial : ℝ) = ((-b) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) :=
          fun t => by rw [mul_pow, ← pow_mul]; ring
        simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; field_simp; ring
      rw [h1]; refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun t _ => ?_
      have ht := exp_neg_ge_odd_taylor (mul_nonneg hb (sq_nonneg t)) 9
      rw [show 2 * 9 = 18 by norm_num] at ht
      have hrew : ∀ k : ℕ, (-(b * t ^ 2)) ^ k / (k.factorial : ℝ) = (-b * t ^ 2) ^ k / (k.factorial : ℝ) :=
        fun k => by rw [neg_mul]
      simp_rw [hrew] at ht
      exact ht.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
    have hval := hge_aux ((35 / 100 : ℝ) ^ 2 * Real.pi) ((35 / 100 : ℝ) ^ 2 * (3141592653589793239 / 10 ^ 18))
      (by norm_num at hpi_hi ⊢; nlinarith) (by norm_num)
    have hnum : (0.619687091546 : ℝ) ≤ 2 * (35 / 100) * ∑ k ∈ Finset.range 18,
        (-((35 / 100 : ℝ) ^ 2 * ((3141592653589793239 : ℝ) / 10 ^ 18))) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
      have hq : ((619687091546 : Rat) / 10 ^ 12) ≤
          2 * (35 / 100) * taylorAltSumQ ((35 / 100) ^ 2 * (3141592653589793239 / 10 ^ 18)) 18 := by
        decide +kernel
      have hR : (((619687091546 : Rat) / 10 ^ 12 : Rat) : ℝ) ≤
          ((2 * (35 / 100) * taylorAltSumQ ((35 / 100) ^ 2 * (3141592653589793239 / 10 ^ 18)) 18 : Rat) : ℝ) := by
        exact_mod_cast hq
      rw [Rat.cast_mul, taylorAltSumQ_cast] at hR
      norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hR ⊢
    linarith
  have hhi : erf ((35 / 100) * Real.sqrt Real.pi) ≤ (0.619687091547 : ℝ) := by
    rw [erf_mul_sqrt_pi_eq]
    have hle_aux : ∀ (a b : ℝ), 0 ≤ b → b ≤ a →
        ∫ t in (0 : ℝ)..1, Real.exp (-a * t ^ 2) ≤
          ∑ k ∈ Finset.range 19, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
      intro a b hb hba
      have h1 : ∑ k ∈ Finset.range 19, (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) =
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range 19, (-b * t ^ 2) ^ k / (k.factorial : ℝ) := by
        rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpt : ∀ t : ℝ, (-b * t ^ 2) ^ k / (k.factorial : ℝ) = ((-b) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) :=
          fun t => by rw [mul_pow, ← pow_mul]; ring
        simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; field_simp; ring
      rw [h1]; refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun t _ => ?_
      have ht := exp_neg_le_even_taylor (mul_nonneg hb (sq_nonneg t)) 9
      rw [show 2 * 9 + 1 = 19 by norm_num] at ht
      have hrew : ∀ k : ℕ, (-(b * t ^ 2)) ^ k / (k.factorial : ℝ) = (-b * t ^ 2) ^ k / (k.factorial : ℝ) :=
        fun k => by rw [neg_mul]
      simp_rw [hrew] at ht
      exact (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])).trans ht
    have hval := hle_aux ((35 / 100 : ℝ) ^ 2 * Real.pi) ((35 / 100 : ℝ) ^ 2 * (3141592653589793238 / 10 ^ 18))
      (by norm_num) (by norm_num at hpi_lo ⊢; nlinarith)
    have hnum : 2 * (35 / 100) * ∑ k ∈ Finset.range 19,
        (-((35 / 100 : ℝ) ^ 2 * ((3141592653589793238 : ℝ) / 10 ^ 18))) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤
        (0.619687091547 : ℝ) := by
      have hq : 2 * (35 / 100) * taylorAltSumQ ((35 / 100) ^ 2 * (3141592653589793238 / 10 ^ 18)) 19 ≤
          ((619687091547 : Rat) / 10 ^ 12) := by
        decide +kernel
      have hR : ((2 * (35 / 100) * taylorAltSumQ ((35 / 100) ^ 2 * (3141592653589793238 / 10 ^ 18)) 19 : Rat) : ℝ) ≤
          (((619687091547 : Rat) / 10 ^ 12 : Rat) : ℝ) := by exact_mod_cast hq
      rw [Rat.cast_mul, taylorAltSumQ_cast] at hR
      norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hR ⊢
    linarith
  unfold cNorm
  constructor
  · rw [le_div_iff₀ (mul_pos Real.pi_pos (by linarith))]; nlinarith
  · rw [div_le_iff₀ (mul_pos Real.pi_pos (by linarith))]; nlinarith

/-! ## 5. Unconditional `hWf_le` Proofs for `λ = 1.00` and `λ = 0.35` -/

/-- Soundness of `ivlEvalH` against `∫_0^{tb} exp(-π x² e^{2t}) sin(2π λ x e^t) dt`
plus the `symm_quad_strip_error_le` and tail bounds for `hP3 lam x`. -/
lemma ivlEvalH_sound_hP3 {S : Nat} (hS : 0 < S) {pairs : List (Int × Int)} {K : ℕ} (hK : 1 ≤ K)
    {tol : Int} (htol : 0 ≤ tol) (hchk : checkSymmQuad S pairs K tol = true)
    {mExp nExp mSin nSin : Nat} {lam x tb : ℝ} {lamI xI tbI : Ivl}
    (hlam0 : 0 < lam) (hx_pos : 0 < x) (htb_pos : 0 < tb)
    (hlamI : lamI.Mem S lam) (hxI : xI.Mem S x) (htbI : tbI.Mem S tb)
    (hsmallExp : 2 * (tb / (2 ^ mExp : ℝ)) ≤ (nExp + 1 : ℝ))
    (hpiPos : 0 < ((ivlPi S).mulInt 2).lo)
    {cNormLo cNormHi expHalfLo expHalfHi quadErr tailErr : ℝ}
    (hc_lo : cNormLo ≤ cNorm lam) (hc_hi : cNorm lam ≤ cNormHi) (hcLo_nn : 0 ≤ cNormLo)
    (he_lo : expHalfLo ≤ Real.exp (Real.pi * x ^ 2 / 2))
    (he_hi : Real.exp (Real.pi * x ^ 2 / 2) ≤ expHalfHi) (heLo_nn : 0 ≤ expHalfLo)
    (hquad :
      let s := 2 * (62 / 100 : ℝ) / tb
      let r := Real.log (s + Real.sqrt (1 + s ^ 2))
      (tb / 2) * (Real.exp (piece2Growth lam (62 / 100)) *
        (2 * ((tol : ℝ) / (S : ℝ)) + 2 * (4 + (tol : ℝ) / (S : ℝ)) * Real.exp (-2 * (K : ℝ) * r)) /
        (1 - Real.exp (-2 * r))) ≤ quadErr)
    (htail : Real.exp (-(Real.pi * x ^ 2 * Real.exp (2 * tb))) /
      (2 * Real.pi * x ^ 2 * Real.exp (2 * tb)) ≤ tailErr) :
    let qI := ivlEvalH S pairs mExp nExp mSin nSin lamI xI tbI
    ∃ hval : ℝ,
      |hP3 lam x - hval| ≤
        max (|hval - (if 0 ≤ qI.lo / (S : ℝ) - quadErr - tailErr
              then cNormLo * expHalfLo * (qI.lo / (S : ℝ) - quadErr - tailErr)
              else cNormHi * expHalfHi * (qI.lo / (S : ℝ) - quadErr - tailErr))|)
            (|(if 0 ≤ qI.hi / (S : ℝ) + quadErr + tailErr
              then cNormHi * expHalfHi * (qI.hi / (S : ℝ) + quadErr + tailErr)
              else cNormLo * expHalfLo * (qI.hi / (S : ℝ) + quadErr + tailErr)) - hval|) ∧
      (if 0 ≤ qI.lo / (S : ℝ) - quadErr - tailErr
        then cNormLo * expHalfLo * (qI.lo / (S : ℝ) - quadErr - tailErr)
        else cNormHi * expHalfHi * (qI.lo / (S : ℝ) - quadErr - tailErr)) ≤ hP3 lam x ∧
      hP3 lam x ≤
      (if 0 ≤ qI.hi / (S : ℝ) + quadErr + tailErr
        then cNormHi * expHalfHi * (qI.hi / (S : ℝ) + quadErr + tailErr)
        else cNormLo * expHalfLo * (qI.hi / (S : ℝ) + quadErr + tailErr)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hchk_s := checkSymmQuad_sound hS htol hchk
  set rp := pairs.map fun p => ((p.1 : ℝ) / (S : ℝ), (p.2 : ℝ) / (S : ℝ))
  let g : ℂ → ℂ := fun v =>
    Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * ((tb / 2 : ℂ) * (1 + v))) * (x : ℂ) ^ 2) *
      Complex.sin (2 * (Real.pi : ℂ) * (lam : ℂ) * Complex.exp ((tb / 2 : ℂ) * (1 + v)) * (x : ℂ))
  have hg_diff : Differentiable ℂ g := by dsimp [g]; fun_prop
  have hg_real : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (g v).im = 0 := fun v _ => by
    have h : g (v : ℂ) = ((Real.exp (-Real.pi * x ^ 2 * Real.exp (tb * (1 + v))) *
        Real.sin (2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2)) : ℝ) : ℂ) := by
      dsimp [g]; push_cast
      rw [show 2 * ((tb : ℂ) / 2 * (1 + (v : ℂ))) = ((tb * (1 + v) : ℝ) : ℂ) by push_cast; ring,
        show (tb : ℂ) / 2 * (1 + (v : ℂ)) = ((tb * (1 + v) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring_nf
    rw [h, Complex.ofReal_im]
  have hg_re : ∀ v : ℝ, (g v).re =
      Real.exp (-Real.pi * x ^ 2 * Real.exp (tb * (1 + v))) *
        Real.sin (2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2)) := fun v => by
    have h : g (v : ℂ) = ((Real.exp (-Real.pi * x ^ 2 * Real.exp (tb * (1 + v))) *
        Real.sin (2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2)) : ℝ) : ℂ) := by
      dsimp [g]; push_cast
      rw [show 2 * ((tb : ℂ) / 2 * (1 + (v : ℂ))) = ((tb * (1 + v) : ℝ) : ℂ) by push_cast; ring,
        show (tb : ℂ) / 2 * (1 + (v : ℂ)) = ((tb * (1 + v) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring_nf
    rw [h, Complex.ofReal_re]
  -- Strip bound with d3 = 0.62
  set d3 : ℝ := 62 / 100
  set s : ℝ := 2 * d3 / tb
  set r : ℝ := Real.log (s + Real.sqrt (1 + s ^ 2))
  have hs_pos : 0 < s := by positivity
  have hrho_gt1 : 1 < s + Real.sqrt (1 + s ^ 2) := by
    have : 1 < Real.sqrt (1 + s ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  have hr_pos : 0 < r := Real.log_pos hrho_gt1
  have hsinh_r : Real.sinh r = s := by
    rw [Real.sinh_eq, Real.exp_log (by linarith), Real.exp_neg, Real.exp_log (by linarith)]
    have hprod : (s + Real.sqrt (1 + s ^ 2)) * (Real.sqrt (1 + s ^ 2) - s) = 1 := by
      have := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity); nlinarith
    rw [inv_eq_of_mul_eq_one_right hprod]; ring
  have hstrip : ∀ θ : ℝ, ‖g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤ Real.exp (piece2Growth lam d3) := by
    intro θ
    set tC : ℂ := (tb / 2 : ℂ) * (1 + Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))
    have htim : tC.im = (tb / 2) * (Real.sin θ * Real.sinh r) := by
      dsimp [tC]
      have hc : (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)).im = Real.sin θ * Real.sinh r := by
        rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.mul_im]
      rw [show (tb : ℂ) / 2 = ((tb / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im]; simp [hc]
    have hη : |tC.im| ≤ d3 := by
      rw [htim, hsinh_r, abs_mul, abs_of_pos (div_pos htb_pos two_pos), abs_mul, abs_of_pos hs_pos]
      dsimp [s]; rw [show tb / 2 * (|Real.sin θ| * (2 * d3 / tb)) = d3 * |Real.sin θ| by field_simp [htb_pos.ne']]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by norm_num)).trans_eq (mul_one _)
    change ‖Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * tC) * (x : ℂ) ^ 2) *
      Complex.sin (2 * (Real.pi : ℂ) * (lam : ℂ) * Complex.exp tC * (x : ℂ))‖ ≤ _
    rw [(Complex.re_add_im tC).symm]
    exact norm_piece2_integrand_strip_le hlam0.le (by norm_num) (by dsimp [d3]; linarith [Real.pi_gt_d6]) hη
  have hQ_err := symm_quad_strip_error_le hchk_s.1 hchk_s.2.1 hchk_s.2.2.1
    (div_nonneg (by exact_mod_cast htol) hSR.le) hK hchk_s.2.2.2 hg_diff hg_real
    (Real.exp_pos _).le hr_pos hstrip
  -- Soundness of ivlEvalH
  have hqI_mem : (ivlEvalH S pairs mExp nExp mSin nSin lamI xI tbI).Mem S
      ((tb / 2) * (rp.map fun p => p.2 * ((g p.1).re + (g (-p.1)).re)).sum) := by
    have hpiI := ivlPi_sound hS
    have htb2I : (tbI.divNat 2).Mem S (tb / 2) := by simpa using Ivl.mem_divNat hS two_pos htbI
    have hx2I := Ivl.mem_sq hS hxI
    have hcSinI : ((Ivl.mul S (Ivl.mul S (ivlPi S) lamI) xI).mulInt 2).Mem S (2 * Real.pi * lam * x) := by
      simpa [mul_assoc] using Ivl.mem_mulInt (Ivl.mem_mul hS (Ivl.mem_mul hS hpiI hlamI) hxI) 2
    have h2piI : ((ivlPi S).mulInt 2).Mem S (2 * Real.pi) := by simpa using Ivl.mem_mulInt hpiI 2
    have heval_pt : ∀ vI : Ivl, ∀ v : ℝ, vI.Mem S v → v ∈ Icc (-1 : ℝ) 1 →
        (let argExp := Ivl.mul S (tbI.divNat 2) (vI.add (Ivl.point 1 S))
         let eT := ivlExpPos S mExp nExp argExp
         let e2T := Ivl.sq S eT
         let sinArg := Ivl.mul S ((Ivl.mul S (Ivl.mul S (ivlPi S) lamI) xI).mulInt 2) eT
         let q : Int := ((sinArg.lo + sinArg.hi) / 2).ediv (((ivlPi S).mulInt 2).lo)
         let sinRed := sinArg.sub (((ivlPi S).mulInt 2).mulInt q)
         let sVal := (ivlSinCos S mSin nSin sinRed).1
         Ivl.mul S (ivlExpNeg S mExp nExp ((Ivl.mul S (ivlPi S) (Ivl.sq S xI)).mul S e2T)) sVal).Mem S (g v).re := by
      intro vI v hvI hv
      dsimp only
      have harg_eq : tb / 2 * (v + 1) = tb * (1 + v) / 2 := by ring
      have hargI : (Ivl.mul S (tbI.divNat 2) (vI.add (Ivl.point 1 S))).Mem S (tb * (1 + v) / 2) := by
        rw [← harg_eq]; exact Ivl.mem_mul hS htb2I (Ivl.mem_add hvI (Ivl.mem_point hS 1))
      have heT_nn : 0 ≤ tb * (1 + v) / 2 := div_nonneg (mul_nonneg htb_pos.le (by linarith [hv.1])) two_pos.le
      have heT_small : 2 * ((tb * (1 + v) / 2) / (2 ^ mExp : ℝ)) ≤ (nExp + 1 : ℝ) := by
        have h1 : tb * (1 + v) / 2 ≤ tb := by nlinarith [hv.2]
        have h2 : (tb * (1 + v) / 2) / (2 ^ mExp : ℝ) ≤ tb / (2 ^ mExp : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        linarith
      have heT := ivlExpPos_sound hS hargI heT_nn heT_small
      have he2T : (Ivl.sq S (ivlExpPos S mExp nExp (Ivl.mul S (tbI.divNat 2) (vI.add (Ivl.point 1 S))))).Mem S
          (Real.exp (tb * (1 + v))) := by
        have h := Ivl.mem_sq hS heT
        rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (tb * (1 + v) / 2) = tb * (1 + v) by push_cast; ring] at h
      have hexpArg := Ivl.mem_mul hS (Ivl.mem_mul hS hpiI hx2I) he2T
      have hexpNeg := ivlExpNeg_sound (m := mExp) (n := nExp) hS hexpArg (by positivity)
      have hsinArg := Ivl.mem_mul hS hcSinI heT
      set q : Int := _
      have hsinRed := Ivl.mem_sub hsinArg (Ivl.mem_mulInt h2piI q)
      have hsin := (ivlSinCos_sound hS mSin nSin hsinRed).1
      have hsin_eq : Real.sin (2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2) - (q : ℝ) * (2 * Real.pi)) =
          Real.sin (2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2)) := by
        have h := Real.sin_add_int_mul_two_pi (2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2)) (-q)
        rwa [show 2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2) + ((-q : ℤ) : ℝ) * (2 * Real.pi) =
          2 * Real.pi * lam * x * Real.exp (tb * (1 + v) / 2) - (q : ℝ) * (2 * Real.pi) by push_cast; ring] at h
      rw [hsin_eq] at hsin
      have hprod := Ivl.mem_mul hS hexpNeg hsin
      rw [hg_re v]
      have harg_eq : -(Real.pi * x ^ 2 * Real.exp (tb * (1 + v))) =
          -Real.pi * x ^ 2 * Real.exp (tb * (1 + v)) := by ring
      rwa [harg_eq] at hprod
    unfold ivlEvalH; dsimp only
    refine Ivl.mem_mul hS htb2I ?_
    have hfold : ∀ (L : List (Int × Int)) (accI : Ivl) (accR : ℝ),
        (∀ p ∈ L, ((p.1 : ℝ) / (S : ℝ)) ∈ Icc (-1 : ℝ) 1) →
        accI.Mem S accR →
        (L.foldl (fun acc p => acc.add (Ivl.mul S ⟨p.2, p.2⟩
          (((fun (vI : Ivl) => let argExp := Ivl.mul S (tbI.divNat 2) (vI.add (Ivl.point 1 S))
            let eT := ivlExpPos S mExp nExp argExp
            let e2T := Ivl.sq S eT
            let sinArg := Ivl.mul S ((Ivl.mul S (Ivl.mul S (ivlPi S) lamI) xI).mulInt 2) eT
            let q : Int := ((sinArg.lo + sinArg.hi) / 2).ediv (((ivlPi S).mulInt 2).lo)
            let sinRed := sinArg.sub (((ivlPi S).mulInt 2).mulInt q)
            let sVal := (ivlSinCos S mSin nSin sinRed).1
            Ivl.mul S (ivlExpNeg S mExp nExp ((Ivl.mul S (ivlPi S) (Ivl.sq S xI)).mul S e2T)) sVal) ⟨p.1, p.1⟩).add
          ((fun (vI : Ivl) => let argExp := Ivl.mul S (tbI.divNat 2) (vI.add (Ivl.point 1 S))
            let eT := ivlExpPos S mExp nExp argExp
            let e2T := Ivl.sq S eT
            let sinArg := Ivl.mul S ((Ivl.mul S (Ivl.mul S (ivlPi S) lamI) xI).mulInt 2) eT
            let q : Int := ((sinArg.lo + sinArg.hi) / 2).ediv (((ivlPi S).mulInt 2).lo)
            let sinRed := sinArg.sub (((ivlPi S).mulInt 2).mulInt q)
            let sVal := (ivlSinCos S mSin nSin sinRed).1
            Ivl.mul S (ivlExpNeg S mExp nExp ((Ivl.mul S (ivlPi S) (Ivl.sq S xI)).mul S e2T)) sVal) ⟨-p.1, -p.1⟩)))) accI).Mem S
          (accR + ((L.map fun p => ((p.1 : ℝ) / (S : ℝ), (p.2 : ℝ) / (S : ℝ))).map
            fun p => p.2 * ((g p.1).re + (g (-p.1)).re)).sum) := by
      intro L; induction L with
      | nil => intro _ _ _ ha; simpa using ha
      | cons p t ih =>
        intro accI accR hvL ha
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hp1 := hvL p List.mem_cons_self
        have hp2 : -((p.1 : ℝ) / (S : ℝ)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
        have hP := heval_pt ⟨p.1, p.1⟩ _ ⟨le_rfl, le_rfl⟩ hp1
        have hN := heval_pt ⟨-p.1, -p.1⟩ _ (by simp [Ivl.Mem, neg_div]) hp2
        have ht_m := Ivl.mem_mul hS (⟨le_rfl, le_rfl⟩ : (⟨p.2, p.2⟩ : Ivl).Mem S _) (Ivl.mem_add hP hN)
        simpa [add_assoc] using ih _ _ (fun q hq => hvL q (List.mem_cons_of_mem _ hq)) (Ivl.mem_add ha ht_m)
    have h0 := hfold pairs ⟨0, 0⟩ 0 (fun p hp => hchk_s.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) (by simp [Ivl.Mem])
    rw [zero_add] at h0
    exact h0
  -- Split hP3 = cNorm * exp(π x² / 2) * (I_[1, exp tb] + I_(exp tb, ∞))
  set T := Real.exp tb
  have hT_gt1 : 1 < T := Real.one_lt_exp_iff.mpr htb_pos
  have hint := integrableOn_modulatedFrullaniKernel lam hx_pos.ne'
  have hsplit : ∫ τ in Ioi (1 : ℝ), modulatedFrullaniKernel lam x τ =
      ((tb / 2) * ∫ v in (-1 : ℝ)..1, (g v).re) + ∫ τ in Ioi T, modulatedFrullaniKernel lam x τ := by
    have h1 : ∫ τ in Ioi (1 : ℝ), modulatedFrullaniKernel lam x τ =
        (∫ τ in (1 : ℝ)..T, modulatedFrullaniKernel lam x τ) + ∫ τ in Ioi T, modulatedFrullaniKernel lam x τ := by
      have hu : Ioi (1 : ℝ) = Ioc (1 : ℝ) T ∪ Ioi T := by
        ext τ; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun h => (le_or_gt τ T).elim (fun hle => Or.inl ⟨h, hle⟩) Or.inr, fun h => h.elim And.left (lt_trans hT_gt1)⟩
      rw [intervalIntegral.integral_of_le hT_gt1.le, hu]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Ioc.mp h1).2 (mem_Ioi.mp h2))
        measurableSet_Ioi (hint.mono_set fun _ h => lt_trans zero_lt_one h.1)
        (hint.mono_set fun _ h => lt_trans zero_lt_one (lt_trans hT_gt1 h))
    rw [h1]; congr 1
    let φ : ℝ → ℝ := fun v => Real.exp (tb * (1 + v) / 2)
    have hφd : ∀ v ∈ uIcc (-1 : ℝ) 1, HasDerivAt φ ((tb / 2) * φ v) v := fun v _ =>
      ((((hasDerivAt_id v).const_add 1).const_mul tb).div_const 2 |>.exp).congr_deriv (by dsimp [φ]; ring)
    let fExt : ℝ → ℝ := fun tau =>
      Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * lam * tau * x) / max 1 tau
    have hfExt_cont : Continuous fExt := by
      dsimp [fExt]
      have hnum : Continuous fun tau : ℝ =>
          Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * lam * tau * x) :=
        (Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_sin.comp (by fun_prop))
      refine hnum.div (continuous_const.max continuous_id) fun tau =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) tau))
    have hch := intervalIntegral.integral_comp_mul_deriv hφd
      (Continuous.continuousOn (by dsimp [φ]; fun_prop)) hfExt_cont
    rw [show φ (-1) = 1 by dsimp [φ]; norm_num, show φ 1 = T by dsimp [φ, T]; congr 1; ring] at hch
    have heq_L : ∫ τ in (1 : ℝ)..T, modulatedFrullaniKernel lam x τ = ∫ τ in (1 : ℝ)..T, fExt τ :=
      intervalIntegral.integral_congr fun τ hτ => by
        rw [uIcc_of_le hT_gt1.le] at hτ; unfold modulatedFrullaniKernel; dsimp [fExt]; rw [max_eq_right hτ.1]
    rw [heq_L, ← hch, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    rw [hg_re v]; dsimp [fExt, φ]
    rw [max_eq_right (Real.one_le_exp (by nlinarith [hv.1, htb_pos]))]
    have hsq : Real.exp (tb * (1 + v) / 2) ^ 2 = Real.exp (tb * (1 + v)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    field_simp [(Real.exp_pos _).ne']; rw [hsq]; ring_nf
  have ha_pos : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hx_pos)
  have htail_bd : |∫ τ in Ioi T, modulatedFrullaniKernel lam x τ| ≤ tailErr := by
    have hTsq : Real.pi * x ^ 2 * T ^ 2 = Real.pi * x ^ 2 * Real.exp (2 * tb) := by
      dsimp [T]; rw [← Real.exp_nat_mul]; norm_num
    have hdom : IntegrableOn (fun τ : ℝ => τ * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / T ^ 2) (Ioi T) :=
      integrableOn_Ioi_deriv_of_nonneg (a := T)
        (g := fun τ : ℝ => -Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / (2 * Real.pi * x ^ 2 * T ^ 2))
        (g' := fun τ : ℝ => τ * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / T ^ 2) (l := 0)
        (Continuous.continuousWithinAt (by fun_prop))
        (fun τ _ => by
          have hp : HasDerivAt (fun s : ℝ => -(Real.pi * x ^ 2) * s ^ 2) (-(Real.pi * x ^ 2) * (2 * τ)) τ := by
            simpa using (hasDerivAt_pow 2 τ).const_mul (-(Real.pi * x ^ 2))
          convert (hp.exp.neg).div_const _ using 1; field_simp [ha_pos.ne', (Real.exp_pos tb).ne'])
        (fun τ hτ => div_nonneg (mul_nonneg (le_of_lt (lt_trans (Real.exp_pos tb) hτ)) (Real.exp_pos _).le) (sq_nonneg _))
        (by
          have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
            simpa [pow_two] using Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
          simpa using ((Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq)).neg).div_const _)
    have hdom_eval : ∫ τ in Ioi T, τ * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / T ^ 2 =
        Real.exp (-(Real.pi * x ^ 2 * Real.exp (2 * tb))) / (2 * Real.pi * x ^ 2 * Real.exp (2 * tb)) := by
      have ht := intervalIntegral_tendsto_integral_Ioi T hdom tendsto_id
      have ht' : Tendsto (fun R : ℝ => ∫ τ in T..R, τ * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / T ^ 2)
          atTop (nhds (Real.exp (-(Real.pi * x ^ 2 * Real.exp (2 * tb))) / (2 * Real.pi * x ^ 2 * Real.exp (2 * tb)))) := by
        have h0 : Tendsto (fun R : ℝ => (Real.exp (-(Real.pi * x ^ 2 * Real.exp (2 * tb))) -
            Real.exp (-(Real.pi * x ^ 2) * R ^ 2)) / (2 * Real.pi * x ^ 2 * Real.exp (2 * tb)))
            atTop (nhds (Real.exp (-(Real.pi * x ^ 2 * Real.exp (2 * tb))) / (2 * Real.pi * x ^ 2 * Real.exp (2 * tb)))) := by
          have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
            simpa [pow_two] using Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
          simpa using (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq))).div_const _
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop T] with R _
        have hd : ∀ τ ∈ uIcc T R,
            HasDerivAt (fun s : ℝ => -Real.exp (-(Real.pi * x ^ 2) * s ^ 2) / (2 * Real.pi * x ^ 2 * Real.exp (2 * tb)))
              (τ * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / T ^ 2) τ := fun τ _ => by
          have hp : HasDerivAt (fun s : ℝ => -(Real.pi * x ^ 2) * s ^ 2) (-(Real.pi * x ^ 2) * (2 * τ)) τ := by
            simpa using (hasDerivAt_pow 2 τ).const_mul (-(Real.pi * x ^ 2))
          convert (hp.exp.neg).div_const _ using 1
          rw [show 2 * Real.pi * x ^ 2 * Real.exp (2 * tb) = 2 * (Real.pi * x ^ 2 * Real.exp (2 * tb)) by ring, ← hTsq]
          field_simp [ha_pos.ne', (Real.exp_pos tb).ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
        rw [show -(Real.pi * x ^ 2) * T ^ 2 = -(Real.pi * x ^ 2 * Real.exp (2 * tb)) by linarith [hTsq]]; ring
      exact tendsto_nhds_unique ht ht'
    calc |∫ τ in Ioi T, modulatedFrullaniKernel lam x τ|
        ≤ ∫ τ in Ioi T, |modulatedFrullaniKernel lam x τ| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (modulatedFrullaniKernel lam x)
      _ ≤ ∫ τ in Ioi T, τ * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / T ^ 2 :=
          setIntegral_mono_on ((hint.mono_set fun _ h => lt_trans zero_lt_one (lt_trans hT_gt1 h)).norm)
            hdom measurableSet_Ioi fun τ hτ => by
            unfold modulatedFrullaniKernel
            have hτp : 0 < τ := lt_trans (Real.exp_pos tb) hτ
            rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hτp]
            have hinv : 1 / τ ≤ τ / T ^ 2 := (div_le_div_iff₀ hτp (sq_pos_of_pos (Real.exp_pos tb))).mpr (by nlinarith [mem_Ioi.mp hτ])
            calc Real.exp (-Real.pi * τ ^ 2 * x ^ 2) * |Real.sin (2 * Real.pi * lam * τ * x)| / τ
                ≤ Real.exp (-Real.pi * τ ^ 2 * x ^ 2) * 1 / τ := by gcongr; exact Real.abs_sin_le_one _
              _ = (1 / τ) * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) := by ring_nf
              _ ≤ (τ / T ^ 2) * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
              _ = τ * Real.exp (-(Real.pi * x ^ 2) * τ ^ 2) / T ^ 2 := by ring
      _ = _ := hdom_eval
      _ ≤ tailErr := htail
  have hQ_scaled : |(tb / 2) * ((∫ v in (-1 : ℝ)..1, (g v).re) - (rp.map fun p => p.2 * ((g p.1).re + (g (-p.1)).re)).sum)| ≤ quadErr := by
    rw [abs_mul, abs_of_pos (div_pos htb_pos two_pos)]
    refine (mul_le_mul_of_nonneg_left hQ_err (div_pos htb_pos two_pos).le).trans ?_
    have he : (2 : ℝ) + (2 + (tol : ℝ) / (S : ℝ)) = 4 + (tol : ℝ) / (S : ℝ) := by ring
    rw [he] at *
    have hrew : (tb / 2) * (Real.exp (piece2Growth lam d3) *
        (2 * ((tol : ℝ) / (S : ℝ)) + 2 * (4 + (tol : ℝ) / (S : ℝ)) * Real.exp (-2 * (K : ℝ) * r)) /
        (1 - Real.exp (-2 * r))) = _ := rfl
    exact hrew ▸ hquad
  set I := ∫ τ in Ioi (1 : ℝ), modulatedFrullaniKernel lam x τ
  set lo := (ivlEvalH S pairs mExp nExp mSin nSin lamI xI tbI).lo / (S : ℝ) - quadErr - tailErr
  set hi := (ivlEvalH S pairs mExp nExp mSin nSin lamI xI tbI).hi / (S : ℝ) + quadErr + tailErr
  have hI_lo : lo ≤ I := by
    rw [hsplit]; have hq := (abs_le.mp hQ_scaled).1; have ht := (abs_le.mp htail_bd).1
    have h1 := hqI_mem.1; dsimp [lo]; linarith
  have hI_hi : I ≤ hi := by
    rw [hsplit]; have hq := (abs_le.mp hQ_scaled).2; have ht := (abs_le.mp htail_bd).2
    have h2 := hqI_mem.2; dsimp [hi]; linarith
  set fac := cNorm lam * Real.exp (Real.pi * x ^ 2 / 2)
  have hfac_lo : cNormLo * expHalfLo ≤ fac := mul_le_mul hc_lo he_lo heLo_nn (cNorm_pos hlam0).le
  have hfac_hi : fac ≤ cNormHi * expHalfHi := mul_le_mul hc_hi he_hi (Real.exp_pos _).le (hcLo_nn.trans (hc_lo.trans hc_hi))
  have hfac_nn : 0 ≤ fac := mul_nonneg (cNorm_pos hlam0).le (Real.exp_pos _).le
  have hlo_le : (if 0 ≤ lo then cNormLo * expHalfLo * lo else cNormHi * expHalfHi * lo) ≤ hP3 lam x := by
    unfold hP3 Rhi; rw [← mul_assoc, mul_comm (Real.exp (Real.pi * x ^ 2 / 2)) (cNorm lam)]
    change _ ≤ fac * I
    split_ifs with h0
    · calc cNormLo * expHalfLo * lo ≤ fac * lo := mul_le_mul_of_nonneg_right hfac_lo h0
        _ ≤ fac * I := mul_le_mul_of_nonneg_left hI_lo hfac_nn
    · calc cNormHi * expHalfHi * lo ≤ fac * lo := mul_le_mul_of_nonpos_right hfac_hi (le_of_not_ge h0)
        _ ≤ fac * I := mul_le_mul_of_nonneg_left hI_lo hfac_nn
  have hhi_ge : hP3 lam x ≤ (if 0 ≤ hi then cNormHi * expHalfHi * hi else cNormLo * expHalfLo * hi) := by
    unfold hP3 Rhi; rw [← mul_assoc, mul_comm (Real.exp (Real.pi * x ^ 2 / 2)) (cNorm lam)]
    change fac * I ≤ _
    split_ifs with h0
    · calc fac * I ≤ fac * hi := mul_le_mul_of_nonneg_left hI_hi hfac_nn
        _ ≤ cNormHi * expHalfHi * hi := mul_le_mul_of_nonneg_right hfac_hi h0
    · calc fac * I ≤ fac * hi := mul_le_mul_of_nonneg_left hI_hi hfac_nn
        _ ≤ cNormLo * expHalfLo * hi := mul_le_mul_of_nonpos_right hfac_lo (le_of_not_ge h0)
  set A := if 0 ≤ lo then cNormLo * expHalfLo * lo else cNormHi * expHalfHi * lo
  set B := if 0 ≤ hi then cNormHi * expHalfHi * hi else cNormLo * expHalfLo * hi
  refine ⟨(A + B) / 2, ?_, hlo_le, hhi_ge⟩
  rw [abs_le]
  have h1 : B - (A + B) / 2 = (B - A) / 2 := by ring
  have h2 : (A + B) / 2 - A = (B - A) / 2 := by ring
  have hAB : 0 ≤ B - A := by linarith
  rw [h1, h2, abs_of_nonneg (by linarith : 0 ≤ (B - A) / 2), max_self]
  constructor <;> linarith

/-! ### Exact Kernel Checks for `WfExact 1 M ≤ 0.10238398` and `WfExact (35/100) M ≤ 0.29115202` -/

-- Check interval evaluations via pure kernel `decide` (zero `native_decide`!)
def wf1_I0 : Ivl := ivlEvalH S22 gl28Pairs 8 10 5 7 (Ivl.point 1 S22) (Ivl.ofRat S22 1 2) (Ivl.ofRat S22 205 100)
def wf1_I1 : Ivl := ivlEvalH S22 gl20Pairs 8 10 5 7 (Ivl.point 1 S22) (Ivl.ofRat S22 3 2) (Ivl.ofRat S22 120 100)
def wf1_I2 : Ivl := ivlEvalH S22 gl16Pairs 8 10 5 7 (Ivl.point 1 S22) (Ivl.ofRat S22 5 2) (Ivl.ofRat S22 80 100)

def wf035_I0 : Ivl := ivlEvalH S22 gl28Pairs 8 10 5 7 (Ivl.ofRat S22 35 100) (Ivl.ofRat S22 1 2) (Ivl.ofRat S22 205 100)
def wf035_I1 : Ivl := ivlEvalH S22 gl20Pairs 8 10 5 7 (Ivl.ofRat S22 35 100) (Ivl.ofRat S22 3 2) (Ivl.ofRat S22 120 100)
def wf035_I2 : Ivl := ivlEvalH S22 gl16Pairs 8 10 5 7 (Ivl.ofRat S22 35 100) (Ivl.ofRat S22 5 2) (Ivl.ofRat S22 80 100)

/-- Compact kernel checks ensuring each integral lies within `10^{-11}` (`I0`), `10^{-13}` (`I1`),
`10^{-15}` (`I2`) of its certified midpoint. -/
lemma wf1_I0_box : (-840694158 : Int) * 10 ^ 12 ≤ wf1_I0.lo && wf1_I0.hi ≤ (-840694157 : Int) * 10 ^ 12 := by decide +kernel
lemma wf1_I1_box : (-23371441 : Int) * 10 ^ 10 ≤ wf1_I1.lo && wf1_I1.hi ≤ (-23371439 : Int) * 10 ^ 10 := by decide +kernel
lemma wf1_I2_box : (-2377605 : Int) * 10 ^ 5 ≤ wf1_I2.lo && wf1_I2.hi ≤ (-2377600 : Int) * 10 ^ 5 := by decide +kernel

lemma wf035_I0_box : (1504387206 : Int) * 10 ^ 12 ≤ wf035_I0.lo && wf035_I0.hi ≤ (1504387207 : Int) * 10 ^ 12 := by decide +kernel
lemma wf035_I1_box : (-18150133 : Int) * 10 ^ 10 ≤ wf035_I1.lo && wf035_I1.hi ≤ (-18150131 : Int) * 10 ^ 10 := by decide +kernel
lemma wf035_I2_box : (-4358439 : Int) * 10 ^ 5 ≤ wf035_I2.lo && wf035_I2.hi ≤ (-4358434 : Int) * 10 ^ 5 := by decide +kernel

private lemma exp_pi_x2_half_bounds :
    (1480972670 : ℝ) / 10 ^ 9 ≤ Real.exp (Real.pi * (1 / 2 : ℝ) ^ 2 / 2) ∧
    Real.exp (Real.pi * (1 / 2 : ℝ) ^ 2 / 2) ≤ (1480972671 : ℝ) / 10 ^ 9 ∧
    (3427073336 : ℝ) / 10 ^ 8 ≤ Real.exp (Real.pi * (3 / 2 : ℝ) ^ 2 / 2) ∧
    Real.exp (Real.pi * (3 / 2 : ℝ) ^ 2 / 2) ≤ (3427073337 : ℝ) / 10 ^ 8 ∧
    (1835169174 : ℝ) / 10 ^ 5 ≤ Real.exp (Real.pi * (5 / 2 : ℝ) ^ 2 / 2) ∧
    Real.exp (Real.pi * (5 / 2 : ℝ) ^ 2 / 2) ≤ (1835169175 : ℝ) / 10 ^ 5 := by
  have hpi := ivlPi_sound (S := S22) (by decide : 0 < S22)
  have hb0 := ivlExpPos_sound (S := S22) (by decide : 0 < S22) (m := 4) (n := 14)
    (Ivl.mem_divNat (by decide) two_pos (Ivl.mem_mul (by decide) hpi (Ivl.mem_sq (by decide) (Ivl.mem_ofRat (by decide) two_pos 1))))
    (by positivity) (by have := Real.pi_lt_d6; norm_num; linarith)
  have hb1 := ivlExpPos_sound (S := S22) (by decide : 0 < S22) (m := 6) (n := 14)
    (Ivl.mem_divNat (by decide) two_pos (Ivl.mem_mul (by decide) hpi (Ivl.mem_sq (by decide) (Ivl.mem_ofRat (by decide) two_pos 3))))
    (by positivity) (by have := Real.pi_lt_d6; norm_num; linarith)
  have hb2 := ivlExpPos_sound (S := S22) (by decide : 0 < S22) (m := 8) (n := 14)
    (Ivl.mem_divNat (by decide) two_pos (Ivl.mem_mul (by decide) hpi (Ivl.mem_sq (by decide) (Ivl.mem_ofRat (by decide) two_pos 5))))
    (by positivity) (by have := Real.pi_lt_d6; norm_num; linarith)
  have hc0 : (1480972670 : Int) * 10 ^ 13 ≤ (ivlExpPos S22 4 14 (((ivlPi S22).mul S22 (Ivl.sq S22 (Ivl.ofRat S22 1 2))).divNat 2)).lo ∧
      (ivlExpPos S22 4 14 (((ivlPi S22).mul S22 (Ivl.sq S22 (Ivl.ofRat S22 1 2))).divNat 2)).hi ≤ (1480972671 : Int) * 10 ^ 13 :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hc1 : (3427073336 : Int) * 10 ^ 14 ≤ (ivlExpPos S22 6 14 (((ivlPi S22).mul S22 (Ivl.sq S22 (Ivl.ofRat S22 3 2))).divNat 2)).lo ∧
      (ivlExpPos S22 6 14 (((ivlPi S22).mul S22 (Ivl.sq S22 (Ivl.ofRat S22 3 2))).divNat 2)).hi ≤ (3427073337 : Int) * 10 ^ 14 :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hc2 : (1835169174 : Int) * 10 ^ 17 ≤ (ivlExpPos S22 8 14 (((ivlPi S22).mul S22 (Ivl.sq S22 (Ivl.ofRat S22 5 2))).divNat 2)).lo ∧
      (ivlExpPos S22 8 14 (((ivlPi S22).mul S22 (Ivl.sq S22 (Ivl.ofRat S22 5 2))).divNat 2)).hi ≤ (1835169175 : Int) * 10 ^ 17 :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hS : (S22 : ℝ) = 10 ^ 22 := by unfold S22; norm_num
  have hS_pos : (0 : ℝ) < (S22 : ℝ) := by rw [hS]; norm_num
  have h0_eq : Real.pi * ((1 : Int) / (2 : Nat) : ℝ) ^ 2 / (2 : Nat) = Real.pi * (1 / 2 : ℝ) ^ 2 / 2 := by norm_num
  have h1_eq : Real.pi * ((3 : Int) / (2 : Nat) : ℝ) ^ 2 / (2 : Nat) = Real.pi * (3 / 2 : ℝ) ^ 2 / 2 := by norm_num
  have h2_eq : Real.pi * ((5 : Int) / (2 : Nat) : ℝ) ^ 2 / (2 : Nat) = Real.pi * (5 / 2 : ℝ) ^ 2 / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (1480972670 : ℝ) / 10 ^ 9 = (((1480972670 : Int) * 10 ^ 13 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS]
      _ ≤ _ := div_le_div_of_nonneg_right (Int.cast_le.mpr hc0.1) hS_pos.le
      _ ≤ Real.exp (Real.pi * (1 / 2 : ℝ) ^ 2 / 2) := h0_eq ▸ hb0.1
  · calc Real.exp (Real.pi * (1 / 2 : ℝ) ^ 2 / 2) ≤ _ := h0_eq ▸ hb0.2
      _ ≤ (((1480972671 : Int) * 10 ^ 13 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (Int.cast_le.mpr hc0.2) hS_pos.le
      _ = (1480972671 : ℝ) / 10 ^ 9 := by norm_num [hS]
  · calc (3427073336 : ℝ) / 10 ^ 8 = (((3427073336 : Int) * 10 ^ 14 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS]
      _ ≤ _ := div_le_div_of_nonneg_right (Int.cast_le.mpr hc1.1) hS_pos.le
      _ ≤ Real.exp (Real.pi * (3 / 2 : ℝ) ^ 2 / 2) := h1_eq ▸ hb1.1
  · calc Real.exp (Real.pi * (3 / 2 : ℝ) ^ 2 / 2) ≤ _ := h1_eq ▸ hb1.2
      _ ≤ (((3427073337 : Int) * 10 ^ 14 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (Int.cast_le.mpr hc1.2) hS_pos.le
      _ = (3427073337 : ℝ) / 10 ^ 8 := by norm_num [hS]
  · calc (1835169174 : ℝ) / 10 ^ 5 = (((1835169174 : Int) * 10 ^ 17 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS]
      _ ≤ _ := div_le_div_of_nonneg_right (Int.cast_le.mpr hc2.1) hS_pos.le
      _ ≤ Real.exp (Real.pi * (5 / 2 : ℝ) ^ 2 / 2) := h2_eq ▸ hb2.1
  · calc Real.exp (Real.pi * (5 / 2 : ℝ) ^ 2 / 2) ≤ _ := h2_eq ▸ hb2.2
      _ ≤ (((1835169175 : Int) * 10 ^ 17 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (Int.cast_le.mpr hc2.2) hS_pos.le
      _ = (1835169175 : ℝ) / 10 ^ 5 := by norm_num [hS]

private lemma hP3_72_abs_le {lam : ℝ} (hlam : 0 < lam) :
    |hP3 lam (7 / 2)| ≤ cNorm lam * (6 / 10 ^ 11) := by
  have hc := cNorm_pos hlam
  have h1 := abs_hP3_le hlam (x := 7 / 2) (by norm_num)
  have hpi := Real.pi_gt_d6
  have hexp_half : Real.exp (-Real.pi / 2) ≤ 0.2079 := by
    have h2 : Real.exp (Real.pi / 2) ≥ ∑ k ∈ Finset.range 10, (3.141592 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
      refine (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by linarith) k) (by positivity)).trans (taylor_sum_le_exp (by positivity) 10)
    have hnum : (4.8104 : ℝ) ≤ ∑ k ∈ Finset.range 10, (3.141592 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; nlinarith
  have he : Real.exp (-Real.pi * (7 / 2 : ℝ) ^ 2 / 2) ≤ (0.2079 : ℝ) ^ 12 * Real.exp (-Real.pi / 8) := by
    have hsplit : -Real.pi * (7 / 2 : ℝ) ^ 2 / 2 = 12 * (-Real.pi / 2) + (-Real.pi / 8) := by ring
    rw [hsplit, Real.exp_add, show (12 : ℝ) * (-Real.pi / 2) = ((12 : ℕ) : ℝ) * (-Real.pi / 2) by norm_num, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 12) (Real.exp_pos _).le
  have he8 : Real.exp (-Real.pi / 8) ≤ 0.6753 := by
    have h4 : (Real.exp (-Real.pi / 8)) ^ 4 = Real.exp (-Real.pi / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-Real.pi / 8)), sq_nonneg ((Real.exp (-Real.pi / 8)) ^ 2 - 0.6753 ^ 2), Real.exp_pos (-Real.pi / 8)]
  refine h1.trans ?_
  have hfac : 1 / (2 * Real.pi * (7 / 2 : ℝ) ^ 2) * Real.exp (-Real.pi * (7 / 2 : ℝ) ^ 2 / 2) ≤ 6 / 10 ^ 11 := by
    calc 1 / (2 * Real.pi * (7 / 2 : ℝ) ^ 2) * Real.exp (-Real.pi * (7 / 2 : ℝ) ^ 2 / 2)
        ≤ 1 / (2 * 3.141592 * (7 / 2 : ℝ) ^ 2) * ((0.2079 : ℝ) ^ 12 * 0.6753) :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) (by nlinarith)) (he.trans (mul_le_mul_of_nonneg_left he8 (by positivity)))
            (Real.exp_pos _).le (by norm_num)
      _ ≤ 6 / 10 ^ 11 := by norm_num
  have hrew : cNorm lam / (2 * Real.pi * (7 / 2 : ℝ) ^ 2) * Real.exp (-Real.pi * (7 / 2 : ℝ) ^ 2 / 2) =
      cNorm lam * (1 / (2 * Real.pi * (7 / 2 : ℝ) ^ 2) * Real.exp (-Real.pi * (7 / 2 : ℝ) ^ 2 / 2)) := by ring
  rw [hrew]; exact mul_le_mul_of_nonneg_left hfac hc.le

/-- Helper bounding `piece2Growth 1 0.62`. -/
private lemma exp_growth_062_lam1_le : Real.exp (piece2Growth 1 (62 / 100)) ≤ 27 := by
  have hsin : Real.sin (62 / 100 : ℝ) ≤ 0.5811 := by
    have h := (abs_sin_sub_taylor_le (62 / 100 : ℝ) 3).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith [(abs_le.mp h).2]
  have hcos : (0.3247 : ℝ) ≤ Real.cos (2 * (62 / 100 : ℝ)) := by
    have h := (abs_sin_sub_taylor_le (2 * (62 / 100 : ℝ)) 5).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith [(abs_le.mp h).1]
  have hG : piece2Growth 1 (62 / 100) ≤ 3.27 := by
    unfold piece2Growth
    have hsin0 : 0 ≤ Real.sin (62 / 100 : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_d6])
    rw [div_le_iff₀ (by linarith)]
    have hsin2 : (Real.sin (62 / 100 : ℝ)) ^ 2 ≤ (0.5811 : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.pi_lt_d6]
  have he : Real.exp 3.27 ≤ 27 := by
    have h1 : Real.exp 3.27 = Real.exp 1 ^ 3 * Real.exp 0.27 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [h1]
    have h0 := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.27) 6 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
    norm_num [Nat.factorial] at h0
    have he3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    have hprod := mul_le_mul he3 h0 (Real.exp_pos _).le (by positivity)
    linarith [hprod]
  exact (Real.exp_le_exp.mpr hG).trans he

private lemma exp_growth_062_lam035_le : Real.exp (piece2Growth (35 / 100) (62 / 100)) ≤ 2 := by
  have hsin : Real.sin (62 / 100 : ℝ) ≤ 0.5811 := by
    have h := (abs_sin_sub_taylor_le (62 / 100 : ℝ) 3).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith [(abs_le.mp h).2]
  have hcos : (0.3247 : ℝ) ≤ Real.cos (2 * (62 / 100 : ℝ)) := by
    have h := (abs_sin_sub_taylor_le (2 * (62 / 100 : ℝ)) 5).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith [(abs_le.mp h).1]
  have hG : piece2Growth (35 / 100) (62 / 100) ≤ 0.41 := by
    unfold piece2Growth
    have hsin0 : 0 ≤ Real.sin (62 / 100 : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_d6])
    rw [div_le_iff₀ (by linarith)]
    have hsin2 : (Real.sin (62 / 100 : ℝ)) ^ 2 ≤ (0.5811 : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.pi_lt_d6]
  have he : Real.exp 0.41 ≤ 2 := by
    have h0 := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.41) 6 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
    norm_num [Nat.factorial] at h0; linarith
  exact (Real.exp_le_exp.mpr hG).trans he

private lemma quad_err_numeric_bound {tb : ℝ} {K : ℕ} {Gub qUb : ℝ}
    (htb : 0 < tb) (hGub : 0 ≤ Gub) (hqUb : 0 ≤ qUb)
    (hcheck :
      let s := 2 * (62 / 100 : ℝ) / tb
      let r := Real.log (s + Real.sqrt (1 + s ^ 2))
      (tb / 2) * (Gub * (2 * (1 / 10 ^ 19 : ℝ) + 2 * (4 + 1 / 10 ^ 19) * Real.exp (-2 * (K : ℝ) * r)) /
        (1 - Real.exp (-2 * r))) ≤ qUb) :
    let s := 2 * (62 / 100 : ℝ) / tb
    let r := Real.log (s + Real.sqrt (1 + s ^ 2))
    (tb / 2) * (Gub * (2 * (((10 ^ 3 : Int) : ℝ) / (S22 : ℝ)) + 2 * (4 + ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ)) * Real.exp (-2 * (K : ℝ) * r)) /
      (1 - Real.exp (-2 * r))) ≤ qUb := by
  have heq : ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ) = (1 / 10 ^ 19 : ℝ) := by unfold S22; norm_num
  simpa only [heq] using hcheck

private lemma wf_quad_bounds_aux {tb : ℝ} {K : ℕ} {rhoLo : ℝ}
    (htb_pos : 0 < tb) (hrho_gt1 : 1 < rhoLo)
    (hrho_le : rhoLo ≤ 2 * (62 / 100 : ℝ) / tb + Real.sqrt (1 + (2 * (62 / 100 : ℝ) / tb) ^ 2)) :
    let s := 2 * (62 / 100 : ℝ) / tb
    let r := Real.log (s + Real.sqrt (1 + s ^ 2))
    Real.exp (-2 * (K : ℝ) * r) ≤ rhoLo⁻¹ ^ (2 * K) ∧
    1 - rhoLo⁻¹ ^ 2 ≤ 1 - Real.exp (-2 * r) := by
  dsimp only
  set rho := 2 * (62 / 100 : ℝ) / tb + Real.sqrt (1 + (2 * (62 / 100 : ℝ) / tb) ^ 2)
  have hrho_pos : 0 < rho := by linarith
  have hinv_le : rho⁻¹ ≤ rhoLo⁻¹ := inv_anti₀ (by linarith) hrho_le
  have he2r : Real.exp (-2 * Real.log rho) = rho⁻¹ ^ 2 := by
    rw [show -2 * Real.log rho = ((2 : ℕ) : ℝ) * (-Real.log rho) by norm_num, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hrho_pos]
  have he2Kr : Real.exp (-2 * (K : ℝ) * Real.log rho) = rho⁻¹ ^ (2 * K) := by
    rw [show -2 * (K : ℝ) * Real.log rho = ((2 * K : ℕ) : ℝ) * (-Real.log rho) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hrho_pos]
  constructor
  · rw [he2Kr]; exact pow_le_pow_left₀ (by positivity) hinv_le (2 * K)
  · rw [he2r]; linarith [pow_le_pow_left₀ (by positivity) hinv_le 2]

/-- **Unconditional Piece-3 `W_fine` Certificate at `λ = 1.00`:**
for ALL even `M ≥ 2`, `WfExact 1 M ≤ 10238398 / 100000000`. -/
theorem WfExact_lam100_le : ∀ M : ℕ, 2 ≤ M → Even M → WfExact 1 M ≤ 10238398 / 100000000 := by
  have hS : 0 < S22 := by decide
  have hc := cNorm_one_tight
  have he := exp_pi_x2_half_bounds
  have hG := exp_growth_062_lam1_le
  have hpi2_pos : 0 < ((ivlPi S22).mulInt 2).lo := by decide
  have hq0 := wf_quad_bounds_aux (tb := 205 / 100) (K := 28) (rhoLo := 1773 / 1000) (by norm_num) (by norm_num) (by
    have hs : (1.1687 : ℝ) ≤ Real.sqrt (1 + (2 * (62 / 100 : ℝ) / (205 / 100)) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hlin : (1773 / 1000 : ℝ) - 1.1687 ≤ 2 * (62 / 100) / (205 / 100) := by norm_num
    linarith only [hs, hlin])
  have hq1 := wf_quad_bounds_aux (tb := 120 / 100) (K := 20) (rhoLo := 2445 / 1000) (by norm_num) (by norm_num) (by
    have hs : (1.437 : ℝ) ≤ Real.sqrt (1 + (2 * (62 / 100 : ℝ) / (120 / 100)) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hlin : (2445 / 1000 : ℝ) - 1.437 ≤ 2 * (62 / 100) / (120 / 100) := by norm_num
    linarith only [hs, hlin])
  have hq2 := wf_quad_bounds_aux (tb := 80 / 100) (K := 16) (rhoLo := 3394 / 1000) (by norm_num) (by norm_num) (by
    have hs : (1.844 : ℝ) ≤ Real.sqrt (1 + (2 * (62 / 100 : ℝ) / (80 / 100)) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hlin : (3394 / 1000 : ℝ) - 1.844 ≤ 2 * (62 / 100) / (80 / 100) := by norm_num
    linarith only [hs, hlin])
  have hB0 := ivlEvalH_sound_hP3 hS (by decide : 1 ≤ 28) (by decide) gl28_verified
    (mExp := 8) (nExp := 10) (mSin := 5) (nSin := 7) (lam := 1) (x := 1 / 2) (tb := 205 / 100)
    one_pos (by norm_num) (by norm_num) (Ivl.mem_point hS 1) (Ivl.mem_ofRat hS two_pos 1) (Ivl.mem_ofRat hS (by decide) 205)
    (by norm_num) hpi2_pos hc.1 hc.2 (by norm_num) he.1 he.2.1 (by norm_num)
    (quadErr := 10 ^ (-11 : ℤ)) (tailErr := 10 ^ (-20 : ℤ))
    (by
      dsimp only; have hS_eq : ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ) = (1 / 10 ^ 19 : ℝ) := by unfold S22; norm_num
      rw [hS_eq]
      have hd : 0 < 1 - (1773 / 1000 : ℝ)⁻¹ ^ 2 := by norm_num
      have hnum : (205 / 100 / 2 : ℝ) * (27 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (1773 / 1000 : ℝ)⁻¹ ^ (2 * 28)) /
          (1 - (1773 / 1000 : ℝ)⁻¹ ^ 2)) ≤ 10 ^ (-11 : ℤ) := by norm_num
      calc _ ≤ (205 / 100 / 2 : ℝ) * (27 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (1773 / 1000 : ℝ)⁻¹ ^ (2 * 28)) /
              (1 - (1773 / 1000 : ℝ)⁻¹ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul hG (by linarith [hq0.1]) (by positivity) (by norm_num)) hd hq0.2) (by norm_num)
        _ ≤ _ := hnum)
    (by
      have he4 : Real.exp (2 * (205 / 100 : ℝ)) ≥ 60 := by
        have h := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 4.1) 12
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have ha : (47 : ℝ) ≤ Real.pi * (1 / 2 : ℝ) ^ 2 * Real.exp (2 * (205 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d6]
      have hexp47 : Real.exp (-47 : ℝ) ≤ 10 ^ (-20 : ℤ) := by
        have h1 : Real.exp 47 ≥ 10 ^ 20 := by
          have : Real.exp 1 ≥ 2.718 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) this 47
          rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; norm_num at h1 ⊢; linarith
      calc Real.exp (-(Real.pi * (1 / 2 : ℝ) ^ 2 * Real.exp (2 * (205 / 100 : ℝ)))) /
              (2 * Real.pi * (1 / 2 : ℝ) ^ 2 * Real.exp (2 * (205 / 100 : ℝ)))
          ≤ Real.exp (-47) / 1 := div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) one_pos (by linarith)
        _ ≤ 10 ^ (-20 : ℤ) := by simpa using hexp47)
  have hB1 := ivlEvalH_sound_hP3 hS (by decide : 1 ≤ 20) (by decide) gl20_verified
    (mExp := 8) (nExp := 10) (mSin := 5) (nSin := 7) (lam := 1) (x := 3 / 2) (tb := 120 / 100)
    one_pos (by norm_num) (by norm_num) (Ivl.mem_point hS 1) (Ivl.mem_ofRat hS two_pos 3) (Ivl.mem_ofRat hS (by decide) 120)
    (by norm_num) hpi2_pos hc.1 hc.2 (by norm_num) he.2.2.1 he.2.2.2.1 (by norm_num)
    (quadErr := 10 ^ (-12 : ℤ)) (tailErr := 10 ^ (-20 : ℤ))
    (by
      dsimp only; have hS_eq : ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ) = (1 / 10 ^ 19 : ℝ) := by unfold S22; norm_num
      rw [hS_eq]
      have hd : 0 < 1 - (2445 / 1000 : ℝ)⁻¹ ^ 2 := by norm_num
      have hnum : (120 / 100 / 2 : ℝ) * (27 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (2445 / 1000 : ℝ)⁻¹ ^ (2 * 20)) /
          (1 - (2445 / 1000 : ℝ)⁻¹ ^ 2)) ≤ 10 ^ (-12 : ℤ) := by norm_num
      calc _ ≤ (120 / 100 / 2 : ℝ) * (27 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (2445 / 1000 : ℝ)⁻¹ ^ (2 * 20)) /
              (1 - (2445 / 1000 : ℝ)⁻¹ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul hG (by linarith [hq1.1]) (by positivity) (by norm_num)) hd hq1.2) (by norm_num)
        _ ≤ _ := hnum)
    (by
      have he2 : Real.exp (2 * (120 / 100 : ℝ)) ≥ 11 := by
        have h := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 2.4) 10
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have ha : (47 : ℝ) ≤ Real.pi * (3 / 2 : ℝ) ^ 2 * Real.exp (2 * (120 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d6]
      have hexp47 : Real.exp (-47 : ℝ) ≤ 10 ^ (-20 : ℤ) := by
        have h1 : Real.exp 47 ≥ 10 ^ 20 := by
          have : Real.exp 1 ≥ 2.718 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) this 47
          rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; norm_num at h1 ⊢; linarith
      calc _ ≤ Real.exp (-47) / 1 := div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) one_pos (by linarith)
        _ ≤ 10 ^ (-20 : ℤ) := by simpa using hexp47)
  have hB2 := ivlEvalH_sound_hP3 hS (by decide : 1 ≤ 16) (by decide) gl16_verified
    (mExp := 8) (nExp := 10) (mSin := 5) (nSin := 7) (lam := 1) (x := 5 / 2) (tb := 80 / 100)
    one_pos (by norm_num) (by norm_num) (Ivl.mem_point hS 1) (Ivl.mem_ofRat hS two_pos 5) (Ivl.mem_ofRat hS (by decide) 80)
    (by norm_num) hpi2_pos hc.1 hc.2 (by norm_num) he.2.2.2.2.1 he.2.2.2.2.2 (by norm_num)
    (quadErr := 10 ^ (-15 : ℤ)) (tailErr := 10 ^ (-20 : ℤ))
    (by
      dsimp only; have hS_eq : ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ) = (1 / 10 ^ 19 : ℝ) := by unfold S22; norm_num
      rw [hS_eq]
      have hd : 0 < 1 - (3394 / 1000 : ℝ)⁻¹ ^ 2 := by norm_num
      have hnum : (80 / 100 / 2 : ℝ) * (27 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (3394 / 1000 : ℝ)⁻¹ ^ (2 * 16)) /
          (1 - (3394 / 1000 : ℝ)⁻¹ ^ 2)) ≤ 10 ^ (-15 : ℤ) := by norm_num
      calc _ ≤ (80 / 100 / 2 : ℝ) * (27 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (3394 / 1000 : ℝ)⁻¹ ^ (2 * 16)) /
              (1 - (3394 / 1000 : ℝ)⁻¹ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul hG (by linarith [hq2.1]) (by positivity) (by norm_num)) hd hq2.2) (by norm_num)
        _ ≤ _ := hnum)
    (by
      have he1 : Real.exp (2 * (80 / 100 : ℝ)) ≥ 4.9 := by
        have h := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 1.6) 8
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have ha : (47 : ℝ) ≤ Real.pi * (5 / 2 : ℝ) ^ 2 * Real.exp (2 * (80 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d6]
      have hexp47 : Real.exp (-47 : ℝ) ≤ 10 ^ (-20 : ℤ) := by
        have h1 : Real.exp 47 ≥ 10 ^ 20 := by
          have : Real.exp 1 ≥ 2.718 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) this 47
          rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; norm_num at h1 ⊢; linarith
      calc _ ≤ Real.exp (-47) / 1 := div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) one_pos (by linarith)
        _ ≤ 10 ^ (-20 : ℤ) := by simpa using hexp47)
  have hb0_dec := Bool.and_eq_true _ _ |>.mp wf1_I0_box
  have hb1_dec := Bool.and_eq_true _ _ |>.mp wf1_I1_box
  have hb2_dec := Bool.and_eq_true _ _ |>.mp wf1_I2_box
  have hS_eq : (S22 : ℝ) = 10 ^ 22 := by unfold S22; norm_num
  have h0_lo : (-840694158 : ℝ) / 10 ^ 10 ≤ wf1_I0.lo / (S22 : ℝ) := by
    have : ((-840694158 : Int) * 10 ^ 12 : Int) ≤ wf1_I0.lo := of_decide_eq_true hb0_dec.1
    calc (-840694158 : ℝ) / 10 ^ 10 = (((-840694158 : Int) * 10 ^ 12 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS_eq]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h0_hi : wf1_I0.hi / (S22 : ℝ) ≤ (-840694157 : ℝ) / 10 ^ 10 := by
    have : wf1_I0.hi ≤ (-840694157 : Int) * 10 ^ 12 := of_decide_eq_true hb0_dec.2
    calc _ ≤ (((-840694157 : Int) * 10 ^ 12 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = _ := by norm_num [hS_eq]
  have h1_lo : (-23371441 : ℝ) / 10 ^ 12 ≤ wf1_I1.lo / (S22 : ℝ) := by
    have : (-23371441 : Int) * 10 ^ 10 ≤ wf1_I1.lo := of_decide_eq_true hb1_dec.1
    calc (-23371441 : ℝ) / 10 ^ 12 = (((-23371441 : Int) * 10 ^ 10 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS_eq]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h1_hi : wf1_I1.hi / (S22 : ℝ) ≤ (-23371439 : ℝ) / 10 ^ 12 := by
    have : wf1_I1.hi ≤ (-23371439 : Int) * 10 ^ 10 := of_decide_eq_true hb1_dec.2
    calc _ ≤ (((-23371439 : Int) * 10 ^ 10 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = _ := by norm_num [hS_eq]
  have h2_lo : (-2377605 : ℝ) / 10 ^ 17 ≤ wf1_I2.lo / (S22 : ℝ) := by
    have : (-2377605 : Int) * 10 ^ 5 ≤ wf1_I2.lo := of_decide_eq_true hb2_dec.1
    calc (-2377605 : ℝ) / 10 ^ 17 = (((-2377605 : Int) * 10 ^ 5 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS_eq]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h2_hi : wf1_I2.hi / (S22 : ℝ) ≤ (-2377600 : ℝ) / 10 ^ 17 := by
    have : wf1_I2.hi ≤ (-2377600 : Int) * 10 ^ 5 := of_decide_eq_true hb2_dec.2
    calc _ ≤ (((-2377600 : Int) * 10 ^ 5 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = _ := by norm_num [hS_eq]
  have h3_bd : |hP3 1 (7 / 2) - 0| ≤ 2 / 10 ^ 11 := by
    rw [sub_zero]
    calc |hP3 1 (7 / 2)| ≤ cNorm 1 * (6 / 10 ^ 11) := hP3_72_abs_le one_pos
      _ ≤ (322237602355 / 10 ^ 12) * (6 / 10 ^ 11) := mul_le_mul_of_nonneg_right hc.2 (by norm_num)
      _ ≤ 2 / 10 ^ 11 := by norm_num
  obtain ⟨_, _, hL0, hH0⟩ := hB0
  obtain ⟨_, _, hL1, hH1⟩ := hB1
  obtain ⟨_, _, hL2, hH2⟩ := hB2
  have hh0_b : |hP3 1 (1 / 2) - (-40120033882 : ℝ) / 10 ^ 12| ≤ 10 ^ (-10 : ℤ) := by
    change (if 0 ≤ wf1_I0.lo / (S22 : ℝ) - 10 ^ (-11 : ℤ) - 10 ^ (-20 : ℤ) then _ else _) ≤ _ at hL0
    change _ ≤ (if 0 ≤ wf1_I0.hi / (S22 : ℝ) + 10 ^ (-11 : ℤ) + 10 ^ (-20 : ℤ) then _ else _) at hH0
    have hl_le : (-40120033882 : ℝ) / 10 ^ 12 - 10 ^ (-10 : ℤ) ≤
        if 0 ≤ wf1_I0.lo / (S22 : ℝ) - 10 ^ (-11 : ℤ) - 10 ^ (-20 : ℤ)
        then (322237602354 / 10 ^ 12) * (1480972670 / 10 ^ 9) * (wf1_I0.lo / (S22 : ℝ) - 10 ^ (-11 : ℤ) - 10 ^ (-20 : ℤ))
        else (322237602355 / 10 ^ 12) * (1480972671 / 10 ^ 9) * (wf1_I0.lo / (S22 : ℝ) - 10 ^ (-11 : ℤ) - 10 ^ (-20 : ℤ)) := by
      split_ifs
      · exact (by norm_num : (-40120033882 : ℝ) / 10 ^ 12 - 10 ^ (-10 : ℤ) ≤
          (322237602354 / 10 ^ 12) * (1480972670 / 10 ^ 9) * ((-840694158 / 10 ^ 10) - 10 ^ (-11 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right h0_lo _) _) (by norm_num))
      · exact (by norm_num : (-40120033882 : ℝ) / 10 ^ 12 - 10 ^ (-10 : ℤ) ≤
          (322237602355 / 10 ^ 12) * (1480972671 / 10 ^ 9) * ((-840694158 / 10 ^ 10) - 10 ^ (-11 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right h0_lo _) _) (by norm_num))
    have hh : ¬ 0 ≤ wf1_I0.hi / (S22 : ℝ) + 10 ^ (-11 : ℤ) + 10 ^ (-20 : ℤ) :=
      not_le_of_gt (lt_of_le_of_lt (add_le_add (add_le_add h0_hi le_rfl) le_rfl) (by norm_num))
    rw [ite_eq_right hh] at hH0; rw [abs_le]
    have hlo' := hl_le.trans hL0
    have hhi' : hP3 1 (1 / 2) ≤ (-40120033882 : ℝ) / 10 ^ 12 + 10 ^ (-10 : ℤ) :=
      hH0.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0_hi le_rfl) le_rfl) (by norm_num)).trans (by norm_num))
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  have hh1_b : |hP3 1 (3 / 2) - (-25809826747 : ℝ) / 10 ^ 14| ≤ 10 ^ (-10 : ℤ) := by
    change (if 0 ≤ wf1_I1.lo / (S22 : ℝ) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ) then _ else _) ≤ _ at hL1
    change _ ≤ (if 0 ≤ wf1_I1.hi / (S22 : ℝ) + 10 ^ (-12 : ℤ) + 10 ^ (-20 : ℤ) then _ else _) at hH1
    have hl_le : (-25809826747 : ℝ) / 10 ^ 14 - 10 ^ (-10 : ℤ) ≤
        if 0 ≤ wf1_I1.lo / (S22 : ℝ) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ)
        then (322237602354 / 10 ^ 12) * (3427073336 / 10 ^ 8) * (wf1_I1.lo / (S22 : ℝ) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ))
        else (322237602355 / 10 ^ 12) * (3427073337 / 10 ^ 8) * (wf1_I1.lo / (S22 : ℝ) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ)) := by
      split_ifs
      · exact (by norm_num : (-25809826747 : ℝ) / 10 ^ 14 - 10 ^ (-10 : ℤ) ≤
          (322237602354 / 10 ^ 12) * (3427073336 / 10 ^ 8) * ((-23371441 / 10 ^ 12) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h1_lo le_rfl) le_rfl) (by norm_num))
      · exact (by norm_num : (-25809826747 : ℝ) / 10 ^ 14 - 10 ^ (-10 : ℤ) ≤
          (322237602355 / 10 ^ 12) * (3427073337 / 10 ^ 8) * ((-23371441 / 10 ^ 12) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h1_lo le_rfl) le_rfl) (by norm_num))
    have hh : ¬ 0 ≤ wf1_I1.hi / (S22 : ℝ) + 10 ^ (-12 : ℤ) + 10 ^ (-20 : ℤ) :=
      not_le_of_gt (lt_of_le_of_lt (add_le_add (add_le_add h1_hi le_rfl) le_rfl) (by norm_num))
    rw [ite_eq_right hh] at hH1; rw [abs_le]
    have hlo' := hl_le.trans hL1
    have hhi' : hP3 1 (3 / 2) ≤ (-25809826747 : ℝ) / 10 ^ 14 + 10 ^ (-10 : ℤ) :=
      hH1.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1_hi le_rfl) le_rfl) (by norm_num)).trans (by norm_num))
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  have hh2_b : |hP3 1 (5 / 2) - (-14060203647 : ℝ) / 10 ^ 17| ≤ 10 ^ (-11 : ℤ) := by
    change (if 0 ≤ wf1_I2.lo / (S22 : ℝ) - 10 ^ (-15 : ℤ) - 10 ^ (-20 : ℤ) then _ else _) ≤ _ at hL2
    change _ ≤ (if 0 ≤ wf1_I2.hi / (S22 : ℝ) + 10 ^ (-15 : ℤ) + 10 ^ (-20 : ℤ) then _ else _) at hH2
    have hl_le : (-14060203647 : ℝ) / 10 ^ 17 - 10 ^ (-11 : ℤ) ≤
        if 0 ≤ wf1_I2.lo / (S22 : ℝ) - 10 ^ (-15 : ℤ) - 10 ^ (-20 : ℤ)
        then (322237602354 / 10 ^ 12) * (1835169174 / 10 ^ 5) * (wf1_I2.lo / (S22 : ℝ) - 10 ^ (-15 : ℤ) - 10 ^ (-20 : ℤ))
        else (322237602355 / 10 ^ 12) * (1835169175 / 10 ^ 5) * (wf1_I2.lo / (S22 : ℝ) - 10 ^ (-15 : ℤ) - 10 ^ (-20 : ℤ)) := by
      split_ifs
      · exact (by norm_num : (-14060203647 : ℝ) / 10 ^ 17 - 10 ^ (-11 : ℤ) ≤
          (322237602354 / 10 ^ 12) * (1835169174 / 10 ^ 5) * ((-2377605 / 10 ^ 17) - 10 ^ (-15 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h2_lo le_rfl) le_rfl) (by norm_num))
      · exact (by norm_num : (-14060203647 : ℝ) / 10 ^ 17 - 10 ^ (-11 : ℤ) ≤
          (322237602355 / 10 ^ 12) * (1835169175 / 10 ^ 5) * ((-2377605 / 10 ^ 17) - 10 ^ (-15 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h2_lo le_rfl) le_rfl) (by norm_num))
    have hh : ¬ 0 ≤ wf1_I2.hi / (S22 : ℝ) + 10 ^ (-15 : ℤ) + 10 ^ (-20 : ℤ) :=
      not_le_of_gt (lt_of_le_of_lt (add_le_add (add_le_add h2_hi le_rfl) le_rfl) (by norm_num))
    rw [ite_eq_right hh] at hH2; rw [abs_le]
    have hlo' := hl_le.trans hL2
    have hhi' : hP3 1 (5 / 2) ≤ (-14060203647 : ℝ) / 10 ^ 17 + 10 ^ (-11 : ℤ) :=
      hH2.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2_hi le_rfl) le_rfl) (by norm_num)).trans (by norm_num))
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  refine WfExact_le_of_h_bounds one_pos hh0_b hh1_b hh2_b h3_bd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · calc 27 * (|(-25809826747 : ℝ) / 10 ^ 14| + 10 ^ (-10 : ℤ)) +
          125 * (|(-14060203647 : ℝ) / 10 ^ 17| + 10 ^ (-11 : ℤ)) +
          343 * (|(0 : ℝ)| + 2 / 10 ^ 11) + cNorm 1 * 10 ^ (-12 : ℤ)
        ≤ 27 * (|(-25809826747 : ℝ) / 10 ^ 14| + 10 ^ (-10 : ℤ)) +
          125 * (|(-14060203647 : ℝ) / 10 ^ 17| + 10 ^ (-11 : ℤ)) +
          343 * (|(0 : ℝ)| + 2 / 10 ^ 11) + (322237602355 / 10 ^ 12) * 10 ^ (-12 : ℤ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hc.2 (by norm_num))
      _ ≤ |(-40120033882 : ℝ) / 10 ^ 12| - 10 ^ (-10 : ℤ) := by norm_num
  · have hpi := Real.pi_gt_d20
    have hdiv : 8 / Real.pi ≤ 8 / 3.141592653589793238 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hpi])
    have hc_nn : 0 ≤ cNorm 1 := by linarith only [hc.1]
    calc _ ≤ (8 / 3.141592653589793238 : ℝ) * (|(-40120033882 : ℝ) / 10 ^ 12 + (-25809826747 : ℝ) / 10 ^ 14 / 3 +
            (-14060203647 : ℝ) / 10 ^ 17 / 5 + 0 / 7| + 10 ^ (-10 : ℤ) + 10 ^ (-10 : ℤ) / 3 +
            10 ^ (-11 : ℤ) / 5 + 2 / 10 ^ 11 / 7 + (322237602355 / 10 ^ 12) * 10 ^ (-12 : ℤ)) :=
          mul_le_mul hdiv (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc.2 (by norm_num)))
            (add_nonneg (by positivity) (mul_nonneg hc_nn (by norm_num))) (by norm_num)
      _ ≤ 10238398 / 100000000 := by norm_num

/-- **Unconditional Piece-3 `W_fine` Certificate at `λ = 0.35`:**
for ALL even `M ≥ 2`, `WfExact (35 / 100) M ≤ 29115202 / 100000000`. -/
theorem WfExact_lam035_le : ∀ M : ℕ, 2 ≤ M → Even M → WfExact (35 / 100) M ≤ 29115202 / 100000000 := by
  have hS : 0 < S22 := by decide
  have hc := cNorm_035_tight
  have he := exp_pi_x2_half_bounds
  have hG := exp_growth_062_lam035_le
  have hpi2_pos : 0 < ((ivlPi S22).mulInt 2).lo := by decide
  have hq0 := wf_quad_bounds_aux (tb := 205 / 100) (K := 28) (rhoLo := 1773 / 1000) (by norm_num) (by norm_num) (by
    have hs : (1.1687 : ℝ) ≤ Real.sqrt (1 + (2 * (62 / 100 : ℝ) / (205 / 100)) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hlin : (1773 / 1000 : ℝ) - 1.1687 ≤ 2 * (62 / 100) / (205 / 100) := by norm_num
    linarith only [hs, hlin])
  have hq1 := wf_quad_bounds_aux (tb := 120 / 100) (K := 20) (rhoLo := 2445 / 1000) (by norm_num) (by norm_num) (by
    have hs : (1.437 : ℝ) ≤ Real.sqrt (1 + (2 * (62 / 100 : ℝ) / (120 / 100)) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hlin : (2445 / 1000 : ℝ) - 1.437 ≤ 2 * (62 / 100) / (120 / 100) := by norm_num
    linarith only [hs, hlin])
  have hq2 := wf_quad_bounds_aux (tb := 80 / 100) (K := 16) (rhoLo := 3394 / 1000) (by norm_num) (by norm_num) (by
    have hs : (1.844 : ℝ) ≤ Real.sqrt (1 + (2 * (62 / 100 : ℝ) / (80 / 100)) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hlin : (3394 / 1000 : ℝ) - 1.844 ≤ 2 * (62 / 100) / (80 / 100) := by norm_num
    linarith only [hs, hlin])
  have hexp47 : Real.exp (-47 : ℝ) ≤ 10 ^ (-20 : ℤ) := by
    have h1 : Real.exp 47 ≥ 10 ^ 20 := by
      have : Real.exp 1 ≥ 2.718 := by linarith [Real.exp_one_gt_d9]
      have hp := pow_le_pow_left₀ (by norm_num) this 47
      rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; norm_num at h1 ⊢; linarith
  have hB0 := ivlEvalH_sound_hP3 hS (by decide : 1 ≤ 28) (by decide) gl28_verified
    (mExp := 8) (nExp := 10) (mSin := 5) (nSin := 7) (lam := 35 / 100) (x := 1 / 2) (tb := 205 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (Ivl.mem_ofRat hS (by decide) 35) (Ivl.mem_ofRat hS two_pos 1) (Ivl.mem_ofRat hS (by decide) 205)
    (by norm_num) hpi2_pos hc.1 hc.2 (by norm_num) he.1 he.2.1 (by norm_num)
    (quadErr := 10 ^ (-12 : ℤ)) (tailErr := 10 ^ (-20 : ℤ))
    (by
      dsimp only; have hS_eq : ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ) = (1 / 10 ^ 19 : ℝ) := by unfold S22; norm_num
      rw [hS_eq]
      have hd : 0 < 1 - (1773 / 1000 : ℝ)⁻¹ ^ 2 := by norm_num
      have hnum : (205 / 100 / 2 : ℝ) * (2 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (1773 / 1000 : ℝ)⁻¹ ^ (2 * 28)) /
          (1 - (1773 / 1000 : ℝ)⁻¹ ^ 2)) ≤ 10 ^ (-12 : ℤ) := by norm_num
      calc _ ≤ (205 / 100 / 2 : ℝ) * (2 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (1773 / 1000 : ℝ)⁻¹ ^ (2 * 28)) /
              (1 - (1773 / 1000 : ℝ)⁻¹ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul hG (by linarith [hq0.1]) (by positivity) (by norm_num)) hd hq0.2) (by norm_num)
        _ ≤ _ := hnum)
    (by
      have he4 : Real.exp (2 * (205 / 100 : ℝ)) ≥ 60 := by
        have h := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 4.1) 12
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have ha : (47 : ℝ) ≤ Real.pi * (1 / 2 : ℝ) ^ 2 * Real.exp (2 * (205 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d6]
      calc _ ≤ Real.exp (-47) / 1 := div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) one_pos (by linarith)
        _ ≤ 10 ^ (-20 : ℤ) := by simpa using hexp47)
  have hB1 := ivlEvalH_sound_hP3 hS (by decide : 1 ≤ 20) (by decide) gl20_verified
    (mExp := 8) (nExp := 10) (mSin := 5) (nSin := 7) (lam := 35 / 100) (x := 3 / 2) (tb := 120 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (Ivl.mem_ofRat hS (by decide) 35) (Ivl.mem_ofRat hS two_pos 3) (Ivl.mem_ofRat hS (by decide) 120)
    (by norm_num) hpi2_pos hc.1 hc.2 (by norm_num) he.2.2.1 he.2.2.2.1 (by norm_num)
    (quadErr := 10 ^ (-13 : ℤ)) (tailErr := 10 ^ (-20 : ℤ))
    (by
      dsimp only; have hS_eq : ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ) = (1 / 10 ^ 19 : ℝ) := by unfold S22; norm_num
      rw [hS_eq]
      have hd : 0 < 1 - (2445 / 1000 : ℝ)⁻¹ ^ 2 := by norm_num
      have hnum : (120 / 100 / 2 : ℝ) * (2 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (2445 / 1000 : ℝ)⁻¹ ^ (2 * 20)) /
          (1 - (2445 / 1000 : ℝ)⁻¹ ^ 2)) ≤ 10 ^ (-13 : ℤ) := by norm_num
      calc _ ≤ (120 / 100 / 2 : ℝ) * (2 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (2445 / 1000 : ℝ)⁻¹ ^ (2 * 20)) /
              (1 - (2445 / 1000 : ℝ)⁻¹ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul hG (by linarith [hq1.1]) (by positivity) (by norm_num)) hd hq1.2) (by norm_num)
        _ ≤ _ := hnum)
    (by
      have he2 : Real.exp (2 * (120 / 100 : ℝ)) ≥ 11 := by
        have h := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 2.4) 10
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have ha : (47 : ℝ) ≤ Real.pi * (3 / 2 : ℝ) ^ 2 * Real.exp (2 * (120 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d6]
      calc _ ≤ Real.exp (-47) / 1 := div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) one_pos (by linarith)
        _ ≤ 10 ^ (-20 : ℤ) := by simpa using hexp47)
  have hB2 := ivlEvalH_sound_hP3 hS (by decide : 1 ≤ 16) (by decide) gl16_verified
    (mExp := 8) (nExp := 10) (mSin := 5) (nSin := 7) (lam := 35 / 100) (x := 5 / 2) (tb := 80 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (Ivl.mem_ofRat hS (by decide) 35) (Ivl.mem_ofRat hS two_pos 5) (Ivl.mem_ofRat hS (by decide) 80)
    (by norm_num) hpi2_pos hc.1 hc.2 (by norm_num) he.2.2.2.2.1 he.2.2.2.2.2 (by norm_num)
    (quadErr := 10 ^ (-16 : ℤ)) (tailErr := 10 ^ (-20 : ℤ))
    (by
      dsimp only; have hS_eq : ((10 ^ 3 : Int) : ℝ) / (S22 : ℝ) = (1 / 10 ^ 19 : ℝ) := by unfold S22; norm_num
      rw [hS_eq]
      have hd : 0 < 1 - (3394 / 1000 : ℝ)⁻¹ ^ 2 := by norm_num
      have hnum : (80 / 100 / 2 : ℝ) * (2 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (3394 / 1000 : ℝ)⁻¹ ^ (2 * 16)) /
          (1 - (3394 / 1000 : ℝ)⁻¹ ^ 2)) ≤ 10 ^ (-16 : ℤ) := by norm_num
      calc _ ≤ (80 / 100 / 2 : ℝ) * (2 * (2 * (1 / 10 ^ 19) + 2 * (4 + 1 / 10 ^ 19) * (3394 / 1000 : ℝ)⁻¹ ^ (2 * 16)) /
              (1 - (3394 / 1000 : ℝ)⁻¹ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul hG (by linarith [hq2.1]) (by positivity) (by norm_num)) hd hq2.2) (by norm_num)
        _ ≤ _ := hnum)
    (by
      have he1 : Real.exp (2 * (80 / 100 : ℝ)) ≥ 4.9 := by
        have h := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 1.6) 8
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have ha : (47 : ℝ) ≤ Real.pi * (5 / 2 : ℝ) ^ 2 * Real.exp (2 * (80 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d6]
      calc _ ≤ Real.exp (-47) / 1 := div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) one_pos (by linarith)
        _ ≤ 10 ^ (-20 : ℤ) := by simpa using hexp47)
  have hb0_dec := Bool.and_eq_true _ _ |>.mp wf035_I0_box
  have hb1_dec := Bool.and_eq_true _ _ |>.mp wf035_I1_box
  have hb2_dec := Bool.and_eq_true _ _ |>.mp wf035_I2_box
  have hS_eq : (S22 : ℝ) = 10 ^ 22 := by unfold S22; norm_num
  have h0_lo : (1504387206 : ℝ) / 10 ^ 10 ≤ wf035_I0.lo / (S22 : ℝ) := by
    have : (1504387206 : Int) * 10 ^ 12 ≤ wf035_I0.lo := of_decide_eq_true hb0_dec.1
    calc (1504387206 : ℝ) / 10 ^ 10 = (((1504387206 : Int) * 10 ^ 12 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS_eq]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h0_hi : wf035_I0.hi / (S22 : ℝ) ≤ (1504387207 : ℝ) / 10 ^ 10 := by
    have : wf035_I0.hi ≤ (1504387207 : Int) * 10 ^ 12 := of_decide_eq_true hb0_dec.2
    calc _ ≤ (((1504387207 : Int) * 10 ^ 12 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = _ := by norm_num [hS_eq]
  have h1_lo : (-18150133 : ℝ) / 10 ^ 12 ≤ wf035_I1.lo / (S22 : ℝ) := by
    have : (-18150133 : Int) * 10 ^ 10 ≤ wf035_I1.lo := of_decide_eq_true hb1_dec.1
    calc (-18150133 : ℝ) / 10 ^ 12 = (((-18150133 : Int) * 10 ^ 10 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS_eq]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h1_hi : wf035_I1.hi / (S22 : ℝ) ≤ (-18150131 : ℝ) / 10 ^ 12 := by
    have : wf035_I1.hi ≤ (-18150131 : Int) * 10 ^ 10 := of_decide_eq_true hb1_dec.2
    calc _ ≤ (((-18150131 : Int) * 10 ^ 10 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = _ := by norm_num [hS_eq]
  have h2_lo : (-4358439 : ℝ) / 10 ^ 17 ≤ wf035_I2.lo / (S22 : ℝ) := by
    have : (-4358439 : Int) * 10 ^ 5 ≤ wf035_I2.lo := of_decide_eq_true hb2_dec.1
    calc (-4358439 : ℝ) / 10 ^ 17 = (((-4358439 : Int) * 10 ^ 5 : Int) : ℝ) / (S22 : ℝ) := by norm_num [hS_eq]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h2_hi : wf035_I2.hi / (S22 : ℝ) ≤ (-4358434 : ℝ) / 10 ^ 17 := by
    have : wf035_I2.hi ≤ (-4358434 : Int) * 10 ^ 5 := of_decide_eq_true hb2_dec.2
    calc _ ≤ (((-4358434 : Int) * 10 ^ 5 : Int) : ℝ) / (S22 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = _ := by norm_num [hS_eq]
  have h3_bd : |hP3 (35 / 100) (7 / 2) - 0| ≤ 4 / 10 ^ 11 := by
    rw [sub_zero]
    calc |hP3 (35 / 100) (7 / 2)| ≤ cNorm (35 / 100) * (6 / 10 ^ 11) := hP3_72_abs_le (by norm_num)
      _ ≤ (513662282992 / 10 ^ 12) * (6 / 10 ^ 11) := mul_le_mul_of_nonneg_right hc.2 (by norm_num)
      _ ≤ 4 / 10 ^ 11 := by norm_num
  obtain ⟨_, _, hL0, hH0⟩ := hB0
  obtain ⟨_, _, hL1, hH1⟩ := hB1
  obtain ⟨_, _, hL2, hH2⟩ := hB2
  have hh0_b : |hP3 (35 / 100) (1 / 2) - (114441713936 : ℝ) / 10 ^ 12| ≤ 10 ^ (-10 : ℤ) := by
    change (if 0 ≤ wf035_I0.lo / (S22 : ℝ) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ) then _ else _) ≤ _ at hL0
    change _ ≤ (if 0 ≤ wf035_I0.hi / (S22 : ℝ) + 10 ^ (-12 : ℤ) + 10 ^ (-20 : ℤ) then _ else _) at hH0
    have hl : 0 ≤ wf035_I0.lo / (S22 : ℝ) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ) :=
      (by norm_num : (0 : ℝ) ≤ (1504387206 / 10 ^ 10) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ)).trans
        (sub_le_sub_right (sub_le_sub_right h0_lo _) _)
    have hh_le :
        (if 0 ≤ wf035_I0.hi / (S22 : ℝ) + 10 ^ (-12 : ℤ) + 10 ^ (-20 : ℤ)
        then (513662282992 / 10 ^ 12) * (1480972671 / 10 ^ 9) * (wf035_I0.hi / (S22 : ℝ) + 10 ^ (-12 : ℤ) + 10 ^ (-20 : ℤ))
        else (513662282990 / 10 ^ 12) * (1480972670 / 10 ^ 9) * (wf035_I0.hi / (S22 : ℝ) + 10 ^ (-12 : ℤ) + 10 ^ (-20 : ℤ))) ≤
        (114441713936 : ℝ) / 10 ^ 12 + 10 ^ (-10 : ℤ) := by
      split_ifs
      · exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0_hi le_rfl) le_rfl) (by norm_num)).trans (by norm_num)
      · exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0_hi le_rfl) le_rfl) (by norm_num)).trans (by norm_num)
    rw [ite_eq_left hl] at hL0; rw [abs_le]
    have hlo' := (by norm_num : (114441713936 : ℝ) / 10 ^ 12 - 10 ^ (-10 : ℤ) ≤
      (513662282990 / 10 ^ 12) * (1480972670 / 10 ^ 9) * ((1504387206 / 10 ^ 10) - 10 ^ (-12 : ℤ) - 10 ^ (-20 : ℤ))).trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h0_lo le_rfl) le_rfl) (by norm_num)).trans hL0)
    have hhi' := hH0.trans hh_le
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  have hh1_b : |hP3 (35 / 100) (3 / 2) - (-31950735766 : ℝ) / 10 ^ 14| ≤ 10 ^ (-10 : ℤ) := by
    change (if 0 ≤ wf035_I1.lo / (S22 : ℝ) - 10 ^ (-13 : ℤ) - 10 ^ (-20 : ℤ) then _ else _) ≤ _ at hL1
    change _ ≤ (if 0 ≤ wf035_I1.hi / (S22 : ℝ) + 10 ^ (-13 : ℤ) + 10 ^ (-20 : ℤ) then _ else _) at hH1
    have hl_le : (-31950735766 : ℝ) / 10 ^ 14 - 10 ^ (-10 : ℤ) ≤
        if 0 ≤ wf035_I1.lo / (S22 : ℝ) - 10 ^ (-13 : ℤ) - 10 ^ (-20 : ℤ)
        then (513662282990 / 10 ^ 12) * (3427073336 / 10 ^ 8) * (wf035_I1.lo / (S22 : ℝ) - 10 ^ (-13 : ℤ) - 10 ^ (-20 : ℤ))
        else (513662282992 / 10 ^ 12) * (3427073337 / 10 ^ 8) * (wf035_I1.lo / (S22 : ℝ) - 10 ^ (-13 : ℤ) - 10 ^ (-20 : ℤ)) := by
      split_ifs
      · exact (by norm_num : (-31950735766 : ℝ) / 10 ^ 14 - 10 ^ (-10 : ℤ) ≤
          (513662282990 / 10 ^ 12) * (3427073336 / 10 ^ 8) * ((-18150133 / 10 ^ 12) - 10 ^ (-13 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h1_lo le_rfl) le_rfl) (by norm_num))
      · exact (by norm_num : (-31950735766 : ℝ) / 10 ^ 14 - 10 ^ (-10 : ℤ) ≤
          (513662282992 / 10 ^ 12) * (3427073337 / 10 ^ 8) * ((-18150133 / 10 ^ 12) - 10 ^ (-13 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h1_lo le_rfl) le_rfl) (by norm_num))
    have hh : ¬ 0 ≤ wf035_I1.hi / (S22 : ℝ) + 10 ^ (-13 : ℤ) + 10 ^ (-20 : ℤ) :=
      not_le_of_gt (lt_of_le_of_lt (add_le_add (add_le_add h1_hi le_rfl) le_rfl) (by norm_num))
    rw [ite_eq_right hh] at hH1; rw [abs_le]
    have hlo' := hl_le.trans hL1
    have hhi' : hP3 (35 / 100) (3 / 2) ≤ (-31950735766 : ℝ) / 10 ^ 14 + 10 ^ (-10 : ℤ) :=
      hH1.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1_hi le_rfl) le_rfl) (by norm_num)).trans (by norm_num))
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  have hh2_b : |hP3 (35 / 100) (5 / 2) - (-41085114945 : ℝ) / 10 ^ 17| ≤ 10 ^ (-11 : ℤ) := by
    change (if 0 ≤ wf035_I2.lo / (S22 : ℝ) - 10 ^ (-16 : ℤ) - 10 ^ (-20 : ℤ) then _ else _) ≤ _ at hL2
    change _ ≤ (if 0 ≤ wf035_I2.hi / (S22 : ℝ) + 10 ^ (-16 : ℤ) + 10 ^ (-20 : ℤ) then _ else _) at hH2
    have hl_le : (-41085114945 : ℝ) / 10 ^ 17 - 10 ^ (-11 : ℤ) ≤
        if 0 ≤ wf035_I2.lo / (S22 : ℝ) - 10 ^ (-16 : ℤ) - 10 ^ (-20 : ℤ)
        then (513662282990 / 10 ^ 12) * (1835169174 / 10 ^ 5) * (wf035_I2.lo / (S22 : ℝ) - 10 ^ (-16 : ℤ) - 10 ^ (-20 : ℤ))
        else (513662282992 / 10 ^ 12) * (1835169175 / 10 ^ 5) * (wf035_I2.lo / (S22 : ℝ) - 10 ^ (-16 : ℤ) - 10 ^ (-20 : ℤ)) := by
      split_ifs
      · exact (by norm_num : (-41085114945 : ℝ) / 10 ^ 17 - 10 ^ (-11 : ℤ) ≤
          (513662282990 / 10 ^ 12) * (1835169174 / 10 ^ 5) * ((-4358439 / 10 ^ 17) - 10 ^ (-16 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h2_lo le_rfl) le_rfl) (by norm_num))
      · exact (by norm_num : (-41085114945 : ℝ) / 10 ^ 17 - 10 ^ (-11 : ℤ) ≤
          (513662282992 / 10 ^ 12) * (1835169175 / 10 ^ 5) * ((-4358439 / 10 ^ 17) - 10 ^ (-16 : ℤ) - 10 ^ (-20 : ℤ))).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub h2_lo le_rfl) le_rfl) (by norm_num))
    have hh : ¬ 0 ≤ wf035_I2.hi / (S22 : ℝ) + 10 ^ (-16 : ℤ) + 10 ^ (-20 : ℤ) :=
      not_le_of_gt (lt_of_le_of_lt (add_le_add (add_le_add h2_hi le_rfl) le_rfl) (by norm_num))
    rw [ite_eq_right hh] at hH2; rw [abs_le]
    have hlo' := hl_le.trans hL2
    have hhi' : hP3 (35 / 100) (5 / 2) ≤ (-41085114945 : ℝ) / 10 ^ 17 + 10 ^ (-11 : ℤ) :=
      hH2.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2_hi le_rfl) le_rfl) (by norm_num)).trans (by norm_num))
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  refine WfExact_le_of_h_bounds (by norm_num) hh0_b hh1_b hh2_b h3_bd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · calc 27 * (|(-31950735766 : ℝ) / 10 ^ 14| + 10 ^ (-10 : ℤ)) +
          125 * (|(-41085114945 : ℝ) / 10 ^ 17| + 10 ^ (-11 : ℤ)) +
          343 * (|(0 : ℝ)| + 4 / 10 ^ 11) + cNorm (35 / 100) * 10 ^ (-12 : ℤ)
        ≤ 27 * (|(-31950735766 : ℝ) / 10 ^ 14| + 10 ^ (-10 : ℤ)) +
          125 * (|(-41085114945 : ℝ) / 10 ^ 17| + 10 ^ (-11 : ℤ)) +
          343 * (|(0 : ℝ)| + 4 / 10 ^ 11) + (513662282992 / 10 ^ 12) * 10 ^ (-12 : ℤ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hc.2 (by norm_num))
      _ ≤ |(114441713936 : ℝ) / 10 ^ 12| - 10 ^ (-10 : ℤ) := by norm_num
  · have hpi := Real.pi_gt_d20
    have hdiv : 8 / Real.pi ≤ 8 / 3.141592653589793238 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hpi])
    have hc_nn : 0 ≤ cNorm (35 / 100) := by linarith only [hc.1]
    calc _ ≤ (8 / 3.141592653589793238 : ℝ) * (|(114441713936 : ℝ) / 10 ^ 12 + (-31950735766 : ℝ) / 10 ^ 14 / 3 +
            (-41085114945 : ℝ) / 10 ^ 17 / 5 + 0 / 7| + 10 ^ (-10 : ℤ) + 10 ^ (-10 : ℤ) / 3 +
            10 ^ (-11 : ℤ) / 5 + 4 / 10 ^ 11 / 7 + (513662282992 / 10 ^ 12) * 10 ^ (-12 : ℤ)) :=
          mul_le_mul hdiv (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc.2 (by norm_num)))
            (add_nonneg (by positivity) (mul_nonneg hc_nn (by norm_num))) (by norm_num)
      _ ≤ 29115202 / 100000000 := by norm_num

end WinRigorousLean.CertifiedLamWeightsClosure
