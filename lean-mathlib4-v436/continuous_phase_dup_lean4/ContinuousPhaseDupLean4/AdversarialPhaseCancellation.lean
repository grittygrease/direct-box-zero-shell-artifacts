import ContinuousPhaseDupLean4.ThetaDefs
import ContinuousPhaseDupLean4.AbsoluteErrorControl
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace ContinuousPhaseDupLean4

open Matrix
open scoped BigOperators

def advX (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j => if i = j then 0 else 1 / 2

def advY (s : ℕ) (lam : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  lam • (1 : Matrix (Fin s) (Fin s) ℝ)

def advPhase (s : ℕ) (t : ℝ) : Fin s → ℝ :=
  fun _ => t

def advOmega (s : ℕ) (lam : ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  siegelOmega (advX s) (advY s lam)

def negOnePow (n : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (n : ℂ))

def fPlusTerm (t lam : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (n : ℂ) ^ 2 / 2 -
    Real.pi * (lam : ℂ) * (n : ℂ) ^ 2 +
    2 * Real.pi * Complex.I * (t : ℂ) * (n : ℂ))

def fMinusTerm (t lam : ℝ) (n : ℤ) : ℂ :=
  fPlusTerm t lam n * negOnePow n

def fPlus (t lam : ℝ) : ℂ :=
  ∑' n : ℤ, fPlusTerm t lam n

def fMinus (t lam : ℝ) : ℂ :=
  ∑' n : ℤ, fMinusTerm t lam n

def A (t lam : ℝ) : ℝ :=
  (fPlus t lam).re

def B (t lam : ℝ) : ℝ :=
  -(fPlus t lam).im

def phaseFactor (m : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 / 2)

def sqrtIter (delta : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Real.sqrt (sqrtIter delta k + delta)

lemma norm_fPlusTerm (t lam : ℝ) (n : ℤ) :
    ‖fPlusTerm t lam n‖ = Real.exp (-Real.pi * lam * (n : ℝ) ^ 2) := by
  unfold fPlusTerm
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

lemma summable_norm_fPlusTerm (t : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun n : ℤ => ‖fPlusTerm t lam n‖) := by
  have h := summable_gaussian_int (μ := lam) (a := 0) hlam
  refine h.congr fun n => ?_
  rw [norm_fPlusTerm t lam n]
  congr 1
  ring

lemma summable_fPlusTerm (t : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun n : ℤ => fPlusTerm t lam n) :=
  Summable.of_norm (summable_norm_fPlusTerm t hlam)

lemma norm_negOnePow (n : ℤ) : ‖negOnePow n‖ = 1 := by
  unfold negOnePow
  rw [Complex.norm_exp]
  have hre : (Real.pi * Complex.I * (n : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  rw [hre, Real.exp_zero]

lemma norm_fMinusTerm (t lam : ℝ) (n : ℤ) :
    ‖fMinusTerm t lam n‖ = ‖fPlusTerm t lam n‖ := by
  unfold fMinusTerm
  rw [norm_mul, norm_negOnePow, mul_one]

lemma summable_norm_fMinusTerm (t : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun n : ℤ => ‖fMinusTerm t lam n‖) := by
  have h := summable_norm_fPlusTerm t hlam
  refine h.congr fun n => ?_
  rw [norm_fMinusTerm]

lemma summable_fMinusTerm (t : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun n : ℤ => fMinusTerm t lam n) :=
  Summable.of_norm (summable_norm_fMinusTerm t hlam)

lemma summable_norm_pi_prod {s : ℕ} (g : ℤ → ℂ)
    (hg : Summable fun n : ℤ => ‖g n‖) :
    Summable fun n : Fin s → ℤ => ‖∏ i : Fin s, g (n i)‖ := by
  induction s with
  | zero => exact Summable.of_finite
  | succ s ih =>
      let e : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (s + 1) => ℤ)
      have hbase : Summable fun m : ℤ => ‖g m‖ := hg
      have htail : Summable fun m : Fin s → ℤ => ∏ i : Fin s, ‖g (m i)‖ := by
        refine ih.congr fun m => ?_
        exact norm_prod Finset.univ (fun i : Fin s => g (m i))
      have hbase_nn : ∀ m : ℤ, 0 ≤ ‖g m‖ := fun m => norm_nonneg _
      have htail_nn : ∀ m : Fin s → ℤ,
          0 ≤ ∏ i : Fin s, ‖g (m i)‖ := fun m =>
        Finset.prod_nonneg fun i _ => norm_nonneg _
      have hprod : Summable fun p : ℤ × (Fin s → ℤ) =>
          ‖g p.1‖ * ∏ i : Fin s, ‖g (p.2 i)‖ :=
        Summable.mul_of_nonneg
          (f := fun m : ℤ => ‖g m‖)
          (g := fun m : Fin s → ℤ => ∏ i : Fin s, ‖g (m i)‖)
          hbase htail hbase_nn htail_nn
      have hcomp : ((fun n : Fin (s + 1) → ℤ =>
          ‖∏ i : Fin (s + 1), g (n i)‖) ∘ e) =
          (fun p : ℤ × (Fin s → ℤ) => ‖g p.1‖ * ∏ i : Fin s, ‖g (p.2 i)‖) := by
        funext p
        have hp : e p = Fin.cons p.1 p.2 :=
          Fin.consEquiv_apply (fun _ : Fin (s + 1) => ℤ) p
        rw [Function.comp_apply, hp, Fin.prod_univ_succ, norm_mul, norm_prod]
        simp [Fin.cons_zero, Fin.cons_succ]
      have hsum : Summable (((fun n : Fin (s + 1) → ℤ =>
          ‖∏ i : Fin (s + 1), g (n i)‖) ∘ e)) := by
        rw [hcomp]
        exact hprod
      exact (Equiv.summable_iff e).mp hsum

lemma tsum_pi_prod {s : ℕ} (g : ℤ → ℂ)
    (hg : Summable fun n : ℤ => ‖g n‖) :
    (∑' n : Fin s → ℤ, ∏ i : Fin s, g (n i)) = (∑' n : ℤ, g n) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      let e : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (s + 1) => ℤ)
      rw [← e.tsum_eq (fun n : Fin (s + 1) → ℤ => ∏ i : Fin (s + 1), g (n i))]
      have hcomp : ∀ p : ℤ × (Fin s → ℤ),
          (∏ i : Fin (s + 1), g ((e p) i)) = g p.1 * ∏ i : Fin s, g (p.2 i) := by
        intro p
        have hp : e p = Fin.cons p.1 p.2 :=
          Fin.consEquiv_apply (fun _ : Fin (s + 1) => ℤ) p
        rw [hp, Fin.prod_univ_succ]
        simp [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hcomp]
      have hsumprod : Summable fun m : Fin s → ℤ =>
          ‖∏ i : Fin s, g (m i)‖ :=
        summable_norm_pi_prod g hg
      rw [← tsum_mul_tsum_of_summable_norm (g := fun m : Fin s → ℤ =>
          ∏ i : Fin s, g (m i)) hg hsumprod]
      rw [ih]
      rw [pow_succ]
      ring

lemma quadFormR_advY (s : ℕ) (lam : ℝ) (v : Fin s → ℝ) :
    quadFormR (advY s lam) v = lam * ∑ i, (v i) ^ 2 := by
  rw [advY, quadFormR_smul_matrix]
  congr 1
  unfold quadFormR bilinearR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hij
    simp [Ne.symm hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma quadFormR_advX (s : ℕ) (v : Fin s → ℝ) :
    quadFormR (advX s) v =
      (1 / 2) * ((∑ i, v i) ^ 2 - ∑ i, (v i) ^ 2) := by
  unfold quadFormR bilinearR advX
  have hterm : ∀ i j : Fin s,
      v i * (if i = j then (0 : ℝ) else 1 / 2) * v j =
        (1 / 2) * (v i * v j) -
          if i = j then (1 / 2) * (v i * v j) else 0 := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp [h]
      ring
  simp_rw [hterm]
  have hrow : ∀ i : Fin s,
      ∑ j : Fin s, ((1 / 2) * (v i * v j) -
          if i = j then (1 / 2) * (v i * v j) else 0) =
        (1 / 2) * (v i * ∑ j, v j) - (1 / 2) * (v i * v i) := by
    intro i
    rw [Finset.sum_sub_distrib]
    have hA : ∑ j : Fin s, (1 / 2) * (v i * v j) =
        (1 / 2) * (v i * ∑ j, v j) := by
      calc
        ∑ j : Fin s, (1 / 2) * (v i * v j)
            = (1 / 2) * ∑ j : Fin s, v i * v j :=
              (Finset.mul_sum Finset.univ (fun j : Fin s => v i * v j) (1 / 2)).symm
        _ = (1 / 2) * (v i * ∑ j, v j) := by
              congr 1
              exact (Finset.mul_sum Finset.univ (fun j : Fin s => v j) (v i)).symm
    have hB : ∑ j : Fin s,
        (if i = j then (1 / 2) * (v i * v j) else 0) =
          (1 / 2) * (v i * v i) := by simp
    rw [hA, hB]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin s, (1 / 2) * (v i * ∑ j, v j) =
      (1 / 2) * (∑ i, v i) * (∑ j, v j) := by
    calc
      ∑ i : Fin s, (1 / 2) * (v i * ∑ j, v j)
          = (1 / 2) * ∑ i : Fin s, v i * (∑ j, v j) :=
            (Finset.mul_sum Finset.univ
              (fun i : Fin s => v i * (∑ j, v j)) (1 / 2)).symm
      _ = (1 / 2) * ((∑ i, v i) * (∑ j, v j)) := by
            congr 1
            exact (Finset.sum_mul Finset.univ v (∑ j, v j)).symm
      _ = (1 / 2) * (∑ i, v i) * (∑ j, v j) := by ring
  have h2 : ∑ i : Fin s, (1 / 2) * (v i * v i) =
      (1 / 2) * ∑ i, (v i) ^ 2 := by
    calc
      ∑ i : Fin s, (1 / 2) * (v i * v i)
          = (1 / 2) * ∑ i : Fin s, v i * v i :=
            (Finset.mul_sum Finset.univ (fun i : Fin s => v i * v i) (1 / 2)).symm
      _ = (1 / 2) * ∑ i, (v i) ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  ring

lemma quadFormC_advOmega (s : ℕ) (lam : ℝ) (v : Fin s → ℝ) :
    quadFormC (advOmega s lam) (fun i => (v i : ℂ)) =
      ((((∑ i, v i) ^ 2 - ∑ i, (v i) ^ 2) / 2 : ℝ) : ℂ) +
        Complex.I * ((lam * ∑ i, (v i) ^ 2 : ℝ) : ℂ) := by
  unfold advOmega
  rw [quadFormC_siegelOmega_ofReal, quadFormR_advX, quadFormR_advY]
  push_cast
  ring

lemma negOnePow_zero : negOnePow 0 = 1 := by simp [negOnePow]

lemma negOnePow_add (a b : ℤ) :
    negOnePow (a + b) = negOnePow a * negOnePow b := by
  unfold negOnePow
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma negOnePow_two_mul (k : ℤ) : negOnePow (2 * k) = 1 := by
  unfold negOnePow
  have h : Real.pi * Complex.I * ((2 * k : ℤ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma negOnePow_one : negOnePow 1 = -1 := by
  unfold negOnePow
  have h : Real.pi * Complex.I * ((1 : ℤ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

lemma phaseFactor_eq (m : ℤ) :
    phaseFactor m =
      (1 + Complex.I) / 2 + (1 - Complex.I) / 2 * negOnePow m := by
  unfold phaseFactor
  rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
  · subst hk
    have hexp : Real.pi * Complex.I * ((2 * k : ℤ) : ℂ) ^ 2 / 2 =
        ((k ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I, negOnePow_two_mul]
    ring
  · subst hk
    have hexp : Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 / 2 =
        ((k ^ 2 + k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (Real.pi * Complex.I) / 2 := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    have hpi2 : Complex.exp ((Real.pi * Complex.I) / 2) = Complex.I := by
      have h : (Real.pi * Complex.I) / 2 = Real.pi / 2 * Complex.I := by ring
      rw [h, Complex.exp_pi_div_two_mul_I]
    rw [hpi2]
    have hnegval : negOnePow (2 * k + 1) = -1 := by
      rw [show (2 * k + 1 : ℤ) = 2 * k + 1 by ring, negOnePow_add,
        negOnePow_two_mul, negOnePow_one]
      ring
    rw [hnegval]
    ring

lemma negOnePow_sum {s : ℕ} (n : Fin s → ℤ) :
    negOnePow (∑ i, n i) = ∏ i, negOnePow (n i) := by
  classical
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp [negOnePow_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, negOnePow_add, ih]

lemma thetaTermC_adv_eq (s : ℕ) (t lam : ℝ) (n : Fin s → ℤ) :
    thetaTermC (0 : Fin s → ℝ) (fun _ => (t : ℂ)) (advOmega s lam) n =
      phaseFactor (∑ i : Fin s, n i) * ∏ i : Fin s, fPlusTerm t lam (n i) := by
  unfold thetaTermC phaseFactor fPlusTerm
  have hv : (fun i : Fin s => ((((n i : ℝ) + (0 : Fin s → ℝ) i : ℝ) : ℂ))) =
      (fun i : Fin s => ((n i : ℝ) : ℂ)) := by
    funext i
    simp
  rw [hv, quadFormC_advOmega, dotC_ofReal]
  have hprod : (∏ i : Fin s,
      Complex.exp (-Real.pi * Complex.I * (n i : ℂ) ^ 2 / 2 -
        Real.pi * (lam : ℂ) * (n i : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (t : ℂ) * (n i : ℂ))) =
      Complex.exp (∑ i : Fin s, (-Real.pi * Complex.I * (n i : ℂ) ^ 2 / 2 -
        Real.pi * (lam : ℂ) * (n i : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (t : ℂ) * (n i : ℂ))) := by
    rw [← Complex.exp_sum Finset.univ]
  rw [hprod, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  have hI2 : Complex.I ^ 2 = -1 := by simp
  rw [hI2]
  have hS1 : (∑ x : Fin s, ((Real.pi : ℂ) * Complex.I * (t : ℂ) * (n x : ℂ) * 2)) =
      ((Real.pi : ℂ) * Complex.I * (t : ℂ) * 2) * (∑ x, (n x : ℂ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hS2 : (∑ x : Fin s, ((Real.pi : ℂ) * Complex.I * ((n x : ℂ) ^ 2) * (-1 / 2))) =
      ((Real.pi : ℂ) * Complex.I * (-1 / 2)) * (∑ x, ((n x : ℂ) ^ 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hS3 : (∑ x : Fin s, ((n x : ℂ) * (t : ℂ))) = (∑ x, (n x : ℂ)) * (t : ℂ) := by
    rw [Finset.sum_mul]
  rw [hS1, hS2, hS3]
  ring

lemma exp_conj_star (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) :=
  (Complex.exp_conj z).symm

lemma star_fPlusTerm_eq (t lam : ℝ) (n : ℤ) :
    star (fPlusTerm t lam n) = fMinusTerm t lam (-n) := by
  unfold fPlusTerm fMinusTerm negOnePow
  simp only [fPlusTerm]
  rw [exp_conj_star, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
  · subst hk
    refine ⟨k * (2 * k + 1), ?_⟩
    simp
    ring
  · subst hk
    refine ⟨(2 * k + 1) * (k + 1), ?_⟩
    simp
    ring

theorem theta_adv_closed_form (s : ℕ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    siegelTheta 0 (advPhase s t) (advOmega s lam) =
      ((1 + Complex.I) / 2) * (fPlus t lam) ^ s +
        ((1 - Complex.I) / 2) * (fMinus t lam) ^ s := by
  have hsumP : Summable fun n : Fin s → ℤ => ∏ i, fPlusTerm t lam (n i) :=
    Summable.of_norm (summable_norm_pi_prod (fPlusTerm t lam)
      (summable_norm_fPlusTerm t hlam))
  have hsumM : Summable fun n : Fin s → ℤ => ∏ i, fMinusTerm t lam (n i) :=
    Summable.of_norm (summable_norm_pi_prod (fMinusTerm t lam)
      (summable_norm_fMinusTerm t hlam))
  have h1 : (∑' n : Fin s → ℤ, thetaTermC (0 : Fin s → ℝ) (fun _ => (t : ℂ))
      (advOmega s lam) n) =
      ∑' n : Fin s → ℤ, phaseFactor (∑ i, n i) * ∏ i, fPlusTerm t lam (n i) :=
    tsum_congr fun n => thetaTermC_adv_eq s t lam n
  unfold siegelTheta siegelThetaComplexB
  simp only [advPhase]
  rw [h1]
  calc
    (∑' n : Fin s → ℤ, phaseFactor (∑ i, n i) * ∏ i, fPlusTerm t lam (n i))
        = ∑' n : Fin s → ℤ, (((1 + Complex.I) / 2) * (∏ i, fPlusTerm t lam (n i)) +
            ((1 - Complex.I) / 2) * (∏ i, fMinusTerm t lam (n i))) := by
          refine tsum_congr fun n => ?_
          rw [phaseFactor_eq]
          have hneg : negOnePow (∑ i, n i) = ∏ i, negOnePow (n i) := negOnePow_sum n
          have hprod : ∏ i, fMinusTerm t lam (n i) =
              (∏ i, negOnePow (n i)) * ∏ i, fPlusTerm t lam (n i) := by
            unfold fMinusTerm
            rw [Finset.prod_mul_distrib, mul_comm]
          rw [hneg, hprod]
          ring_nf
    _ = ((1 + Complex.I) / 2) * (∑' n : Fin s → ℤ, ∏ i, fPlusTerm t lam (n i)) +
          ((1 - Complex.I) / 2) * (∑' n : Fin s → ℤ, ∏ i, fMinusTerm t lam (n i)) := by
          rw [Summable.tsum_add (Summable.mul_left _ hsumP) (Summable.mul_left _ hsumM)]
          rw [tsum_mul_left, tsum_mul_left]
    _ = ((1 + Complex.I) / 2) * (fPlus t lam) ^ s +
          ((1 - Complex.I) / 2) * (fMinus t lam) ^ s := by
          rw [tsum_pi_prod (fPlusTerm t lam) (summable_norm_fPlusTerm t hlam),
            tsum_pi_prod (fMinusTerm t lam) (summable_norm_fMinusTerm t hlam)]
          simp only [fPlus, fMinus]

theorem fMinus_eq_star_fPlus (t lam : ℝ) :
    fMinus t lam = star (fPlus t lam) := by
  unfold fMinus fPlus
  rw [tsum_star]
  simp_rw [star_fPlusTerm_eq]
  exact ((Equiv.neg ℤ).tsum_eq (fun n : ℤ => fMinusTerm t lam n)).symm

theorem fPlus_eq_A_sub_I_B (t lam : ℝ) :
    fPlus t lam = (A t lam : ℂ) - Complex.I * (B t lam : ℂ) := by
  apply Complex.ext <;> simp [A, B]

theorem fMinus_eq_A_add_I_B (t lam : ℝ) :
    fMinus t lam = (A t lam : ℂ) + Complex.I * (B t lam : ℂ) := by
  rw [fMinus_eq_star_fPlus]
  apply Complex.ext <;> simp [A, B]

theorem theta_adv_im_zero {s : ℕ} {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (siegelTheta 0 (advPhase s t) (advOmega s lam)).im = 0 := by
  rw [theta_adv_closed_form s hlam t, fMinus_eq_star_fPlus]
  let w : ℂ := ((1 + Complex.I) / 2) * (fPlus t lam) ^ s
  have hconj : ((1 - Complex.I) / 2) * (star (fPlus t lam)) ^ s = star w := by
    unfold w
    rw [star_mul, star_pow]
    have hc : star ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 := by
      apply Complex.ext <;> simp
    rw [hc]
    ring
  change (w + ((1 - Complex.I) / 2) * (star (fPlus t lam)) ^ s).im = 0
  rw [hconj]
  simp

theorem theta_adv_eq_re_formula {s : ℕ} {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    siegelTheta 0 (advPhase s t) (advOmega s lam) =
      (((1 + Complex.I) * (fPlus t lam) ^ s).re : ℂ) := by
  rw [theta_adv_closed_form s hlam t, fMinus_eq_star_fPlus]
  let w : ℂ := ((1 + Complex.I) / 2) * (fPlus t lam) ^ s
  have hconj : ((1 - Complex.I) / 2) * (star (fPlus t lam)) ^ s = star w := by
    unfold w
    rw [star_mul, star_pow]
    have hc : star ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 := by
      apply Complex.ext <;> simp
    rw [hc]
    ring
  change w + ((1 - Complex.I) / 2) * (star (fPlus t lam)) ^ s =
    (((1 + Complex.I) * (fPlus t lam) ^ s).re : ℂ)
  rw [hconj]
  have h2 : (2 * w.re : ℝ) = ((1 + Complex.I) * (fPlus t lam) ^ s).re := by
    simp [w, Complex.mul_re]
    ring
  rw [← h2]
  apply Complex.ext
  · simp
    ring
  · simp

theorem theta_adv_eq_re_AB {s : ℕ} {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    siegelTheta 0 (advPhase s t) (advOmega s lam) =
      (((1 + Complex.I) * ((A t lam : ℂ) - Complex.I * (B t lam : ℂ)) ^ s).re : ℂ) := by
  rw [theta_adv_eq_re_formula (s := s) hlam t, fPlus_eq_A_sub_I_B]

theorem continuous_fPlus {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun t : ℝ => fPlus t lam) := by
  have hu : Summable (fun n : ℤ => Real.exp (-Real.pi * lam * (n : ℝ) ^ 2)) := by
    have h := summable_gaussian_int (μ := lam) (a := 0) hlam
    refine h.congr fun n => ?_
    congr 1
    ring
  have hcont : ∀ n : ℤ, Continuous (fun t : ℝ => fPlusTerm t lam n) := by
    intro n
    unfold fPlusTerm
    fun_prop
  unfold fPlus
  exact continuous_tsum hcont hu (fun n t => by rw [norm_fPlusTerm])

theorem continuous_A {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun t : ℝ => A t lam) :=
  Complex.continuous_re.comp (continuous_fPlus hlam)

theorem continuous_B {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun t : ℝ => B t lam) :=
  (Complex.continuous_im.comp (continuous_fPlus hlam)).neg

theorem continuous_theta_adv {s : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun t : ℝ => siegelTheta 0 (advPhase s t) (advOmega s lam)) := by
  have hP : Continuous (fun t : ℝ => fPlus t lam) := continuous_fPlus hlam
  have hM : Continuous (fun t : ℝ => fMinus t lam) := by
    have heq : (fun t : ℝ => fMinus t lam) = fun t : ℝ => star (fPlus t lam) := by
      funext t
      exact fMinus_eq_star_fPlus t lam
    rw [heq]
    exact continuous_star.comp hP
  have hR : Continuous (fun t : ℝ =>
      ((1 + Complex.I) / 2) * (fPlus t lam) ^ s +
        ((1 - Complex.I) / 2) * (fMinus t lam) ^ s) :=
    (continuous_const.mul (hP.pow s)).add (continuous_const.mul (hM.pow s))
  exact hR.congr fun t => (theta_adv_closed_form s hlam t).symm

theorem tail_bound_sqrtC
    (hTail : ∀ t : ℝ, ‖fPlus t sqrtC - 1‖ ≤ 14 / 100) :
    ∀ t : ℝ, ‖fPlus t sqrtC - 1‖ ≤ 14 / 100 ∧ 86 / 100 ≤ A t sqrtC := by
  intro t
  refine ⟨hTail t, ?_⟩
  have h := hTail t
  unfold A
  have hre : (fPlus t sqrtC).re = 1 + (fPlus t sqrtC - 1).re := by simp
  have h1 : -(fPlus t sqrtC - 1).re ≤ ‖fPlus t sqrtC - 1‖ := by
    calc
      -(fPlus t sqrtC - 1).re ≤ |(fPlus t sqrtC - 1).re| := neg_le_abs _
      _ ≤ ‖fPlus t sqrtC - 1‖ := Complex.abs_re_le_norm _
  rw [hre]
  linarith

theorem cascading_sqrt_amplification {delta : ℝ} (hdelta : 0 < delta)
    {k : ℕ} (hk : 1 ≤ k) :
    delta ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤ sqrtIter delta k := by
  have hmain : ∀ m : ℕ,
      delta ^ ((1 : ℝ) / (2 : ℝ) ^ (m + 1)) ≤ sqrtIter delta (m + 1) := by
    intro m
    induction m with
    | zero =>
        have h : (1 : ℝ) / (2 : ℝ) ^ (0 + 1) = 1 / 2 := by norm_num
        rw [h, ← Real.sqrt_eq_rpow]
        simp [sqrtIter]
    | succ m ih =>
        calc
          delta ^ ((1 : ℝ) / (2 : ℝ) ^ (m + 1 + 1))
              = Real.sqrt (delta ^ ((1 : ℝ) / (2 : ℝ) ^ (m + 1))) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdelta.le]
                congr 1
                field_simp
                rw [pow_succ]
                ring
          _ ≤ Real.sqrt (sqrtIter delta (m + 1)) := Real.sqrt_le_sqrt ih
          _ ≤ Real.sqrt (sqrtIter delta (m + 1) + delta) :=
                Real.sqrt_le_sqrt (by linarith)
          _ = sqrtIter delta (m + 1 + 1) := rfl
  cases k with
  | zero => omega
  | succ m => exact hmain m

theorem cascading_sqrt_precision_blowup {delta : ℝ} (hdelta : 0 < delta)
    {k : ℕ} (hk : 1 ≤ k) {P : ℝ}
    (h : sqrtIter delta k < (2 : ℝ) ^ (-P)) :
    delta < (2 : ℝ) ^ (-((2 : ℝ) ^ k * P)) := by
  have hamp := cascading_sqrt_amplification hdelta hk
  have hlt : delta ^ ((1 : ℝ) / (2 : ℝ) ^ k) < (2 : ℝ) ^ (-P) :=
    lt_of_le_of_lt hamp h
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hdelta.le _) hlt
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
  have hleft : (delta ^ ((1 : ℝ) / (2 : ℝ) ^ k)) ^ ((2 : ℝ) ^ k) = delta := by
    rw [← Real.rpow_mul hdelta.le]
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [show (1 : ℝ) / (2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 by field_simp]
    exact Real.rpow_one delta
  have hright : ((2 : ℝ) ^ (-P)) ^ ((2 : ℝ) ^ k) =
      (2 : ℝ) ^ (-((2 : ℝ) ^ k * P)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rwa [hleft, hright] at hpow

/-! ## Adversarial phase polar geometry -/

lemma norm_fPlus_sub_one_le {t lam : ℝ} (hlam : sqrtC ≤ lam) :
    ‖fPlus t lam - 1‖ ≤ (14 : ℝ) / 100 := by
  have hlam0 : 0 < lam := lt_of_lt_of_le sqrtC_pos hlam
  have hsum : Summable (fun n : ℤ => fPlusTerm t lam n) := summable_fPlusTerm t hlam0
  have hsumN : Summable (fun n : ℤ => ‖fPlusTerm t lam n‖) :=
    summable_norm_fPlusTerm t hlam0
  have hf0 : fPlusTerm t lam 0 = 1 := by simp [fPlusTerm]
  have hdecomp := hsum.tsum_eq_add_tsum_ite (0 : ℤ)
  have hrewrite : fPlus t lam - 1 =
      ∑' n : ℤ, (if n = 0 then (0 : ℂ) else fPlusTerm t lam n) := by
    rw [fPlus, hdecomp, hf0]
    simp
  have hN : Summable (fun n : ℤ =>
      ‖if n = 0 then (0 : ℂ) else fPlusTerm t lam n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hsumN
    by_cases h : n = 0 <;> simp [h]
  have hsub : (∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else fPlusTerm t lam n‖) =
      ∑' n : {n : ℤ // n ≠ 0}, ‖fPlusTerm t lam n.1‖ := by
    have hind : (∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else fPlusTerm t lam n‖) =
        ∑' n : ℤ, ({n : ℤ | n ≠ 0}.indicator (fun n => ‖fPlusTerm t lam n‖)) n := by
      apply tsum_congr
      intro n
      by_cases h : n = 0 <;> simp [Set.indicator, h]
    rw [hind]
    exact (tsum_subtype (s := {n : ℤ | n ≠ 0}) (fun n => ‖fPlusTerm t lam n‖)).symm
  have hle : (∑' n : {n : ℤ // n ≠ 0}, ‖fPlusTerm t lam n.1‖) ≤
      ∑' n : {n : ℤ // n ≠ 0}, Real.exp (-Real.pi * sqrtC * (n.1 : ℝ) ^ 2) := by
    apply Summable.tsum_le_tsum
    · intro n
      rw [norm_fPlusTerm t lam n.1]
      apply Real.exp_le_exp.mpr
      have hmul : Real.pi * sqrtC * (n.1 : ℝ) ^ 2 ≤
          Real.pi * lam * (n.1 : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hlam Real.pi_pos.le
      linarith
    · exact hsumN.comp_injective Subtype.val_injective
    · exact summable_exp_neg_pi_sqrtC.comp_injective Subtype.val_injective
  calc
    ‖fPlus t lam - 1‖
        = ‖∑' n : ℤ, (if n = 0 then (0 : ℂ) else fPlusTerm t lam n)‖ := by
            rw [hrewrite]
    _ ≤ ∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else fPlusTerm t lam n‖ :=
          norm_tsum_le_tsum_norm hN
    _ = ∑' n : {n : ℤ // n ≠ 0}, ‖fPlusTerm t lam n.1‖ := hsub
    _ ≤ ∑' n : {n : ℤ // n ≠ 0}, Real.exp (-Real.pi * sqrtC * (n.1 : ℝ) ^ 2) := hle
    _ ≤ (14 : ℝ) / 100 := tsum_nonzero_exp_neg_pi_sqrtC_le

lemma A_pos_of_lam_ge_sqrtC {t lam : ℝ} (hlam : sqrtC ≤ lam) :
    (1 : ℝ) / 2 < A t lam := by
  have h := norm_fPlus_sub_one_le (t := t) hlam
  have hre : A t lam - 1 = (fPlus t lam - 1).re := by
    rw [fPlus_eq_A_sub_I_B]
    simp [Complex.mul_re]
  have hle : -(fPlus t lam - 1).re ≤ ‖fPlus t lam - 1‖ := by
    calc
      -(fPlus t lam - 1).re ≤ |(fPlus t lam - 1).re| := neg_le_abs _
      _ ≤ ‖fPlus t lam - 1‖ := Complex.abs_re_le_norm _
  linarith

lemma A_le_of_lam_ge_sqrtC {t lam : ℝ} (hlam : sqrtC ≤ lam) :
    A t lam ≤ (114 : ℝ) / 100 := by
  have h := norm_fPlus_sub_one_le (t := t) hlam
  have hre : A t lam - 1 = (fPlus t lam - 1).re := by
    rw [fPlus_eq_A_sub_I_B]
    simp [Complex.mul_re]
  have hle : (fPlus t lam - 1).re ≤ ‖fPlus t lam - 1‖ := by
    calc
      (fPlus t lam - 1).re ≤ |(fPlus t lam - 1).re| := le_abs_self _
      _ ≤ ‖fPlus t lam - 1‖ := Complex.abs_re_le_norm _
  linarith

lemma norm_fPlus_le_57_50 {t lam : ℝ} (hlam : sqrtC ≤ lam) :
    ‖fPlus t lam‖ ≤ (57 : ℝ) / 50 := by
  have h := norm_fPlus_sub_one_le (t := t) hlam
  have h1 : fPlus t lam = 1 + (fPlus t lam - 1) := by ring
  calc
    ‖fPlus t lam‖ = ‖(1 : ℂ) + (fPlus t lam - 1)‖ := by
      conv_lhs => rw [h1]
    _ ≤ ‖(1 : ℂ)‖ + ‖fPlus t lam - 1‖ := norm_add_le _ _
    _ ≤ 1 + (14 : ℝ) / 100 := by
          simp only [norm_one]
          linarith
    _ = (57 : ℝ) / 50 := by norm_num

lemma sqrt_AB_eq_norm_fPlus (t lam : ℝ) :
    Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) = ‖fPlus t lam‖ := by
  have hsq : ‖fPlus t lam‖ ^ 2 = (A t lam) ^ 2 + (B t lam) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (fPlus t lam).re = A t lam := by
      rw [fPlus_eq_A_sub_I_B]
      simp
    have him : (fPlus t lam).im = -B t lam := by
      rw [fPlus_eq_A_sub_I_B]
      simp
    rw [hre, him]
    ring
  calc
    Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) = Real.sqrt (‖fPlus t lam‖ ^ 2) := by rw [hsq]
    _ = ‖fPlus t lam‖ := Real.sqrt_sq (norm_nonneg _)

lemma fPlusTerm_zero_even (lam : ℝ) (k : ℤ) :
    fPlusTerm 0 lam (2 * k) =
      ((Real.exp (-Real.pi * lam * (((2 * k : ℤ) : ℝ) ^ 2)) : ℝ) : ℂ) := by
  unfold fPlusTerm
  have hexp : -Real.pi * Complex.I * ((2 * k : ℤ) : ℂ) ^ 2 / 2 -
        Real.pi * (lam : ℂ) * ((2 * k : ℤ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (0 : ℝ) * ((2 * k : ℤ) : ℂ) =
      ((-k ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((-Real.pi * lam * (((2 * k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    Complex.ofReal_exp]

lemma fPlusTerm_zero_odd (lam : ℝ) (k : ℤ) :
    fPlusTerm 0 lam (2 * k + 1) =
      -Complex.I * ((Real.exp (-Real.pi * lam * (((2 * k + 1 : ℤ) : ℝ) ^ 2)) : ℝ) : ℂ) := by
  unfold fPlusTerm
  have hexp : -Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 / 2 -
        Real.pi * (lam : ℂ) * ((2 * k + 1 : ℤ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (0 : ℝ) * ((2 * k + 1 : ℤ) : ℂ) =
      ((-(k ^ 2 + k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((-Real.pi * lam * (((2 * k + 1 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) +
        (-(Real.pi : ℂ) / 2 * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    one_mul, Complex.ofReal_exp, Complex.exp_neg_pi_div_two_mul_I]
  ring

lemma fPlusTerm_zero_im_nonpos (lam : ℝ) (n : ℤ) :
    (fPlusTerm 0 lam n).im ≤ 0 := by
  rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
  · subst hk
    rw [fPlusTerm_zero_even]
    simp only [Complex.ofReal_im]
    norm_num
  · subst hk
    rw [fPlusTerm_zero_odd]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith [Real.exp_pos (-Real.pi * lam * (((2 * k + 1 : ℤ) : ℝ) ^ 2))]

lemma fPlusTerm_zero_neg (lam : ℝ) (n : ℤ) :
    fPlusTerm 0 lam (-n) = fPlusTerm 0 lam n := by
  unfold fPlusTerm
  have hcast : ((-n : ℤ) : ℂ) = -((n : ℤ) : ℂ) := by push_cast; ring
  rw [hcast]
  congr 1
  push_cast
  ring

lemma B_zero_ge {lam : ℝ} (hlam : 0 < lam) :
    2 * Real.exp (-Real.pi * lam) ≤ B 0 lam := by
  let f : ℤ → ℂ := fun n => fPlusTerm 0 lam n
  have hEven : Function.Even f := fPlusTerm_zero_neg lam
  have hsum : Summable f := summable_fPlusTerm (t := 0) hlam
  have hsumN : Summable (fun n : ℤ => ‖f n‖) := summable_norm_fPlusTerm (t := 0) hlam
  have htsum := tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hsum
  have hSumP : Summable (fun p : ℕ+ => f (p : ℤ)) := by
    refine hsum.comp_injective ?_
    intro a b h
    exact Subtype.ext (Int.ofNat.inj h)
  have hImP : (∑' p : ℕ+, f (p : ℤ)).im = ∑' p : ℕ+, (f (p : ℤ)).im :=
    Complex.im_tsum hSumP
  have hImTsum : (∑' n : ℤ, f n).im = ∑' n : ℤ, (f n).im := Complex.im_tsum hsum
  have hf0 : f 0 = 1 := by simp [f, fPlusTerm]
  have hR : (f 0 + (2 : ℕ) • ∑' p : ℕ+, f (p : ℤ)).im =
      2 * ∑' p : ℕ+, (f (p : ℤ)).im := by
    have h2 : ((2 : ℕ) • (∑' p : ℕ+, f (p : ℤ))).im =
        2 * (∑' p : ℕ+, f (p : ℤ)).im := by
      rw [two_nsmul, Complex.add_im, hImP]
      ring
    rw [Complex.add_im, hf0, Complex.one_im, zero_add, h2, hImP]
  have him := congrArg Complex.im htsum
  rw [hImTsum, hR] at him
  let g : ℕ → ℝ := fun k => (f ((k + 1 : ℕ) : ℤ)).im
  have hPsum : (∑' p : ℕ+, (f (p : ℤ)).im) = ∑' k : ℕ, g k := by
    simpa [g] using (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (f ((n : ℕ) : ℤ)).im))
  rw [hPsum] at him
  have hNat : Summable (fun n : ℕ => f (n : ℤ)) :=
    hsum.comp_injective (fun a b h => Int.ofNat.inj h)
  have hNatN : Summable (fun n : ℕ => ‖f (n : ℤ)‖) :=
    hsumN.comp_injective (fun a b h => Int.ofNat.inj h)
  have hshiftN : Summable (fun k : ℕ => ‖f ((k + 1 : ℕ) : ℤ)‖) := by
    simpa using (summable_nat_add_iff 1).mpr hNatN
  have hgAbs : Summable (fun k : ℕ => |(f ((k + 1 : ℕ) : ℤ)).im|) := by
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hshiftN
    exact Complex.abs_im_le_norm _
  have hgN : Summable (fun k : ℕ => ‖g k‖) := by
    simpa [g, Real.norm_eq_abs] using hgAbs
  have hg : Summable g := Summable.of_norm hgN
  have hg_nonpos : ∀ k : ℕ, g k ≤ 0 := by
    intro k
    exact fPlusTerm_zero_im_nonpos lam (((k + 1 : ℕ) : ℤ))
  have hg0 : g 0 = -Real.exp (-Real.pi * lam) := by
    have h1 : g 0 = (fPlusTerm 0 lam (2 * (0 : ℤ) + 1)).im := by
      simp [g, f]
    rw [h1, fPlusTerm_zero_odd]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hshift_g : Summable (fun k : ℕ => g (k + 1)) := by
    simpa using (summable_nat_add_iff 1).mpr hg
  have hshift_nonpos : (∑' k : ℕ, g (k + 1)) ≤ 0 := by
    have h := Summable.tsum_le_tsum (fun k : ℕ => hg_nonpos (k + 1)) hshift_g
      (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    simpa using h
  have hsplit : (∑' k : ℕ, g k) = g 0 + ∑' k : ℕ, g (k + 1) := hg.tsum_eq_zero_add
  have hsum_le : (∑' k : ℕ, g k) ≤ g 0 := by
    rw [hsplit]
    linarith
  have him_le : (fPlus 0 lam).im ≤ -2 * Real.exp (-Real.pi * lam) := by
    change (∑' n : ℤ, f n).im ≤ -2 * Real.exp (-Real.pi * lam)
    rw [hImTsum, him]
    have hle := hsum_le
    rw [hg0] at hle
    linarith
  unfold B
  linarith

lemma B_pos_zero {lam : ℝ} (hlam : 0 < lam) : 0 < B 0 lam := by
  have h := B_zero_ge hlam
  have hpos : (0 : ℝ) < 2 * Real.exp (-Real.pi * lam) := by positivity
  linarith

lemma fPlusTerm_half_eq_fMinusTerm_zero (lam : ℝ) (n : ℤ) :
    fPlusTerm (1 / 2) lam n = fMinusTerm 0 lam n := by
  simp only [fPlusTerm, fMinusTerm, negOnePow]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma fPlus_half_eq_star (lam : ℝ) :
    fPlus (1 / 2) lam = star (fPlus 0 lam) := by
  have hterm : fPlus (1 / 2) lam = fMinus 0 lam := by
    unfold fPlus fMinus
    apply tsum_congr
    intro n
    exact fPlusTerm_half_eq_fMinusTerm_zero lam n
  rw [hterm, fMinus_eq_star_fPlus]

lemma A_half_eq (lam : ℝ) : A (1 / 2) lam = A 0 lam := by
  unfold A
  rw [fPlus_half_eq_star]
  simp

lemma B_half_eq_neg (lam : ℝ) : B (1 / 2) lam = -B 0 lam := by
  unfold B
  rw [fPlus_half_eq_star]
  simp

def thetaAngle (t lam : ℝ) : ℝ := Real.arctan (B t lam / A t lam)

lemma thetaAngle_zero_pos {lam : ℝ} (hlam : sqrtC ≤ lam) :
    0 < thetaAngle 0 lam := by
  unfold thetaAngle
  rw [Real.arctan_pos]
  have hA : 0 < A 0 lam := by
    have h := A_pos_of_lam_ge_sqrtC (t := 0) hlam
    linarith
  have hB : 0 < B 0 lam := B_pos_zero (lt_of_lt_of_le sqrtC_pos hlam)
  exact div_pos hB hA

lemma thetaAngle_half_eq_neg {lam : ℝ} (hlam : sqrtC ≤ lam) :
    thetaAngle (1 / 2) lam = -thetaAngle 0 lam := by
  have hA0 : A 0 lam ≠ 0 := by
    have h := A_pos_of_lam_ge_sqrtC (t := 0) hlam
    linarith
  unfold thetaAngle
  rw [B_half_eq_neg, A_half_eq, neg_div, Real.arctan_neg]

lemma continuous_thetaAngle {lam : ℝ} (hlam : sqrtC ≤ lam) :
    Continuous (fun t : ℝ => thetaAngle t lam) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le sqrtC_pos hlam
  have hA : Continuous (fun t : ℝ => A t lam) := continuous_A hlam0
  have hB : Continuous (fun t : ℝ => B t lam) := continuous_B hlam0
  have hAne : ∀ t : ℝ, A t lam ≠ 0 := by
    intro t
    have h := A_pos_of_lam_ge_sqrtC (t := t) hlam
    linarith
  have hdiv : Continuous (fun t : ℝ => B t lam / A t lam) :=
    hB.div hA hAne
  exact Real.continuous_arctan.comp hdiv

lemma exp_polar_of_pos {t lam : ℝ} (hA : 0 < A t lam) :
    (A t lam : ℂ) - Complex.I * (B t lam : ℂ) =
      ((Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (thetaAngle t lam : ℂ)) := by
  set r : ℝ := Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) with hrdef
  set θ : ℝ := thetaAngle t lam with hθdef
  have hsumpos : 0 < (A t lam) ^ 2 + (B t lam) ^ 2 := by
    have hA2 : 0 < (A t lam) ^ 2 := pow_pos hA 2
    nlinarith [sq_nonneg (B t lam)]
  have hrpos : 0 < r := Real.sqrt_pos.mpr hsumpos
  have hsq : 1 + (B t lam / A t lam) ^ 2 =
      ((A t lam) ^ 2 + (B t lam) ^ 2) / (A t lam) ^ 2 := by
    field_simp [ne_of_gt hA]
  have hsqrt : Real.sqrt (1 + (B t lam / A t lam) ^ 2) = r / A t lam := by
    rw [hsq, Real.sqrt_div (le_of_lt hsumpos), Real.sqrt_sq (le_of_lt hA)]
  have hcos : Real.cos θ = A t lam / r := by
    rw [hθdef, thetaAngle, Real.cos_arctan, hsqrt]
    field_simp [ne_of_gt hrpos, ne_of_gt hA]
  have hsin : Real.sin θ = B t lam / r := by
    rw [hθdef, thetaAngle, Real.sin_arctan, hsqrt]
    field_simp [ne_of_gt hrpos, ne_of_gt hA]
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg]
    ring
  rw [hexp]
  apply Complex.ext
  · simp [Complex.mul_re, hcos, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    field_simp [ne_of_gt hrpos]
  · simp [Complex.mul_im, hsin, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    field_simp [ne_of_gt hrpos]

lemma one_add_I_eq_sqrt_two_exp :
    (1 : ℂ) + Complex.I =
      (Real.sqrt 2 : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> field_simp [hsqrt2] <;> nlinarith

theorem theta_adv_polar_formula (s : ℕ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ)
    (hA : 0 < A t lam) :
    (siegelTheta 0 (advPhase s t) (advOmega s lam)).re =
      Real.sqrt 2 * (Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2)) ^ s *
        Real.cos (Real.pi / 4 - s * thetaAngle t lam) := by
  set r : ℝ := Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) with hrdef
  set θ : ℝ := thetaAngle t lam with hθdef
  have hexp_pow : (Complex.exp (-Complex.I * (θ : ℂ))) ^ s =
      Complex.exp (((-(s * θ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcomplex : (1 + Complex.I) *
        (((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ s) =
      ((Real.sqrt 2 * r ^ s : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 4 - s * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, hexp_pow, one_add_I_eq_sqrt_two_exp, ← Complex.ofReal_pow]
    calc
      (Real.sqrt 2 : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          ((↑(r ^ s) : ℂ) * Complex.exp (((-(s * θ) : ℝ) : ℂ) * Complex.I))
          = ((Real.sqrt 2 * r ^ s : ℝ) : ℂ) *
              (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-(s * θ) : ℝ) : ℂ) * Complex.I)) := by
              simp only [Complex.ofReal_mul]
              ring
      _ = ((Real.sqrt 2 * r ^ s : ℝ) : ℂ) *
            Complex.exp ((((Real.pi / 4 : ℝ) : ℂ) * Complex.I) +
              (((-(s * θ) : ℝ) : ℂ) * Complex.I)) := by
              rw [← Complex.exp_add]
      _ = ((Real.sqrt 2 * r ^ s : ℝ) : ℂ) *
            Complex.exp (((Real.pi / 4 - s * θ : ℝ) : ℂ) * Complex.I) := by
              congr 1
              push_cast
              ring
  have hre : ((((Real.sqrt 2 * r ^ s : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 4 - s * θ : ℝ) : ℂ) * Complex.I))).re =
      Real.sqrt 2 * r ^ s * Real.cos (Real.pi / 4 - s * θ) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hTheta : (siegelTheta 0 (advPhase s t) (advOmega s lam)).re =
      ((1 + Complex.I) *
        (((A t lam : ℂ) - Complex.I * (B t lam : ℂ)) ^ s)).re := by
    rw [theta_adv_eq_re_AB (s := s) hlam t]
    simp
  rw [hTheta, exp_polar_of_pos hA, hcomplex]
  exact hre

lemma sqrtC_lt_87 : sqrtC < (87 : ℝ) / 100 := by
  unfold sqrtC
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < (87 : ℝ) / 100)]
  unfold cConst
  norm_num

lemma pi_mul_sqrtC_lt_275 : Real.pi * sqrtC < (275 : ℝ) / 100 := by
  have hpi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  calc
    Real.pi * sqrtC < ((315 : ℝ) / 100) * sqrtC :=
      mul_lt_mul_of_pos_right hpi sqrtC_pos
    _ < ((315 : ℝ) / 100) * ((87 : ℝ) / 100) :=
      mul_lt_mul_of_pos_left sqrtC_lt_87 (by norm_num)
    _ = (27405 : ℝ) / 10000 := by norm_num
    _ < (275 : ℝ) / 100 := by norm_num

lemma exp_11_4_lt_16 : Real.exp ((11 : ℝ) / 4) < 16 := by
  have h1 : Real.exp 1 < (27183 : ℝ) / 10000 := by
    linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 < ((27183 : ℝ) / 10000) ^ 3 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hpow]
    exact pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h3num : ((27183 : ℝ) / 10000) ^ 3 < (20086 : ℝ) / 1000 := by norm_num
  have h4 : ((41 : ℝ) / 32) ≤ Real.exp ((1 : ℝ) / 4) := by
    have h := Real.sum_le_exp_of_nonneg (x := ((1 : ℝ) / 4)) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at h ⊢
    exact h
  have hdiv : Real.exp ((11 : ℝ) / 4) = Real.exp 3 / Real.exp ((1 : ℝ) / 4) := by
    rw [show ((11 : ℝ) / 4) = 3 - (1 : ℝ) / 4 by norm_num, Real.exp_sub]
  rw [hdiv, div_lt_iff₀ (Real.exp_pos ((1 : ℝ) / 4))]
  have hmul : (16 : ℝ) * ((41 : ℝ) / 32) ≤ 16 * Real.exp ((1 : ℝ) / 4) :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hval : (16 : ℝ) * ((41 : ℝ) / 32) = (41 : ℝ) / 2 := by norm_num
  linarith

lemma exp_neg_11_4_gt_inv16 : (1 : ℝ) / 16 < Real.exp (-((11 : ℝ) / 4)) := by
  have hpos : (0 : ℝ) < Real.exp ((11 : ℝ) / 4) := Real.exp_pos _
  have hinv : (1 : ℝ) / 16 < (Real.exp ((11 : ℝ) / 4))⁻¹ := by
    rw [show (1 : ℝ) / 16 = ((16 : ℝ))⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 16) hpos).mpr exp_11_4_lt_16
  simpa [Real.exp_neg] using hinv

lemma exp_neg_pi_sqrtC_gt_inv16 : (1 : ℝ) / 16 < Real.exp (-Real.pi * sqrtC) := by
  have he : Real.exp (-((11 : ℝ) / 4)) < Real.exp (-Real.pi * sqrtC) := by
    apply Real.exp_lt_exp.mpr
    have := pi_mul_sqrtC_lt_275
    linarith
  exact lt_trans exp_neg_11_4_gt_inv16 he

lemma B_zero_ge_one_eighth : (1 : ℝ) / 8 ≤ B 0 sqrtC := by
  have h := B_zero_ge sqrtC_pos
  have hq := exp_neg_pi_sqrtC_gt_inv16
  linarith

lemma one_tenth_lt_B_over_A : (1 : ℝ) / 10 < B 0 sqrtC / A 0 sqrtC := by
  have hB := B_zero_ge_one_eighth
  have hAup := A_le_of_lam_ge_sqrtC (t := 0) (le_refl sqrtC)
  have hAp : 0 < A 0 sqrtC := by
    have h := A_pos_of_lam_ge_sqrtC (t := 0) (le_refl sqrtC)
    linarith
  rw [lt_div_iff₀ hAp]
  nlinarith

lemma tan_pi_div_32_lt_one_tenth : Real.tan (Real.pi / 32) < (1 : ℝ) / 10 := by
  have hpi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hα_nonneg : 0 ≤ Real.pi / 32 := by positivity
  have hα_lt : Real.pi / 32 < (99 : ℝ) / 1000 := by
    calc
      Real.pi / 32 < ((315 : ℝ) / 100) / 32 :=
        div_lt_div_of_pos_right hpi (by norm_num)
      _ = (315 : ℝ) / 3200 := by norm_num
      _ < (99 : ℝ) / 1000 := by norm_num
  have hsin : Real.sin (Real.pi / 32) < (99 : ℝ) / 1000 :=
    lt_of_le_of_lt (Real.sin_le hα_nonneg) hα_lt
  have hcos_low : (995 : ℝ) / 1000 < Real.cos (Real.pi / 32) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 32)
    have hsq : (Real.pi / 32) ^ 2 < ((99 : ℝ) / 1000) ^ 2 :=
      pow_lt_pow_left₀ hα_lt hα_nonneg (by norm_num)
    have hnum : (1 : ℝ) - ((99 : ℝ) / 1000) ^ 2 / 2 > (995 : ℝ) / 1000 := by norm_num
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / 32) := by linarith
  rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
  have h2 : ((99 : ℝ) / 1000) < (1 : ℝ) / 10 * Real.cos (Real.pi / 32) := by
    nlinarith [hcos_low]
  linarith

lemma pi_div_32_lt_thetaAngle_zero_sqrtC :
    Real.pi / 32 < thetaAngle 0 sqrtC := by
  have htan := tan_pi_div_32_lt_one_tenth
  have hratio := one_tenth_lt_B_over_A
  have hlt := Real.arctan_lt_arctan_iff.mpr (lt_trans htan hratio)
  have hα1 : -(Real.pi / 2) < Real.pi / 32 := by linarith [Real.pi_pos]
  have hα2 : Real.pi / 32 < Real.pi / 2 := by linarith [Real.pi_pos]
  rwa [Real.arctan_tan hα1 hα2] at hlt

theorem exists_exact_theta_zero_of_angle {s : ℕ} (hs : 1 ≤ s) {lam : ℝ}
    (hlam : sqrtC ≤ lam) (hangle : Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 lam) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) (1 / 2),
      thetaAngle tStar lam = -(Real.pi / (4 * (s : ℝ))) ∧
      siegelTheta 0 (advPhase s tStar) (advOmega s lam) = 0 := by
  have hsR : (0 : ℝ) < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hs)
  have hlam0 : 0 < lam := lt_of_lt_of_le sqrtC_pos hlam
  have hcont : Continuous (fun t : ℝ => thetaAngle t lam) := continuous_thetaAngle hlam
  have hθ0 : 0 < thetaAngle 0 lam := thetaAngle_zero_pos hlam
  have hmem : -(Real.pi / (4 * (s : ℝ))) ∈
      Set.Icc (thetaAngle (1 / 2) lam) (thetaAngle 0 lam) := by
    constructor
    · rw [thetaAngle_half_eq_neg hlam]
      linarith
    · have hπpos : 0 ≤ Real.pi / (4 * (s : ℝ)) := by positivity
      linarith
  have hsub := intermediate_value_Icc' (a := (0 : ℝ)) (b := (1 / 2))
    (by norm_num) hcont.continuousOn
  rcases hsub hmem with ⟨tStar, ht_mem, ht_eq⟩
  have ht_eq' : thetaAngle tStar lam = -(Real.pi / (4 * (s : ℝ))) := ht_eq
  have hA : 0 < A tStar lam := by
    have h := A_pos_of_lam_ge_sqrtC (t := tStar) hlam
    linarith
  have hcos0 : Real.cos (Real.pi / 4 - (s : ℝ) * thetaAngle tStar lam) = 0 := by
    rw [ht_eq']
    have hsne : (s : ℝ) ≠ 0 := ne_of_gt hsR
    have harg : Real.pi / 4 - (s : ℝ) * (-(Real.pi / (4 * (s : ℝ)))) = Real.pi / 2 := by
      field_simp [hsne]
      ring
    rw [harg, Real.cos_pi_div_two]
  have hre0 : (siegelTheta 0 (advPhase s tStar) (advOmega s lam)).re = 0 := by
    rw [theta_adv_polar_formula s hlam0 tStar hA, hcos0, mul_zero]
  refine ⟨tStar, ht_mem, ht_eq', ?_⟩
  apply Complex.ext
  · simpa using hre0
  · simpa using theta_adv_im_zero (s := s) hlam0 tStar

theorem exists_arbitrarily_small_nonzero_theta_of_angle {s : ℕ} (hs : 1 ≤ s)
    {lam : ℝ} (hlam : sqrtC ≤ lam)
    (hangle : Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 lam)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 < ‖siegelTheta 0 (advPhase s t) (advOmega s lam)‖ ∧
      ‖siegelTheta 0 (advPhase s t) (advOmega s lam)‖ < ε := by
  have hsR : (0 : ℝ) < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hs)
  have hlam0 : 0 < lam := lt_of_lt_of_le sqrtC_pos hlam
  have hθ0 : 0 < thetaAngle 0 lam := thetaAngle_zero_pos hlam
  have hcont : Continuous (fun t : ℝ => thetaAngle t lam) := continuous_thetaAngle hlam
  let C : ℝ := Real.sqrt 2 * ((57 : ℝ) / 50) ^ s * (s : ℝ)
  have hCpos : 0 < C := by
    have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : 0 < ((57 : ℝ) / 50) ^ s := pow_pos (by norm_num) s
    exact mul_pos (mul_pos h1 h2) hsR
  let δ : ℝ := min (Real.pi / (8 * (s : ℝ))) (ε / (2 * C))
  have hδpos : 0 < δ := by
    have h1 : 0 < Real.pi / (8 * (s : ℝ)) := div_pos Real.pi_pos (by positivity)
    have h2 : 0 < ε / (2 * C) := div_pos hε (by positivity)
    exact lt_min h1 h2
  have hδle1 : δ ≤ Real.pi / (8 * (s : ℝ)) := min_le_left _ _
  have hδle2 : δ ≤ ε / (2 * C) := min_le_right _ _
  have hδlt : δ < Real.pi / (4 * (s : ℝ)) := by
    have hhalf : Real.pi / (8 * (s : ℝ)) = (Real.pi / (4 * (s : ℝ))) / 2 := by
      field_simp
      ring
    have hpos : 0 < Real.pi / (4 * (s : ℝ)) := div_pos Real.pi_pos (by positivity)
    linarith
  let c : ℝ := -(Real.pi / (4 * (s : ℝ))) + δ
  have hc_mem : c ∈ Set.Icc (thetaAngle (1 / 2) lam) (thetaAngle 0 lam) := by
    constructor
    · rw [thetaAngle_half_eq_neg hlam]
      have hπpos : 0 ≤ Real.pi / (4 * (s : ℝ)) :=
        le_of_lt (div_pos Real.pi_pos (by positivity))
      dsimp [c]
      linarith
    · have hc_lt_zero : c < 0 := by
        have hπpos : 0 < Real.pi / (4 * (s : ℝ)) := div_pos Real.pi_pos (by positivity)
        dsimp [c]
        linarith
      linarith
  have hsub := intermediate_value_Icc' (a := (0 : ℝ)) (b := (1 / 2))
    (by norm_num) hcont.continuousOn
  rcases hsub hc_mem with ⟨t, ht_mem, ht_eq⟩
  have ht_eq' : thetaAngle t lam = c := ht_eq
  have hA : 0 < A t lam := by
    have h := A_pos_of_lam_ge_sqrtC (t := t) hlam
    linarith
  have harg_eq : Real.pi / 4 - (s : ℝ) * thetaAngle t lam = Real.pi / 2 - (s : ℝ) * δ := by
    rw [ht_eq']
    have hsne : (s : ℝ) ≠ 0 := ne_of_gt hsR
    dsimp [c]
    field_simp [hsne]
    ring
  have hsδpos : 0 < (s : ℝ) * δ := mul_pos hsR hδpos
  have hsδ_lt_pi : (s : ℝ) * δ < Real.pi := by
    have h1 : (s : ℝ) * δ ≤ (s : ℝ) * (Real.pi / (8 * (s : ℝ))) :=
      mul_le_mul_of_nonneg_left hδle1 hsR.le
    have h2 : (s : ℝ) * (Real.pi / (8 * (s : ℝ))) = Real.pi / 8 := by
      field_simp [ne_of_gt hsR]
    have hpi : Real.pi / 8 < Real.pi := by linarith [Real.pi_pos]
    linarith
  have hsin_pos : 0 < Real.sin ((s : ℝ) * δ) :=
    Real.sin_pos_of_pos_of_lt_pi hsδpos hsδ_lt_pi
  have hsin_le : Real.sin ((s : ℝ) * δ) ≤ (s : ℝ) * δ :=
    Real.sin_le hsδpos.le
  have hre_pos : 0 < (siegelTheta 0 (advPhase s t) (advOmega s lam)).re := by
    rw [theta_adv_polar_formula s hlam0 t hA, harg_eq, Real.cos_pi_div_two_sub]
    have hrpos : 0 < Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) := by
      have hsumpos : 0 < (A t lam) ^ 2 + (B t lam) ^ 2 := by
        have hA2 : 0 < (A t lam) ^ 2 := pow_pos hA 2
        nlinarith [sq_nonneg (B t lam)]
      exact Real.sqrt_pos.mpr hsumpos
    have hrpow : 0 < (Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2)) ^ s := pow_pos hrpos s
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact mul_pos (mul_pos hsqrt2 hrpow) hsin_pos
  have hre_lt : (siegelTheta 0 (advPhase s t) (advOmega s lam)).re < ε := by
    rw [theta_adv_polar_formula s hlam0 t hA, harg_eq, Real.cos_pi_div_two_sub]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hr_le : Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) ≤ (57 : ℝ) / 50 := by
      rw [sqrt_AB_eq_norm_fPlus]
      exact norm_fPlus_le_57_50 hlam
    have hr_nonneg : 0 ≤ Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2) := Real.sqrt_nonneg _
    have hrpow_le : (Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2)) ^ s ≤ ((57 : ℝ) / 50) ^ s :=
      pow_le_pow_left₀ hr_nonneg hr_le s
    have hsin_nonneg : 0 ≤ Real.sin ((s : ℝ) * δ) := le_of_lt hsin_pos
    calc
      Real.sqrt 2 * (Real.sqrt ((A t lam) ^ 2 + (B t lam) ^ 2)) ^ s * Real.sin ((s : ℝ) * δ)
          ≤ Real.sqrt 2 * ((57 : ℝ) / 50) ^ s * ((s : ℝ) * δ) := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left hrpow_le hsqrt2_pos.le
            · exact hsin_le
            · exact hsin_nonneg
            · exact mul_nonneg hsqrt2_pos.le (pow_nonneg (by norm_num) s)
      _ = C * δ := by
            simp [C]
            ring
      _ ≤ C * (ε / (2 * C)) := by
            exact mul_le_mul_of_nonneg_left hδle2 hCpos.le
      _ = ε / 2 := by
            field_simp [ne_of_gt hCpos]
      _ < ε := by linarith
  have him0 : (siegelTheta 0 (advPhase s t) (advOmega s lam)).im = 0 :=
    theta_adv_im_zero (s := s) hlam0 t
  have hTheta_eq : siegelTheta 0 (advPhase s t) (advOmega s lam) =
      ((siegelTheta 0 (advPhase s t) (advOmega s lam)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him0]
  refine ⟨t, ht_mem, ?_, ?_⟩
  · rw [hTheta_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos]
    exact hre_pos
  · rw [hTheta_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos]
    exact hre_lt

lemma pi_div_four_mul_le_thetaAngle_zero_sqrtC {s : ℕ} (hs : 8 ≤ s) :
    Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 sqrtC := by
  have hsR : (8 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1 : Real.pi / (4 * (s : ℝ)) ≤ Real.pi / 32 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 32)
      (by linarith : (32 : ℝ) ≤ 4 * (s : ℝ))
  exact le_of_lt (lt_of_le_of_lt h1 pi_div_32_lt_thetaAngle_zero_sqrtC)

theorem exists_exact_theta_zero_ge8 {s : ℕ} (hs : 8 ≤ s) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) (1 / 2),
      thetaAngle tStar sqrtC = -(Real.pi / (4 * (s : ℝ))) ∧
      siegelTheta 0 (advPhase s tStar) (advOmega s sqrtC) = 0 :=
  exists_exact_theta_zero_of_angle (by omega) (le_refl sqrtC)
    (pi_div_four_mul_le_thetaAngle_zero_sqrtC hs)

theorem exists_exact_theta_zero_s8 :
    ∃ tStar ∈ Set.Icc (0 : ℝ) (1 / 2),
      thetaAngle tStar sqrtC = -(Real.pi / (4 * (8 : ℝ))) ∧
      siegelTheta 0 (advPhase 8 tStar) (advOmega 8 sqrtC) = 0 := by
  have h := exists_exact_theta_zero_ge8 (s := 8) (le_refl 8)
  simpa using h

lemma hasMinEigGe_advY_sqrtC (s : ℕ) :
    HasMinEigGe (advY s sqrtC) sqrtC := by
  constructor
  · ext i j
    by_cases h : i = j
    · subst h
      rfl
    · have h' : j ≠ i := Ne.symm h
      simp [advY, Matrix.smul_apply, h, h']
  · intro v
    rw [quadFormR_advY]

theorem refute_uniform_relative_precision_bound {s : ℕ} (hs : 8 ≤ s)
    {M : ℝ} (hM : 0 < M) :
    ∃ b : Fin s → ℝ,
      0 < ‖siegelTheta 0 b (siegelOmega (advX s) (advY s sqrtC))‖ ∧
      ‖siegelTheta 0 b (siegelOmega (advX s) (advY s sqrtC))‖ < 1 / M := by
  have hangle : Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 sqrtC :=
    pi_div_four_mul_le_thetaAngle_zero_sqrtC hs
  have hε : 0 < 1 / M := one_div_pos.mpr hM
  obtain ⟨t, ht_mem, hpos, hlt⟩ :=
    exists_arbitrarily_small_nonzero_theta_of_angle (s := s) (by omega) (le_refl sqrtC)
      hangle hε
  exact ⟨advPhase s t, by simpa [advOmega] using hpos, by simpa [advOmega] using hlt⟩

theorem refute_uniform_relative_precision_bound_radix {s : ℕ} (hs : 8 ≤ s)
    {k : ℕ} (htail : thetaTailY (advY s sqrtC) ((2 : ℝ) ^ (2 * k)) < (1 : ℝ) / 3)
    {M : ℝ} (hM : 0 < M) :
    ∃ b : Fin s → ℝ,
      M < ‖siegelTheta 0 (fun i => (2 : ℝ) ^ k * b i)
            ((2 : ℂ) ^ (2 * k) • siegelOmega (advX s) (advY s sqrtC))‖ /
          ‖siegelTheta 0 b (siegelOmega (advX s) (advY s sqrtC))‖ := by
  have hangle : Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 sqrtC :=
    pi_div_four_mul_le_thetaAngle_zero_sqrtC hs
  let ε : ℝ := 2 / (3 * M)
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨t, ht_mem, hpos, hlt⟩ :=
    exists_arbitrarily_small_nonzero_theta_of_angle (s := s) (by omega) (le_refl sqrtC)
      hangle hεpos
  let b : Fin s → ℝ := advPhase s t
  have hTheta_pos : 0 < ‖siegelTheta 0 b (advOmega s sqrtC)‖ := by
    simpa [b, advOmega] using hpos
  have hTheta_lt : ‖siegelTheta 0 b (advOmega s sqrtC)‖ < ε := by
    simpa [b, advOmega] using hlt
  have hY : HasMinEigGe (advY s sqrtC) sqrtC := hasMinEigGe_advY_sqrtC s
  have hlow := (theta_high_scale_nonvanishing (s := s) (Y := advY s sqrtC)
      (μ := sqrtC) (k := k) hY sqrtC_pos htail (advX s) b).1
  have hratio_gt : M < (2 / 3 : ℝ) / ‖siegelTheta 0 b (advOmega s sqrtC)‖ := by
    rw [lt_div_iff₀ hTheta_pos]
    have hmul : M * ‖siegelTheta 0 b (advOmega s sqrtC)‖ < 2 / 3 := by
      have h1 : M * ‖siegelTheta 0 b (advOmega s sqrtC)‖ < M * ε :=
        mul_lt_mul_of_pos_left hTheta_lt hM
      have h2 : M * ε = 2 / 3 := by
        dsimp [ε]
        field_simp [ne_of_gt hM]
      linarith
    exact hmul
  have hle : (2 / 3 : ℝ) / ‖siegelTheta 0 b (advOmega s sqrtC)‖ ≤
      ‖siegelTheta 0 (fun i => (2 : ℝ) ^ k * b i)
        ((2 : ℂ) ^ (2 * k) • siegelOmega (advX s) (advY s sqrtC))‖ /
        ‖siegelTheta 0 b (advOmega s sqrtC)‖ :=
    div_le_div_of_nonneg_right hlow (le_of_lt hTheta_pos)
  refine ⟨b, ?_⟩
  simpa [advOmega] using lt_of_lt_of_le hratio_gt hle

theorem exists_intermediate_duplication_zero (m : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ bStar : Fin s → ℝ,
      ((1 : ℝ) / (2 : ℝ) ^ (2 * m)) • advX s ≠ 0 ∧
      siegelTheta 0 ((2 : ℝ) ^ m • bStar)
        ((2 : ℂ) ^ (2 * m) •
          siegelOmega (((1 : ℝ) / (2 : ℝ) ^ (2 * m)) • advX s) (advY s sqrtC)) = 0 := by
  let lam : ℝ := (2 : ℝ) ^ (2 * m) * sqrtC
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hlam_ge : sqrtC ≤ lam := by
    dsimp [lam]
    simpa using mul_le_mul_of_nonneg_right hpow1 sqrtC_pos.le
  have hθ0 : 0 < thetaAngle 0 lam := thetaAngle_zero_pos hlam_ge
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / (4 * thetaAngle 0 lam))
  let s : ℕ := max n 2
  have hs2 : 2 ≤ s := le_max_right _ _
  have hsn : n ≤ s := le_max_left _ _
  have hsR : (0 : ℝ) < (s : ℝ) := by
    exact_mod_cast (by omega : 0 < s)
  have hnlt : Real.pi / (4 * thetaAngle 0 lam) < (s : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast hsn)
  have hangle : Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 lam := by
    have hdt : (0 : ℝ) < 4 * thetaAngle 0 lam := by positivity
    have h1 : Real.pi < (s : ℝ) * (4 * thetaAngle 0 lam) :=
      (div_lt_iff₀ hdt).mp hnlt
    have h2 : Real.pi < thetaAngle 0 lam * (4 * (s : ℝ)) := by
      calc
        Real.pi < (s : ℝ) * (4 * thetaAngle 0 lam) := h1
        _ = thetaAngle 0 lam * (4 * (s : ℝ)) := by ring
    exact le_of_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (s : ℝ))).mpr h2)
  obtain ⟨tStar, ht_mem, ht_angle, hzero⟩ :=
    exists_exact_theta_zero_of_angle (s := s) (by omega : 1 ≤ s) hlam_ge hangle
  let bStar : Fin s → ℝ := fun _ => tStar / (2 : ℝ) ^ m
  have hb : ((2 : ℝ) ^ m) • bStar = advPhase s tStar := by
    funext i
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp [bStar, advPhase, Pi.smul_apply, smul_eq_mul]
    field_simp [h2m]
  let X : Matrix (Fin s) (Fin s) ℝ := ((1 : ℝ) / (2 : ℝ) ^ (2 * m)) • advX s
  let Y : Matrix (Fin s) (Fin s) ℝ := advY s sqrtC
  have hXscale : ((2 : ℝ) ^ (2 * m)) • X = advX s := by
    dsimp [X]
    rw [smul_smul, mul_one_div_cancel (by positivity : (2 : ℝ) ^ (2 * m) ≠ 0), one_smul]
  have hYscale : ((2 : ℝ) ^ (2 * m)) • Y = advY s lam := by
    dsimp [Y, lam, advY]
    rw [smul_smul]
  have hOmega : ((2 : ℂ) ^ (2 * m)) • siegelOmega X Y = advOmega s lam := by
    rw [← ofReal_two_pow_two_mul m, smul_siegelOmega, hXscale, hYscale]
    rfl
  refine ⟨s, hs2, bStar, ?_, ?_⟩
  · intro hXzero
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    have hij : i0 ≠ i1 := by
      intro h
      exact absurd (congrArg Fin.val h) (by norm_num)
    have hz : X = 0 := hXzero
    have h01 : X i0 i1 = 0 := by
      rw [hz]
      simp
    have h01' : X i0 i1 = (1 / (2 : ℝ) ^ (2 * m)) * (1 / 2) := by
      simp [X, advX, Matrix.smul_apply, smul_eq_mul, hij]
    have hpos : (0 : ℝ) < (1 / (2 : ℝ) ^ (2 * m)) * (1 / 2) := by positivity
    linarith
  · rw [hb, hOmega]
    exact hzero

lemma sqrtC_lt_86547 : sqrtC < (86547 : ℝ) / 100000 := by
  unfold sqrtC
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < (86547 : ℝ) / 100000)]
  unfold cConst
  norm_num

lemma pi_mul_sqrtC_lt_272 : Real.pi * sqrtC < (272 : ℝ) / 100 := by
  have hpi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  calc
    Real.pi * sqrtC < ((31416 : ℝ) / 10000) * sqrtC :=
      mul_lt_mul_of_pos_right hpi sqrtC_pos
    _ < ((31416 : ℝ) / 10000) * ((86547 : ℝ) / 100000) :=
      mul_lt_mul_of_pos_left sqrtC_lt_86547 (by norm_num)
    _ = (2718960552 : ℝ) / 1000000000 := by norm_num
    _ < (272 : ℝ) / 100 := by norm_num

lemma exp_three_lt_20086 : Real.exp 3 < (20086 : ℝ) / 1000 := by
  have h1 : Real.exp 1 < (27183 : ℝ) / 10000 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 < ((27183 : ℝ) / 10000) ^ 3 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hpow]
    exact pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h3num : ((27183 : ℝ) / 10000) ^ 3 < (20086 : ℝ) / 1000 := by norm_num
  linarith

lemma exp_272_lt_153_div_10 : Real.exp ((272 : ℝ) / 100) < (153 : ℝ) / 10 := by
  have h4 : ((132 : ℝ) / 100) ≤ Real.exp ((28 : ℝ) / 100) := by
    have h := Real.sum_le_exp_of_nonneg (x := ((28 : ℝ) / 100)) (by norm_num) 4
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have hdiv : Real.exp ((272 : ℝ) / 100) = Real.exp 3 / Real.exp ((28 : ℝ) / 100) := by
    rw [show ((272 : ℝ) / 100) = 3 - (28 : ℝ) / 100 by norm_num, Real.exp_sub]
  rw [hdiv, div_lt_iff₀ (Real.exp_pos ((28 : ℝ) / 100))]
  have hmul : (153 : ℝ) / 10 * ((132 : ℝ) / 100) ≤
      (153 : ℝ) / 10 * Real.exp ((28 : ℝ) / 100) :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hval : (153 : ℝ) / 10 * ((132 : ℝ) / 100) = (20196 : ℝ) / 1000 := by norm_num
  linarith [exp_three_lt_20086]

lemma exp_neg_272_gt_10_div_153 : (10 : ℝ) / 153 < Real.exp (-((272 : ℝ) / 100)) := by
  have hpos : (0 : ℝ) < Real.exp ((272 : ℝ) / 100) := Real.exp_pos _
  have hinv : (10 : ℝ) / 153 < (Real.exp ((272 : ℝ) / 100))⁻¹ := by
    rw [show (10 : ℝ) / 153 = ((153 : ℝ) / 10)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < (153 : ℝ) / 10) hpos).mpr
      exp_272_lt_153_div_10
  simpa [Real.exp_neg] using hinv

lemma exp_neg_pi_sqrtC_gt_10_div_153 : (10 : ℝ) / 153 < Real.exp (-Real.pi * sqrtC) := by
  have he : Real.exp (-((272 : ℝ) / 100)) < Real.exp (-Real.pi * sqrtC) := by
    apply Real.exp_lt_exp.mpr
    have := pi_mul_sqrtC_lt_272
    linarith
  exact lt_trans exp_neg_272_gt_10_div_153 he

lemma B_zero_gt_20_div_153 : (20 : ℝ) / 153 < B 0 sqrtC := by
  have h := B_zero_ge sqrtC_pos
  have hq := exp_neg_pi_sqrtC_gt_10_div_153
  linarith

lemma tan_pi_div_28_lt_5_div_44 : Real.tan (Real.pi / 28) < (5 : ℝ) / 44 := by
  have hpi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hα_nonneg : 0 ≤ Real.pi / 28 := by positivity
  have hα_lt : Real.pi / 28 < (1125 : ℝ) / 10000 := by
    calc
      Real.pi / 28 < ((315 : ℝ) / 100) / 28 :=
        div_lt_div_of_pos_right hpi (by norm_num)
      _ = (1125 : ℝ) / 10000 := by norm_num
  have hsin : Real.sin (Real.pi / 28) < (1125 : ℝ) / 10000 :=
    lt_of_le_of_lt (Real.sin_le hα_nonneg) hα_lt
  have hcos_low : (993 : ℝ) / 1000 < Real.cos (Real.pi / 28) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 28)
    have hsq : (Real.pi / 28) ^ 2 < ((1125 : ℝ) / 10000) ^ 2 :=
      pow_lt_pow_left₀ hα_lt hα_nonneg (by norm_num)
    have hnum : (1 : ℝ) - ((1125 : ℝ) / 10000) ^ 2 / 2 > (993 : ℝ) / 1000 := by norm_num
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / 28) := by linarith
  rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
  have h2 : ((1125 : ℝ) / 10000) < (5 : ℝ) / 44 * Real.cos (Real.pi / 28) := by
    nlinarith [hcos_low]
  linarith

lemma five_div_44_lt_B_over_A : (5 : ℝ) / 44 < B 0 sqrtC / A 0 sqrtC := by
  have hB := B_zero_gt_20_div_153
  have hAup := A_le_of_lam_ge_sqrtC (t := 0) (le_refl sqrtC)
  have hAp : 0 < A 0 sqrtC := by
    have h := A_pos_of_lam_ge_sqrtC (t := 0) (le_refl sqrtC)
    linarith
  rw [lt_div_iff₀ hAp]
  nlinarith

lemma pi_div_28_lt_thetaAngle_zero_sqrtC :
    Real.pi / 28 < thetaAngle 0 sqrtC := by
  have htan := tan_pi_div_28_lt_5_div_44
  have hratio := five_div_44_lt_B_over_A
  have hlt := Real.arctan_lt_arctan_iff.mpr (lt_trans htan hratio)
  have hα1 : -(Real.pi / 2) < Real.pi / 28 := by linarith [Real.pi_pos]
  have hα2 : Real.pi / 28 < Real.pi / 2 := by linarith [Real.pi_pos]
  rwa [Real.arctan_tan hα1 hα2] at hlt

lemma pi_div_four_mul_le_thetaAngle_zero_sqrtC_ge7 {s : ℕ} (hs : 7 ≤ s) :
    Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 sqrtC := by
  have hsR : (7 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1 : Real.pi / (4 * (s : ℝ)) ≤ Real.pi / 28 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 28)
      (by linarith : (28 : ℝ) ≤ 4 * (s : ℝ))
  exact le_of_lt (lt_of_le_of_lt h1 pi_div_28_lt_thetaAngle_zero_sqrtC)

theorem exists_exact_theta_zero_ge7 {s : ℕ} (hs : 7 ≤ s) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) (1 / 2),
      thetaAngle tStar sqrtC = -(Real.pi / (4 * (s : ℝ))) ∧
      siegelTheta 0 (advPhase s tStar) (advOmega s sqrtC) = 0 :=
  exists_exact_theta_zero_of_angle (by omega) (le_refl sqrtC)
    (pi_div_four_mul_le_thetaAngle_zero_sqrtC_ge7 hs)

theorem exists_exact_theta_zero_s7 :
    ∃ tStar ∈ Set.Icc (0 : ℝ) (1 / 2),
      thetaAngle tStar sqrtC = -(Real.pi / (4 * (7 : ℝ))) ∧
      siegelTheta 0 (advPhase 7 tStar) (advOmega 7 sqrtC) = 0 := by
  have h := exists_exact_theta_zero_ge7 (s := 7) (le_refl 7)
  simpa using h

lemma A_zero_le {lam : ℝ} (hlam : 0 < lam) :
    A 0 lam ≤ 1 + 2 * ∑' k : ℕ,
      Real.exp (-Real.pi * lam * (((k + 2 : ℕ) : ℝ) ^ 2)) := by
  let f : ℤ → ℂ := fun n => fPlusTerm 0 lam n
  have hsum : Summable f := summable_fPlusTerm (t := 0) hlam
  have hEven : Function.Even f := fPlusTerm_zero_neg lam
  have htsum := tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hsum
  have hSumP : Summable (fun p : ℕ+ => f (p : ℤ)) := by
    refine hsum.comp_injective ?_
    intro a b h
    exact Subtype.ext (Int.ofNat.inj h)
  have hreP : (∑' p : ℕ+, f (p : ℤ)).re = ∑' p : ℕ+, (f (p : ℤ)).re :=
    Complex.re_tsum hSumP
  have hf0 : f 0 = 1 := by simp [f, fPlusTerm]
  have hmain : (∑' n : ℤ, f n).re =
      1 + 2 * ∑' p : ℕ+, (f (p : ℤ)).re := by
    have hR : (f 0 + (2 : ℕ) • ∑' p : ℕ+, f (p : ℤ)).re =
        1 + 2 * ∑' p : ℕ+, (f (p : ℤ)).re := by
      have h2 : ((2 : ℕ) • (∑' p : ℕ+, f (p : ℤ))).re =
          2 * (∑' p : ℕ+, f (p : ℤ)).re := by
        rw [two_nsmul, Complex.add_re, hreP]
        ring
      rw [Complex.add_re, hf0, Complex.one_re, h2, hreP]
    have h := congrArg Complex.re htsum
    rw [hR] at h
    exact h
  have hAeq : A 0 lam = 1 + 2 * ∑' p : ℕ+, (f (p : ℤ)).re := by
    simpa [A, fPlus, f] using hmain
  let g : ℕ → ℝ := fun k => (f ((k + 1 : ℕ) : ℤ)).re
  have hNat : Summable (fun n : ℕ => f (n : ℤ)) :=
    hsum.comp_injective (fun a b h => Int.ofNat.inj h)
  have hNat1 : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) := by
    simpa using (summable_nat_add_iff 1).mpr hNat
  have hg : Summable g := by
    simpa [g] using Complex.reCLM.summable hNat1
  have hg0 : g 0 = 0 := by
    have h1 : g 0 = (fPlusTerm 0 lam (2 * (0 : ℤ) + 1)).re := by
      simp [g, f]
    rw [h1, fPlusTerm_zero_odd]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hPsum : (∑' p : ℕ+, (f (p : ℤ)).re) = ∑' k : ℕ, g k := by
    simpa [g] using (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (f (n : ℤ)).re))
  have hsplit : (∑' k : ℕ, g k) = ∑' k : ℕ, g (k + 1) := by
    rw [hg.tsum_eq_zero_add, hg0, zero_add]
  have hgshift : (∑' k : ℕ, g (k + 1)) =
      ∑' k : ℕ, (f ((k + 2 : ℕ) : ℤ)).re := by
    apply tsum_congr
    intro k
    have hk : ((k : ℤ) + 1 + 1) = ((k : ℤ) + 2) := by ring
    simp [g, f, hk]
  have hbound : ∀ k : ℕ, g (k + 1) ≤
      Real.exp (-Real.pi * lam * (((k + 2 : ℕ) : ℝ) ^ 2)) := by
    intro k
    have hk : ((k : ℤ) + 1 + 1) = ((k : ℤ) + 2) := by ring
    have h1 : g (k + 1) = (fPlusTerm 0 lam ((k + 2 : ℕ) : ℤ)).re := by
      simp [g, f, hk]
    rw [h1]
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_fPlusTerm 0 lam ((k + 2 : ℕ) : ℤ)]
    have hcast : ((((k + 2 : ℕ) : ℤ)) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
  have hbase : Summable (fun n : ℕ => Real.exp (-Real.pi * lam * (n : ℝ) ^ 2)) := by
    have h := (summable_gaussian_int (μ := lam) (a := 0) hlam).comp_injective
      (fun a b h => Int.ofNat.inj h)
    exact h.congr (fun n => by simp)
  have hexp_shift : Summable (fun k : ℕ =>
      Real.exp (-Real.pi * lam * (((k + 2 : ℕ) : ℝ) ^ 2))) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 2).mpr hbase
  have hshift_g : Summable (fun k : ℕ => g (k + 1)) := by
    simpa using (summable_nat_add_iff 1).mpr hg
  have hle_sum : (∑' k : ℕ, g (k + 1)) ≤
      ∑' k : ℕ, Real.exp (-Real.pi * lam * (((k + 2 : ℕ) : ℝ) ^ 2)) :=
    Summable.tsum_le_tsum hbound hshift_g hexp_shift
  calc
    A 0 lam = 1 + 2 * ∑' p : ℕ+, (f (p : ℤ)).re := hAeq
    _ = 1 + 2 * ∑' k : ℕ, g k := by rw [hPsum]
    _ = 1 + 2 * ∑' k : ℕ, g (k + 1) := by rw [hsplit]
    _ = 1 + 2 * ∑' k : ℕ, (f ((k + 2 : ℕ) : ℤ)).re := by rw [hgshift]
    _ ≤ 1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * lam * (((k + 2 : ℕ) : ℝ) ^ 2)) := by
        have h2 := mul_le_mul_of_nonneg_left hle_sum (by norm_num : (0 : ℝ) ≤ 2)
        linarith

lemma A_zero_sqrtC_le : A 0 sqrtC ≤ (100005 : ℝ) / 100000 := by
  have hA := A_zero_le (lam := sqrtC) sqrtC_pos
  let q : ℝ := Real.exp (-Real.pi * sqrtC)
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq_lt : q < (68 : ℝ) / 1000 := exp_neg_pi_sqrtC_lt
  let r : ℝ := q ^ 2
  have hr0 : 0 ≤ r := sq_nonneg q
  have hrlt : r < (289 : ℝ) / 62500 := by
    have hsq : q ^ 2 < ((68 : ℝ) / 1000) ^ 2 :=
      pow_lt_pow_left₀ hq_lt hq0 (by norm_num)
    have hnum : ((68 : ℝ) / 1000) ^ 2 = (289 : ℝ) / 62500 := by norm_num
    dsimp [r]
    linarith
  have hrlt1 : r < 1 := by norm_num at hrlt ⊢; linarith
  have hr : r = Real.exp (-(2 * Real.pi * sqrtC)) := by
    dsimp [r, q]
    rw [show -(2 * Real.pi * sqrtC) = (2 : ℕ) * (-Real.pi * sqrtC) by ring,
      Real.exp_nat_mul]
  have hterm : ∀ k : ℕ,
      Real.exp (-Real.pi * sqrtC * (((k + 2 : ℕ) : ℝ) ^ 2)) ≤ r ^ (k + 2) := by
    intro k
    have hn_ge2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      have h : (2 : ℕ) ≤ k + 2 := by omega
      exact_mod_cast h
    have hn_nonneg : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hss : 2 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hcoef : 0 ≤ Real.pi * sqrtC := mul_nonneg Real.pi_pos.le sqrtC_pos.le
    have hexp_le : -Real.pi * sqrtC * (((k + 2 : ℕ) : ℝ) ^ 2) ≤
        -(2 * Real.pi * sqrtC) * ((k + 2 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hss hcoef
      nlinarith
    calc
      Real.exp (-Real.pi * sqrtC * (((k + 2 : ℕ) : ℝ) ^ 2))
          ≤ Real.exp (-(2 * Real.pi * sqrtC) * ((k + 2 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr hexp_le
      _ = r ^ (k + 2) := by
            rw [hr]
            rw [show -(2 * Real.pi * sqrtC) * ((k + 2 : ℕ) : ℝ) =
                ((k + 2 : ℕ) : ℝ) * (-(2 * Real.pi * sqrtC)) by ring]
            exact Real.exp_nat_mul (-(2 * Real.pi * sqrtC)) (k + 2)
  have hgeo : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr0 hrlt1
  have hgeo2 : Summable (fun k : ℕ => r ^ (k + 2)) := by
    simpa [add_comm] using (summable_nat_add_iff 2).mpr hgeo
  have hb : Summable (fun n : ℕ => Real.exp (-Real.pi * sqrtC * (n : ℝ) ^ 2)) := by
    have h := (summable_gaussian_int (μ := sqrtC) (a := 0) sqrtC_pos).comp_injective
      (fun a b h => Int.ofNat.inj h)
    exact h.congr (fun n => by simp)
  have hbase : Summable (fun k : ℕ =>
      Real.exp (-Real.pi * sqrtC * (((k + 2 : ℕ) : ℝ) ^ 2))) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 2).mpr hb
  have hsum_le : (∑' k : ℕ,
        Real.exp (-Real.pi * sqrtC * (((k + 2 : ℕ) : ℝ) ^ 2))) ≤
      ∑' k : ℕ, r ^ (k + 2) :=
    Summable.tsum_le_tsum hterm hbase hgeo2
  have htsum_geo : (∑' k : ℕ, r ^ (k + 2)) = r ^ 2 * (1 - r)⁻¹ := by
    have hcongr : (fun k : ℕ => r ^ (k + 2)) = fun k : ℕ => r ^ 2 * r ^ k := by
      funext k
      rw [pow_add]
      ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hr0 hrlt1]
  have hden_pos : 0 < 1 - r := by linarith
  have hden_ub_pos : 0 < 1 - (289 : ℝ) / 62500 := by norm_num
  have hinv_lt : (1 - r)⁻¹ < (1 - (289 : ℝ) / 62500)⁻¹ :=
    (inv_lt_inv₀ hden_pos hden_ub_pos).mpr (by linarith)
  have hr2_lt : r ^ 2 < ((289 : ℝ) / 62500) ^ 2 :=
    pow_lt_pow_left₀ hrlt hr0 (by norm_num)
  have hprod_lt : r ^ 2 * (1 - r)⁻¹ <
      ((289 : ℝ) / 62500) ^ 2 * (1 - (289 : ℝ) / 62500)⁻¹ := by
    have h1 : 0 < (1 - r)⁻¹ := inv_pos.mpr hden_pos
    have h2 : 0 < ((289 : ℝ) / 62500) ^ 2 := by positivity
    exact lt_trans (mul_lt_mul_of_pos_right hr2_lt h1)
      (mul_lt_mul_of_pos_left hinv_lt h2)
  have hrat : ((289 : ℝ) / 62500) ^ 2 * (1 - (289 : ℝ) / 62500)⁻¹ <
      (1 : ℝ) / 40000 := by norm_num
  have hgeo_lt : (∑' k : ℕ, r ^ (k + 2)) < (1 : ℝ) / 40000 := by
    rw [htsum_geo]
    exact lt_trans hprod_lt hrat
  have hsum_lt : (∑' k : ℕ,
      Real.exp (-Real.pi * sqrtC * (((k + 2 : ℕ) : ℝ) ^ 2))) < (1 : ℝ) / 40000 :=
    lt_of_le_of_lt hsum_le hgeo_lt
  have h2 : 2 * (∑' k : ℕ,
      Real.exp (-Real.pi * sqrtC * (((k + 2 : ℕ) : ℝ) ^ 2))) ≤ 2 * ((1 : ℝ) / 40000) :=
    mul_le_mul_of_nonneg_left (le_of_lt hsum_lt) (by norm_num)
  linarith

lemma pi_mul_sqrtC_lt_2719 : Real.pi * sqrtC < (2719 : ℝ) / 1000 := by
  have hpi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  calc
    Real.pi * sqrtC < ((31416 : ℝ) / 10000) * sqrtC :=
      mul_lt_mul_of_pos_right hpi sqrtC_pos
    _ < ((31416 : ℝ) / 10000) * ((86547 : ℝ) / 100000) :=
      mul_lt_mul_of_pos_left sqrtC_lt_86547 (by norm_num)
    _ = (2718960552 : ℝ) / 1000000000 := by norm_num
    _ < (2719 : ℝ) / 1000 := by norm_num

lemma exp_2719_lt_1517_div_100 :
    Real.exp ((2719 : ℝ) / 1000) < (1517 : ℝ) / 100 := by
  have h4 : ((13241 : ℝ) / 10000) ≤ Real.exp ((281 : ℝ) / 1000) := by
    have h := Real.sum_le_exp_of_nonneg (x := ((281 : ℝ) / 1000)) (by norm_num) 4
    have hsum : ((13241 : ℝ) / 10000) ≤
        ∑ i ∈ Finset.range 4, ((281 : ℝ) / 1000) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact le_trans hsum h
  have hdiv : Real.exp ((2719 : ℝ) / 1000) =
      Real.exp 3 / Real.exp ((281 : ℝ) / 1000) := by
    rw [show ((2719 : ℝ) / 1000) = 3 - (281 : ℝ) / 1000 by norm_num, Real.exp_sub]
  rw [hdiv, div_lt_iff₀ (Real.exp_pos ((281 : ℝ) / 1000))]
  have hmul : (1517 : ℝ) / 100 * ((13241 : ℝ) / 10000) ≤
      (1517 : ℝ) / 100 * Real.exp ((281 : ℝ) / 1000) :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hval : (1517 : ℝ) / 100 * ((13241 : ℝ) / 10000) =
      (20086597 : ℝ) / 1000000 := by norm_num
  linarith [exp_three_lt_20086]

lemma exp_neg_2719_gt_6591_div_100000 :
    (6591 : ℝ) / 100000 < Real.exp (-((2719 : ℝ) / 1000)) := by
  have hpos : (0 : ℝ) < Real.exp ((2719 : ℝ) / 1000) := Real.exp_pos _
  have hinv : ((1517 : ℝ) / 100)⁻¹ < (Real.exp ((2719 : ℝ) / 1000))⁻¹ :=
    (inv_lt_inv₀ (by norm_num : (0 : ℝ) < (1517 : ℝ) / 100) hpos).mpr
      exp_2719_lt_1517_div_100
  have hval : (6591 : ℝ) / 100000 < ((1517 : ℝ) / 100)⁻¹ := by norm_num
  have h := lt_trans hval hinv
  simpa [Real.exp_neg] using h

lemma exp_neg_pi_sqrtC_gt_6591_div_100000 :
    (6591 : ℝ) / 100000 < Real.exp (-Real.pi * sqrtC) := by
  have he : Real.exp (-((2719 : ℝ) / 1000)) < Real.exp (-Real.pi * sqrtC) := by
    apply Real.exp_lt_exp.mpr
    have := pi_mul_sqrtC_lt_2719
    linarith
  exact lt_trans exp_neg_2719_gt_6591_div_100000 he

lemma B_zero_gt_13182_div_100000 :
    (13182 : ℝ) / 100000 < B 0 sqrtC := by
  have h := B_zero_ge sqrtC_pos
  have hq := exp_neg_pi_sqrtC_gt_6591_div_100000
  linarith

lemma tan_pi_div_24_lt_1318_div_10000 :
    Real.tan (Real.pi / 24) < (1318 : ℝ) / 10000 := by
  let α : ℝ := Real.pi / 24
  let α0 : ℝ := (1309 : ℝ) / 10000
  let αl : ℝ := (1308 : ℝ) / 10000
  have hα0 : α < α0 := by
    have hpi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
    dsimp [α, α0]
    calc
      Real.pi / 24 < ((31416 : ℝ) / 10000) / 24 :=
        div_lt_div_of_pos_right hpi (by norm_num)
      _ = (1309 : ℝ) / 10000 := by norm_num
  have hαl : αl < α := by
    have hpi : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
    dsimp [α, αl]
    calc
      (1308 : ℝ) / 10000 < ((314 : ℝ) / 100) / 24 := by norm_num
      _ < Real.pi / 24 := div_lt_div_of_pos_right hpi (by norm_num)
  have hα_nonneg : 0 ≤ α := by dsimp [α]; positivity
  have hα0_lt1 : α0 < 1 := by dsimp [α0]; norm_num
  have habs : |α| ≤ 1 := by
    rw [abs_of_nonneg hα_nonneg]
    linarith
  have hsinb := Real.sin_bound (x := α) habs
  have hsin_ub : Real.sin α < (13053 : ℝ) / 100000 := by
    have h1 : Real.sin α - (α - α ^ 3 / 6) ≤ |α| ^ 5 / 100 :=
      (le_abs_self _).trans hsinb
    rw [abs_of_nonneg hα_nonneg] at h1
    have hsin_le : Real.sin α ≤ α - α ^ 3 / 6 + α ^ 5 / 100 := by linarith
    have hpow3 : αl ^ 3 ≤ α ^ 3 :=
      pow_le_pow_left₀ (by dsimp [αl]; norm_num) (le_of_lt hαl) 3
    have hpow3div : αl ^ 3 / 6 ≤ α ^ 3 / 6 :=
      div_le_div_of_nonneg_right hpow3 (by norm_num)
    have hpow5 : α ^ 5 ≤ α0 ^ 5 :=
      pow_le_pow_left₀ hα_nonneg (le_of_lt hα0) 5
    have hstepA : α - α ^ 3 / 6 ≤ α0 - α ^ 3 / 6 :=
      sub_le_sub_right (le_of_lt hα0) _
    have hstepB : α0 - α ^ 3 / 6 ≤ α0 - αl ^ 3 / 6 :=
      sub_le_sub_left hpow3div α0
    have hstep2 : α - α ^ 3 / 6 ≤ α0 - αl ^ 3 / 6 := le_trans hstepA hstepB
    have hpoly : α0 - αl ^ 3 / 6 + α0 ^ 5 / 100 < (13053 : ℝ) / 100000 := by
      dsimp [α0, αl]
      norm_num
    have h5 : α ^ 5 / 100 ≤ α0 ^ 5 / 100 :=
      div_le_div_of_nonneg_right hpow5 (by norm_num)
    linarith [hsin_le, hstep2, h5, hpoly]
  have hcosb := Real.cos_bound (x := α) habs
  have hcos_lb : (991 : ℝ) / 1000 ≤ Real.cos α := by
    have h1 : (1 - α ^ 2 / 2) - Real.cos α ≤ |α| ^ 4 * (5 / 96) := by
      calc
        (1 - α ^ 2 / 2) - Real.cos α = -(Real.cos α - (1 - α ^ 2 / 2)) := by ring
        _ ≤ |Real.cos α - (1 - α ^ 2 / 2)| := neg_le_abs _
        _ ≤ |α| ^ 4 * (5 / 96) := hcosb
    rw [abs_of_nonneg hα_nonneg] at h1
    have hcos_ge : 1 - α ^ 2 / 2 - α ^ 4 * (5 / 96) ≤ Real.cos α := by linarith
    have hpow2 : α ^ 2 ≤ α0 ^ 2 :=
      pow_le_pow_left₀ hα_nonneg (le_of_lt hα0) 2
    have hpow4 : α ^ 4 ≤ α0 ^ 4 :=
      pow_le_pow_left₀ hα_nonneg (le_of_lt hα0) 4
    have hpow2div : α ^ 2 / 2 ≤ α0 ^ 2 / 2 :=
      div_le_div_of_nonneg_right hpow2 (by norm_num)
    have hpow4mul : α ^ 4 * (5 / 96) ≤ α0 ^ 4 * (5 / 96) :=
      mul_le_mul_of_nonneg_right hpow4 (by norm_num)
    have hA : 1 - α0 ^ 2 / 2 - α0 ^ 4 * (5 / 96) ≤
        1 - α ^ 2 / 2 - α0 ^ 4 * (5 / 96) := by linarith [hpow2div]
    have hB : 1 - α ^ 2 / 2 - α0 ^ 4 * (5 / 96) ≤
        1 - α ^ 2 / 2 - α ^ 4 * (5 / 96) := by linarith [hpow4mul]
    have hstep : 1 - α0 ^ 2 / 2 - α0 ^ 4 * (5 / 96) ≤
        1 - α ^ 2 / 2 - α ^ 4 * (5 / 96) := le_trans hA hB
    have hrat : (991 : ℝ) / 1000 ≤ 1 - α0 ^ 2 / 2 - α0 ^ 4 * (5 / 96) := by
      dsimp [α0]
      norm_num
    linarith [hcos_ge, hstep, hrat]
  have hcos_pos : 0 < Real.cos α := by linarith
  rw [show Real.tan (Real.pi / 24) = Real.tan α from rfl, Real.tan_eq_sin_div_cos,
    div_lt_iff₀ hcos_pos]
  have hmul : (1318 : ℝ) / 10000 * ((991 : ℝ) / 1000) ≤
      (1318 : ℝ) / 10000 * Real.cos α :=
    mul_le_mul_of_nonneg_left hcos_lb (by norm_num)
  have hrat : (13053 : ℝ) / 100000 < (1318 : ℝ) / 10000 * ((991 : ℝ) / 1000) := by norm_num
  linarith

lemma B_over_A_gt_1318_div_10000 :
    (1318 : ℝ) / 10000 < B 0 sqrtC / A 0 sqrtC := by
  have hB := B_zero_gt_13182_div_100000
  have hAup := A_zero_sqrtC_le
  have hAp : 0 < A 0 sqrtC := by
    have h := A_pos_of_lam_ge_sqrtC (t := 0) (le_refl sqrtC)
    linarith
  rw [lt_div_iff₀ hAp]
  nlinarith

lemma pi_div_24_lt_thetaAngle_zero_sqrtC :
    Real.pi / 24 < thetaAngle 0 sqrtC := by
  have htan := tan_pi_div_24_lt_1318_div_10000
  have hratio := B_over_A_gt_1318_div_10000
  have hlt := Real.arctan_lt_arctan_iff.mpr (lt_trans htan hratio)
  have hα1 : -(Real.pi / 2) < Real.pi / 24 := by linarith [Real.pi_pos]
  have hα2 : Real.pi / 24 < Real.pi / 2 := by linarith [Real.pi_pos]
  rwa [Real.arctan_tan hα1 hα2] at hlt

lemma pi_div_four_mul_le_thetaAngle_zero_sqrtC_ge6 {s : ℕ} (hs : 6 ≤ s) :
    Real.pi / (4 * (s : ℝ)) ≤ thetaAngle 0 sqrtC := by
  have hsR : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1 : Real.pi / (4 * (s : ℝ)) ≤ Real.pi / 24 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 24)
      (by linarith : (24 : ℝ) ≤ 4 * (s : ℝ))
  exact le_of_lt (lt_of_le_of_lt h1 pi_div_24_lt_thetaAngle_zero_sqrtC)

theorem exists_exact_theta_zero_ge6 {s : ℕ} (hs : 6 ≤ s) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) (1 / 2),
      thetaAngle tStar sqrtC = -(Real.pi / (4 * (s : ℝ))) ∧
      siegelTheta 0 (advPhase s tStar) (advOmega s sqrtC) = 0 :=
  exists_exact_theta_zero_of_angle (by omega) (le_refl sqrtC)
    (pi_div_four_mul_le_thetaAngle_zero_sqrtC_ge6 hs)

theorem exists_exact_theta_zero_s6 :
    ∃ tStar ∈ Set.Icc (0 : ℝ) (1 / 2),
      thetaAngle tStar sqrtC = -(Real.pi / (4 * (6 : ℝ))) ∧
      siegelTheta 0 (advPhase 6 tStar) (advOmega 6 sqrtC) = 0 := by
  have h := exists_exact_theta_zero_ge6 (s := 6) (le_refl 6)
  simpa using h

end ContinuousPhaseDupLean4
