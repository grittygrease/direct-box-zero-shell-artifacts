import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Core definitions for `ContinuousPhaseDupLean4`

This module sets up the Siegel upper half-space data, real and complex quadratic
forms, the standard Siegel theta series with real and complex characteristics,
its normalized prefactor-stripped variant, the lattice tail, and unconditional
absolute summability over `Fin s → ℤ`.
-/

noncomputable section

namespace ContinuousPhaseDupLean4

open Matrix
open scoped BigOperators

/-! ## Constants and quadratic forms -/

/-- The numerical constant `c = 3/4 - 2^(-10) = 767/1024`. -/
def cConst : ℝ := (3 : ℝ) / 4 - (1 : ℝ) / 1024

/-- The square root `sqrt c` with `c = 767/1024`. -/
def sqrtC : ℝ := Real.sqrt cConst

/-- Real bilinear form associated to a real matrix `Y`. -/
def bilinearR {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (u v : Fin s → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * Y i j * v j

/-- Real quadratic form associated to a real matrix `Y`. -/
def quadFormR {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) : ℝ :=
  bilinearR Y v v

/-- Complex bilinear form associated to a complex matrix `Ω`. -/
def bilinearC {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) (u v : Fin s → ℂ) : ℂ :=
  ∑ i, ∑ j, u i * Ω i j * v j

/-- Complex quadratic form associated to a complex matrix `Ω`. -/
def quadFormC {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) (v : Fin s → ℂ) : ℂ :=
  bilinearC Ω v v

/-- Bilinear dot product without conjugation. -/
def dotC {s : ℕ} (u v : Fin s → ℂ) : ℂ :=
  ∑ i, u i * v i

/-- Symmetric real matrix whose quadratic form is bounded below by `μ ‖v‖²`. -/
def HasMinEigGe {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (μ : ℝ) : Prop :=
  Y.IsSymm ∧ ∀ v : Fin s → ℝ, μ * ∑ i, (v i) ^ 2 ≤ quadFormR Y v

/-- Positive-definite symmetric real matrix. -/
def IsSiegelPosDef {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  Y.IsSymm ∧ ∃ lam > 0, ∀ v : Fin s → ℝ, lam * ∑ i, (v i) ^ 2 ≤ quadFormR Y v

/-- Symmetric complex period matrix `Ω = X + i Y`. -/
def siegelOmega {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s) (Fin s) ℂ :=
  X.map (fun x : ℝ => (x : ℂ)) + Complex.I • Y.map (fun x : ℝ => (x : ℂ))

/-! ## Siegel theta series -/

/-- A single summand of the Siegel theta series with real shift `a` and complex phase `b`. -/
def thetaTermC {s : ℕ} (a : Fin s → ℝ) (b : Fin s → ℂ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (n : Fin s → ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
      quadFormC Ω (fun i => ((((n i : ℝ) + a i : ℝ) : ℂ))) +
    2 * Real.pi * Complex.I *
      dotC (fun i => ((((n i : ℝ) + a i : ℝ) : ℂ))) b)

/-- Siegel theta series with real shift `a` and complex phase `b`. -/
def siegelThetaComplexB {s : ℕ} (a : Fin s → ℝ) (b : Fin s → ℂ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) : ℂ :=
  ∑' n : Fin s → ℤ, thetaTermC a b Ω n

/-- Standard Siegel theta series with real characteristics `(a, b)`. -/
def siegelTheta {s : ℕ} (a b : Fin s → ℝ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) : ℂ :=
  siegelThetaComplexB a (fun i => (b i : ℂ)) Ω

/-- Prefactor-stripped Siegel theta series. -/
def siegelThetaNorm {s : ℕ} (a b : Fin s → ℝ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * quadFormC Ω (fun i => (a i : ℂ))) *
    siegelTheta a b Ω

/-- Lattice tail of the imaginary-part Gaussian over nonzero integer vectors. -/
def thetaTailY {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (scale : ℝ) : ℝ :=
  ∑' n : {n : Fin s → ℤ // n ≠ 0},
    Real.exp (-scale * Real.pi * quadFormR Y (fun i => (n.1 i : ℝ)))

/-! ## Basic quadratic-form algebra -/

lemma bilinearR_smul_matrix {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (a : ℝ)
    (u v : Fin s → ℝ) :
    bilinearR (a • Y) u v = a * bilinearR Y u v := by
  simp only [bilinearR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadFormR_smul_matrix {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (a : ℝ)
    (v : Fin s → ℝ) :
    quadFormR (a • Y) v = a * quadFormR Y v := by
  simpa [quadFormR] using bilinearR_smul_matrix Y a v v

lemma bilinearR_add_left {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ)
    (u₁ u₂ v : Fin s → ℝ) :
    bilinearR Y (u₁ + u₂) v = bilinearR Y u₁ v + bilinearR Y u₂ v := by
  simp [bilinearR, add_mul, Finset.sum_add_distrib]

lemma bilinearR_add_right {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ)
    (u v₁ v₂ : Fin s → ℝ) :
    bilinearR Y u (v₁ + v₂) = bilinearR Y u v₁ + bilinearR Y u v₂ := by
  simp [bilinearR, mul_add, Finset.sum_add_distrib]

lemma bilinearR_smul_left {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (a : ℝ)
    (u v : Fin s → ℝ) :
    bilinearR Y (a • u) v = a * bilinearR Y u v := by
  simp only [bilinearR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinearR_smul_right {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (a : ℝ)
    (u v : Fin s → ℝ) :
    bilinearR Y u (a • v) = a * bilinearR Y u v := by
  simp only [bilinearR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadFormR_smul_vector {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (a : ℝ)
    (v : Fin s → ℝ) :
    quadFormR Y (a • v) = a ^ 2 * quadFormR Y v := by
  unfold quadFormR
  rw [bilinearR_smul_left, bilinearR_smul_right]
  ring

lemma bilinearR_swap {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.IsSymm)
    (u v : Fin s → ℝ) :
    bilinearR Y u v = bilinearR Y v u := by
  unfold bilinearR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hY.apply i j]
  ring

lemma quadFormR_add {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.IsSymm)
    (u v : Fin s → ℝ) :
    quadFormR Y (u + v) = quadFormR Y u + 2 * bilinearR Y u v + quadFormR Y v := by
  unfold quadFormR
  rw [bilinearR_add_left, bilinearR_add_right, bilinearR_add_right, bilinearR_swap hY u v]
  ring

lemma quadFormR_nonneg {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hY : HasMinEigGe Y μ) (hμ : 0 ≤ μ) (v : Fin s → ℝ) :
    0 ≤ quadFormR Y v :=
  le_trans (mul_nonneg hμ (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))) (hY.2 v)

lemma bilinearC_smul_matrix {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) (a : ℂ)
    (u v : Fin s → ℂ) :
    bilinearC (a • Ω) u v = a * bilinearC Ω u v := by
  simp only [bilinearC, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadFormC_smul_matrix {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) (a : ℂ)
    (v : Fin s → ℂ) :
    quadFormC (a • Ω) v = a * quadFormC Ω v := by
  simpa [quadFormC] using bilinearC_smul_matrix Ω a v v

lemma bilinearC_add_left {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ)
    (u₁ u₂ v : Fin s → ℂ) :
    bilinearC Ω (u₁ + u₂) v = bilinearC Ω u₁ v + bilinearC Ω u₂ v := by
  simp [bilinearC, add_mul, Finset.sum_add_distrib]

lemma bilinearC_add_right {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ)
    (u v₁ v₂ : Fin s → ℂ) :
    bilinearC Ω u (v₁ + v₂) = bilinearC Ω u v₁ + bilinearC Ω u v₂ := by
  simp [bilinearC, mul_add, Finset.sum_add_distrib]

lemma bilinearC_smul_left {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) (a : ℂ)
    (u v : Fin s → ℂ) :
    bilinearC Ω (a • u) v = a * bilinearC Ω u v := by
  simp only [bilinearC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinearC_smul_right {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) (a : ℂ)
    (u v : Fin s → ℂ) :
    bilinearC Ω u (a • v) = a * bilinearC Ω u v := by
  simp only [bilinearC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadFormC_smul_vector {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) (a : ℂ)
    (v : Fin s → ℂ) :
    quadFormC Ω (a • v) = a ^ 2 * quadFormC Ω v := by
  unfold quadFormC
  rw [bilinearC_smul_left, bilinearC_smul_right]
  ring

lemma quadFormC_zero {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    quadFormC Ω (0 : Fin s → ℂ) = 0 := by
  simp [quadFormC, bilinearC]

lemma bilinearC_swap {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : Ωᵀ = Ω)
    (u v : Fin s → ℂ) :
    bilinearC Ω u v = bilinearC Ω v u := by
  unfold bilinearC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have hij : Ω j i = Ω i j := by
    have := congrFun (congrFun hΩ i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

lemma quadFormC_add {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : Ωᵀ = Ω)
    (u v : Fin s → ℂ) :
    quadFormC Ω (u + v) = quadFormC Ω u + 2 * bilinearC Ω u v + quadFormC Ω v := by
  unfold quadFormC
  rw [bilinearC_add_left, bilinearC_add_right, bilinearC_add_right, bilinearC_swap hΩ u v]
  ring

lemma bilinearC_siegelOmega_ofReal {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ)
    (u v : Fin s → ℝ) :
    bilinearC (siegelOmega X Y) (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) =
      ((bilinearR X u v : ℝ) : ℂ) + Complex.I * ((bilinearR Y u v : ℝ) : ℂ) := by
  unfold bilinearC bilinearR
  have hterm : ∀ i j : Fin s,
      (u i : ℂ) * (siegelOmega X Y) i j * (v j : ℂ) =
        (((u i * X i j * v j : ℝ) : ℂ) + Complex.I * ((u i * Y i j * v j : ℝ) : ℂ)) := by
    intro i j
    simp [siegelOmega, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [hterm]
  simp only [Finset.sum_add_distrib]
  have hX : (∑ i : Fin s, ∑ j : Fin s, ((u i * X i j * v j : ℝ) : ℂ)) =
      ((∑ i : Fin s, ∑ j : Fin s, u i * X i j * v j : ℝ) : ℂ) := by
    have h1 : ∀ i : Fin s,
        (∑ j : Fin s, ((u i * X i j * v j : ℝ) : ℂ)) =
          ((∑ j : Fin s, u i * X i j * v j : ℝ) : ℂ) := by
      intro i
      exact (Complex.ofReal_sum Finset.univ (fun j : Fin s => u i * X i j * v j)).symm
    simp_rw [h1]
    exact (Complex.ofReal_sum Finset.univ
      (fun i : Fin s => ∑ j : Fin s, u i * X i j * v j)).symm
  have hY : (∑ i : Fin s, ∑ j : Fin s, Complex.I * ((u i * Y i j * v j : ℝ) : ℂ)) =
      Complex.I * ((∑ i : Fin s, ∑ j : Fin s, u i * Y i j * v j : ℝ) : ℂ) := by
    have h1 : ∀ i : Fin s,
        (∑ j : Fin s, Complex.I * ((u i * Y i j * v j : ℝ) : ℂ)) =
          Complex.I * ((∑ j : Fin s, u i * Y i j * v j : ℝ) : ℂ) := by
      intro i
      rw [Complex.ofReal_sum Finset.univ]
      rw [Finset.mul_sum Finset.univ]
    simp_rw [h1]
    rw [Complex.ofReal_sum Finset.univ]
    rw [Finset.mul_sum Finset.univ]
  rw [hX, hY]

lemma quadFormC_siegelOmega_ofReal {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ)
    (v : Fin s → ℝ) :
    quadFormC (siegelOmega X Y) (fun i => (v i : ℂ)) =
      ((quadFormR X v : ℝ) : ℂ) + Complex.I * ((quadFormR Y v : ℝ) : ℂ) := by
  simpa [quadFormC, quadFormR] using bilinearC_siegelOmega_ofReal X Y v v

lemma dotC_ofReal {s : ℕ} (u b : Fin s → ℝ) :
    dotC (fun i => (u i : ℂ)) (fun i => (b i : ℂ)) =
      ((∑ i, u i * b i : ℝ) : ℂ) := by
  simp [dotC, Complex.ofReal_sum, Complex.ofReal_mul]

lemma re_pi_I_mul_quad_add {A B D : ℝ} :
    (Real.pi * Complex.I * ((A : ℂ) + Complex.I * (B : ℂ)) +
      2 * Real.pi * Complex.I * (D : ℂ)).re = -Real.pi * B := by
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

lemma norm_thetaTermC_real {s : ℕ} (a b : Fin s → ℝ)
    (X Y : Matrix (Fin s) (Fin s) ℝ) (n : Fin s → ℤ) :
    ‖thetaTermC a (fun i => (b i : ℂ)) (siegelOmega X Y) n‖ =
      Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ) + a i)) := by
  unfold thetaTermC
  rw [Complex.norm_exp]
  have hquad := quadFormC_siegelOmega_ofReal X Y (fun i => (n i : ℝ) + a i)
  have hdot := dotC_ofReal (fun i => (n i : ℝ) + a i) b
  rw [hquad, hdot]
  exact congrArg Real.exp (re_pi_I_mul_quad_add
    (A := quadFormR X (fun i => (n i : ℝ) + a i))
    (B := quadFormR Y (fun i => (n i : ℝ) + a i))
    (D := ∑ i, ((n i : ℝ) + a i) * b i))

lemma thetaTermC_zero {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) :
    thetaTermC (0 : Fin s → ℝ) (0 : Fin s → ℂ) (siegelOmega X Y) (0 : Fin s → ℤ) = 1 := by
  simp [thetaTermC, quadFormC, bilinearC, dotC]

/-! ## Gaussian summability on `ℤ` and `Fin s → ℤ` -/

lemma summable_gaussian_int {μ a : ℝ} (hμ : 0 < μ) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * μ * ((n : ℝ) + a) ^ 2)) := by
  have h := (HurwitzZeta.hasSum_int_evenKernel a hμ).summable
  refine h.congr ?_
  intro n
  exact congrArg Real.exp (by ring)

lemma summable_gaussian_fin {s : ℕ} {μ : ℝ} (hμ : 0 < μ) (a : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      Real.exp (-Real.pi * μ * ∑ i, ((n i : ℝ) + a i) ^ 2)) := by
  have hind : ∀ s : ℕ, ∀ a : Fin s → ℝ,
      Summable (fun n : Fin s → ℤ =>
        ∏ i : Fin s, Real.exp (-Real.pi * μ * ((n i : ℝ) + a i) ^ 2)) := by
    intro s
    induction s with
    | zero =>
        intro a
        exact Summable.of_finite
    | succ s ih =>
        intro a
        let e : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) :=
          Fin.consEquiv (fun _ : Fin (s + 1) => ℤ)
        have h1 : Summable (fun m : ℤ =>
            Real.exp (-Real.pi * μ * ((m : ℝ) + a 0) ^ 2)) :=
          summable_gaussian_int hμ
        have h2 : Summable (fun n : Fin s → ℤ =>
            ∏ i : Fin s, Real.exp (-Real.pi * μ * ((n i : ℝ) + a i.succ) ^ 2)) :=
          ih (fun i => a i.succ)
        have h1nn : ∀ m : ℤ,
            0 ≤ Real.exp (-Real.pi * μ * ((m : ℝ) + a 0) ^ 2) :=
          fun m => (Real.exp_pos (-Real.pi * μ * ((m : ℝ) + a 0) ^ 2)).le
        have h2nn : ∀ n : Fin s → ℤ,
            0 ≤ ∏ i : Fin s, Real.exp (-Real.pi * μ * ((n i : ℝ) + a i.succ) ^ 2) :=
          fun n => Finset.prod_nonneg
            (fun i _ => (Real.exp_pos (-Real.pi * μ * ((n i : ℝ) + a i.succ) ^ 2)).le)
        have h12 : Summable (fun p : ℤ × (Fin s → ℤ) =>
            Real.exp (-Real.pi * μ * ((p.1 : ℝ) + a 0) ^ 2) *
              ∏ i : Fin s, Real.exp (-Real.pi * μ * ((p.2 i : ℝ) + a i.succ) ^ 2)) :=
          Summable.mul_of_nonneg
            (f := fun m : ℤ => Real.exp (-Real.pi * μ * ((m : ℝ) + a 0) ^ 2))
            (g := fun n : Fin s → ℤ =>
              ∏ i : Fin s, Real.exp (-Real.pi * μ * ((n i : ℝ) + a i.succ) ^ 2))
            h1 h2 h1nn h2nn
        have hcomp : ((fun n : Fin (s + 1) → ℤ =>
              ∏ i : Fin (s + 1), Real.exp (-Real.pi * μ * ((n i : ℝ) + a i) ^ 2)) ∘ e) =
            (fun p : ℤ × (Fin s → ℤ) =>
              Real.exp (-Real.pi * μ * ((p.1 : ℝ) + a 0) ^ 2) *
                ∏ i : Fin s, Real.exp (-Real.pi * μ * ((p.2 i : ℝ) + a i.succ) ^ 2)) := by
          funext p
          have hp : e p = Fin.cons p.1 p.2 :=
            Fin.consEquiv_apply (fun _ : Fin (s + 1) => ℤ) p
          rw [Function.comp_apply, hp, Fin.prod_univ_succ]
          simp [Fin.cons_zero, Fin.cons_succ]
        have h12' : Summable ((fun n : Fin (s + 1) → ℤ =>
              ∏ i : Fin (s + 1), Real.exp (-Real.pi * μ * ((n i : ℝ) + a i) ^ 2)) ∘ e) := by
          rw [hcomp]
          exact h12
        exact (Equiv.summable_iff e).mp h12'
  have hprod := hind s a
  refine hprod.congr ?_
  intro n
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]

/-! ## Absolute summability of theta terms -/

theorem summable_siegelTheta_term {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hY : HasMinEigGe Y μ) (hμ : 0 < μ) (a b : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      ‖thetaTermC a (fun i => (b i : ℂ)) (siegelOmega X Y) n‖) := by
  have hbound : ∀ n : Fin s → ℤ,
      Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ) + a i)) ≤
        Real.exp (-Real.pi * μ * ∑ i, ((n i : ℝ) + a i) ^ 2) := by
    intro n
    have h := hY.2 (fun i => (n i : ℝ) + a i)
    have hmul : Real.pi * (μ * ∑ i, ((n i : ℝ) + a i) ^ 2) ≤
        Real.pi * quadFormR Y (fun i => (n i : ℝ) + a i) :=
      mul_le_mul_of_nonneg_left h Real.pi_pos.le
    have hneg := neg_le_neg hmul
    refine Real.exp_le_exp.mpr ?_
    calc
      -Real.pi * quadFormR Y (fun i => (n i : ℝ) + a i)
          = -(Real.pi * quadFormR Y (fun i => (n i : ℝ) + a i)) := by ring
      _ ≤ -(Real.pi * (μ * ∑ i, ((n i : ℝ) + a i) ^ 2)) := hneg
      _ = -Real.pi * μ * ∑ i, ((n i : ℝ) + a i) ^ 2 := by ring
  have hsum := summable_gaussian_fin (s := s) hμ a
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum
  intro n
  calc
    ‖thetaTermC a (fun i => (b i : ℂ)) (siegelOmega X Y) n‖
        = Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ) + a i)) :=
          norm_thetaTermC_real a b X Y n
    _ ≤ Real.exp (-Real.pi * μ * ∑ i, ((n i : ℝ) + a i) ^ 2) := hbound n

lemma summable_siegelTheta {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hY : HasMinEigGe Y μ) (hμ : 0 < μ) (a b : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      thetaTermC a (fun i => (b i : ℂ)) (siegelOmega X Y) n) :=
  Summable.of_norm (summable_siegelTheta_term hY hμ a b)

end ContinuousPhaseDupLean4
