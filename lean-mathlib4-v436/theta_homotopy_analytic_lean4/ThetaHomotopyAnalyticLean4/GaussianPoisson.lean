import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Multi-dimensional Gaussian Poisson Summation and Banaszczyk's Lemma

This module defines the real bilinear/quadratic forms and proves the
`s`-dimensional shifted Gaussian Poisson summation identity purely by
induction on `s` via the Schur complement and Mathlib's 1D Jacobi theta
transformation `Complex.tsum_exp_neg_quadratic`.

From this identity we derive:
1. `thetaReal_shift_le_zero`: shifting a real lattice Gaussian never increases
   its sum (`θ(M, a) ≤ θ(M, 0)` for any SPD `M` and any `a : Fin s → ℝ`).
2. `thetaReal_scale_two_le`: `θ(M, 0) ≤ 2^(s/2) * θ(2 • M, 0)`.
3. `banaszczyk_tail_bound`: for any SPD `Y` with `∀ n ≠ 0, a ≤ quadFormR Y n`,
   `τ(Y, t) ≤ eps / (1 - eps)` where `eps = (2β · exp(1 - 2β))^(s/2)` and
   `β = 2π t a / s > 1/2`.
-/

noncomputable section

namespace ThetaHomotopyAnalyticLean4

open Matrix Complex
open scoped BigOperators

/-! ## Core real quadratic-form definitions -/

/-- Real bilinear dot product on `Fin s → ℝ`. -/
def dotR {s : ℕ} (u v : Fin s → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Real bilinear form associated to a matrix `M`. -/
def bilinearR {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (u v : Fin s → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * M i j * v j

/-- Real quadratic form associated to a matrix `M`. -/
def quadFormR {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) : ℝ :=
  bilinearR M v v

/-- Symmetric real matrix with quadratic form bounded below by `μ ‖v‖²`. -/
def HasMinEigGe {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (μ : ℝ) : Prop :=
  M.IsSymm ∧ ∀ v : Fin s → ℝ, μ * ∑ i, (v i) ^ 2 ≤ quadFormR M v

/-- Shifted real lattice Gaussian sum `∑_{n ∈ ℤ^s} exp(-π (n + a)ᵀ M (n + a))`. -/
def thetaReal {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (a : Fin s → ℝ) : ℝ :=
  ∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadFormR M (fun i => (n i : ℝ) + a i))

/-- Complex shifted lattice Gaussian sum with linear phase `b`. -/
def thetaGaussianC {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ) : ℂ :=
  ∑' n : Fin s → ℤ,
    Complex.exp
      (-(Real.pi : ℂ) * ((quadFormR M (fun i => (n i : ℝ) + a i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((dotR (fun i => (n i : ℝ) + a i) b : ℝ) : ℂ))

/-- Nonzero-vector lattice tail `τ(Y, t) = ∑_{n ≠ 0} exp(-2π t nᵀ Y n)`. -/
def thetaTail {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (t : ℝ) : ℝ :=
  ∑' n : {n : Fin s → ℤ // n ≠ 0},
    Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ)))

/-! ## Basic algebra for `dotR`, `bilinearR`, `quadFormR` -/

lemma dotR_comm {s : ℕ} (u v : Fin s → ℝ) : dotR u v = dotR v u := by
  simp only [dotR]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dotR_add_left {s : ℕ} (u₁ u₂ v : Fin s → ℝ) :
    dotR (u₁ + u₂) v = dotR u₁ v + dotR u₂ v := by
  simp [dotR, add_mul, Finset.sum_add_distrib]

lemma dotR_add_right {s : ℕ} (u v₁ v₂ : Fin s → ℝ) :
    dotR u (v₁ + v₂) = dotR u v₁ + dotR u v₂ := by
  simp [dotR, mul_add, Finset.sum_add_distrib]

lemma dotR_sub_right {s : ℕ} (u v₁ v₂ : Fin s → ℝ) :
    dotR u (v₁ - v₂) = dotR u v₁ - dotR u v₂ := by
  simp [dotR, mul_sub, Finset.sum_sub_distrib]

lemma dotR_smul_left {s : ℕ} (c : ℝ) (u v : Fin s → ℝ) :
    dotR (c • u) v = c * dotR u v := by
  simp only [dotR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma dotR_smul_right {s : ℕ} (c : ℝ) (u v : Fin s → ℝ) :
    dotR u (c • v) = c * dotR u v := by
  simp only [dotR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma quadFormR_eq_dotProduct_mulVec {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (v : Fin s → ℝ) :
    quadFormR M v = star v ⬝ᵥ M.mulVec v := by
  simp only [quadFormR, bilinearR, dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinearR_smul_matrix {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (c : ℝ)
    (u v : Fin s → ℝ) :
    bilinearR (c • M) u v = c * bilinearR M u v := by
  simp only [bilinearR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma quadFormR_smul_matrix {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (c : ℝ)
    (v : Fin s → ℝ) :
    quadFormR (c • M) v = c * quadFormR M v :=
  bilinearR_smul_matrix M c v v

lemma bilinearR_add_left {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (u₁ u₂ v : Fin s → ℝ) :
    bilinearR M (u₁ + u₂) v = bilinearR M u₁ v + bilinearR M u₂ v := by
  simp [bilinearR, add_mul, Finset.sum_add_distrib]

lemma bilinearR_add_right {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (u v₁ v₂ : Fin s → ℝ) :
    bilinearR M u (v₁ + v₂) = bilinearR M u v₁ + bilinearR M u v₂ := by
  simp [bilinearR, mul_add, Finset.sum_add_distrib]

lemma bilinearR_smul_left {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (c : ℝ)
    (u v : Fin s → ℝ) :
    bilinearR M (c • u) v = c * bilinearR M u v := by
  simp only [bilinearR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma bilinearR_smul_right {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (c : ℝ)
    (u v : Fin s → ℝ) :
    bilinearR M u (c • v) = c * bilinearR M u v := by
  simp only [bilinearR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma bilinearR_swap {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.IsSymm)
    (u v : Fin s → ℝ) :
    bilinearR M u v = bilinearR M v u := by
  unfold bilinearR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM.apply i j]
  ring

lemma quadFormR_add {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.IsSymm)
    (u v : Fin s → ℝ) :
    quadFormR M (u + v) = quadFormR M u + 2 * bilinearR M u v + quadFormR M v := by
  unfold quadFormR
  rw [bilinearR_add_left, bilinearR_add_right, bilinearR_add_right, bilinearR_swap hM u v]
  ring

lemma quadFormR_sub {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.IsSymm)
    (u v : Fin s → ℝ) :
    quadFormR M (u - v) = quadFormR M u - 2 * bilinearR M u v + quadFormR M v := by
  have h1 : u - v = u + (-1 : ℝ) • v := by funext i; simp [sub_eq_add_neg]
  rw [h1, quadFormR_add hM, bilinearR_smul_right]
  have hq : quadFormR M ((-1 : ℝ) • v) = quadFormR M v := by
    unfold quadFormR; rw [bilinearR_smul_left, bilinearR_smul_right]; ring
  rw [hq]
  ring

lemma quadFormR_neg {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    quadFormR M (-v) = quadFormR M v := by
  simp only [quadFormR, bilinearR, Pi.neg_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma quadFormR_smul_vector {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (c : ℝ)
    (v : Fin s → ℝ) :
    quadFormR M (c • v) = c ^ 2 * quadFormR M v := by
  unfold quadFormR
  rw [bilinearR_smul_left, bilinearR_smul_right]
  ring

lemma quadFormR_zero {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) :
    quadFormR M (0 : Fin s → ℝ) = 0 := by
  simp [quadFormR, bilinearR]

lemma quadFormR_nonneg {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hM : HasMinEigGe M μ) (hμ : 0 ≤ μ) (v : Fin s → ℝ) :
    0 ≤ quadFormR M v :=
  le_trans (mul_nonneg hμ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hM.2 v)

lemma hasMinEigGe_of_posDef {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosDef) :
    ∃ μ > 0, HasMinEigGe M μ := by
  by_cases hs : s = 0
  · subst hs
    exact ⟨1, one_pos, hM.isHermitian, fun v => by simp [quadFormR, bilinearR]⟩
  · have hne : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
    let μ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin s => hM.isHermitian.eigenvalues i)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hM.eigenvalues_pos i
    refine ⟨μ, hμ_pos, hM.isHermitian, fun v => ?_⟩
    rw [quadFormR_eq_dotProduct_mulVec]
    let hU := hM.isHermitian.eigenvectorUnitary
    let w : Fin s → ℝ := star (hU : Matrix (Fin s) (Fin s) ℝ) *ᵥ v
    have hquad : star v ⬝ᵥ M.mulVec v = ∑ i : Fin s, hM.isHermitian.eigenvalues i * (w i) ^ 2 := by
      have hspec_eq : M = (hU : Matrix (Fin s) (Fin s) ℝ) *
          diagonal hM.isHermitian.eigenvalues * star (hU : Matrix (Fin s) (Fin s) ℝ) := by
        have h := hM.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        simpa [hU, Function.comp_def] using h
      conv_lhs => rw [hspec_eq]
      have h1 : star v ⬝ᵥ ((hU : Matrix (Fin s) (Fin s) ℝ) *ᵥ
          (diagonal hM.isHermitian.eigenvalues *ᵥ (star (hU : Matrix (Fin s) (Fin s) ℝ) *ᵥ v))) =
          w ⬝ᵥ (diagonal hM.isHermitian.eigenvalues *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec]
        have hvm : star v ᵥ* (hU : Matrix (Fin s) (Fin s) ℝ) = w := by
          funext j
          simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_apply,
            star_trivial]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hvm]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hnorm : ∑ i : Fin s, (w i) ^ 2 = ∑ i : Fin s, (v i) ^ 2 := by
      have hUU : (hU : Matrix (Fin s) (Fin s) ℝ) * star (hU : Matrix (Fin s) (Fin s) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hU.2
      have hdot : w ⬝ᵥ w = v ⬝ᵥ v := by
        simp only [w]
        rw [Matrix.dotProduct_mulVec]
        have hvm : (star (hU : Matrix (Fin s) (Fin s) ℝ) *ᵥ v) ᵥ*
            star (hU : Matrix (Fin s) (Fin s) ℝ) =
            (hU : Matrix (Fin s) (Fin s) ℝ) *ᵥ (star (hU : Matrix (Fin s) (Fin s) ℝ) *ᵥ v) := by
          funext j
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_apply, star_trivial]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hvm, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      simpa [dotProduct, sq] using hdot
    rw [hquad, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

lemma posDef_of_hasMinEigGe {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hM : HasMinEigGe M μ) (hμ : 0 < μ) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.1, fun v hv => ?_⟩
  rw [← quadFormR_eq_dotProduct_mulVec]
  have hsum_pos : 0 < ∑ i : Fin s, (v i) ^ 2 := by
    have ⟨i, hi⟩ : ∃ i : Fin s, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  exact lt_of_lt_of_le (mul_pos hμ hsum_pos) (hM.2 v)

lemma hasMinEigGe_smul_pos {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} {μ c : ℝ}
    (hM : HasMinEigGe M μ) (hc : 0 ≤ c) :
    HasMinEigGe (c • M) (c * μ) := by
  refine ⟨hM.1.smul c, fun v => ?_⟩
  rw [quadFormR_smul_matrix, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM.2 v) hc

/-! ## Summability of real lattice Gaussians -/

lemma summable_gaussian_int {μ a : ℝ} (hμ : 0 < μ) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * μ * ((n : ℝ) + a) ^ 2)) := by
  have h := (HurwitzZeta.hasSum_int_evenKernel a hμ).summable
  exact h.congr fun n => congrArg Real.exp (by ring)

lemma summable_gaussian_fin {s : ℕ} {μ : ℝ} (hμ : 0 < μ) (a : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      Real.exp (-Real.pi * μ * ∑ i, ((n i : ℝ) + a i) ^ 2)) := by
  have hind : ∀ s : ℕ, ∀ a : Fin s → ℝ,
      Summable (fun n : Fin s → ℤ =>
        ∏ i : Fin s, Real.exp (-Real.pi * μ * ((n i : ℝ) + a i) ^ 2)) := by
    intro s
    induction s with
    | zero => intro _; exact Summable.of_finite
    | succ s ih =>
        intro a
        let e : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) :=
          Fin.consEquiv (fun _ : Fin (s + 1) => ℤ)
        have h1 := summable_gaussian_int (μ := μ) (a := a 0) hμ
        have h2 := ih (fun i => a i.succ)
        have h12 := Summable.mul_of_nonneg h1 h2
          (fun _ => (Real.exp_pos _).le)
          (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        have hcomp : ((fun n : Fin (s + 1) → ℤ =>
              ∏ i : Fin (s + 1), Real.exp (-Real.pi * μ * ((n i : ℝ) + a i) ^ 2)) ∘ e) =
            (fun p : ℤ × (Fin s → ℤ) =>
              Real.exp (-Real.pi * μ * ((p.1 : ℝ) + a 0) ^ 2) *
                ∏ i : Fin s, Real.exp (-Real.pi * μ * ((p.2 i : ℝ) + a i.succ) ^ 2)) := by
          funext p
          rw [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ]
          simp [Fin.cons_zero, Fin.cons_succ]
        rw [← Equiv.summable_iff e, hcomp]
        exact h12
  exact (hind s a).congr fun n => by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]

lemma summable_thetaReal {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosDef)
    (a : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      Real.exp (-Real.pi * quadFormR M (fun i => (n i : ℝ) + a i))) := by
  obtain ⟨μ, hμ, hMeig⟩ := hasMinEigGe_of_posDef hM
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    (summable_gaussian_fin hμ a)
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (hMeig.2 (fun i => (n i : ℝ) + a i)) Real.pi_pos.le
  linarith

lemma summable_thetaGaussianC_norm {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosDef)
    (a b : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      ‖Complex.exp
        (-(Real.pi : ℂ) * ((quadFormR M (fun i => (n i : ℝ) + a i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((dotR (fun i => (n i : ℝ) + a i) b : ℝ) : ℂ))‖) := by
  refine (summable_thetaReal hM a).congr fun n => ?_
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

lemma summable_thetaGaussianC {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosDef)
    (a b : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      Complex.exp
        (-(Real.pi : ℂ) * ((quadFormR M (fun i => (n i : ℝ) + a i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((dotR (fun i => (n i : ℝ) + a i) b : ℝ) : ℂ))) :=
  Summable.of_norm (summable_thetaGaussianC_norm hM a b)

lemma thetaReal_pos {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosDef)
    (a : Fin s → ℝ) :
    0 < thetaReal M a :=
  Summable.tsum_pos (summable_thetaReal hM a) (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-! ## 1D shifted Gaussian Poisson summation from `Complex.tsum_exp_neg_quadratic` -/

lemma tsum_gaussian_1d_poisson {m : ℝ} (hm : 0 < m) (a b : ℝ) :
    (∑' n : ℤ,
      Complex.exp
        (-(Real.pi : ℂ) * (m : ℂ) * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) + a : ℝ) : ℂ) * (b : ℂ))) =
    ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑' k : ℤ,
        Complex.exp
          (-(Real.pi : ℂ) / (m : ℂ) * (((k : ℝ) - b : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have h1 := Complex.tsum_exp_neg_quadratic (a := (m : ℂ)) (by simpa using hm)
    (-(m : ℂ) * (a : ℂ) + Complex.I * (b : ℂ))
  have hlhs : ∀ n : ℤ,
      Complex.exp
        (-(Real.pi : ℂ) * (m : ℂ) * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) + a : ℝ) : ℂ) * (b : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (a : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (n : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (-(m : ℂ) * (a : ℂ) + Complex.I * (b : ℂ)) * (n : ℂ)) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hrhs : ∀ k : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (a : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) / (m : ℂ) *
          ((k : ℂ) + Complex.I * (-(m : ℂ) * (a : ℂ) + Complex.I * (b : ℂ))) ^ 2) =
      Complex.exp (-(Real.pi : ℂ) / (m : ℂ) * (((k : ℝ) - b : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ)) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hm_ne]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; simp
    ring_nf
    simp only [hI2, hI3, hI4]
    ring
  have hpow : (1 : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) = ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    have hpos : (0 : ℝ) < m := hm
    have hcpow : (m : ℂ) ^ (1 / 2 : ℂ) = ((m ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      have h := Complex.ofReal_cpow hpos.le (1 / 2 : ℝ)
      simpa using h.symm
    rw [hcpow, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hpos.le]
  calc
    (∑' n : ℤ,
      Complex.exp
        (-(Real.pi : ℂ) * (m : ℂ) * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) + a : ℝ) : ℂ) * (b : ℂ)))
        = ∑' n : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (a : ℂ) ^ 2 +
                2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) *
              Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (n : ℂ) ^ 2 +
                2 * (Real.pi : ℂ) * (-(m : ℂ) * (a : ℂ) + Complex.I * (b : ℂ)) * (n : ℂ)) :=
          tsum_congr hlhs
    _ = Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (a : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) *
          ∑' n : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (n : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * (-(m : ℂ) * (a : ℂ) + Complex.I * (b : ℂ)) * (n : ℂ)) :=
          tsum_mul_left
    _ = Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (a : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) *
          ((1 / (m : ℂ) ^ (1 / 2 : ℂ)) *
            ∑' k : ℤ,
              Complex.exp (-(Real.pi : ℂ) / (m : ℂ) *
                ((k : ℂ) + Complex.I * (-(m : ℂ) * (a : ℂ) + Complex.I * (b : ℂ))) ^ 2)) := by
          rw [h1]
    _ = ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑' k : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (m : ℂ) * (a : ℂ) ^ 2 +
                2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) *
              Complex.exp (-(Real.pi : ℂ) / (m : ℂ) *
                ((k : ℂ) + Complex.I * (-(m : ℂ) * (a : ℂ) + Complex.I * (b : ℂ))) ^ 2) := by
          rw [hpow, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, tsum_mul_left]
    _ = ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑' k : ℤ,
            Complex.exp (-(Real.pi : ℂ) / (m : ℂ) * (((k : ℝ) - b : ℝ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ)) := by
          congr 1
          exact tsum_congr hrhs

/-! ## Schur complement helper lemmas -/

private def schurVec {s : ℕ} (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) : Fin s → ℝ :=
  fun i => M i.succ 0

private def schurComp {s : ℕ} (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  fun i j => M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0

private lemma schur_entry_pos {s : ℕ} {M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hM : M.PosDef) : 0 < M 0 0 := by
  have h := hM.dotProduct_mulVec_pos (x := Pi.single 0 (1 : ℝ)) (by
    intro heq
    have := congrFun heq 0
    simp at this)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma schur_quadForm_decomp {s : ℕ} {M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hMs : M.IsSymm) (hm : M 0 0 ≠ 0) (x : Fin (s + 1) → ℝ) :
    quadFormR M x =
      M 0 0 * (x 0 + (M 0 0)⁻¹ * dotR (schurVec M) (Fin.tail x)) ^ 2 +
        quadFormR (schurComp M) (Fin.tail x) := by
  unfold quadFormR bilinearR schurComp schurVec dotR
  rw [Fin.sum_univ_succ]
  have hrow0 : ∑ j : Fin (s + 1), x 0 * M 0 j * x j =
      x 0 * M 0 0 * x 0 + ∑ j : Fin s, x 0 * M j.succ 0 * x j.succ := by
    rw [Fin.sum_univ_succ]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hMs.apply 0 j.succ]
  have hrows : ∑ i : Fin s, ∑ j : Fin (s + 1), x i.succ * M i.succ j * x j =
      (∑ i : Fin s, x i.succ * M i.succ 0 * x 0) +
        ∑ i : Fin s, ∑ j : Fin s, x i.succ * M i.succ j.succ * x j.succ := by
    conv_lhs => arg 2; ext i; rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
  rw [hrow0, hrows]
  have htail : ∀ i : Fin s, Fin.tail x i = x i.succ := fun _ => rfl
  simp_rw [htail]
  have hsq : (∑ i : Fin s, M i.succ 0 * x i.succ) ^ 2 =
      ∑ i : Fin s, ∑ j : Fin s, x i.succ * ((M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) * x j.succ * M 0 0 := by
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp [hm]
  have hsub :
      ∑ i : Fin s, ∑ j : Fin s,
        x i.succ * (M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) * x j.succ =
      (∑ i : Fin s, ∑ j : Fin s, x i.succ * M i.succ j.succ * x j.succ) -
        ∑ i : Fin s, ∑ j : Fin s,
          x i.succ * ((M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) * x j.succ := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  have hcross : ∑ i : Fin s, x i.succ * M i.succ 0 * x 0 =
      ∑ j : Fin s, x 0 * M j.succ 0 * x j.succ :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hcross]
  have hcross2 : ∑ j : Fin s, x 0 * M j.succ 0 * x j.succ =
      x 0 * ∑ j : Fin s, M j.succ 0 * x j.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcross2]
  have hS2 : M 0 0 * ((M 0 0)⁻¹ * ∑ i : Fin s, M i.succ 0 * x i.succ) ^ 2 =
      ∑ i : Fin s, ∑ j : Fin s,
        x i.succ * ((M 0 0)⁻¹ * M i.succ 0 * M j.succ 0) * x j.succ := by
    have : M 0 0 * ((M 0 0)⁻¹ * ∑ i : Fin s, M i.succ 0 * x i.succ) ^ 2 =
        (M 0 0)⁻¹ * (∑ i : Fin s, M i.succ 0 * x i.succ) ^ 2 := by
      field_simp [hm]
    rw [this, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hexp :
      M 0 0 * (x 0 + (M 0 0)⁻¹ * ∑ i : Fin s, M i.succ 0 * x i.succ) ^ 2 =
        x 0 * M 0 0 * x 0 +
          2 * (x 0 * ∑ i : Fin s, M i.succ 0 * x i.succ) +
          M 0 0 * ((M 0 0)⁻¹ * ∑ i : Fin s, M i.succ 0 * x i.succ) ^ 2 := by
    field_simp [hm]
    ring
  rw [hexp, hS2]
  ring

private lemma schurComp_posDef {s : ℕ} {M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hM : M.PosDef) : (schurComp M).PosDef := by
  have hm := schur_entry_pos hM
  have hMs : M.IsSymm := hM.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, schurComp]
    rw [hMs.apply i.succ j.succ]
    ring
  · rw [← quadFormR_eq_dotProduct_mulVec]
    let x : Fin (s + 1) → ℝ := Fin.cons (-(M 0 0)⁻¹ * dotR (schurVec M) w) w
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hw
      funext i
      have := congrFun hx0 i.succ
      simpa [x, Fin.cons_succ] using this
    have hx_pos : 0 < quadFormR M x := by
      rw [quadFormR_eq_dotProduct_mulVec]
      exact hM.dotProduct_mulVec_pos hx_ne
    have hdec := schur_quadForm_decomp hMs hm.ne' x
    have htail : Fin.tail x = w := by funext i; simp [x, Fin.tail, Fin.cons_succ]
    have h0 : x 0 + (M 0 0)⁻¹ * dotR (schurVec M) w = 0 := by
      simp [x, Fin.cons_zero]
    rw [htail, h0] at hdec
    linarith

private lemma schur_det {s : ℕ} {M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hMs : M.IsSymm) (hm : M 0 0 ≠ 0) :
    M.det = M 0 0 * (schurComp M).det := by
  let L : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 1 else 0)
      else if j = 0 then (M 0 0)⁻¹ * M i 0
      else if i = j then 1 else 0
  let D : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    Matrix.of fun i j =>
      Fin.cases
        (Fin.cases (M 0 0) (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => schurComp M i' j') j)
        i
  have hfac : M = L * D * Lᵀ := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, L, D, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp
    · have hinner0 : (∑ l : Fin (s + 1), L 0 l * D l 0) = M 0 0 := by
        rw [Fin.sum_univ_succ]; simp [L, D]
      have hinnerS : ∀ k' : Fin s, (∑ l : Fin (s + 1), L 0 l * D l k'.succ) = 0 := by
        intro k'; rw [Fin.sum_univ_succ]; simp [L, D]
      change M 0 j'.succ = ∑ k : Fin (s + 1), (∑ l : Fin (s + 1), L 0 l * D l k) * L j'.succ k
      rw [Fin.sum_univ_succ, hinner0]
      simp only [hinnerS, zero_mul, Finset.sum_const_zero, add_zero]
      simp only [L, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      field_simp [hm]
      exact (hMs.apply 0 j'.succ).symm
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, L, D, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, mul_one, Fin.succ_ne_zero, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, ↓reduceIte, Fin.succ_ne_zero]
      field_simp [hm]
      simp
    · have hinner0 : (∑ l : Fin (s + 1), L i'.succ l * D l 0) = M i'.succ 0 := by
        rw [Fin.sum_univ_succ]
        simp only [L, D, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.cases_zero,
          Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero]
        field_simp [hm]
      have hinnerS : ∀ k' : Fin s,
          (∑ l : Fin (s + 1), L i'.succ l * D l k'.succ) = schurComp M i' k' := by
        intro k'
        rw [Fin.sum_univ_succ]
        simp only [L, D, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.cases_zero,
          Fin.cases_succ, mul_zero, zero_add]
        rw [Finset.sum_eq_single i']
        · simp
        · intro l _ hl
          have : i'.succ ≠ l.succ := fun h => hl (Fin.succ_injective _ h).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i') h
      change M i'.succ j'.succ = ∑ k : Fin (s + 1), (∑ l : Fin (s + 1), L i'.succ l * D l k) * L j'.succ k
      rw [Fin.sum_univ_succ, hinner0]
      have hrest : ∑ k : Fin s,
          (∑ l : Fin (s + 1), L i'.succ l * D l k.succ) * L j'.succ k.succ =
          schurComp M i' j' := by
        rw [Finset.sum_eq_single j']
        · rw [hinnerS j']; simp [L]
        · intro k _ hk
          have : j'.succ ≠ k.succ := fun h => hk (Fin.succ_injective _ h).symm
          simp [L, this]
        · intro h; exact absurd (Finset.mem_univ j') h
      rw [hrest]
      simp only [L, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, schurComp]
      ring
  have hL_det : L.det = 1 := by
    rw [Matrix.det_succ_row_zero]
    rw [Fin.sum_univ_succ]
    simp only [L, Matrix.of_apply, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succ_ne_zero,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hsub : L.submatrix Fin.succ Fin.succ = (1 : Matrix (Fin s) (Fin s) ℝ) := by
      ext i j
      simp [L, Matrix.submatrix_apply, Fin.succ_ne_zero, Matrix.one_apply, Fin.succ_inj]
    have hsub_eq : (L.submatrix Fin.succ (Fin.succAbove 0)) = L.submatrix Fin.succ Fin.succ := rfl
    rw [hsub_eq, hsub, Matrix.det_one]
  have hD_det : D.det = M 0 0 * (schurComp M).det := by
    rw [Matrix.det_succ_row_zero]
    rw [Fin.sum_univ_succ]
    simp only [D, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, pow_zero,
      one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hsub : D.submatrix Fin.succ (Fin.succAbove 0) = schurComp M := by
      ext i j
      simp [D, Matrix.submatrix_apply]
    rw [hsub]
  calc M.det = (L * D * Lᵀ).det := congrArg Matrix.det hfac
    _ = L.det * D.det * L.det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    _ = M 0 0 * (schurComp M).det := by rw [hL_det, hD_det]; ring

private lemma schur_inv_quadForm {s : ℕ} {M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hM : M.PosDef) (k : Fin (s + 1) → ℝ) :
    quadFormR M⁻¹ k =
      (M 0 0)⁻¹ * (k 0) ^ 2 +
        quadFormR (schurComp M)⁻¹ (Fin.tail k - (k 0 * (M 0 0)⁻¹) • schurVec M) := by
  have hm := schur_entry_pos hM
  have hS := schurComp_posDef hM
  have hSs : (schurComp M).IsSymm := hS.isHermitian
  have hSinv_s : (schurComp M)⁻¹.IsSymm := by
    exact hS.inv.isHermitian
  let Sinv := (schurComp M)⁻¹
  let v := schurVec M
  let w : Fin s → ℝ := Sinv.mulVec v
  let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    Matrix.of fun i j =>
      Fin.cases
        (Fin.cases ((M 0 0)⁻¹ + (M 0 0)⁻¹ ^ 2 * dotR v w) (fun j' => -(M 0 0)⁻¹ * w j') j)
        (fun i' => Fin.cases (-(M 0 0)⁻¹ * w i') (fun j' => Sinv i' j') j)
        i
  have hSSinv : schurComp M * Sinv = 1 :=
    Matrix.mul_nonsing_inv (schurComp M) (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hM'_mul : ∀ i' : Fin s,
      (∑ l : Fin s, M i'.succ l.succ * w l) = v i' + (M 0 0)⁻¹ * v i' * dotR v w := by
    intro i'
    have h1 : ((schurComp M) *ᵥ w) i' = v i' := by
      simp only [w, Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
    simp only [Matrix.mulVec, dotProduct, schurComp] at h1
    have h2 : ∑ l : Fin s, (M i'.succ l.succ - (M 0 0)⁻¹ * v i' * v l) * w l =
        (∑ l : Fin s, M i'.succ l.succ * w l) - (M 0 0)⁻¹ * v i' * dotR v w := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp only [dotR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change ∑ l : Fin s, (M i'.succ l.succ - (M 0 0)⁻¹ * v i' * v l) * w l = v i' at h1
    linarith
  have hMB : M * B = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, B, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hsum : ∑ l : Fin s, M 0 l.succ * (-(M 0 0)⁻¹ * w l) = -(M 0 0)⁻¹ * dotR v w := by
        simp only [dotR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hsym : M 0 l.succ = M l.succ 0 := (show M.IsSymm from hM.isHermitian).apply 0 l.succ |>.symm
        rw [hsym]
        simp only [v, schurVec]
        ring
      rw [hsum]
      field_simp [hm.ne']
      ring
    · simp only [Matrix.mul_apply, Matrix.one_apply, (Fin.succ_ne_zero j').symm, ↓reduceIte,
        B, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hsum : ∑ l : Fin s, M 0 l.succ * Sinv l j' = w j' := by
        change ∑ l : Fin s, M 0 l.succ * Sinv l j' = ∑ l : Fin s, Sinv j' l * v l
        refine Finset.sum_congr rfl fun l _ => ?_
        have hsym : M 0 l.succ = M l.succ 0 := (show M.IsSymm from hM.isHermitian).apply 0 l.succ |>.symm
        have hSsym : Sinv l j' = Sinv j' l := (hSinv_s.apply l j').symm
        rw [hsym, hSsym]
        simp only [v, schurVec]
        ring
      rw [hsum]
      field_simp [hm.ne']
      ring
    · simp only [Matrix.mul_apply, Matrix.one_apply, Fin.succ_ne_zero i', ↓reduceIte,
        B, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hsum : ∑ l : Fin s, M i'.succ l.succ * (-(M 0 0)⁻¹ * w l) =
          -(M 0 0)⁻¹ * (∑ l : Fin s, M i'.succ l.succ * w l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum, hM'_mul i']
      change v i' * ((M 0 0)⁻¹ + (M 0 0)⁻¹ ^ 2 * dotR v w) +
          -(M 0 0)⁻¹ * (v i' + (M 0 0)⁻¹ * v i' * dotR v w) = 0
      field_simp [hm.ne']
      ring
    · simp only [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj, B, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have h1 := congrFun (congrFun hSSinv i') j'
      simp only [Matrix.mul_apply, Matrix.one_apply, schurComp] at h1
      have h2 : ∑ l : Fin s, (M i'.succ l.succ - (M 0 0)⁻¹ * v i' * v l) * Sinv l j' =
          (∑ l : Fin s, M i'.succ l.succ * Sinv l j') - (M 0 0)⁻¹ * v i' * w j' := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        change ∑ l : Fin s, (M 0 0)⁻¹ * v i' * v l * Sinv l j' =
          (M 0 0)⁻¹ * v i' * ∑ l : Fin s, Sinv j' l * v l
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hSsym : Sinv l j' = Sinv j' l := (hSinv_s.apply l j').symm
        rw [hSsym]
        ring
      change ∑ l : Fin s, (M i'.succ l.succ - (M 0 0)⁻¹ * v i' * v l) * Sinv l j' =
        if i' = j' then 1 else 0 at h1
      rw [h2] at h1
      change v i' * (-(M 0 0)⁻¹ * w j') + ∑ l : Fin s, M i'.succ l.succ * Sinv l j' =
        if i' = j' then 1 else 0
      linarith
  have hMinv : M⁻¹ = B := by
    have hMM : M⁻¹ * M = 1 :=
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * B) := by rw [hMB]
      _ = (M⁻¹ * M) * B := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * B := by rw [hMM]
      _ = B := Matrix.one_mul _
  rw [hMinv]
  unfold quadFormR bilinearR
  rw [Fin.sum_univ_succ]
  have h00 : ∑ j : Fin (s + 1), k 0 * B 0 j * k j =
      k 0 * ((M 0 0)⁻¹ + (M 0 0)⁻¹ ^ 2 * dotR v w) * k 0 +
        ∑ j' : Fin s, k 0 * (-(M 0 0)⁻¹ * w j') * k j'.succ := by
    rw [Fin.sum_univ_succ]
    simp [B]
  have hrest : ∑ i' : Fin s, ∑ j : Fin (s + 1), k i'.succ * B i'.succ j * k j =
      (∑ i' : Fin s, k i'.succ * (-(M 0 0)⁻¹ * w i') * k 0) +
        ∑ i' : Fin s, ∑ j' : Fin s, k i'.succ * Sinv i' j' * k j'.succ := by
    conv_lhs => arg 2; ext i'; rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    simp [B]
  rw [h00, hrest]
  have hrhs : quadFormR (schurComp M)⁻¹ (Fin.tail k - (k 0 * (M 0 0)⁻¹) • schurVec M) =
      quadFormR Sinv (Fin.tail k) - 2 * bilinearR Sinv (Fin.tail k) ((k 0 * (M 0 0)⁻¹) • v) +
        quadFormR Sinv ((k 0 * (M 0 0)⁻¹) • v) :=
    quadFormR_sub hSinv_s (Fin.tail k) ((k 0 * (M 0 0)⁻¹) • v)
  change _ = (M 0 0)⁻¹ * (k 0) ^ 2 +
      quadFormR (schurComp M)⁻¹ (Fin.tail k - (k 0 * (M 0 0)⁻¹) • schurVec M)
  rw [hrhs, bilinearR_smul_right, quadFormR_smul_vector]
  have hbil : bilinearR Sinv (Fin.tail k) v = ∑ j' : Fin s, w j' * k j'.succ := by
    rw [bilinearR_swap hSinv_s]
    simp only [bilinearR, w, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by
      have hss : Sinv j' i' = Sinv i' j' := hSinv_s.apply i' j'
      change v j' * Sinv j' i' * k i'.succ = Sinv i' j' * v j' * k i'.succ
      rw [hss]; ring
  have hqvv : quadFormR Sinv v = dotR v w := by
    rw [quadFormR_eq_dotProduct_mulVec]
    rfl
  rw [hbil, hqvv]
  have htail_q : quadFormR Sinv (Fin.tail k) =
      ∑ i' : Fin s, ∑ j' : Fin s, k i'.succ * Sinv i' j' * k j'.succ := rfl
  rw [htail_q]
  have hs1 : ∑ j' : Fin s, k 0 * (-(M 0 0)⁻¹ * w j') * k j'.succ =
      -(k 0 * (M 0 0)⁻¹) * ∑ j' : Fin s, w j' * k j'.succ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hs2 : ∑ i' : Fin s, k i'.succ * (-(M 0 0)⁻¹ * w i') * k 0 =
      -(k 0 * (M 0 0)⁻¹) * ∑ j' : Fin s, w j' * k j'.succ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1, hs2]
  ring

/-! ## Multi-dimensional Gaussian Poisson summation theorem -/

theorem thetaGaussianC_poisson :
    ∀ {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (_hM : M.PosDef) (a b : Fin s → ℝ),
      thetaGaussianC M a b =
        ((M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑' k : Fin s → ℤ,
            Complex.exp
              (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (k i : ℝ) - b i) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((dotR (fun i => (k i : ℝ)) a : ℝ) : ℂ)) := by
  intro s
  induction s with
  | zero =>
      intro M _hM a b
      have hdet : M.det = 1 := Matrix.det_isEmpty
      simp [thetaGaussianC, hdet, quadFormR, bilinearR, dotR]
  | succ s ih =>
      intro M hM a b
      have hm := schur_entry_pos hM
      have hS := schurComp_posDef hM
      let m := M 0 0
      let v := schurVec M
      let S := schurComp M
      let e : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (s + 1) => ℤ)
      -- Rewrite LHS via Fin.consEquiv and apply 1D Poisson summation on the first coordinate
      have hsumL := summable_thetaGaussianC hM a b
      have hsumLP : Summable (fun p : ℤ × (Fin s → ℤ) =>
          Complex.exp
            (-(Real.pi : ℂ) * ((quadFormR M (fun i => (e p i : ℝ) + a i) : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((dotR (fun i => (e p i : ℝ) + a i) b : ℝ) : ℂ))) :=
        hsumL.comp_injective e.injective
      have hsumLP_swap : Summable (fun p : (Fin s → ℤ) × ℤ =>
          Complex.exp
            (-(Real.pi : ℂ) * ((quadFormR M (fun i => (e (p.2, p.1) i : ℝ) + a i) : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((dotR (fun i => (e (p.2, p.1) i : ℝ) + a i) b : ℝ) : ℂ))) :=
        hsumLP.comp_injective (Equiv.prodComm (Fin s → ℤ) ℤ).injective
      have hL1 : thetaGaussianC M a b =
          ∑' n' : Fin s → ℤ,
            Complex.exp
              (-(Real.pi : ℂ) * ((quadFormR S (fun i => (n' i : ℝ) + a i.succ) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((dotR (fun i => (n' i : ℝ) + a i.succ)
                    (fun i => b i.succ - m⁻¹ * b 0 * v i) : ℝ) : ℂ)) *
            ∑' n0 : ℤ,
              Complex.exp
                (-(Real.pi : ℂ) * (m : ℂ) *
                    (((n0 : ℝ) + (a 0 + m⁻¹ * dotR v (fun i => (n' i : ℝ) + a i.succ)) : ℝ) : ℂ) ^ 2 +
                  2 * (Real.pi : ℂ) * Complex.I *
                    (((n0 : ℝ) + (a 0 + m⁻¹ * dotR v (fun i => (n' i : ℝ) + a i.succ)) : ℝ) : ℂ) *
                    (b 0 : ℂ)) := by
        unfold thetaGaussianC
        rw [← Equiv.tsum_eq e]
        have hcomm : (∑' p : ℤ × (Fin s → ℤ),
            Complex.exp
              (-(Real.pi : ℂ) * ((quadFormR M (fun i => (e p i : ℝ) + a i) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((dotR (fun i => (e p i : ℝ) + a i) b : ℝ) : ℂ))) =
          ∑' p : (Fin s → ℤ) × ℤ,
            Complex.exp
              (-(Real.pi : ℂ) * ((quadFormR M (fun i => (e (p.2, p.1) i : ℝ) + a i) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((dotR (fun i => (e (p.2, p.1) i : ℝ) + a i) b : ℝ) : ℂ)) :=
          (Equiv.tsum_eq (Equiv.prodComm (Fin s → ℤ) ℤ) (fun p =>
            Complex.exp
              (-(Real.pi : ℂ) * ((quadFormR M (fun i => (e p i : ℝ) + a i) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((dotR (fun i => (e p i : ℝ) + a i) b : ℝ) : ℂ)))).symm
        rw [hcomm, Summable.tsum_prod' hsumLP_swap (fun n' => hsumLP_swap.prod_factor n')]
        refine tsum_congr fun n' => ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun n0 => ?_
        rw [← Complex.exp_add]
        congr 1
        have htail : Fin.tail (fun i : Fin (s + 1) => (e (n0, n') i : ℝ) + a i) =
            fun i : Fin s => (n' i : ℝ) + a i.succ := by
          funext i; simp [e, Fin.tail, Fin.consEquiv_apply, Fin.cons_succ]
        have h0 : (e (n0, n') 0 : ℝ) + a 0 = (n0 : ℝ) + a 0 := by
          simp [e, Fin.consEquiv_apply, Fin.cons_zero]
        have hd : dotR (fun i : Fin (s + 1) => (e (n0, n') i : ℝ) + a i) b =
            ((n0 : ℝ) + a 0) * b 0 +
              dotR (fun i : Fin s => (n' i : ℝ) + a i.succ) (fun i => b i.succ) := by
          simp only [dotR]
          rw [Fin.sum_univ_succ, h0]
          congr 1
        have hd2 : dotR (fun i : Fin s => (n' i : ℝ) + a i.succ)
            (fun i => b i.succ - m⁻¹ * b 0 * v i) =
            dotR (fun i : Fin s => (n' i : ℝ) + a i.succ) (fun i => b i.succ) -
              m⁻¹ * dotR v (fun i : Fin s => (n' i : ℝ) + a i.succ) * b 0 := by
          simp only [dotR, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        have hq' : quadFormR M (fun i => (e (n0, n') i : ℝ) + a i) =
            m * ((n0 : ℝ) + (a 0 + m⁻¹ * dotR v (fun i => (n' i : ℝ) + a i.succ))) ^ 2 +
              quadFormR S (fun i => (n' i : ℝ) + a i.succ) := by
          have hdec := schur_quadForm_decomp hM.isHermitian hm.ne'
            (fun i => (e (n0, n') i : ℝ) + a i)
          rw [htail, h0] at hdec
          change _ = _ at hdec
          have hdec' : quadFormR M (fun i => (e (n0, n') i : ℝ) + a i) =
              m * ((n0 : ℝ) + a 0 + m⁻¹ * dotR v (fun i => (n' i : ℝ) + a i.succ)) ^ 2 +
                quadFormR S (fun i => (n' i : ℝ) + a i.succ) := hdec
          rw [hdec']; ring
        rw [show (fun i : Fin (s + 1) => (e ((n', n0).2, (n', n0).1) i : ℝ) + a i) =
            (fun i => (e (n0, n') i : ℝ) + a i) from rfl, hq', hd, hd2]
        push_cast
        ring
      -- Apply 1D Poisson to each inner sum
      have hL2 : thetaGaussianC M a b =
          ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' n' : Fin s → ℤ,
              ∑' k0 : ℤ,
                Complex.exp
                  (-(Real.pi : ℂ) / (m : ℂ) * (((k0 : ℝ) - b 0 : ℝ) : ℂ) ^ 2 +
                    2 * (Real.pi : ℂ) * Complex.I * (k0 : ℂ) * (a 0 : ℂ)) *
                Complex.exp
                  (-(Real.pi : ℂ) * ((quadFormR S (fun i => (n' i : ℝ) + a i.succ) : ℝ) : ℂ) +
                    2 * (Real.pi : ℂ) * Complex.I *
                      ((dotR (fun i => (n' i : ℝ) + a i.succ)
                        (fun i => b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i) : ℝ) : ℂ)) := by
        rw [hL1, ← tsum_mul_left]
        refine tsum_congr fun n' => ?_
        rw [tsum_gaussian_1d_poisson hm
          (a 0 + m⁻¹ * dotR v (fun i => (n' i : ℝ) + a i.succ)) (b 0)]
        rw [← mul_assoc, mul_comm (Complex.exp _) ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), mul_assoc]
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun k0 => ?_
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hdot : dotR (fun i : Fin s => (n' i : ℝ) + a i.succ)
            (fun i => b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i) =
            dotR (fun i : Fin s => (n' i : ℝ) + a i.succ)
              (fun i => b i.succ - m⁻¹ * b 0 * v i) +
            (k0 : ℝ) * m⁻¹ * dotR v (fun i : Fin s => (n' i : ℝ) + a i.succ) := by
          unfold dotR
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hdot]
        push_cast
        ring
      -- Joint summability in (n', k0) to swap the sums
      have hjoint : Summable (fun p : (Fin s → ℤ) × ℤ =>
          Complex.exp
            (-(Real.pi : ℂ) / (m : ℂ) * (((p.2 : ℝ) - b 0 : ℝ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (a 0 : ℂ)) *
          Complex.exp
            (-(Real.pi : ℂ) * ((quadFormR S (fun i => (p.1 i : ℝ) + a i.succ) : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((dotR (fun i => (p.1 i : ℝ) + a i.succ)
                  (fun i => b i.succ + ((p.2 : ℝ) - b 0) * m⁻¹ * v i) : ℝ) : ℂ))) := by
        refine Summable.of_norm ?_
        have h1 : Summable (fun n' : Fin s → ℤ =>
            Real.exp (-Real.pi * quadFormR S (fun i => (n' i : ℝ) + a i.succ))) :=
          summable_thetaReal hS (fun i => a i.succ)
        have h2 : Summable (fun k0 : ℤ =>
            Real.exp (-Real.pi * m⁻¹ * ((k0 : ℝ) + (-b 0)) ^ 2)) :=
          summable_gaussian_int (inv_pos.mpr hm)
        have h12 := Summable.mul_of_nonneg h1 h2
          (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
        refine h12.congr fun p => ?_
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
        congr 1
        have hsq : (((p.2 : ℝ) - b 0 : ℝ) : ℂ) ^ 2 = ((((p.2 : ℝ) - b 0) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsq]
        have hre1 : (-(Real.pi : ℂ) / (m : ℂ) * ((((p.2 : ℝ) - b 0) ^ 2 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (a 0 : ℂ)).re =
            -Real.pi * m⁻¹ * ((p.2 : ℝ) + (-b 0)) ^ 2 := by
          have : -(Real.pi : ℂ) / (m : ℂ) * ((((p.2 : ℝ) - b 0) ^ 2 : ℝ) : ℂ) =
              ((-Real.pi * m⁻¹ * ((p.2 : ℝ) + (-b 0)) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, Complex.add_re, Complex.ofReal_re]
          have him : (2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (a 0 : ℂ)).re = 0 := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [him, add_zero]
        have hre2 : (-(Real.pi : ℂ) * ((quadFormR S (fun i => (p.1 i : ℝ) + a i.succ) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((dotR (fun i => (p.1 i : ℝ) + a i.succ)
                (fun i => b i.succ + ((p.2 : ℝ) - b 0) * m⁻¹ * v i) : ℝ) : ℂ)).re =
            -Real.pi * quadFormR S (fun i => (p.1 i : ℝ) + a i.succ) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre1, hre2, add_comm]
      have hL3 : thetaGaussianC M a b =
          ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' k0 : ℤ,
              Complex.exp
                (-(Real.pi : ℂ) / (m : ℂ) * (((k0 : ℝ) - b 0 : ℝ) : ℂ) ^ 2 +
                  2 * (Real.pi : ℂ) * Complex.I * (k0 : ℂ) * (a 0 : ℂ)) *
              thetaGaussianC S (fun i => a i.succ)
                (fun i => b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i) := by
        rw [hL2]
        congr 1
        let F : (Fin s → ℤ) → ℤ → ℂ := fun n' k0 =>
          Complex.exp
            (-(Real.pi : ℂ) / (m : ℂ) * (((k0 : ℝ) - b 0 : ℝ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (k0 : ℂ) * (a 0 : ℂ)) *
          Complex.exp
            (-(Real.pi : ℂ) * ((quadFormR S (fun i => (n' i : ℝ) + a i.succ) : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I *
                ((dotR (fun i => (n' i : ℝ) + a i.succ)
                  (fun i => b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i) : ℝ) : ℂ))
        have hjointF : Summable (Function.uncurry F) := hjoint
        change ∑' n', ∑' k0, F n' k0 = _
        rw [← Summable.tsum_comm (f := F) hjointF]
        refine tsum_congr fun k0 => ?_
        simp only [F, tsum_mul_left]
        rfl
      -- Apply induction hypothesis on S!
      have hL4 : thetaGaussianC M a b =
          ((M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' k0 : ℤ, ∑' k' : Fin s → ℤ,
              Complex.exp
                (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (e (k0, k') i : ℝ) - b i) : ℝ) : ℂ) +
                  2 * (Real.pi : ℂ) * Complex.I *
                    ((dotR (fun i => (e (k0, k') i : ℝ)) a : ℝ) : ℂ)) := by
        rw [hL3]
        have hdet : m ^ (-(1 / 2 : ℝ)) * S.det ^ (-(1 / 2 : ℝ)) = M.det ^ (-(1 / 2 : ℝ)) := by
          have hsd : M.det = m * S.det := schur_det hM.isHermitian hm.ne'
          rw [hsd, Real.mul_rpow hm.le hS.det_pos.le]
        calc
          ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' k0 : ℤ,
              Complex.exp
                (-(Real.pi : ℂ) / (m : ℂ) * (((k0 : ℝ) - b 0 : ℝ) : ℂ) ^ 2 +
                  2 * (Real.pi : ℂ) * Complex.I * (k0 : ℂ) * (a 0 : ℂ)) *
              thetaGaussianC S (fun i => a i.succ)
                (fun i => b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i)
              = ((m ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ∑' k0 : ℤ,
                  ((S.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                    ∑' k' : Fin s → ℤ,
                      Complex.exp
                        (-(Real.pi : ℂ) / (m : ℂ) * (((k0 : ℝ) - b 0 : ℝ) : ℂ) ^ 2 +
                          2 * (Real.pi : ℂ) * Complex.I * (k0 : ℂ) * (a 0 : ℂ)) *
                      Complex.exp
                        (-(Real.pi : ℂ) *
                            ((quadFormR S⁻¹
                              (fun i => (k' i : ℝ) -
                                (b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i)) : ℝ) : ℂ) +
                          2 * (Real.pi : ℂ) * Complex.I *
                            ((dotR (fun i => (k' i : ℝ)) (fun i => a i.succ) : ℝ) : ℂ)) := by
                  congr 1
                  refine tsum_congr fun k0 => ?_
                  rw [ih hS (fun i => a i.succ)
                    (fun i => b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i)]
                  rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, tsum_mul_left]
          _ = ((M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ∑' k0 : ℤ, ∑' k' : Fin s → ℤ,
                  Complex.exp
                    (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (e (k0, k') i : ℝ) - b i) : ℝ) : ℂ) +
                      2 * (Real.pi : ℂ) * Complex.I *
                        ((dotR (fun i => (e (k0, k') i : ℝ)) a : ℝ) : ℂ)) := by
                  rw [tsum_mul_left, ← mul_assoc, ← Complex.ofReal_mul, hdet]
                  congr 1
                  refine tsum_congr fun k0 => tsum_congr fun k' => ?_
                  rw [← Complex.exp_add]
                  congr 1
                  have hinv := schur_inv_quadForm hM
                    (fun i : Fin (s + 1) => (e (k0, k') i : ℝ) - b i)
                  have h0 : (e (k0, k') 0 : ℝ) - b 0 = (k0 : ℝ) - b 0 := by
                    simp [e, Fin.consEquiv_apply, Fin.cons_zero]
                  have hvec :
                      Fin.tail (fun i : Fin (s + 1) => (e (k0, k') i : ℝ) - b i) -
                        (((k0 : ℝ) - b 0) * m⁻¹) • v =
                      fun i : Fin s => (k' i : ℝ) - (b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i) := by
                    funext i
                    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.tail,
                      e, Fin.consEquiv_apply, Fin.cons_succ]
                    ring
                  rw [h0, hvec] at hinv
                  have hdot : dotR (fun i : Fin (s + 1) => (e (k0, k') i : ℝ)) a =
                      (k0 : ℝ) * a 0 + dotR (fun i : Fin s => (k' i : ℝ)) (fun i => a i.succ) := by
                    simp only [dotR]
                    rw [Fin.sum_univ_succ]
                    simp [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
                  have hinv' : quadFormR M⁻¹ (fun i => (e (k0, k') i : ℝ) - b i) =
                      m⁻¹ * ((k0 : ℝ) - b 0) ^ 2 +
                        quadFormR S⁻¹ (fun i => (k' i : ℝ) - (b i.succ + ((k0 : ℝ) - b 0) * m⁻¹ * v i)) := hinv
                  rw [hinv', hdot]
                  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
                  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
                    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_intCast]
                  field_simp [hm0]
                  ring
      rw [hL4]
      congr 1
      have hsumR := summable_thetaGaussianC hM.inv (-b) a
      have hfactor : Summable (fun p : ℤ × (Fin s → ℤ) =>
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((dotR b a : ℝ) : ℂ)) *
            Complex.exp
              (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (e p i : ℝ) + (-b) i) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((dotR (fun i => (e p i : ℝ) + (-b) i) a : ℝ) : ℂ))) :=
        (hsumR.comp_injective e.injective).mul_left _
      let G : (Fin (s + 1) → ℤ) → ℂ := fun k =>
        Complex.exp
          (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (k i : ℝ) - b i) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((dotR (fun i => (k i : ℝ)) a : ℝ) : ℂ))
      have hsumRP : Summable (fun p : ℤ × (Fin s → ℤ) => G (e p)) := by
        refine hfactor.congr fun p => ?_
        simp only [G, ← Complex.exp_add]
        congr 1
        have hv1 : (fun i : Fin (s + 1) => (e p i : ℝ) + (-b) i) =
            (fun i => (e p i : ℝ) - b i) := by funext i; simp [sub_eq_add_neg]
        have hv2 : dotR (fun i : Fin (s + 1) => (e p i : ℝ) - b i) a =
            dotR (fun i : Fin (s + 1) => (e p i : ℝ)) a - dotR b a := by
          simp [dotR, sub_mul, Finset.sum_sub_distrib]
        rw [hv1, hv2]
        push_cast
        ring
      change ∑' k0, ∑' k', G (e (k0, k')) = ∑' k, G k
      rw [← Summable.tsum_prod' hsumRP (fun k0 => hsumRP.prod_factor k0)]
      exact Equiv.tsum_eq e G

/-! ## Consequences: Gaussian shift bound, scaling bound, and Banaszczyk's Lemma -/

lemma thetaGaussianC_zero_b {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (a : Fin s → ℝ) :
    thetaGaussianC M a 0 = ((thetaReal M a : ℝ) : ℂ) := by
  unfold thetaGaussianC thetaReal
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have hdot : dotR (fun i => (n i : ℝ) + a i) (0 : Fin s → ℝ) = 0 := by simp [dotR]
  rw [hdot]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Shifting a real lattice Gaussian never increases its sum: `θ(M, a) ≤ θ(M, 0)`. -/
theorem thetaReal_shift_le_zero {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosDef)
    (a : Fin s → ℝ) :
    thetaReal M a ≤ thetaReal M 0 := by
  have h1 := thetaGaussianC_poisson hM a 0
  have h2 := thetaGaussianC_poisson hM 0 0
  rw [thetaGaussianC_zero_b M a] at h1
  rw [thetaGaussianC_zero_b M 0] at h2
  have hpos : 0 < thetaReal M a := thetaReal_pos hM a
  have hnorm1 : thetaReal M a ≤ M.det ^ (-(1 / 2 : ℝ)) * thetaReal M⁻¹ 0 := by
    calc
      thetaReal M a = ‖((thetaReal M a : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
      _ = ‖((M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' k : Fin s → ℤ,
              Complex.exp
                (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (k i : ℝ) - (0 : Fin s → ℝ) i) : ℝ) : ℂ) +
                  2 * (Real.pi : ℂ) * Complex.I *
                    ((dotR (fun i => (k i : ℝ)) a : ℝ) : ℂ))‖ := by
        rw [h1]
      _ = M.det ^ (-(1 / 2 : ℝ)) *
            ‖∑' k : Fin s → ℤ,
              Complex.exp
                (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (k i : ℝ) - (0 : Fin s → ℝ) i) : ℝ) : ℂ) +
                  2 * (Real.pi : ℂ) * Complex.I *
                    ((dotR (fun i => (k i : ℝ)) a : ℝ) : ℂ))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hM.det_pos _).le]
      _ ≤ M.det ^ (-(1 / 2 : ℝ)) * thetaReal M⁻¹ 0 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hM.det_pos _).le
        have hsn : Summable (fun k : Fin s → ℤ =>
            ‖Complex.exp
              (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (k i : ℝ) - (0 : Fin s → ℝ) i) : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  ((dotR (fun i => (k i : ℝ)) a : ℝ) : ℂ))‖) := by
          refine (summable_thetaReal hM.inv 0).congr fun k => ?_
          rw [Complex.norm_exp]
          congr 1
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        calc
          ‖∑' k : Fin s → ℤ, _‖
              ≤ ∑' k : Fin s → ℤ, ‖_‖ := norm_tsum_le_tsum_norm hsn
          _ = thetaReal M⁻¹ 0 := by
            unfold thetaReal
            refine tsum_congr fun k => ?_
            rw [Complex.norm_exp]
            congr 1
            simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hdet_eq : thetaReal M 0 = M.det ^ (-(1 / 2 : ℝ)) * thetaReal M⁻¹ 0 := by
    have hrhs : ∑' k : Fin s → ℤ,
        Complex.exp
          (-(Real.pi : ℂ) * ((quadFormR M⁻¹ (fun i => (k i : ℝ) - (0 : Fin s → ℝ) i) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((dotR (fun i => (k i : ℝ)) (0 : Fin s → ℝ) : ℝ) : ℂ)) =
        ((thetaReal M⁻¹ 0 : ℝ) : ℂ) := by
      unfold thetaReal
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      have hdot : dotR (fun i => (k i : ℝ)) (0 : Fin s → ℝ) = 0 := by simp [dotR]
      rw [hdot]
      simp only [Pi.zero_apply, sub_zero, add_zero, Complex.ofReal_zero, mul_zero]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    have h2' : ((thetaReal M 0 : ℝ) : ℂ) =
        ((M.det ^ (-(1 / 2 : ℝ)) * thetaReal M⁻¹ 0 : ℝ) : ℂ) := by
      rw [h2, hrhs, ← Complex.ofReal_mul]
    exact Complex.ofReal_injective h2'
  linarith

/-- Exact scaling inequality from Poisson summation: for `0 < t0 ≤ 1`,
    `θ(t0 • M, 0) ≤ t0^(-s/2) * θ(M, 0)`. -/
theorem thetaReal_scale_le {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosDef)
    {t0 : ℝ} (ht0 : 0 < t0) (ht0_le : t0 ≤ 1) :
    thetaReal (t0 • M) 0 ≤ t0 ^ (-(s : ℝ) / 2) * thetaReal M 0 := by
  have hMt : (t0 • M).PosDef := hM.smul ht0
  have hpois := fun {N : Matrix (Fin s) (Fin s) ℝ} (hN : N.PosDef) => by
    have h := thetaGaussianC_poisson hN 0 0
    rw [thetaGaussianC_zero_b N 0] at h
    have hrhs : ∑' k : Fin s → ℤ,
        Complex.exp
          (-(Real.pi : ℂ) * ((quadFormR N⁻¹ (fun i => (k i : ℝ) - (0 : Fin s → ℝ) i) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((dotR (fun i => (k i : ℝ)) (0 : Fin s → ℝ) : ℝ) : ℂ)) =
        ((thetaReal N⁻¹ 0 : ℝ) : ℂ) := by
      unfold thetaReal
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      have hdot : dotR (fun i => (k i : ℝ)) (0 : Fin s → ℝ) = 0 := by simp [dotR]
      rw [hdot]
      simp only [Pi.zero_apply, sub_zero, add_zero, Complex.ofReal_zero, mul_zero]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    have h' : ((thetaReal N 0 : ℝ) : ℂ) =
        ((N.det ^ (-(1 / 2 : ℝ)) * thetaReal N⁻¹ 0 : ℝ) : ℂ) := by
      rw [h, hrhs, ← Complex.ofReal_mul]
    exact Complex.ofReal_injective h'
  have h1 := hpois hMt
  have h2 := hpois hM
  have hdet : (t0 • M).det = t0 ^ s * M.det := by
    simp [Fintype.card_fin]
  have hinv : (t0 • M)⁻¹ = t0⁻¹ • M⁻¹ := by
    have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
    have hmul : (t0 • M) * (t0⁻¹ • M⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, hMinv]
    have hunit : IsUnit (t0 • M).det := isUnit_iff_ne_zero.mpr hMt.det_pos.ne'
    calc (t0 • M)⁻¹ = (t0 • M)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (t0 • M)⁻¹ * ((t0 • M) * (t0⁻¹ • M⁻¹)) := by rw [hmul]
      _ = ((t0 • M)⁻¹ * (t0 • M)) * (t0⁻¹ • M⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (t0⁻¹ • M⁻¹) := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = t0⁻¹ • M⁻¹ := Matrix.one_mul _
  have hmono : thetaReal (t0⁻¹ • M⁻¹) 0 ≤ thetaReal M⁻¹ 0 := by
    unfold thetaReal
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ (summable_thetaReal hM.inv 0)
    · refine Real.exp_le_exp.mpr ?_
      have hq_nn : 0 ≤ quadFormR M⁻¹ (fun i => (k i : ℝ) + (0 : Fin s → ℝ) i) := by
        obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hM.inv
        exact quadFormR_nonneg hMe hμ.le _
      rw [quadFormR_smul_matrix]
      have hge1 : 1 ≤ t0⁻¹ := one_le_inv₀ ht0 |>.mpr ht0_le
      have hpi := Real.pi_pos
      have : quadFormR M⁻¹ (fun i => (k i : ℝ) + (0 : Fin s → ℝ) i) ≤
          t0⁻¹ * quadFormR M⁻¹ (fun i => (k i : ℝ) + (0 : Fin s → ℝ) i) := by
        nlinarith
      linarith [mul_le_mul_of_nonneg_left this hpi.le]
    · exact summable_thetaReal (hM.inv.smul (inv_pos.mpr ht0)) 0
  have hrpow : (t0 • M).det ^ (-(1 / 2 : ℝ)) = t0 ^ (-(s : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ)) := by
    rw [hdet, Real.mul_rpow (pow_nonneg ht0.le s) hM.det_pos.le]
    congr 1
    rw [← Real.rpow_natCast t0 s, ← Real.rpow_mul ht0.le]
    congr 1; ring
  rw [h1, hinv, hrpow, h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hM.det_pos _).le)
    (Real.rpow_pos_of_pos ht0 _).le

/-- **Banaszczyk's Lemma 1.5** for the lattice tail `τ(Y, t)`.
    If `∀ n ≠ 0, a ≤ nᵀ Y n` and `β := 2π t a / s > 1/2`, then
    `τ(Y, t) ≤ eps / (1 - eps)` whenever `eps := (2β · exp(1 - 2β))^(s/2) < 1`. -/
theorem banaszczyk_tail_bound {s : ℕ} (hs : 0 < s) {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {t a : ℝ} (ht : 0 < t)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → a ≤ quadFormR Y (fun i => (n i : ℝ)))
    (hbeta : (1 : ℝ) / 2 < 2 * Real.pi * t * a / (s : ℝ)) :
    let β := 2 * Real.pi * t * a / (s : ℝ)
    let eps := (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2)
    thetaTail Y t ≤ eps * (1 + thetaTail Y t) := by
  intro β eps
  have hβ_pos : 0 < β := lt_trans (by norm_num) hbeta
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h2β_gt1 : 1 < 2 * β := by linarith
  set t0 : ℝ := (2 * β)⁻¹
  have ht0_pos : 0 < t0 := inv_pos.mpr (by linarith)
  have ht0_le1 : t0 ≤ 1 := (inv_le_one₀ (by linarith)).mpr h2β_gt1.le
  let M : Matrix (Fin s) (Fin s) ℝ := (2 * t) • Y
  have hM : M.PosDef := hY.smul (by linarith)
  have hM_eq : thetaReal M 0 = 1 + thetaTail Y t := by
    have hsum := summable_thetaReal hM 0
    have hsplit := hsum.tsum_eq_add_tsum_ite (0 : Fin s → ℤ)
    unfold thetaReal at *
    rw [hsplit]
    have h0 : Real.exp (-Real.pi * quadFormR M (fun i => ((0 : Fin s → ℤ) i : ℝ) + (0 : Fin s → ℝ) i)) = 1 := by
      simp [quadFormR, bilinearR]
    rw [h0]
    congr 1
    have hsub : (∑' n : Fin s → ℤ,
        if n = 0 then 0 else Real.exp (-Real.pi * quadFormR M (fun i => (n i : ℝ) + 0))) =
        ∑' n : {n : Fin s → ℤ // n ≠ 0},
          Real.exp (-Real.pi * quadFormR M (fun i => (n.1 i : ℝ) + 0)) := by
      have h := tsum_subtype_eq_of_support_subset (s := {n : Fin s → ℤ | n ≠ 0})
        (f := fun n : Fin s → ℤ =>
          if n = 0 then 0 else Real.exp (-Real.pi * quadFormR M (fun i => (n i : ℝ) + 0)))
        (by intro n hn; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hn ⊢; intro heq; simp [heq] at hn)
      exact h.symm.trans (tsum_congr fun n => by simp [show n.1 ≠ 0 from n.2])
    have hsub' : (∑' n : Fin s → ℤ,
        if n = 0 then 0 else Real.exp (-Real.pi * quadFormR M (fun i => (n i : ℝ) + (0 : Fin s → ℝ) i))) =
        ∑' n : {n : Fin s → ℤ // n ≠ 0},
          Real.exp (-Real.pi * quadFormR M (fun i => (n.1 i : ℝ) + 0)) := by
      simpa only [Pi.zero_apply] using hsub
    rw [hsub']
    unfold thetaTail
    refine tsum_congr fun n => ?_
    congr 1
    simp only [M, add_zero, quadFormR_smul_matrix]
    ring
  have hMt_sum := summable_thetaReal (hM.smul ht0_pos) 0
  have hchernoff : thetaTail Y t ≤
      Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) * thetaReal (t0 • M) 0 := by
    unfold thetaTail thetaReal
    have htail_sum : Summable (fun n : {n : Fin s → ℤ // n ≠ 0} =>
        Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ)))) :=
      ((summable_thetaReal hM 0).subtype (fun n : Fin s → ℤ => n ≠ 0)).congr fun n =>
        congrArg Real.exp (by simp only [M, Pi.zero_apply, add_zero, quadFormR_smul_matrix]; ring)
    have hrhs_sub : Summable (fun n : {n : Fin s → ℤ // n ≠ 0} =>
        Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) *
          Real.exp (-Real.pi * quadFormR (t0 • M) (fun i => (n.1 i : ℝ) + 0))) :=
      (hMt_sum.subtype _).mul_left _
    have hstep1 : (∑' n : {n : Fin s → ℤ // n ≠ 0},
        Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ)))) ≤
        ∑' n : {n : Fin s → ℤ // n ≠ 0},
          Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) *
            Real.exp (-Real.pi * quadFormR (t0 • M) (fun i => (n.1 i : ℝ) + 0)) := by
      refine htail_sum.tsum_le_tsum (fun n => ?_) hrhs_sub
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmin_n := hmin n.1 n.2
      simp only [add_zero, M, quadFormR_smul_matrix]
      have h1mt0 : 0 ≤ 1 - t0 := by linarith
      have hmul : 2 * Real.pi * t * (1 - t0) * a ≤
          2 * Real.pi * t * (1 - t0) * quadFormR Y (fun i => (n.1 i : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin_n (by positivity)
      linarith
    have hstep2 : (∑' n : {n : Fin s → ℤ // n ≠ 0},
        Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) *
          Real.exp (-Real.pi * quadFormR (t0 • M) (fun i => (n.1 i : ℝ) + 0))) ≤
        Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) *
          ∑' n : Fin s → ℤ,
            Real.exp (-Real.pi * quadFormR (t0 • M) (fun i => (n i : ℝ) + 0)) := by
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (hMt_sum.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) hMt_sum
    exact le_trans hstep1 hstep2
  have hscale := thetaReal_scale_le hM ht0_pos ht0_le1
  have hconst : Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) * t0 ^ (-(s : ℝ) / 2) = eps := by
    have hexp_eq : -Real.pi * (1 - t0) * (2 * t * a) = (s : ℝ) / 2 * (1 - 2 * β) := by
      have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
      have h2β_ne : (2 * β) ≠ 0 := by linarith
      change -Real.pi * (1 - (2 * β)⁻¹) * (2 * t * a) = (s : ℝ) / 2 * (1 - 2 * β)
      have hβ_def : 2 * Real.pi * t * a = (s : ℝ) * β := by
        simp only [β]; field_simp [hs_ne]
      calc -Real.pi * (1 - (2 * β)⁻¹) * (2 * t * a)
          = -(2 * Real.pi * t * a) * (1 - (2 * β)⁻¹) := by ring
        _ = -((s : ℝ) * β) * (1 - (2 * β)⁻¹) := by rw [hβ_def]
        _ = (s : ℝ) / 2 * (1 - 2 * β) := by field_simp [h2β_ne]; ring
    have hpow_eq : t0 ^ (-(s : ℝ) / 2) = (2 * β) ^ ((s : ℝ) / 2) := by
      simp only [t0]
      rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
      congr 1; ring
    rw [hexp_eq, hpow_eq]
    have he : Real.exp ((s : ℝ) / 2 * (1 - 2 * β)) =
        (Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; ring
    rw [he, ← Real.mul_rpow (Real.exp_pos _).le (by linarith)]
    simp only [eps]
    congr 1; ring
  calc
    thetaTail Y t
        ≤ Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) * thetaReal (t0 • M) 0 := hchernoff
    _ ≤ Real.exp (-Real.pi * (1 - t0) * (2 * t * a)) *
          (t0 ^ (-(s : ℝ) / 2) * thetaReal M 0) :=
        mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le
    _ = eps * (1 + thetaTail Y t) := by rw [← mul_assoc, hconst, hM_eq]

end ThetaHomotopyAnalyticLean4
