import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Base
import HKZSp2s.SymplecticFlip
import HKZSp2s.DetMaxBound

/-!
# Working-Precision Perturbation Bounds (`P_eval`) and Sequential Loop Bound

Pure linear-algebraic formalization of:
1. Operator-norm bound on `Γ ∈ Sp_{2s}(ℝ)` from `G(Γ · Ω₀) = Γ G(Ω₀) Γᵀ`:
   `‖Γ‖₂ ≤ √(λ_max(G') / λ_min(G₀))`.
2. Operator-norm bound on `M⁻¹ = (C Ω₀ + D)⁻¹` from `Y' = M⁻ᴴ Y₀ M⁻¹`:
   `‖M⁻¹‖₂ ≤ √(λ_max(Y') / λ_min(Y₀))`.
3. Finite-dimensional Neumann inverse perturbation: if `‖M⁻¹‖₂ * ‖δM‖₂ ≤ 1/2`, then
   `M + δM` is invertible, `‖(M + δM)⁻¹‖₂ ≤ 2 * ‖M⁻¹‖₂`, and
   `‖(M + δM)⁻¹ - M⁻¹‖₂ ≤ 2 * ‖M⁻¹‖₂² * ‖δM‖₂`.
4. Exact forward-error bound for evaluating `Ω' = N M⁻¹ = (A Ω₀ + B)(C Ω₀ + D)⁻¹`
   and its imaginary part `Y' = Im(Ω')`, linking `‖Ŷ - Y'‖₂ ≤ α * λ_min(Y')` directly
   to the bit precision condition
   `P_eval ≥ log₂‖Γ‖₂ + log₂(1 + ‖Ω₀‖₂) + log₂(1 + ‖Ω'‖₂) + log₂‖M⁻¹‖₂ + log₂(λ_min(Y')⁻¹) + log₂(2/α)`.
5. Sequential-stage potential-drop loop bound `∑ i, T_i ≤ s * P_eval / log₂(1 / δ)`.
-/

namespace HKZSp2s

open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder
open Matrix

private lemma l2_opNorm_le_of_mulVec_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : n → ℝ, ∑ i : n, (A *ᵥ v) i ^ 2 ≤ C ^ 2 * ∑ i : n, v i ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hsq : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hx : ∀ i : n, ‖x.ofLp i‖ ^ 2 = x.ofLp i ^ 2 := fun i => by simp [Real.norm_eq_abs, sq_abs]
    have hAx : ∀ i : n, ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) x).ofLp i‖ ^ 2 =
        (A *ᵥ x.ofLp) i ^ 2 := fun i => by
      rw [Matrix.ofLp_toEuclideanCLM]; simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hx, hAx]
    exact h x.ofLp
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) x), mul_nonneg hC (norm_nonneg x)]

private lemma l2_opNorm_le_of_mulVec_sq_complex {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : n → ℂ, ∑ i : n, ‖(A *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ i : n, ‖v i‖ ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hsq : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hAx : ∀ i : n, ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) x).ofLp i‖ ^ 2 =
        ‖(A *ᵥ x.ofLp) i‖ ^ 2 := fun i => by rw [Matrix.ofLp_toEuclideanCLM]
    simp_rw [hAx]
    exact h x.ofLp
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) x), mul_nonneg hC (norm_nonneg x)]

/-- Bound on the `ℓ₂` operator norm of a symplectic matrix from Gram congruence:
if `G' = Γ G₀ Γᵀ` with `λ₀ ‖v‖² ≤ vᵀ G₀ v` (`λ₀ > 0`) and `vᵀ G' v ≤ Λ' ‖v‖²` (`Λ' ≥ 0`),
then `‖Γ‖₂ ≤ √(Λ' / λ₀)`. -/
theorem symplectic_l2_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {Γ G₀ G' : Matrix n n ℝ}
    (hcong : G' = Γ * G₀ * Γᵀ)
    {lam0 Lam' : ℝ} (hlam0 : 0 < lam0) (hLam' : 0 ≤ Lam')
    (hlo : ∀ v : n → ℝ, lam0 * ∑ i : n, v i ^ 2 ≤ v ⬝ᵥ (G₀ *ᵥ v))
    (hhi : ∀ v : n → ℝ, v ⬝ᵥ (G' *ᵥ v) ≤ Lam' * ∑ i : n, v i ^ 2) :
    ‖Γ‖ ≤ Real.sqrt (Lam' / lam0) := by
  -- First bound `‖Γᵀ‖₂`, then use `‖Γ‖₂ = ‖Γᵀ‖₂` via `CStarRing`.
  have hT_le : ‖Γᵀ‖ ≤ Real.sqrt (Lam' / lam0) := by
    refine l2_opNorm_le_of_mulVec_sq (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.sq_sqrt (div_nonneg hLam' hlam0.le)]
    have h1 := hlo (Γᵀ *ᵥ v)
    have h2 : (Γᵀ *ᵥ v) ⬝ᵥ (G₀ *ᵥ (Γᵀ *ᵥ v)) = v ⬝ᵥ (G' *ᵥ v) := by
      rw [hcong]
      calc
        (Γᵀ *ᵥ v) ⬝ᵥ (G₀ *ᵥ (Γᵀ *ᵥ v))
            = (v ᵥ* Γ) ⬝ᵥ (G₀ *ᵥ (Γᵀ *ᵥ v)) := by
              congr 1; ext i; simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
              exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = v ⬝ᵥ (Γ *ᵥ (G₀ *ᵥ (Γᵀ *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
        _ = v ⬝ᵥ ((Γ * G₀ * Γᵀ) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 := hhi v
    have hcomb : lam0 * ∑ i : n, (Γᵀ *ᵥ v) i ^ 2 ≤ Lam' * ∑ i : n, v i ^ 2 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam0]
    linarith
  have hnorm_eq : ‖Γ‖ = ‖Γᵀ‖ := by
    have hstar : star Γ = Γᵀ := by ext i j; simp [star]
    rw [← hstar, norm_star]
  rwa [hnorm_eq]

/-- Bound on `‖M⁻¹‖₂` for `Γ · Ω₀ = (A Ω₀ + B)(C Ω₀ + D)⁻¹` from `Y' = (M⁻¹)ᴴ Y₀ M⁻¹`:
if `λ₀ ‖v‖² ≤ Re (vᴴ Y₀ v)` (`λ₀ > 0`) and `Re (vᴴ Y' v) ≤ Λ' ‖v‖²` (`Λ' ≥ 0`),
then `‖M⁻¹‖₂ ≤ √(Λ' / λ₀)`. -/
theorem symplectic_denom_inv_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {Y₀ Y' : Matrix n n ℝ}
    (hY' : Y'.map Complex.ofReal = (M⁻¹)ᴴ * Y₀.map Complex.ofReal * M⁻¹)
    {lam0 Lam' : ℝ} (hlam0 : 0 < lam0) (hLam' : 0 ≤ Lam')
    (hlo : ∀ v : n → ℂ, lam0 * ∑ i : n, ‖v i‖ ^ 2 ≤
      (star v ⬝ᵥ (Y₀.map Complex.ofReal *ᵥ v)).re)
    (hhi : ∀ v : n → ℂ, (star v ⬝ᵥ (Y'.map Complex.ofReal *ᵥ v)).re ≤
      Lam' * ∑ i : n, ‖v i‖ ^ 2) :
    ‖M⁻¹‖ ≤ Real.sqrt (Lam' / lam0) := by
  refine l2_opNorm_le_of_mulVec_sq_complex (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (div_nonneg hLam' hlam0.le)]
  have h1 := hlo (M⁻¹ *ᵥ v)
  have h2 : star (M⁻¹ *ᵥ v) ⬝ᵥ (Y₀.map Complex.ofReal *ᵥ (M⁻¹ *ᵥ v)) =
      star v ⬝ᵥ (Y'.map Complex.ofReal *ᵥ v) := by
    rw [hY']
    simp only [Matrix.star_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, Matrix.vecMul_vecMul]
  have h3 := hhi v
  have hcomb : lam0 * ∑ i : n, ‖(M⁻¹ *ᵥ v) i‖ ^ 2 ≤ Lam' * ∑ i : n, ‖v i‖ ^ 2 := by
    rw [h2] at h1; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam0]
  linarith

/-- Finite-dimensional Neumann inverse perturbation lemma in `ℓ₂` operator norm:
if `M` is invertible and `‖M⁻¹‖₂ * ‖δM‖₂ ≤ 1/2`, then `M + δM` is invertible,
`‖(M + δM)⁻¹‖₂ ≤ 2 * ‖M⁻¹‖₂`, and `‖(M + δM)⁻¹ - M⁻¹‖₂ ≤ 2 * ‖M⁻¹‖₂² * ‖δM‖₂`. -/
theorem opNorm_inv_perturb_le {n : Type*} [Fintype n] [DecidableEq n]
    {M δM : Matrix n n ℂ} (hM : IsUnit M.det)
    (hsmall : ‖M⁻¹‖ * ‖δM‖ ≤ 1 / 2) :
    IsUnit (M + δM).det ∧
    ‖(M + δM)⁻¹‖ ≤ 2 * ‖M⁻¹‖ ∧
    ‖(M + δM)⁻¹ - M⁻¹‖ ≤ 2 * ‖M⁻¹‖ ^ 2 * ‖δM‖ := by
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  -- Injectivity of `M + δM` on `EuclideanSpace ℂ n` gives invertibility in finite dimensions.
  have hinj : Function.Injective (M + δM).mulVecLin := by
    intro u v huv
    have hw : (M + δM) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr huv
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 (u - v)
    have hmul : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * δM)) x = -x := by
      have h1 : (M⁻¹ * (M + δM)) *ᵥ (u - v) = 0 := by rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      rw [Matrix.mul_add, hMinv, Matrix.add_mulVec, Matrix.one_mulVec] at h1
      ext i
      have hi := congrFun h1 i
      have hclm : ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * δM)) x).ofLp i =
          ((M⁻¹ * δM) *ᵥ (u - v)) i := by
        exact congrFun (Matrix.ofLp_toEuclideanCLM (M⁻¹ * δM) x) i
      change ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * δM)) x).ofLp i = -(u - v) i
      rw [hclm]
      exact eq_neg_of_add_eq_zero_right hi
    have hnorm_le : ‖x‖ ≤ (1 / 2) * ‖x‖ := by
      calc
        ‖x‖ = ‖-x‖ := (norm_neg x).symm
        _ = ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * δM)) x‖ := by rw [hmul]
        _ ≤ ‖M⁻¹ * δM‖ * ‖x‖ := by
            simpa [Matrix.cstar_norm_def] using
              (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * δM)).le_opNorm x
        _ ≤ (‖M⁻¹‖ * ‖δM‖) * ‖x‖ := mul_le_mul_of_nonneg_right (norm_mul_le M⁻¹ δM) (norm_nonneg x)
        _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
    have hx0 : x = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg x])
    ext i
    have := congrFun (congrArg WithLp.ofLp hx0) i
    exact sub_eq_zero.mp this
  have hMhat : IsUnit (M + δM).det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hlin : (M + δM).mulVecLin v = (M + δM).mulVecLin 0 := by
      rw [Matrix.mulVecLin_apply, hv0, map_zero]
    exact hv_ne (hinj hlin)
  have hres : (M + δM)⁻¹ - M⁻¹ = -M⁻¹ * δM * (M + δM)⁻¹ := by
    have h1 : (M + δM)⁻¹ + M⁻¹ * δM * (M + δM)⁻¹ = M⁻¹ := by
      calc
        (M + δM)⁻¹ + M⁻¹ * δM * (M + δM)⁻¹
            = (1 + M⁻¹ * δM) * (M + δM)⁻¹ := by rw [Matrix.add_mul, Matrix.one_mul]
        _ = (M⁻¹ * (M + δM)) * (M + δM)⁻¹ := by rw [Matrix.mul_add, hMinv]
        _ = M⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMhat, Matrix.mul_one]
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply] at hij ⊢
    rw [← hij]; ring
  have hnorm_hat : ‖(M + δM)⁻¹‖ ≤ 2 * ‖M⁻¹‖ := by
    have htri : ‖(M + δM)⁻¹‖ ≤ ‖M⁻¹‖ + ‖(M + δM)⁻¹ - M⁻¹‖ := by
      simpa [add_sub_cancel] using norm_add_le M⁻¹ ((M + δM)⁻¹ - M⁻¹)
    have hsub : ‖(M + δM)⁻¹ - M⁻¹‖ ≤ (1 / 2) * ‖(M + δM)⁻¹‖ := by
      rw [hres]
      calc
        ‖-M⁻¹ * δM * (M + δM)⁻¹‖ = ‖M⁻¹ * δM * (M + δM)⁻¹‖ := by
          rw [neg_mul, neg_mul, norm_neg]
        _ ≤ ‖M⁻¹ * δM‖ * ‖(M + δM)⁻¹‖ := norm_mul_le _ _
        _ ≤ (‖M⁻¹‖ * ‖δM‖) * ‖(M + δM)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 / 2) * ‖(M + δM)⁻¹‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    linarith
  have hnorm_diff : ‖(M + δM)⁻¹ - M⁻¹‖ ≤ 2 * ‖M⁻¹‖ ^ 2 * ‖δM‖ := by
    rw [hres]
    calc
      ‖-M⁻¹ * δM * (M + δM)⁻¹‖ = ‖M⁻¹ * δM * (M + δM)⁻¹‖ := by
        rw [neg_mul, neg_mul, norm_neg]
      _ ≤ ‖M⁻¹ * δM‖ * ‖(M + δM)⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖M⁻¹‖ * ‖δM‖) * (2 * ‖M⁻¹‖) :=
          mul_le_mul (norm_mul_le _ _) hnorm_hat (norm_nonneg _) (by positivity)
      _ = 2 * ‖M⁻¹‖ ^ 2 * ‖δM‖ := by ring
  exact ⟨hMhat, hnorm_hat, hnorm_diff⟩

/-- Exact forward-error bound for evaluating `Ω' = N M⁻¹` with perturbed factors
`N + δN` and `M + δM`:
`‖(N + δN)(M + δM)⁻¹ - Ω'‖₂ ≤ 2 * ‖M⁻¹‖₂ * (‖δN‖₂ + ‖Ω'‖₂ * ‖δM‖₂)`. -/
theorem siegel_eval_forward_err_le {n : Type*} [Fintype n] [DecidableEq n]
    {N M δN δM : Matrix n n ℂ} (hM : IsUnit M.det)
    (hsmall : ‖M⁻¹‖ * ‖δM‖ ≤ 1 / 2) :
    let Ω' := N * M⁻¹
    let Ωhat := (N + δN) * (M + δM)⁻¹
    ‖Ωhat - Ω'‖ ≤ 2 * ‖M⁻¹‖ * (‖δN‖ + ‖Ω'‖ * ‖δM‖) := by
  intro Ω' Ωhat
  obtain ⟨hMhat, hnorm_hat, _⟩ := opNorm_inv_perturb_le hM hsmall
  have hid : Ωhat - Ω' = (δN - Ω' * δM) * (M + δM)⁻¹ := by
    have hN : N = Ω' * M := by dsimp [Ω']; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
    have h1 : Ω' = Ω' * (M + δM) * (M + δM)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMhat, Matrix.mul_one]
    calc
      Ωhat - Ω' = (N + δN) * (M + δM)⁻¹ - Ω' * (M + δM) * (M + δM)⁻¹ := by
        dsimp [Ωhat]; rw [← h1]
      _ = ((Ω' * M + δN) - (Ω' * M + Ω' * δM)) * (M + δM)⁻¹ := by
        rw [← Matrix.sub_mul, hN, Matrix.mul_add]
      _ = (δN - Ω' * δM) * (M + δM)⁻¹ := by congr 1; abel
  rw [hid]
  calc
    ‖(δN - Ω' * δM) * (M + δM)⁻¹‖ ≤ ‖δN - Ω' * δM‖ * ‖(M + δM)⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖δN‖ + ‖Ω' * δM‖) * (2 * ‖M⁻¹‖) :=
        mul_le_mul (norm_sub_le _ _) hnorm_hat (norm_nonneg _) (by positivity)
    _ ≤ (‖δN‖ + ‖Ω'‖ * ‖δM‖) * (2 * ‖M⁻¹‖) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (norm_mul_le _ _)) (by positivity)
    _ = 2 * ‖M⁻¹‖ * (‖δN‖ + ‖Ω'‖ * ‖δM‖) := by ring

/-- Imaginary-part `ℓ₂` operator norm is bounded by the full complex `ℓ₂` operator norm. -/
theorem opNorm_map_im_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A.map Complex.im‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_mulVec_sq (norm_nonneg A) fun v => ?_
  let vc : n → ℂ := fun i => (v i : ℂ)
  have h1 : ∀ i : n, ((A.map Complex.im) *ᵥ v) i ^ 2 ≤ ‖(A *ᵥ vc) i‖ ^ 2 := fun i => by
    have him : ((A.map Complex.im) *ᵥ v) i = ((A *ᵥ vc) i).im := by
      simp [Matrix.mulVec, dotProduct, vc]
    rw [him]
    have h := Complex.abs_im_le_norm ((A *ᵥ vc) i)
    calc
      ((A *ᵥ vc) i).im ^ 2 = |((A *ᵥ vc) i).im| ^ 2 := (sq_abs _).symm
      _ ≤ ‖(A *ᵥ vc) i‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : ∑ i : n, ‖(A *ᵥ vc) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i : n, ‖vc i‖ ^ 2 := by
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 vc
    have hle := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm x
    rw [← Matrix.cstar_norm_def] at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hAx : ∀ i : n, ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) x).ofLp i‖ ^ 2 =
        ‖(A *ᵥ vc) i‖ ^ 2 := fun i => by rw [Matrix.ofLp_toEuclideanCLM]
    simpa [hAx, x] using hsq
  calc
    ∑ i : n, ((A.map Complex.im) *ᵥ v) i ^ 2
        ≤ ∑ i : n, ‖(A *ᵥ vc) i‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ ≤ ‖A‖ ^ 2 * ∑ i : n, ‖vc i‖ ^ 2 := h2
    _ = ‖A‖ ^ 2 * ∑ i : n, v i ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun i _ => by simp [vc, Real.norm_eq_abs, sq_abs]

/-- **Exact `P_eval` precision theorem** for evaluating `Ω' = (A Ω₀ + B)(C Ω₀ + D)⁻¹`
to accuracy `α * λ_min(Y')`: whenever `δN, δM` satisfy the rounding model
`‖δN‖₂, ‖δM‖₂ ≤ 2^{-P_eval} * B_Γ * (1 + B_Ω₀)` and
`P_eval ≥ log₂(B_Γ) + log₂(1 + B_Ω₀) + log₂(1 + B_Ω') + log₂(B_Minv) + log₂(λ_min⁻¹) + log₂(2 / α)`
(with `0 < α ≤ 1` and `λ_min ≤ 1 + B_Ω'`), both `M + δM` is invertible and
`‖Im(Ω̂) - Im(Ω')‖₂ ≤ ‖Ω̂ - Ω'‖₂ ≤ α * λ_min`. -/
theorem peval_cancellation_bound {n : Type*} [Fintype n] [DecidableEq n]
    {N M δN δM : Matrix n n ℂ} (hM : IsUnit M.det)
    {B_Γ B_Ω0 B_Ω' B_Minv lam_min α P_eval : ℝ}
    (hΓ : 0 < B_Γ) (hΩ0 : 0 ≤ B_Ω0) (hΩ' : 0 ≤ B_Ω') (hMinv : 0 < B_Minv)
    (hlam : 0 < lam_min) (hlam_le : lam_min ≤ 1 + B_Ω')
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM_norm : ‖M⁻¹‖ ≤ B_Minv)
    (hΩ'_norm : ‖N * M⁻¹‖ ≤ B_Ω')
    (hδN : ‖δN‖ ≤ (2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0))
    (hδM : ‖δM‖ ≤ (2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0))
    (hP : Real.logb 2 B_Γ + Real.logb 2 (1 + B_Ω0) + Real.logb 2 (1 + B_Ω') +
          Real.logb 2 B_Minv + Real.logb 2 lam_min⁻¹ + Real.logb 2 (2 / α) ≤ P_eval) :
    let Ω' := N * M⁻¹
    let Ωhat := (N + δN) * (M + δM)⁻¹
    IsUnit (M + δM).det ∧
    ‖Ωhat - Ω'‖ ≤ α * lam_min ∧
    ‖Ωhat.map Complex.im - Ω'.map Complex.im‖ ≤ α * lam_min := by
  intro Ω' Ωhat
  have h1Ω0 : 0 < 1 + B_Ω0 := by linarith
  have h1Ω' : 0 < 1 + B_Ω' := by linarith
  have h2α : 0 < 2 / α := div_pos (by norm_num) hα_pos
  have hprod_le : B_Γ * (1 + B_Ω0) * (1 + B_Ω') * B_Minv * lam_min⁻¹ * (2 / α) ≤ (2 : ℝ) ^ P_eval := by
    have hlog_eq :
        Real.logb 2 (B_Γ * (1 + B_Ω0) * (1 + B_Ω') * B_Minv * lam_min⁻¹ * (2 / α)) =
          Real.logb 2 B_Γ + Real.logb 2 (1 + B_Ω0) + Real.logb 2 (1 + B_Ω') +
          Real.logb 2 B_Minv + Real.logb 2 lam_min⁻¹ + Real.logb 2 (2 / α) := by
      rw [Real.logb_mul (by positivity) h2α.ne',
          Real.logb_mul (by positivity) (inv_pos.mpr hlam).ne',
          Real.logb_mul (by positivity) hMinv.ne',
          Real.logb_mul (by positivity) h1Ω'.ne',
          Real.logb_mul hΓ.ne' h1Ω0.ne']
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (hlog_eq ▸ hP)
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
  have hη_bound : 2 * B_Minv * (1 + B_Ω') * ((2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0)) ≤ α * lam_min := by
    have hneg : (2 : ℝ) ^ (-P_eval) = ((2 : ℝ) ^ P_eval)⁻¹ := Real.rpow_neg (by norm_num) P_eval
    rw [hneg]
    have h2P_pos : 0 < (2 : ℝ) ^ P_eval := Real.rpow_pos_of_pos (by norm_num) _
    have h1 := mul_le_mul_of_nonneg_left hprod_le (div_nonneg (mul_nonneg hα_pos.le hlam.le) h2P_pos.le)
    have hlhs : α * lam_min / (2 : ℝ) ^ P_eval *
        (B_Γ * (1 + B_Ω0) * (1 + B_Ω') * B_Minv * lam_min⁻¹ * (2 / α)) =
        2 * B_Minv * (1 + B_Ω') * (((2 : ℝ) ^ P_eval)⁻¹ * B_Γ * (1 + B_Ω0)) := by
      field_simp [hα_pos.ne', hlam.ne', h2P_pos.ne']
    have hrhs : α * lam_min / (2 : ℝ) ^ P_eval * (2 : ℝ) ^ P_eval = α * lam_min := by
      field_simp [h2P_pos.ne']
    linarith
  have hsmall : ‖M⁻¹‖ * ‖δM‖ ≤ 1 / 2 := by
    have h1 : ‖M⁻¹‖ * ‖δM‖ ≤ B_Minv * ((2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0)) :=
      mul_le_mul hM_norm hδM (norm_nonneg _) hMinv.le
    have h2 : 2 * (1 + B_Ω') * (B_Minv * ((2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0))) ≤ α * lam_min := by
      linarith
    have h3 : α * lam_min ≤ 1 + B_Ω' := by nlinarith
    nlinarith
  have hMhat : IsUnit (M + δM).det := (opNorm_inv_perturb_le hM hsmall).1
  have herr : ‖Ωhat - Ω'‖ ≤ α * lam_min := by
    have hf := siegel_eval_forward_err_le (N := N) (δN := δN) hM hsmall
    calc
      ‖Ωhat - Ω'‖ ≤ 2 * ‖M⁻¹‖ * (‖δN‖ + ‖Ω'‖ * ‖δM‖) := hf
      _ ≤ 2 * B_Minv * ((2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0) +
            B_Ω' * ((2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact add_le_add hδN (mul_le_mul hΩ'_norm hδM (norm_nonneg _) hΩ')
      _ = 2 * B_Minv * (1 + B_Ω') * ((2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0)) := by ring
      _ ≤ α * lam_min := hη_bound
  have him_err : ‖Ωhat.map Complex.im - Ω'.map Complex.im‖ ≤ α * lam_min := by
    have heq : Ωhat.map Complex.im - Ω'.map Complex.im = (Ωhat - Ω').map Complex.im := by
      ext i j; simp
    rw [heq]
    exact le_trans (opNorm_map_im_le _) herr
  exact ⟨hMhat, herr, him_err⟩

/-- Single-stage potential-drop iteration bound: if `y 0 ≤ lam_max`, `lam_min ≤ y T`,
and `y (t + 1) ≤ δ * y t` (`0 < δ < 1`) for all `t < T`, then
`T ≤ log_{1/δ}(lam_max / lam_min)`. -/
theorem quasi_hkz_stage_bound {T : ℕ} {y : ℕ → ℝ} {δ lam_min lam_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hmin : 0 < lam_min)
    (h0 : y 0 ≤ lam_max) (hT : lam_min ≤ y T)
    (hstep : ∀ t < T, y (t + 1) ≤ δ * y t) :
    (T : ℝ) ≤ Real.logb (1 / δ) (lam_max / lam_min) := by
  have hind : ∀ t ≤ T, y t ≤ δ ^ t * lam_max := by
    intro t ht
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      calc
        y (t + 1) ≤ δ * y t := hstep t (by omega)
        _ ≤ δ * (δ ^ t * lam_max) := mul_le_mul_of_nonneg_left (ih (by omega)) hδ0.le
        _ = δ ^ (t + 1) * lam_max := by rw [pow_succ]; ring
  have h1 : lam_min ≤ δ ^ T * lam_max := le_trans hT (hind T le_rfl)
  have hinv_gt : (1 : ℝ) < 1 / δ := by rw [one_lt_div hδ0]; exact hδ1
  have hpow : (1 / δ) ^ T ≤ lam_max / lam_min := by
    rw [one_div, inv_pow, le_div_iff₀ hmin]
    have hdT : 0 < δ ^ T := pow_pos hδ0 T
    rw [inv_mul_le_iff₀ hdT]
    linarith
  have hlog := Real.logb_le_logb_of_le hinv_gt (pow_pos (by linarith) T) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one hinv_gt, mul_one] at hlog

/-- Total `O(s P_eval)` loop bound across `s` sequential quasi-HKZ stages:
when each stage `i : Fin s` decreases its diagonal value by factor `δ ∈ (0, 1)` within
`[lam_min, lam_max]` satisfying `lam_max / lam_min ≤ 2 ^ P_eval`,
`∑ i : Fin s, T i ≤ s * P_eval / log₂(1 / δ)`. -/
theorem quasi_hkz_total_bound_peval {s : ℕ} (T : Fin s → ℕ)
    {δ lam_min lam_max P_eval : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hmin : 0 < lam_min)
    (hκ : lam_max / lam_min ≤ (2 : ℝ) ^ P_eval)
    (y : Fin s → ℕ → ℝ)
    (h0 : ∀ i, y i 0 ≤ lam_max) (hT : ∀ i, lam_min ≤ y i (T i))
    (hstep : ∀ i t, t < T i → y i (t + 1) ≤ δ * y i t) :
    (∑ i : Fin s, (T i : ℝ)) ≤ (s : ℝ) * P_eval / Real.logb 2 (1 / δ) := by
  have hinv_gt : (1 : ℝ) < 1 / δ := by rw [one_lt_div hδ0]; exact hδ1
  have hlog_pos : 0 < Real.logb 2 (1 / δ) := Real.logb_pos (by norm_num) hinv_gt
  have hstage : ∀ i : Fin s, (T i : ℝ) ≤ P_eval / Real.logb 2 (1 / δ) := fun i => by
    have h1 := quasi_hkz_stage_bound hδ0 hδ1 hmin (h0 i) (hT i) (hstep i)
    have hlam_max_pos : 0 < lam_max := by
      by_contra hneg
      push Not at hneg
      have hind : ∀ t ≤ T i, y i t ≤ δ ^ t * lam_max := fun t ht => by
        induction t with
        | zero => simpa using h0 i
        | succ t ih =>
          calc
            y i (t + 1) ≤ δ * y i t := hstep i t (by omega)
            _ ≤ δ * (δ ^ t * lam_max) := mul_le_mul_of_nonneg_left (ih (by omega)) hδ0.le
            _ = δ ^ (t + 1) * lam_max := by rw [pow_succ]; ring
      have hT' := hind (T i) le_rfl
      have hδT_nn : 0 ≤ δ ^ T i := pow_nonneg hδ0.le _
      have hprod_le : δ ^ T i * lam_max ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδT_nn hneg
      linarith [hT i]
    have h2 : Real.logb (1 / δ) (lam_max / lam_min) ≤ Real.logb (1 / δ) ((2 : ℝ) ^ P_eval) :=
      Real.logb_le_logb_of_le hinv_gt (div_pos hlam_max_pos hmin) hκ
    have h3 : Real.logb (1 / δ) ((2 : ℝ) ^ P_eval) = P_eval / Real.logb 2 (1 / δ) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.logb, Real.logb]
      have hlog1d_ne : Real.log (1 / δ) ≠ 0 := (Real.log_pos hinv_gt).ne'
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
      field_simp [hlog1d_ne, hlog2_ne]
    linarith
  calc
    (∑ i : Fin s, (T i : ℝ)) ≤ ∑ _i : Fin s, (P_eval / Real.logb 2 (1 / δ)) :=
      Finset.sum_le_sum fun i _ => hstage i
    _ = (s : ℝ) * P_eval / Real.logb 2 (1 / δ) := by
      simp [mul_div_assoc]

end HKZSp2s
