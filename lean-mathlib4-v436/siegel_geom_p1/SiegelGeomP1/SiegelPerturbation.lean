import SiegelGeomP1.OperatorNormBridge

namespace SiegelGeomP1
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

lemma l2OpNorm_one_le_one {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← opNorm2C_eq_l2OpNorm, opNorm2C_le_iff _ zero_le_one]
  intro x
  have hx : (EuclideanSpace.equiv n ℂ).symm ((1 : Matrix n n ℂ) *ᵥ x.ofLp) = x := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.one_mulVec]
  rw [hx, one_mul]

lemma l2OpNorm_inv_one_add_le {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) (hT : ‖T‖ ≤ 1 / 2) :
    IsUnit (1 + T).det ∧ ‖(1 + T)⁻¹‖ ≤ 2 := by
  have hneg_le : ‖-T‖ ≤ 1 / 2 := by simpa using hT
  have hneg_lt : ‖-T‖ < 1 := lt_of_le_of_lt hneg_le (by norm_num)
  have hunit : IsUnit (1 - (-T)) := isUnit_one_sub_of_norm_lt_one hneg_lt
  have hEq : (1 : Matrix n n ℂ) + T = 1 - (-T) := by simp
  have hdet : IsUnit ((1 : Matrix n n ℂ) + T).det := by
    exact (Matrix.isUnit_iff_isUnit_det _).mp (by rwa [hEq])
  refine ⟨hdet, ?_⟩
  have hsum_eq : ((1 : Matrix n n ℂ) + T)⁻¹ = ∑' k : ℕ, (-T) ^ k := by
    rw [hEq, Matrix.nonsing_inv_eq_ringInverse]
    exact (geom_series_eq_inverse (-T) hneg_lt).symm
  have hgeom := tsum_geometric_le_of_norm_lt_one (-T) hneg_lt
  rw [hsum_eq]
  have hnormone := l2OpNorm_one_le_one (n := n)
  have hhalf : (1 : ℝ) / 2 ≤ 1 - ‖-T‖ := by linarith
  have hpos1 : 0 < (1 : ℝ) / 2 := by norm_num
  have hpos2 : 0 < 1 - ‖-T‖ := lt_of_lt_of_le hpos1 hhalf
  have hinv : (1 - ‖-T‖)⁻¹ ≤ 2 := by
    have h := (inv_le_inv₀ hpos2 hpos1).mpr hhalf
    simpa using h
  calc
    ‖∑' k : ℕ, (-T) ^ k‖ ≤ ‖(1 : Matrix n n ℂ)‖ - 1 + (1 - ‖-T‖)⁻¹ := hgeom
    _ ≤ 1 - 1 + 2 := by
      have h1 : ‖(1 : Matrix n n ℂ)‖ - 1 ≤ 0 := by linarith
      linarith
    _ = 2 := by norm_num

theorem opNorm_inv_perturb_le {n : Type*} [Fintype n] [DecidableEq n]
    {M δM : Matrix n n ℂ} (hM : IsUnit M.det)
    (hsmall : ‖M⁻¹‖ * ‖δM‖ ≤ 1 / 2) :
    IsUnit (M + δM).det ∧
    ‖(M + δM)⁻¹‖ ≤ 2 * ‖M⁻¹‖ ∧
    ‖(M + δM)⁻¹ - M⁻¹‖ ≤ 2 * ‖M⁻¹‖ ^ 2 * ‖δM‖ := by
  let T : Matrix n n ℂ := M⁻¹ * δM
  have hTnorm : ‖T‖ ≤ 1 / 2 := by
    exact (Matrix.l2_opNorm_mul M⁻¹ δM).trans (by simpa [T] using hsmall)
  let U : Matrix n n ℂ := 1 + T
  have hU := l2OpNorm_inv_one_add_le T hTnorm
  have hUdet : IsUnit U.det := hU.1
  have hUinv : ‖U⁻¹‖ ≤ 2 := hU.2
  have hMUeq : M * U = M + δM := by
    dsimp [U, T]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc M M⁻¹ δM, Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
  have hMunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr hM
  have hUunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr hUdet
  have hMδunit : IsUnit (M + δM) := by rw [← hMUeq]; exact hMunit.mul hUunit
  have hMδdet : IsUnit (M + δM).det := (Matrix.isUnit_iff_isUnit_det _).mp hMδunit
  have hMinv_le : ‖(M + δM)⁻¹‖ ≤ 2 * ‖M⁻¹‖ := by
    have hinv_eq : (M + δM)⁻¹ = U⁻¹ * M⁻¹ := by
      rw [← hMUeq]
      exact Matrix.mul_inv_rev M U
    rw [hinv_eq]
    calc
      ‖U⁻¹ * M⁻¹‖ ≤ ‖U⁻¹‖ * ‖M⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 2 * ‖M⁻¹‖ := mul_le_mul_of_nonneg_right hUinv (norm_nonneg _)
  have hdiff_le : ‖(M + δM)⁻¹ - M⁻¹‖ ≤ 2 * ‖M⁻¹‖ ^ 2 * ‖δM‖ := by
    have hiff : IsUnit (M + δM) ↔ IsUnit M :=
      ⟨fun _ => hMunit, fun _ => hMδunit⟩
    have hsub := Matrix.inv_sub_inv (A := M + δM) (B := M) hiff
    have hsubarg : M - (M + δM) = -δM := by abel
    rw [hsubarg] at hsub
    have hEq : (M + δM)⁻¹ - M⁻¹ = -((M + δM)⁻¹ * δM * M⁻¹) := by
      calc
        (M + δM)⁻¹ - M⁻¹ = (M + δM)⁻¹ * (-δM) * M⁻¹ := hsub
        _ = -((M + δM)⁻¹ * δM * M⁻¹) := by
          rw [Matrix.mul_neg]
          rw [Matrix.neg_mul]
    rw [hEq]
    calc
      ‖-((M + δM)⁻¹ * δM * M⁻¹)‖ = ‖(M + δM)⁻¹ * δM * M⁻¹‖ := norm_neg _
      _ ≤ ‖(M + δM)⁻¹ * δM‖ * ‖M⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(M + δM)⁻¹‖ * ‖δM‖) * ‖M⁻¹‖ := by
            exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((2 * ‖M⁻¹‖) * ‖δM‖) * ‖M⁻¹‖ := by
            have h1 : ‖(M + δM)⁻¹‖ * ‖δM‖ ≤ (2 * ‖M⁻¹‖) * ‖δM‖ :=
              mul_le_mul_of_nonneg_right hMinv_le (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 2 * ‖M⁻¹‖ ^ 2 * ‖δM‖ := by ring
  exact ⟨hMδdet, hMinv_le, hdiff_le⟩

theorem opNorm_inv_perturb_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    {M δM : Matrix n n ℂ} (hM : IsUnit M.det)
    (hsmall : ‖M⁻¹‖ * ‖δM‖ ≤ 1 / 2) (x : EuclideanSpace ℂ n) :
    ‖(EuclideanSpace.equiv n ℂ).symm (((M + δM)⁻¹ - M⁻¹) *ᵥ x.ofLp)‖ ≤
      (2 * ‖M⁻¹‖ ^ 2 * ‖δM‖) * ‖x‖ := by
  have hdiff := (opNorm_inv_perturb_le hM hsmall).2.2
  rw [← opNorm2C_eq_l2OpNorm] at hdiff
  calc
    ‖(EuclideanSpace.equiv n ℂ).symm (((M + δM)⁻¹ - M⁻¹) *ᵥ x.ofLp)‖
        ≤ opNorm2C ((M + δM)⁻¹ - M⁻¹) * ‖x‖ := opNorm2C_mulVec_le _ x
    _ ≤ (2 * ‖M⁻¹‖ ^ 2 * ‖δM‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hdiff (norm_nonneg x)


lemma rpow_neg_mul_le_one_real {P K : ℝ} (hK : 0 < K)
    (hP : Real.logb 2 K ≤ P) :
    K * (2 : ℝ) ^ (-P) ≤ 1 := by
  have hKle : K ≤ (2 : ℝ) ^ P :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hK).mp hP
  have hpow0 : 0 ≤ (2 : ℝ) ^ (-P) :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hmul := mul_le_mul_of_nonneg_right hKle hpow0
  calc
    K * (2 : ℝ) ^ (-P) ≤ (2 : ℝ) ^ P * (2 : ℝ) ^ (-P) := hmul
    _ = (2 : ℝ) ^ (P + -P) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = 1 := by rw [add_neg_cancel, Real.rpow_zero]

lemma peval_matrix_diff_eq {n : Type*} [Fintype n] [DecidableEq n]
    {N δN M δM : Matrix n n ℂ} (hM : IsUnit M)
    (hM' : IsUnit (M + δM)) :
    (N + δN) * (M + δM)⁻¹ - N * M⁻¹ =
      δN * (M + δM)⁻¹ - (N * M⁻¹) * δM * (M + δM)⁻¹ := by
  have hiff : IsUnit M ↔ IsUnit (M + δM) := ⟨fun _ => hM', fun _ => hM⟩
  have hsub := Matrix.inv_sub_inv (A := M) (B := M + δM) hiff
  have hsubarg : (M + δM) - M = δM := by abel
  rw [hsubarg] at hsub
  calc
    (N + δN) * (M + δM)⁻¹ - N * M⁻¹
        = δN * (M + δM)⁻¹ + N * (M + δM)⁻¹ - N * M⁻¹ := by rw [Matrix.add_mul]; abel
    _ = δN * (M + δM)⁻¹ - N * (M⁻¹ - (M + δM)⁻¹) := by
          rw [Matrix.mul_sub]
          abel
    _ = δN * (M + δM)⁻¹ - N * (M⁻¹ * δM * (M + δM)⁻¹) := by rw [hsub]
    _ = δN * (M + δM)⁻¹ - (N * M⁻¹) * δM * (M + δM)⁻¹ := by
          congr 1
          simp only [Matrix.mul_assoc]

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
  dsimp only
  let E : ℝ := (2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0)
  let K : ℝ := B_Γ * (1 + B_Ω0) * (1 + B_Ω') * B_Minv * lam_min⁻¹ * (2 / α)
  let L : ℝ := α * lam_min / (2 * (1 + B_Ω'))
  have h1Ω0 : 0 < 1 + B_Ω0 := by linarith
  have h1Ω' : 0 < 1 + B_Ω' := by linarith
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hlogK : Real.logb 2 K =
      Real.logb 2 B_Γ + Real.logb 2 (1 + B_Ω0) + Real.logb 2 (1 + B_Ω') +
      Real.logb 2 B_Minv + Real.logb 2 lam_min⁻¹ + Real.logb 2 (2 / α) := by
    dsimp [K]
    exact logb_prod6_eq hΓ.ne' h1Ω0.ne' h1Ω'.ne' hMinv.ne' (inv_ne_zero hlam.ne')
      (div_ne_zero (by norm_num) hα_pos.ne')
  have hKle : Real.logb 2 K ≤ P_eval := by rw [hlogK]; exact hP
  have hKmul : K * (2 : ℝ) ^ (-P_eval) ≤ 1 := rpow_neg_mul_le_one_real hKpos hKle
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hE_bound : E * B_Minv ≤ L := by
    have hcalc : (K * (2 : ℝ) ^ (-P_eval)) * L = E * B_Minv := by
      dsimp [K, E, L]
      field_simp [hΓ.ne', h1Ω0.ne', h1Ω'.ne', hMinv.ne', hlam.ne', hα_pos.ne']
    calc
      E * B_Minv = (K * (2 : ℝ) ^ (-P_eval)) * L := hcalc.symm
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hKmul hLpos.le
      _ = L := one_mul L
  have hL_le_half : L ≤ 1 / 2 := by
    have hαlam : α * lam_min ≤ 1 + B_Ω' := by
      calc
        α * lam_min ≤ 1 * lam_min := mul_le_mul_of_nonneg_right hα_le hlam.le
        _ = lam_min := one_mul _
        _ ≤ 1 + B_Ω' := hlam_le
    have hdenpos : 0 < 2 * (1 + B_Ω') := by positivity
    have hdiv := div_le_div_of_nonneg_right hαlam hdenpos.le
    have hEq : (1 + B_Ω') / (2 * (1 + B_Ω')) = (1 : ℝ) / 2 := by
      field_simp [h1Ω'.ne']
    dsimp [L]
    rw [← hEq]
    exact hdiv
  have hsmall_bound : ‖M⁻¹‖ * ‖δM‖ ≤ L := by
    calc
      ‖M⁻¹‖ * ‖δM‖ ≤ B_Minv * E :=
        mul_le_mul hM_norm hδM (norm_nonneg _) hMinv.le
      _ = E * B_Minv := mul_comm _ _
      _ ≤ L := hE_bound
  have hsmall : ‖M⁻¹‖ * ‖δM‖ ≤ 1 / 2 := hsmall_bound.trans hL_le_half
  obtain ⟨hMδdet, hMinv_le, _hdiff_le⟩ := opNorm_inv_perturb_le hM hsmall
  have hMunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr hM
  have hMδunit : IsUnit (M + δM) := (Matrix.isUnit_iff_isUnit_det _).mpr hMδdet
  have hΩeq := peval_matrix_diff_eq (N := N) (δN := δN) (M := M) (δM := δM) hMunit hMδunit
  have hMinv_hat_le : ‖(M + δM)⁻¹‖ ≤ 2 * B_Minv :=
    hMinv_le.trans (mul_le_mul_of_nonneg_left hM_norm (by norm_num))
  have hE_nonneg : 0 ≤ E := by dsimp [E]; positivity
  have hterm1 : ‖δN * (M + δM)⁻¹‖ ≤ E * (2 * B_Minv) := by
    calc
      ‖δN * (M + δM)⁻¹‖ ≤ ‖δN‖ * ‖(M + δM)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ E * (2 * B_Minv) := mul_le_mul hδN hMinv_hat_le (norm_nonneg _) hE_nonneg
  have hterm2 : ‖(N * M⁻¹) * δM * (M + δM)⁻¹‖ ≤ (B_Ω' * E) * (2 * B_Minv) := by
    calc
      ‖(N * M⁻¹) * δM * (M + δM)⁻¹‖
          ≤ ‖(N * M⁻¹) * δM‖ * ‖(M + δM)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖N * M⁻¹‖ * ‖δM‖) * ‖(M + δM)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (B_Ω' * E) * (2 * B_Minv) := by
            have hprod : ‖N * M⁻¹‖ * ‖δM‖ ≤ B_Ω' * E :=
              mul_le_mul hΩ'_norm hδM (norm_nonneg _) hΩ'
            exact mul_le_mul hprod hMinv_hat_le (norm_nonneg _) (mul_nonneg hΩ' hE_nonneg)
  have hΩnorm : ‖(N + δN) * (M + δM)⁻¹ - N * M⁻¹‖ ≤ α * lam_min := by
    rw [hΩeq]
    calc
      ‖δN * (M + δM)⁻¹ - (N * M⁻¹) * δM * (M + δM)⁻¹‖
          ≤ ‖δN * (M + δM)⁻¹‖ + ‖(N * M⁻¹) * δM * (M + δM)⁻¹‖ := norm_sub_le _ _
      _ ≤ E * (2 * B_Minv) + (B_Ω' * E) * (2 * B_Minv) := add_le_add hterm1 hterm2
      _ = 2 * (E * B_Minv) * (1 + B_Ω') := by ring
      _ ≤ 2 * L * (1 + B_Ω') := by
            have h2 : 2 * (E * B_Minv) ≤ 2 * L :=
              mul_le_mul_of_nonneg_left hE_bound (by norm_num)
            exact mul_le_mul_of_nonneg_right h2 h1Ω'.le
      _ = α * lam_min := by
            dsimp [L]
            field_simp [h1Ω'.ne']
  have him_eq :
      ((N + δN) * (M + δM)⁻¹).map Complex.im -
        (N * M⁻¹).map Complex.im =
      matIm ((N + δN) * (M + δM)⁻¹ - N * M⁻¹) := by
    change matIm ((N + δN) * (M + δM)⁻¹) - matIm (N * M⁻¹) =
      matIm ((N + δN) * (M + δM)⁻¹ - N * M⁻¹)
    rw [matIm_sub]
  have himnorm :
      ‖((N + δN) * (M + δM)⁻¹).map Complex.im -
        (N * M⁻¹).map Complex.im‖ ≤ α * lam_min := by
    rw [him_eq, ← opNorm2R_eq_l2OpNorm]
    have h1 := opNorm2R_im_le ((N + δN) * (M + δM)⁻¹ - N * M⁻¹)
    rw [opNorm2C_eq_l2OpNorm] at h1
    exact h1.trans hΩnorm
  exact ⟨hMδdet, hΩnorm, himnorm⟩


lemma eigMinSym_im_le_opNorm2C {s : ℕ} [NeZero s]
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : IsSiegelUpperHalf Ω) :
    eigMinSym (A := matIm Ω) hΩ.2.isHermitian ≤ opNorm2C Ω := by
  let A := matIm Ω
  let hA : A.IsHermitian := hΩ.2.isHermitian
  let i0 : Fin s := Classical.arbitrary (Fin s)
  have hbase : eigMinSym hA ≤ hA.eigenvalues i0 := eigMinSym_le_eigenvalues hA i0
  have habs : |hA.eigenvalues i0| ≤ opNorm2R A := by
    let v := hA.eigenvectorBasis i0
    have hvnorm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i0
    have hvec : (EuclideanSpace.equiv (Fin s) ℝ).symm (A *ᵥ v) =
        hA.eigenvalues i0 • v := by
      apply WithLp.ofLp_injective 2
      funext j
      have hmv := congrFun (hA.mulVec_eigenvectorBasis i0) j
      simpa [v, A, hA] using hmv
    have hle := opNorm2R_mulVec_le A v
    rw [hvec, norm_smul, Real.norm_eq_abs, hvnorm, mul_one] at hle
    simpa using hle
  have hle_abs : hA.eigenvalues i0 ≤ |hA.eigenvalues i0| := le_abs_self _
  have hle_opR : hA.eigenvalues i0 ≤ opNorm2R A := hle_abs.trans habs
  have hRleC : opNorm2R A ≤ opNorm2C Ω := opNorm2R_im_le Ω
  exact hbase.trans (hle_opR.trans hRleC)


lemma peval_log_budget_of_mobius {s : ℕ} {P : ℕ} {γ o0 o mi lam : ℝ}
    (hlam : 0 < lam)
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 γ) +
      Real.logb 2 (max 1 o0) +
      Real.logb 2 (max 1 o) +
      Real.logb 2 (max 1 mi) +
      Real.logb 2 (max 1 lam⁻¹) +
      C0 s) :
    Real.logb 2 (c1 s * max 1 γ) + Real.logb 2 (1 + max 1 o0) +
      Real.logb 2 (1 + max 1 o) + Real.logb 2 (max 1 mi) +
      Real.logb 2 lam⁻¹ + Real.logb 2 (2 / (1 / 4)) ≤ (P : ℝ) := by
  let Mγ := max 1 γ
  let M0 := max 1 o0
  let M1 := max 1 o
  let Mmi := max 1 mi
  let Mlam := max 1 lam⁻¹
  change Real.logb 2 (c1 s * Mγ) + Real.logb 2 (1 + M0) +
      Real.logb 2 (1 + M1) + Real.logb 2 Mmi +
      Real.logb 2 lam⁻¹ + Real.logb 2 (2 / (1 / 4)) ≤ (P : ℝ)
  have hMγ0 : 0 < Mγ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM00 : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM10 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMmi0 : 0 < Mmi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMlam0 : 0 < Mlam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc10 : 0 < c1 s := c1_pos s
  have hlam_inv0 : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hBΓlog : Real.logb 2 (c1 s * Mγ) = Real.logb 2 (c1 s) + Real.logb 2 Mγ :=
    Real.logb_mul hc10.ne' hMγ0.ne'
  have hB0le : Real.logb 2 (1 + M0) ≤ Real.logb 2 M0 + 1 := by
    have hle : Real.logb 2 (1 + M0) ≤ Real.logb 2 (2 * M0) := by
      refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ?_ ?_
      · positivity
      · have hM0ge : 1 ≤ M0 := le_max_left _ _
        nlinarith
    have heq : Real.logb 2 (2 * M0) = Real.logb 2 M0 + 1 := by
      rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hM00.ne']
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    rw [heq] at hle
    exact hle
  have hB1le : Real.logb 2 (1 + M1) ≤ Real.logb 2 M1 + 1 := by
    have hle : Real.logb 2 (1 + M1) ≤ Real.logb 2 (2 * M1) := by
      refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ?_ ?_
      · positivity
      · have hM1ge : 1 ≤ M1 := le_max_left _ _
        nlinarith
    have heq : Real.logb 2 (2 * M1) = Real.logb 2 M1 + 1 := by
      rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hM10.ne']
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    rw [heq] at hle
    exact hle
  have hlaminv_le : Real.logb 2 lam⁻¹ ≤ Real.logb 2 Mlam := by
    refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlam_inv0 ?_
    exact le_max_right _ _
  have h2a : Real.logb 2 (2 / (1 / 4)) = 3 := by
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have h256log : Real.logb 2 (256 : ℝ) = 8 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hC0split : C0 s = 8 + Real.logb 2 (c1 s) := by
    dsimp [C0]
    rw [Real.logb_mul (by norm_num : (256 : ℝ) ≠ 0) hc10.ne', h256log]
  have hextra : Real.logb 2 (c1 s) + 5 ≤ C0 s := by
    rw [hC0split]
    linarith
  have hLHS :
      Real.logb 2 (c1 s * Mγ) + Real.logb 2 (1 + M0) +
        Real.logb 2 (1 + M1) + Real.logb 2 Mmi +
        Real.logb 2 lam⁻¹ + Real.logb 2 (2 / (1 / 4)) ≤
      (Real.logb 2 Mγ + Real.logb 2 M0 + Real.logb 2 M1 +
        Real.logb 2 Mmi + Real.logb 2 Mlam) +
      (Real.logb 2 (c1 s) + 5) := by
    rw [hBΓlog, h2a]
    linarith [hB0le, hB1le, hlaminv_le]
  have hMobius_eq :
      Real.logb 2 (max 1 γ) + Real.logb 2 (max 1 o0) +
        Real.logb 2 (max 1 o) + Real.logb 2 (max 1 mi) +
        Real.logb 2 (max 1 lam⁻¹) + C0 s =
      (Real.logb 2 Mγ + Real.logb 2 M0 + Real.logb 2 M1 +
        Real.logb 2 Mmi + Real.logb 2 Mlam) + C0 s := rfl
  have hP' : (P : ℝ) ≥ (Real.logb 2 Mγ + Real.logb 2 M0 + Real.logb 2 M1 +
        Real.logb 2 Mmi + Real.logb 2 Mlam) + C0 s := by
    rw [← hMobius_eq]
    exact hP
  have hsum_le : (Real.logb 2 Mγ + Real.logb 2 M0 + Real.logb 2 M1 +
        Real.logb 2 Mmi + Real.logb 2 Mlam) + (Real.logb 2 (c1 s) + 5) ≤ (P : ℝ) := by
    have h := add_le_add_left hextra (Real.logb 2 Mγ + Real.logb 2 M0 + Real.logb 2 M1 +
      Real.logb 2 Mmi + Real.logb 2 Mlam)
    linarith [h, hP']
  exact hLHS.trans hsum_le


theorem peval_cancellation_bound_siegel {s : ℕ} [NeZero s]
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    {N_hat M_hat : Matrix (Fin s) (Fin s) ℂ}
    {B_Γ B_Ω0 B_Ω' B_Minv α P_eval : ℝ}
    (hΓpos : 0 < B_Γ) (hΩ0 : 0 ≤ B_Ω0) (hΩ' : 0 ≤ B_Ω') (hMinv : 0 < B_Minv)
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hlam_le : eigMinSym (A := matIm (siegelAction Γ Ω₀))
        (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian ≤ 1 + B_Ω')
    (hM_norm : ‖(siegelM Γ Ω₀)⁻¹‖ ≤ B_Minv)
    (hΩ'_norm : ‖siegelAction Γ Ω₀‖ ≤ B_Ω')
    (hδN : ‖N_hat - siegelN Γ Ω₀‖ ≤ (2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0))
    (hδM : ‖M_hat - siegelM Γ Ω₀‖ ≤ (2 : ℝ) ^ (-P_eval) * B_Γ * (1 + B_Ω0))
    (hP : Real.logb 2 B_Γ + Real.logb 2 (1 + B_Ω0) + Real.logb 2 (1 + B_Ω') +
          Real.logb 2 B_Minv +
          Real.logb 2 (eigMinSym (A := matIm (siegelAction Γ Ω₀))
            (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian)⁻¹ +
          Real.logb 2 (2 / α) ≤ P_eval) :
    IsUnit M_hat.det ∧
    ‖N_hat * M_hat⁻¹ - siegelAction Γ Ω₀‖ ≤
      α * eigMinSym (A := matIm (siegelAction Γ Ω₀))
        (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian ∧
    ‖(N_hat * M_hat⁻¹).map Complex.im -
        (siegelAction Γ Ω₀).map Complex.im‖ ≤
      α * eigMinSym (A := matIm (siegelAction Γ Ω₀))
        (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian := by
  let lam := eigMinSym (A := matIm (siegelAction Γ Ω₀))
    (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2.isHermitian
  have hlam : 0 < lam := eigMinSym_pos (isSiegelUpperHalf_siegelAction hΓ hΩ₀).2
  have hMdet : IsUnit (siegelM Γ Ω₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ₀)
  have hpeval := peval_cancellation_bound (N := siegelN Γ Ω₀) (M := siegelM Γ Ω₀)
    (δN := N_hat - siegelN Γ Ω₀) (δM := M_hat - siegelM Γ Ω₀)
    hMdet hΓpos hΩ0 hΩ' hMinv hlam hlam_le hα_pos hα_le hM_norm hΩ'_norm
    hδN hδM hP
  have hNsum : siegelN Γ Ω₀ + (N_hat - siegelN Γ Ω₀) = N_hat := by abel
  have hMsum : siegelM Γ Ω₀ + (M_hat - siegelM Γ Ω₀) = M_hat := by abel
  dsimp only at hpeval
  simpa [hNsum, hMsum, siegelAction, lam] using hpeval

theorem mobius_precision_sufficient_via_opNorm_inv_perturb {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    {E : MobiusFloatEval s P}
    (hN_err : opNorm2C (E.N_hat - siegelN Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hM_err : opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hsmall : ‖(siegelM Γ Ω₀)⁻¹‖ * ‖E.M_hat - siegelM Γ Ω₀‖ ≤ 1 / 2)
    (hOmega : E.Omega_hat = E.N_hat * E.M_hat⁻¹)
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s) :
    opNorm2R (matIm E.Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian := by
  have hMdet : IsUnit (siegelM Γ Ω₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ₀)
  obtain ⟨hMhat_det_pert, hMinv_pert, _⟩ := opNorm_inv_perturb_le hMdet hsmall
  have hEq : siegelM Γ Ω₀ + (E.M_hat - siegelM Γ Ω₀) = E.M_hat := by abel
  have hMhat : IsUnit E.M_hat.det := by
    rw [← hEq]
    exact hMhat_det_pert
  have hMinv : opNorm2C E.M_hat⁻¹ ≤ 2 * opNorm2C (siegelM Γ Ω₀)⁻¹ := by
    rw [hEq] at hMinv_pert
    rw [opNorm2C_eq_l2OpNorm, opNorm2C_eq_l2OpNorm]
    exact hMinv_pert
  have hsmallC : opNorm2C (siegelM Γ Ω₀)⁻¹ *
      opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤ 1 / 2 := by
    rwa [opNorm2C_eq_l2OpNorm, opNorm2C_eq_l2OpNorm]
  exact mobius_precision_sufficient hΓ hΩ₀ hΩ hN_err hM_err hMhat hMinv hsmallC hOmega hP

theorem peval_cancellation_bound_siegel_of_mobius {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    {E : MobiusFloatEval s P}
    (hN_err : opNorm2C (E.N_hat - siegelN Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hM_err : opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hOmega : E.Omega_hat = E.N_hat * E.M_hat⁻¹)
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s) :
    IsUnit E.M_hat.det ∧
    opNorm2R (matIm E.Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian := by
  let γ := opNorm2R Γ
  let o0 := opNorm2C Ω₀
  let o := opNorm2C (siegelAction Γ Ω₀)
  let mi := opNorm2C (siegelM Γ Ω₀)⁻¹
  let lam := eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian
  let BΓ := c1 s * max 1 γ
  let B0 := max 1 o0
  let B1 := max 1 o
  let Bmi := max 1 mi
  have hlampos : 0 < lam := eigMinSym_pos hΩ.2
  have hBΓpos : 0 < BΓ :=
    mul_pos (c1_pos s) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hB00 : 0 ≤ B0 := le_trans zero_le_one (le_max_left _ _)
  have hB10 : 0 ≤ B1 := le_trans zero_le_one (le_max_left _ _)
  have hBmi0 : 0 < Bmi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlamle : lam ≤ 1 + B1 := by
    have h1 : lam ≤ o := eigMinSym_im_le_opNorm2C hΩ
    have h2 : o ≤ B1 := le_max_right _ _
    linarith
  have hu : E.u = (2 : ℝ) ^ (-(P : ℝ)) := E.hu.trans (floatU_eq_rpow P)
  have hc1u0 : 0 ≤ c1 s * E.u := by
    have hc1 : 0 ≤ c1 s := (c1_pos s).le
    have hu0 : 0 ≤ E.u := by
      rw [hu]; exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    positivity
  have hγle : γ ≤ max 1 γ := le_max_right _ _
  have h1o0 : o0 + 1 ≤ 1 + B0 := by
    have h : o0 ≤ B0 := le_max_right _ _
    linarith
  have ho00 : 0 ≤ o0 + 1 := by
    have := opNorm2C_nonneg Ω₀
    linarith
  have hmaxγ0 : 0 ≤ max 1 γ := by
    have := le_max_left 1 γ
    linarith
  have hδN : ‖E.N_hat - siegelN Γ Ω₀‖ ≤
      (2 : ℝ) ^ (-(P : ℝ)) * BΓ * (1 + B0) := by
    have hN := hN_err
    rw [opNorm2C_eq_l2OpNorm] at hN
    calc
      ‖E.N_hat - siegelN Γ Ω₀‖ ≤ c1 s * E.u * γ * (o0 + 1) := hN
      _ ≤ c1 s * E.u * max 1 γ * (1 + B0) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hγle hc1u0) h1o0 ho00
              (mul_nonneg hc1u0 hmaxγ0)
      _ = (2 : ℝ) ^ (-(P : ℝ)) * BΓ * (1 + B0) := by
            rw [hu]; dsimp [BΓ]; ring
  have hδM : ‖E.M_hat - siegelM Γ Ω₀‖ ≤
      (2 : ℝ) ^ (-(P : ℝ)) * BΓ * (1 + B0) := by
    have hM := hM_err
    rw [opNorm2C_eq_l2OpNorm] at hM
    calc
      ‖E.M_hat - siegelM Γ Ω₀‖ ≤ c1 s * E.u * γ * (o0 + 1) := hM
      _ ≤ c1 s * E.u * max 1 γ * (1 + B0) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hγle hc1u0) h1o0 ho00
              (mul_nonneg hc1u0 hmaxγ0)
      _ = (2 : ℝ) ^ (-(P : ℝ)) * BΓ * (1 + B0) := by
            rw [hu]; dsimp [BΓ]; ring
  have hM_norm : ‖(siegelM Γ Ω₀)⁻¹‖ ≤ Bmi := by
    rw [← opNorm2C_eq_l2OpNorm]
    dsimp [Bmi]
    exact le_max_right _ _
  have hΩ'_norm : ‖siegelAction Γ Ω₀‖ ≤ B1 := by
    rw [← opNorm2C_eq_l2OpNorm]
    dsimp [B1]
    exact le_max_right _ _
  have hP_peval : Real.logb 2 BΓ + Real.logb 2 (1 + B0) + Real.logb 2 (1 + B1) +
      Real.logb 2 Bmi + Real.logb 2 lam⁻¹ + Real.logb 2 (2 / (1 / 4)) ≤ (P : ℝ) := by
    have hPm : (P : ℝ) ≥
        Real.logb 2 (max 1 γ) + Real.logb 2 (max 1 o0) + Real.logb 2 (max 1 o) +
        Real.logb 2 (max 1 mi) + Real.logb 2 (max 1 lam⁻¹) + C0 s := by
      simpa [γ, o0, o, mi, lam] using hP
    simpa [BΓ, B0, B1, Bmi] using
      peval_log_budget_of_mobius (s := s) (P := P) (γ := γ) (o0 := o0) (o := o)
        (mi := mi) (lam := lam) hlampos hPm
  have hMdet : IsUnit (siegelM Γ Ω₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ₀)
  have hpeval := peval_cancellation_bound (N := siegelN Γ Ω₀) (M := siegelM Γ Ω₀)
    (δN := E.N_hat - siegelN Γ Ω₀) (δM := E.M_hat - siegelM Γ Ω₀)
    (B_Γ := BΓ) (B_Ω0 := B0) (B_Ω' := B1) (B_Minv := Bmi)
    (lam_min := lam) (α := 1 / 4) (P_eval := (P : ℝ))
    hMdet hBΓpos hB00 hB10 hBmi0 hlampos hlamle (by norm_num) (by norm_num)
    hM_norm hΩ'_norm hδN hδM hP_peval
  dsimp only at hpeval
  obtain ⟨hMhat_det_raw, _hΩdist, hΩim⟩ := hpeval
  have hNsum : siegelN Γ Ω₀ + (E.N_hat - siegelN Γ Ω₀) = E.N_hat := by abel
  have hMsum : siegelM Γ Ω₀ + (E.M_hat - siegelM Γ Ω₀) = E.M_hat := by abel
  have hMhat_det : IsUnit E.M_hat.det := by
    rw [← hMsum]
    exact hMhat_det_raw
  have hfin : ‖E.Omega_hat.map Complex.im - (siegelAction Γ Ω₀).map Complex.im‖ ≤
      (1 / 4) * lam := by
    simpa [hNsum, hMsum, ← hOmega, siegelAction] using hΩim
  have hEq : E.Omega_hat.map Complex.im - (siegelAction Γ Ω₀).map Complex.im =
      matIm (E.Omega_hat - siegelAction Γ Ω₀) := by
    change matIm E.Omega_hat - matIm (siegelAction Γ Ω₀) =
      matIm (E.Omega_hat - siegelAction Γ Ω₀)
    rw [matIm_sub]
  refine ⟨hMhat_det, ?_⟩
  rw [← matIm_sub, opNorm2R_eq_l2OpNorm, ← hEq]
  exact hfin

theorem mobius_precision_sufficient_of_peval_cancellation {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    {E : MobiusFloatEval s P}
    (hN_err : opNorm2C (E.N_hat - siegelN Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hM_err : opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hOmega : E.Omega_hat = E.N_hat * E.M_hat⁻¹)
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s) :
    opNorm2R (matIm E.Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian :=
  (peval_cancellation_bound_siegel_of_mobius hΓ hΩ₀ hΩ hN_err hM_err hOmega hP).2

end SiegelGeomP1

namespace HKZSp2s.SiegelPerturbation

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

theorem opNorm_inv_perturb_le {n : Type*} [Fintype n] [DecidableEq n]
    {M δM : Matrix n n ℂ} (hM : IsUnit M.det)
    (hsmall : ‖M⁻¹‖ * ‖δM‖ ≤ 1 / 2) :
    IsUnit (M + δM).det ∧
    ‖(M + δM)⁻¹‖ ≤ 2 * ‖M⁻¹‖ ∧
    ‖(M + δM)⁻¹ - M⁻¹‖ ≤ 2 * ‖M⁻¹‖ ^ 2 * ‖δM‖ :=
  SiegelGeomP1.opNorm_inv_perturb_le hM hsmall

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
    ‖Ωhat.map Complex.im - Ω'.map Complex.im‖ ≤ α * lam_min :=
  SiegelGeomP1.peval_cancellation_bound hM hΓ hΩ0 hΩ' hMinv hlam hlam_le hα_pos hα_le
    hM_norm hΩ'_norm hδN hδM hP

end HKZSp2s.SiegelPerturbation
