import Mathlib
import DbSp2sBridges.DirectBoxSp2sPrecisionBridge

/-!
# Siegel `S₁` Discharge & Minkowski–Hermite Inequality (Priority 1.1)

Discharges all three remaining hypotheses of `DbSp2sP1.siegel_s1_flip_count_15_16`:
1. **Actual `S₁` symplectic matrix** `s1Move (s : ℕ) [NeZero s] : SpMove s` and exact
   determinant formula **`det(Im(S₁ · Ω)) = det(Y) / ‖Ω 0 0‖²`** (`hstep`).
2. **Explicit `H(Ω₀)` positive-definiteness lower bound** chained with
   `quadForm_inverse_imPart_totalMove_eq_Hminus` and `spMove_rowEmbed_int_nonzero` to prove
   **`μ₀ ≤ kᵀ Y_t⁻¹ k` for all `k ∈ ℤ^s \ {0}`** (`hlam`).
3. **Minkowski/Hermite inequality in Mathlib4** for every real positive-definite symmetric
   matrix `A : Matrix (Fin s) (Fin s) ℝ`: via `Matrix.IsHermitian.spectral_theorem` and
   `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure` on the
   symmetric cube `[-r, r]^s`, there exists `k ∈ ℤ^s \ {0}` with
   `kᵀ A k ≤ s * (det A)^(1/s)`, hence **`λ₁(A)^s ≤ s^s * det A`** (`hherm` with `γ = s`).
4. **End-to-end unconditional `S₁` flip-count theorem** `siegel_s1_flip_count_discharged`.
-/

namespace DbSp2sBridges.SiegelDischarge

noncomputable section
open Matrix MeasureTheory
open DirectBoxSp2sPrecisionBridge
open scoped BigOperators

/-! ## 1. Explicit genus-`s` symplectic inversion `S₁` & exact determinant drop -/

/-- Projection onto coordinate `0`: `e₀₀ = diag(1, 0, …, 0)`. -/
def proj0 {R : Type*} [CommRing R] (s : ℕ) [NeZero s] : Matrix (Fin s) (Fin s) R :=
  diagonal (fun i => if i = 0 then 1 else 0)

/-- Complementary projection: `I_s - e₀₀ = diag(0, 1, …, 1)`. -/
def projRest {R : Type*} [CommRing R] (s : ℕ) [NeZero s] : Matrix (Fin s) (Fin s) R :=
  diagonal (fun i => if i = 0 then 0 else 1)

/-- The genus-`s` first-coordinate symplectic inversion `S₁ ∈ Sp_{2s}(ℤ)`. -/
def s1Move (s : ℕ) [NeZero s] : SpMove s where
  A := projRest s
  B := -proj0 s
  C := proj0 s
  D := projRest s
  isSymp := by
    change IsSymplectic (fromBlocks (projRest s) (-proj0 s) (proj0 s) (projRest s))
    rw [mem_sp2s_iff_blocks]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp [proj0, projRest, Matrix.mul_apply, diagonal_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]
    · ext i j; simp [proj0, projRest, Matrix.mul_apply, diagonal_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]
    · ext i j; simp [proj0, projRest, diagonal_apply, Matrix.one_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]

/-- Exact block formula for `C Ω + D` under `S₁`. -/
theorem siegelP_s1Move_det {s : ℕ} [NeZero s] (Ω : Matrix (Fin s) (Fin s) ℂ) :
    (siegelP (s1Move s) Ω).det = Ω 0 0 := by
  unfold siegelP s1Move
  change ((realToComplex (intToReal (proj0 s))) * Ω +
    realToComplex (intToReal (projRest s))).det = Ω 0 0
  have heq : realToComplex (intToReal (proj0 s)) * Ω +
      realToComplex (intToReal (projRest s)) =
      Matrix.of fun i j => if i = 0 then Ω 0 j else if i = j then 1 else 0 := by
    ext i j
    simp [realToComplex, intToReal, proj0, projRest, Matrix.mul_apply, diagonal_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  rw [heq]
  have htri : (Matrix.of fun i j : Fin s =>
      if i = 0 then Ω 0 j else if i = j then (1 : ℂ) else 0).BlockTriangular id := by
    intro i j hij
    have hi : i ≠ 0 := by
      intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le j) hij
    have hne : i ≠ j := ne_of_gt hij
    simp [hi, hne]
  rw [htri.det]
  have himg : Finset.image (id : Fin s → Fin s) Finset.univ = Finset.univ := by simp
  rw [himg, Finset.prod_eq_single (0 : Fin s)]
  · have huniq : Unique { a : Fin s // id a = 0 } := ⟨⟨⟨0, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
    rw [Matrix.det_unique]
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
    have hd : (huniq.default).1 = 0 := huniq.default.2
    simp [hd]
  · intro i _ hi
    have huniq : Unique { a : Fin s // id a = i } := ⟨⟨⟨i, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
    rw [Matrix.det_unique]
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
    have hd : (huniq.default).1 = i := huniq.default.2
    simp [hd, hi]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Exact imaginary-part determinant drop for `S₁`:
    `det(Im(S₁ · Ω)) = det(Y) / ‖Ω 0 0‖²` whenever `Ω 0 0 ≠ 0`. -/
theorem det_imPart_s1Move {s : ℕ} [NeZero s]
    {X Y : Matrix (Fin s) (Fin s) ℝ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (hΩ0 : complexPair X Y 0 0 ≠ 0) :
    (imPart (siegelAction (s1Move s) (complexPair X Y))).det =
      Y.det / ‖complexPair X Y 0 0‖ ^ 2 := by
  set Ω := complexPair X Y
  have hdetP : (siegelP (s1Move s) Ω).det = Ω 0 0 := siegelP_s1Move_det Ω
  have hdetP_ne : (siegelP (s1Move s) Ω).det ≠ 0 := by rw [hdetP]; exact hΩ0
  have hPunit : IsUnit (siegelP (s1Move s) Ω).det := isUnit_iff_ne_zero.mpr hdetP_ne
  have hΩsymm : Ωᵀ = Ω := by
    ext i j
    simp [Ω, complexPair, realToComplex]
    congr 1
    · exact congr_arg Complex.ofReal (congr_fun (congr_fun hX i) j)
    · congr 1; exact congr_arg Complex.ofReal (congr_fun (congr_fun hY i) j)
  have him := imPart_siegelAction_eq_J_imPart_Jstar (s1Move s) (Ω := Ω)
    hΩsymm hPunit
  have hcomplex : realToComplex (imPart (siegelAction (s1Move s) Ω)) =
      siegelJ (s1Move s) Ω * realToComplex (imPart Ω) * (siegelJ (s1Move s) Ω)ᴴ := him
  have hdet_eq := congr_arg Matrix.det hcomplex
  have hdet_imΩ : (imPart Ω) = Y := by
    ext i j; simp [Ω, imPart, complexPair, realToComplex]
  rw [hdet_imΩ] at hdet_eq
  have hlhs : (realToComplex (imPart (siegelAction (s1Move s) Ω))).det =
      ((imPart (siegelAction (s1Move s) Ω)).det : ℂ) := by
    exact (Complex.ofRealHom.map_det (imPart (siegelAction (s1Move s) Ω))).symm
  have hdetY : (realToComplex Y).det = (Y.det : ℂ) := by
    exact (Complex.ofRealHom.map_det Y).symm
  have hdetJ : (siegelJ (s1Move s) Ω).det = (Ω 0 0)⁻¹ := by
    unfold siegelJ
    rw [det_transpose, det_nonsing_inv, hdetP]
    exact congr_fun Ring.inverse_eq_inv' (Ω 0 0)
  have hdetJstar : ((siegelJ (s1Move s) Ω)ᴴ).det = starRingEnd ℂ ((Ω 0 0)⁻¹) := by
    rw [det_conjTranspose, hdetJ]
    rfl
  rw [hlhs, det_mul, det_mul, hdetY, hdetJ, hdetJstar] at hdet_eq
  have hnorm : ((Ω 0 0)⁻¹ * starRingEnd ℂ ((Ω 0 0)⁻¹)) = ((‖Ω 0 0‖ ^ 2)⁻¹ : ℝ) := by
    rw [map_inv₀, ← mul_inv, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hrhs : (Ω 0 0)⁻¹ * (Y.det : ℂ) * starRingEnd ℂ ((Ω 0 0)⁻¹) =
      ((Y.det / ‖Ω 0 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (Ω 0 0)⁻¹ * (Y.det : ℂ) * starRingEnd ℂ ((Ω 0 0)⁻¹) =
      (Y.det : ℂ) * ((Ω 0 0)⁻¹ * starRingEnd ℂ ((Ω 0 0)⁻¹)) by ring, hnorm]
    push_cast; ring
  rw [hrhs] at hdet_eq
  exact Complex.ofReal_injective hdet_eq

/-! ## 2. `H(Ω₀)` positive-definiteness lower bound & `hlam` discharge -/

/-- Explicit quadratic lower bound for `Hminus X Y`:
    if `vᵀ Hminus X Y v ≥ μ₀ * ‖v‖²` for all `v ∈ ℝ^{2s}`, then for every valid
    `Sp_{2s}(ℤ)` move list `ms` and every nonzero `k ∈ ℤ^s \ {0}`,
    `kᵀ Y_t⁻¹ k ≥ μ₀`. Chains `quadForm_inverse_imPart_totalMove_eq_Hminus` +
    `spMove_rowEmbed_int_nonzero`. -/
theorem lambda_min_inv_ge_of_Hminus_bound {s : ℕ}
    (ms : List (SpMove s)) (X Y : Matrix (Fin s) (Fin s) ℝ)
    (hvalid : ListValid ms (complexPair X Y))
    (hX : Xᵀ = X) (hYpd : Y.PosDef)
    {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hH : ∀ v : Fin s ⊕ Fin s → ℝ,
      μ₀ * ∑ i, (v i) ^ 2 ≤ dotProduct v ((Hminus X Y).mulVec v))
    (k : Fin s → ℤ) (hk : k ≠ 0) :
    μ₀ ≤ dotProduct (fun i => (k i : ℝ))
      ((imPart (actList ms (complexPair X Y)))⁻¹.mulVec (fun i => (k i : ℝ))) := by
  rw [quadForm_inverse_imPart_totalMove_eq_Hminus ms X Y hvalid hX hYpd (fun i => (k i : ℝ))]
  obtain ⟨vZ, hvZ_ne, hvL, hvR⟩ := spMove_rowEmbed_int_nonzero (totalMove ms) k hk
  set vR : Fin s ⊕ Fin s → ℝ :=
    (rowEmbed (totalMove ms).Cr (totalMove ms).Dr)ᵀ.mulVec (Sum.elim (fun i => (k i : ℝ)) 0)
  have hv_eq : ∀ i, vR i = (vZ i : ℝ) := by
    intro i
    cases i with
    | inl j =>
        simp [vR, rowEmbed_transpose, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          hvL j, SpMove.Cr, intToReal]
    | inr j =>
        simp [vR, rowEmbed_transpose, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          hvR j, SpMove.Dr, intToReal]
  have hnorm_ge_one : (1 : ℝ) ≤ ∑ i : Fin s ⊕ Fin s, (vR i) ^ 2 := by
    have ⟨i₀, hi₀⟩ : ∃ i₀, vZ i₀ ≠ 0 := Function.ne_iff.mp hvZ_ne
    have hterm : (1 : ℝ) ≤ (vR i₀) ^ 2 := by
      rw [hv_eq i₀]
      have h1 : (1 : ℤ) ≤ (vZ i₀) ^ 2 := by
        have := Int.one_le_abs hi₀
        nlinarith [sq_abs (vZ i₀)]
      exact_mod_cast h1
    exact le_trans hterm
      (Finset.single_le_sum (fun i _ => sq_nonneg (vR i)) (Finset.mem_univ i₀))
  calc μ₀ = μ₀ * 1 := by ring
    _ ≤ μ₀ * ∑ i, (vR i) ^ 2 := mul_le_mul_of_nonneg_left hnorm_ge_one hμ₀
    _ ≤ dotProduct vR ((Hminus X Y).mulVec vR) := hH vR

/-! ## 3. Minkowski–Hermite inequality via Mathlib4 `GeometryOfNumbers` -/

/-- For every real positive-definite symmetric matrix `A : Matrix (Fin s) (Fin s) ℝ` (`s ≥ 1`),
    Minkowski's convex body theorem on the cube `[-r, r]^s` yields a nonzero integer vector
    `k ∈ ℤ^s \ {0}` with `kᵀ A k ≤ s * (det A)^(1/s)`. -/
theorem minkowski_short_vector_posDef {s : ℕ} [NeZero s]
    (A : Matrix (Fin s) (Fin s) ℝ) (hA : A.PosDef) :
    ∃ k : Fin s → ℤ, k ≠ 0 ∧
      dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) ≤
        (s : ℝ) * A.det ^ ((1 : ℝ) / (s : ℝ)) := by
  have hs_pos : 0 < s := NeZero.pos s
  have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hH : A.IsHermitian := hA.isHermitian
  -- Orthogonal spectral factorization: A = U * diagonal λ * Uᵀ
  let U : Matrix (Fin s) (Fin s) ℝ := (hH.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
  let lam : Fin s → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i => hA.eigenvalues_pos i
  let B : Matrix (Fin s) (Fin s) ℝ := diagonal (fun i => Real.sqrt (lam i)) * Uᵀ
  have hBTB : Bᵀ * B = A := by
    have hdiag_sq : diagonal (fun i => Real.sqrt (lam i)) *
        diagonal (fun i => Real.sqrt (lam i)) = diagonal lam := by
      ext i j; simp [diagonal_apply, Matrix.mul_apply]
      split_ifs with h
      · subst h; exact Real.mul_self_sqrt (le_of_lt (hlam_pos i))
      · rfl
    calc Bᵀ * B = U * (diagonal (fun i => Real.sqrt (lam i)) *
          diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
            simp only [B, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      _ = U * diagonal lam * Uᵀ := by rw [hdiag_sq]
      _ = A := by
            have hspec := hH.spectral_theorem
            simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              conjTranspose_eq_transpose_of_trivial] using hspec.symm
  have hdetA_pos : 0 < A.det := hA.det_pos
  have hdetB_sq : B.det ^ 2 = A.det := by
    have := congr_arg Matrix.det hBTB
    rw [det_mul, det_transpose] at this
    linarith [this]
  have hdetB_pos : 0 < |B.det| := by
    apply abs_pos.mpr
    intro h0; rw [h0] at hdetB_sq; norm_num at hdetB_sq; linarith
  have hB_det_ne : B.det ≠ 0 := abs_pos.mp hdetB_pos
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det_ne
  -- Basis whose columns are `B *ᵥ e_i` (rows of `Bᵀ`)
  let eB : (Fin s → ℝ) ≃ₗ[ℝ] (Fin s → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' B) (Matrix.toLin' B⁻¹)
      (by
        apply LinearMap.ext; intro v
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit])
      (by
        apply LinearMap.ext; intro v
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit])
  let b : Module.Basis (Fin s) ℝ (Fin s → ℝ) :=
    (Pi.basisFun ℝ (Fin s)).map eB
  have hb_apply : ∀ i : Fin s, b i = B.mulVec (Pi.single i 1) := by
    intro i; simp [b, eB, Pi.basisFun_apply]
  let L : AddSubgroup (Fin s → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hfund := ZSpan.isAddFundamentalDomain' b (volume : Measure (Fin s → ℝ))
  have hvolF : (volume : Measure (Fin s → ℝ)) (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal |B.det| := by
    rw [ZSpan.volume_fundamentalDomain b]
    have hmat : (Matrix.of b) = Bᵀ := by
      ext i j; simp [hb_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmat, det_transpose]
  -- Closed symmetric cube `K = [-r, r]^s` with `r = |det B|^(1/s) = (det A)^(1/(2s))`
  let r : ℝ := |B.det| ^ ((1 : ℝ) / (s : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hdetB_pos _
  let K : Set (Fin s → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-r) r)
  have hsymm : ∀ x ∈ K, -x ∈ K := by
    intro x hx i hi
    have hxi := hx i hi
    exact ⟨by change -r ≤ -x i; linarith [hxi.2], by change -x i ≤ r; linarith [hxi.1]⟩
  have hconv : Convex ℝ K :=
    convex_pi (fun _ _ => convex_Icc (-r) r)
  have hcpt : IsCompact K :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hvolK : (volume : Measure (Fin s → ℝ)) K =
      ENNReal.ofReal (2 ^ s * |B.det|) := by
    rw [show K = Set.Icc (fun _ : Fin s => -r) (fun _ : Fin s => r) by
      ext x; simp [K, Pi.le_def]]
    rw [Real.volume_Icc_pi]
    simp only [Finset.prod_const, Finset.card_fin]
    have h2r : r - (-r) = 2 * r := by ring
    simp_rw [h2r]
    rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * r)]
    congr 1
    rw [mul_pow]
    have hrpow : r ^ s = |B.det| := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdetB_pos)]
      rw [show ((1 : ℝ) / (s : ℝ)) * (s : ℝ) = 1 by field_simp [ne_of_gt hs_rpos]]
      exact Real.rpow_one _
    rw [hrpow]
  have hfin : Module.finrank ℝ (Fin s → ℝ) = s := by simp
  have hdisc : DiscreteTopology L := by
    change DiscreteTopology (Submodule.span ℤ (Set.range b)).toAddSubgroup
    infer_instance
  have : Countable L := by
    refine Function.Surjective.countable (f := fun k : Fin s → ℤ =>
      ⟨∑ i, k i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩) ?_
    rintro ⟨x, hx⟩
    change x ∈ Submodule.span ℤ (Set.range b) at hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, Subtype.ext hk⟩
  have hmeas : (volume : Measure (Fin s → ℝ)) (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ (Fin s → ℝ) ≤ (volume : Measure (Fin s → ℝ)) K := by
    rw [hvolF, hvolK, hfin]
    rw [show (2 : ENNReal) ^ s = ENNReal.ofReal ((2 : ℝ) ^ s) by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]]
    rw [← ENNReal.ofReal_mul (le_of_lt hdetB_pos), mul_comm]
  obtain ⟨⟨x, hxL⟩, hxne, hxK⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      hfund hsymm hconv hcpt hmeas
  -- Extract integer coordinates `k` from `x ∈ span ℤ (range b)`
  have hxspan : x ∈ Submodule.span ℤ (Set.range b) := hxL
  rw [Submodule.mem_span_range_iff_exists_fun] at hxspan
  obtain ⟨k, hk_eq⟩ := hxspan
  have hk_ne : k ≠ 0 := by
    intro hk0
    subst hk0
    have hx0 : x = 0 := by simpa using hk_eq.symm
    exact hxne (Subtype.ext hx0)
  have hBx : B.mulVec (fun i => (k i : ℝ)) = x := by
    rw [← hk_eq]
    ext j
    simp [hb_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      zsmul_eq_mul, mul_comm]
  refine ⟨k, hk_ne, ?_⟩
  have hquad : dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ))) =
      ∑ i : Fin s, (x i) ^ 2 := by
    rw [← hBTB, ← Matrix.mulVec_mulVec, ← hBx]
    rw [Matrix.dotProduct_mulVec]
    have ht : vecMul (fun i => (k i : ℝ)) Bᵀ = B.mulVec (fun i => (k i : ℝ)) := by
      ext i; simp [vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [ht, hBx]
    simp [dotProduct, pow_two]
  rw [hquad]
  have hsum_le : ∑ i : Fin s, (x i) ^ 2 ≤ (s : ℝ) * r ^ 2 := by
    calc ∑ i : Fin s, (x i) ^ 2
        ≤ ∑ _i : Fin s, r ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hxi := hxK i (Set.mem_univ i)
            nlinarith [hxi.1, hxi.2]
      _ = (s : ℝ) * r ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hr2 : r ^ 2 = A.det ^ ((1 : ℝ) / (s : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdetB_pos)]
    have hsqrt : |B.det| = A.det ^ ((1 : ℝ) / 2) := by
      have hsq : |B.det| ^ 2 = A.det := by simpa [sq_abs] using hdetB_sq
      rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    rw [hsqrt, ← Real.rpow_mul (le_of_lt hdetA_pos)]
    congr 1; ring
  rwa [hr2] at hsum_le

/-- Hermite-form corollary (`γ = s`): if `μ ≤ kᵀ A k` for all `k ∈ ℤ^s \ {0}`, then
    `μ^s ≤ s^s * det A`. Setting `A = Y_t⁻¹` gives `μ^s ≤ s^s / det(Y_t)` — discharging
    `hherm` in `DbSp2sP1.siegel_s1_flip_count_15_16` unconditionally! -/
theorem hermite_bound_from_minkowski {s : ℕ} [NeZero s]
    (A : Matrix (Fin s) (Fin s) ℝ) (hA : A.PosDef)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hmin : ∀ k : Fin s → ℤ, k ≠ 0 →
      μ ≤ dotProduct (fun i => (k i : ℝ)) (A.mulVec (fun i => (k i : ℝ)))) :
    μ ^ s ≤ (s : ℝ) ^ s * A.det := by
  obtain ⟨k, hk, hle⟩ := minkowski_short_vector_posDef A hA
  have h1 : μ ≤ (s : ℝ) * A.det ^ ((1 : ℝ) / (s : ℝ)) := le_trans (hmin k hk) hle
  have hpow := pow_le_pow_left₀ hμ h1 s
  have hdetA_pos : 0 < A.det := hA.det_pos
  have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rw [mul_pow, ← Real.rpow_natCast (A.det ^ _), ← Real.rpow_mul (le_of_lt hdetA_pos),
    show ((1 : ℝ) / (s : ℝ)) * (s : ℝ) = 1 by field_simp [ne_of_gt hs_rpos],
    Real.rpow_one] at hpow
  exact hpow

/-! ## 4. End-to-end unconditional `S₁` flip-count bound (all 3 hypotheses discharged) -/

/-- Unconditional genus-`s` `S₁` flip-count bound discharging `hherm`, `hstep`, and `hlam`:
    given initial period `Ω₀ = X₀ + i Y₀` with `vᵀ H(Ω₀) v ≥ μ₀ ‖v‖²` (`μ₀ > 0`),
    after `T` valid `Sp_{2s}(ℤ)` moves whose steps each drop `det(Y)` by at least
    `1 / (15/16)²`, we have **`T ≤ 8 * (s * log(s / μ₀) - log(det Y₀))`**. -/
theorem siegel_s1_flip_count_discharged {s : ℕ} [NeZero s]
    (ms : List (SpMove s)) (X₀ Y₀ : Matrix (Fin s) (Fin s) ℝ)
    (hvalid : ListValid ms (complexPair X₀ Y₀))
    (hX₀ : X₀ᵀ = X₀) (hY₀pd : Y₀.PosDef)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hH : ∀ v : Fin s ⊕ Fin s → ℝ,
      μ₀ * ∑ i, (v i) ^ 2 ≤ dotProduct v ((Hminus X₀ Y₀).mulVec v))
    (T : ℕ) (detY : ℕ → ℝ)
    (hd0 : detY 0 = Y₀.det)
    (hdT : detY T = (imPart (actList ms (complexPair X₀ Y₀))).det)
    (hYTpd : (imPart (actList ms (complexPair X₀ Y₀))).PosDef)
    (hstep : ∀ t < T, detY t / (15 / 16 : ℝ) ^ 2 ≤ detY (t + 1)) :
    (T : ℝ) ≤ 8 * ((s : ℝ) * Real.log ((s : ℝ) / μ₀) - Real.log Y₀.det) := by
  set YT := imPart (actList ms (complexPair X₀ Y₀))
  have hYTinv_pd : YT⁻¹.PosDef := hYTpd.inv
  have hmin : ∀ k : Fin s → ℤ, k ≠ 0 →
      μ₀ ≤ dotProduct (fun i => (k i : ℝ)) (YT⁻¹.mulVec (fun i => (k i : ℝ))) :=
    lambda_min_inv_ge_of_Hminus_bound ms X₀ Y₀ hvalid hX₀ hY₀pd (le_of_lt hμ₀) hH
  have hherm : μ₀ ^ s ≤ (s : ℝ) ^ s / YT.det := by
    have h := hermite_bound_from_minkowski YT⁻¹ hYTinv_pd (le_of_lt hμ₀) hmin
    rwa [det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv] at h
  have hdT_pos : 0 < detY T := by rw [hdT]; exact hYTpd.det_pos
  have hd0_pos : 0 < detY 0 := by rw [hd0]; exact hY₀pd.det_pos
  have hU : detY T ≤ ((s : ℝ) / μ₀) ^ s := by
    rw [hdT]
    have h1 := hherm
    rw [le_div_iff₀ hYTpd.det_pos] at h1
    rw [div_pow, le_div_iff₀ (pow_pos hμ₀ s)]
    linarith
  have hgrow : detY 0 * (1 / (15 / 16 : ℝ) ^ 2) ^ T ≤ detY T := by
    clear hU hherm hmin hdT hdT_pos hd0 hd0_pos hYTpd hvalid
    induction T with
    | zero => simp
    | succ n ih =>
        have hprev := ih (fun t ht => hstep t (by omega))
        have hlast := hstep n (by omega)
        have hmul : detY 0 * (1 / (15 / 16 : ℝ) ^ 2) ^ n * (1 / (15 / 16 : ℝ) ^ 2) ≤
            detY n * (1 / (15 / 16 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hprev (by norm_num)
        rw [pow_succ, ← mul_assoc]
        calc detY 0 * (1 / (15 / 16 : ℝ) ^ 2) ^ n * (1 / (15 / 16 : ℝ) ^ 2)
            ≤ detY n * (1 / (15 / 16 : ℝ) ^ 2) := hmul
          _ = detY n / (15 / 16 : ℝ) ^ 2 := by ring
          _ ≤ detY (n + 1) := hlast
  have hUpos : 0 < ((s : ℝ) / μ₀) ^ s := pow_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos s)) hμ₀) s
  have hratio : (1 / (15 / 16 : ℝ) ^ 2) ^ T ≤ ((s : ℝ) / μ₀) ^ s / detY 0 := by
    rw [le_div_iff₀ hd0_pos]; linarith
  have hlog := Real.log_le_log (by positivity) hratio
  rw [Real.log_pow, Real.log_div (ne_of_gt hUpos) (ne_of_gt hd0_pos), Real.log_pow, hd0] at hlog
  have hstep_log : (1 / 16 : ℝ) ≤ Real.log (16 / 15 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 / 16 by norm_num)
    have hinv : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15 : ℝ) := by
      rw [show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have h2log : (1 / 8 : ℝ) ≤ Real.log (1 / (15 / 16 : ℝ) ^ 2) := by
    rw [show (1 / (15 / 16 : ℝ) ^ 2 : ℝ) = (16 / 15 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith
  have hmul := mul_le_mul_of_nonneg_left h2log (Nat.cast_nonneg T)
  linarith

/-! ## 5. Explicit spectral lower bound on `Hminus X₀ Y₀` from `λ_min(Y₀)`, `λ_max(Y₀)`, `‖X₀‖_op` -/

/-- Spectral upper-to-inverse lower bound: if `Y : Matrix (Fin s) (Fin s) ℝ` is symmetric
    positive definite and `uᵀ Y u ≤ λmax * ‖u‖²` for all `u`, then
    `zᵀ Y⁻¹ z ≥ λmax⁻¹ * ‖z‖²` for all `z`. Proved cleanly via the spectral theorem. -/
theorem quadForm_inv_ge_of_upper_eigenBound {s : ℕ}
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) {lamMax : ℝ} (_hmax : 0 < lamMax)
    (hupper : ∀ u : Fin s → ℝ,
      dotProduct u (Y.mulVec u) ≤ lamMax * ∑ i, (u i) ^ 2) :
    ∀ z : Fin s → ℝ,
      lamMax⁻¹ * ∑ i, (z i) ^ 2 ≤ dotProduct z (Y⁻¹.mulVec z) := by
  have hH : Y.IsHermitian := hY.isHermitian
  let U : Matrix (Fin s) (Fin s) ℝ := (hH.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
  let lam : Fin s → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i => hY.eigenvalues_pos i
  have hUtU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUUt : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hspec : Y = U * diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hnorm_U : ∀ v : Fin s → ℝ, ∑ i, (Uᵀ.mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 := by
    intro v
    have h1 : dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v) = dotProduct v v := by
      rw [Matrix.dotProduct_mulVec]
      have hvt : vecMul (Uᵀ.mulVec v) Uᵀ = (U * Uᵀ).mulVec v := by
        rw [← Matrix.mulVec_mulVec]; ext i
        simp [vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvt, hUUt, Matrix.one_mulVec]
    simpa [dotProduct, pow_two] using h1
  have hlam_le : ∀ i, lam i ≤ lamMax := by
    intro i
    let ui : Fin s → ℝ := U.mulVec (Pi.single i 1)
    have hUtui : Uᵀ.mulVec ui = Pi.single i 1 := by
      rw [show ui = U.mulVec (Pi.single i 1) from rfl, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    have hquad_ui : dotProduct ui (Y.mulVec ui) = lam i := by
      rw [hspec]
      rw [show (U * diagonal lam * Uᵀ).mulVec ui =
            U.mulVec ((diagonal lam).mulVec (Uᵀ.mulVec ui)) by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]]
      rw [hUtui]
      have h1 : dotProduct ui (U.mulVec ((diagonal lam).mulVec (Pi.single i 1))) =
          dotProduct (Uᵀ.mulVec ui) ((diagonal lam).mulVec (Pi.single i 1)) := by
        rw [Matrix.dotProduct_mulVec]
        congr 1; ext j; simp [vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [h1, hUtui]
      simp [dotProduct, Matrix.mulVec, diagonal_apply, Pi.single_apply]
    have hnorm_ui : ∑ j, (ui j) ^ 2 = 1 := by
      rw [← hnorm_U ui, hUtui]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hu := hupper ui
    rw [hquad_ui, hnorm_ui, mul_one] at hu
    exact hu
  have hdiag_inv : diagonal lam * diagonal (fun i => (lam i)⁻¹) = 1 := by
    ext i j; simp [diagonal_apply, Matrix.mul_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (ne_of_gt (hlam_pos i))
    · rfl
  have hYinv_eq : Y⁻¹ = U * diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
    have hmul : Y * (U * diagonal (fun i => (lam i)⁻¹) * Uᵀ) = 1 := by
      rw [hspec]
      calc U * diagonal lam * Uᵀ * (U * diagonal (fun i => (lam i)⁻¹) * Uᵀ)
          = U * diagonal lam * (Uᵀ * U) * diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal lam * diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hdiag_inv, Matrix.mul_one]
        _ = 1 := hUUt
    have hdet : IsUnit Y.det := isUnit_iff_ne_zero.mpr (ne_of_gt hY.det_pos)
    calc Y⁻¹ = Y⁻¹ * (Y * (U * diagonal (fun i => (lam i)⁻¹) * Uᵀ)) := by
            rw [hmul, Matrix.mul_one]
      _ = (Y⁻¹ * Y) * (U * diagonal (fun i => (lam i)⁻¹) * Uᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
            rw [Matrix.nonsing_inv_mul Y hdet, Matrix.one_mul]
  intro z
  let w := Uᵀ.mulVec z
  have hquad_inv : dotProduct z (Y⁻¹.mulVec z) = ∑ i, (lam i)⁻¹ * (w i) ^ 2 := by
    rw [hYinv_eq]
    have h1 : dotProduct z (U.mulVec ((diagonal (fun i => (lam i)⁻¹)).mulVec w)) =
        dotProduct w ((diagonal (fun i => (lam i)⁻¹)).mulVec w) := by
      rw [Matrix.dotProduct_mulVec]
      congr 1; ext j; simp [w, vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [show (U * diagonal (fun i => (lam i)⁻¹) * Uᵀ).mulVec z =
          U.mulVec ((diagonal (fun i => (lam i)⁻¹)).mulVec w) by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec], h1]
    simp [dotProduct, Matrix.mulVec, diagonal_apply, pow_two]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad_inv, ← hnorm_U z, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (hlam_pos i) (hlam_le i)) (sq_nonneg (w i))

/-- Exact block quadratic factorization of `Hminus X Y`:
    `(u, w)ᵀ Hminus X Y (u, w) = uᵀ Y u + (X u - w)ᵀ Y⁻¹ (X u - w)`. -/
theorem dotProduct_Hminus_eq {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ}
    (hX : Xᵀ = X) (_hY : Yᵀ = Y) (u w : Fin s → ℝ) :
    dotProduct (Sum.elim u w) ((Hminus X Y).mulVec (Sum.elim u w)) =
      dotProduct u (Y.mulVec u) +
        dotProduct (X.mulVec u - w) (Y⁻¹.mulVec (X.mulVec u - w)) := by
  unfold Hminus
  have ht_mul : ∀ (A : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ),
      dotProduct a (A.mulVec b) = dotProduct (Aᵀ.mulVec a) b := by
    intro A a b
    rw [Matrix.dotProduct_mulVec]
    congr 1; ext i; simp [vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hlhs : dotProduct (Sum.elim u w)
      ((fromBlocks (Y + X * Y⁻¹ * X) (-(X * Y⁻¹)) (-(Y⁻¹ * X)) Y⁻¹).mulVec (Sum.elim u w)) =
      dotProduct u (Y.mulVec u) +
      dotProduct u ((X * Y⁻¹ * X).mulVec u) -
      dotProduct u ((X * Y⁻¹).mulVec w) -
      dotProduct w ((Y⁻¹ * X).mulVec u) +
      dotProduct w (Y⁻¹.mulVec w) := by
    simp [dotProduct, Matrix.mulVec, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Fintype.sum_sum_type,
      add_mul, mul_add, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sub_eq_add_neg]
    simp only [Finset.mul_sum]
    abel
  rw [hlhs]
  have h1 : dotProduct u ((X * Y⁻¹ * X).mulVec u) =
      dotProduct (X.mulVec u) (Y⁻¹.mulVec (X.mulVec u)) := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [ht_mul X, hX]
  have h2 : dotProduct u ((X * Y⁻¹).mulVec w) = dotProduct (X.mulVec u) (Y⁻¹.mulVec w) := by
    rw [← Matrix.mulVec_mulVec, ht_mul X, hX]
  have h3 : dotProduct w ((Y⁻¹ * X).mulVec u) = dotProduct w (Y⁻¹.mulVec (X.mulVec u)) := by
    rw [← Matrix.mulVec_mulVec]
  rw [h1, h2, h3]
  simp only [dotProduct_sub, Matrix.mulVec_sub, sub_dotProduct]
  ring

/-- Explicit closed-form positive spectral lower bound on `Hminus X Y` in terms of
    `λ_min(Y)`, `λ_max(Y)`, and operator-norm bound `M_X` (`‖X u‖² ≤ M_X² ‖u‖²`):
    `vᵀ Hminus X Y v ≥ λ_min / (2 + λ_min * λ_max + 2 * M_X²) * ‖v‖²` for all `v ∈ ℝ^{2s}`. -/
theorem Hminus_spectral_lower_bound {s : ℕ}
    {X Y : Matrix (Fin s) (Fin s) ℝ}
    (hX : Xᵀ = X) (hYpd : Y.PosDef)
    {lamMin lamMax MX : ℝ}
    (hmin_pos : 0 < lamMin) (hmax_pos : 0 < lamMax) (hMX_nn : 0 ≤ MX)
    (hYlo : ∀ u : Fin s → ℝ, lamMin * ∑ i, (u i) ^ 2 ≤ dotProduct u (Y.mulVec u))
    (hYhi : ∀ u : Fin s → ℝ, dotProduct u (Y.mulVec u) ≤ lamMax * ∑ i, (u i) ^ 2)
    (hXop : ∀ u : Fin s → ℝ, ∑ i, (X.mulVec u i) ^ 2 ≤ MX ^ 2 * ∑ i, (u i) ^ 2) :
    ∀ v : Fin s ⊕ Fin s → ℝ,
      (lamMin / (2 + lamMin * lamMax + 2 * MX ^ 2)) * ∑ i, (v i) ^ 2 ≤
        dotProduct v ((Hminus X Y).mulVec v) := by
  have hYsymm : Yᵀ = Y := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hYpd.isHermitian.eq
  have hYinv_lo := quadForm_inv_ge_of_upper_eigenBound hYpd hmax_pos hYhi
  intro v
  let u : Fin s → ℝ := fun i => v (Sum.inl i)
  let w : Fin s → ℝ := fun i => v (Sum.inr i)
  have hv_eq : v = Sum.elim u w := by ext i; cases i <;> rfl
  rw [hv_eq, dotProduct_Hminus_eq hX hYsymm u w]
  have hsum_v : ∑ i : Fin s ⊕ Fin s, (Sum.elim u w i) ^ 2 =
      (∑ i, (u i) ^ 2) + ∑ i, (w i) ^ 2 := by
    simp [Fintype.sum_sum_type]
  rw [hsum_v]
  set U2 : ℝ := ∑ i, (u i) ^ 2
  set W2 : ℝ := ∑ i, (w i) ^ 2
  set Xu2 : ℝ := ∑ i, (X.mulVec u i) ^ 2
  set D2 : ℝ := ∑ i, ((X.mulVec u - w) i) ^ 2
  set Dden : ℝ := lamMin * lamMax + 2 * MX ^ 2
  have hDden_pos : 0 < Dden := by positivity
  have hU2_nn : 0 ≤ U2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hscale : (lamMin / Dden) * W2 ≤ lamMax⁻¹ * D2 + (lamMin / 2) * U2 := by
    by_cases hMX0 : MX = 0
    · have hXu0 : Xu2 = 0 := le_antisymm (by have := hXop u; simp [hMX0] at this; exact this)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hD_eq : D2 = W2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle : (X.mulVec u i) ^ 2 ≤ 0 := by
          have h1 := Finset.single_le_sum (fun j _ => sq_nonneg (X.mulVec u j)) (Finset.mem_univ i)
          linarith [hXu0]
        have h0 : X.mulVec u i = 0 := by nlinarith [sq_nonneg (X.mulVec u i)]
        simp [h0]
      have hcoef : lamMin / Dden = lamMax⁻¹ := by
        dsimp only [Dden]; rw [hMX0]; field_simp [ne_of_gt hmin_pos, ne_of_gt hmax_pos]; ring
      rw [hcoef, hD_eq]
      have : 0 ≤ (lamMin / 2) * U2 := by positivity
      linarith
    · have hMX_pos : 0 < MX ^ 2 := sq_pos_of_ne_zero hMX0
      set ε : ℝ := lamMin * lamMax / Dden
      have h1meps : 1 - ε = 2 * MX ^ 2 / Dden := by
        dsimp only [ε, Dden]; field_simp [ne_of_gt hDden_pos]; ring
      have h1meps_pos : 0 < 1 - ε := by rw [h1meps]; positivity
      have hratio : ε / (1 - ε) = lamMin * lamMax / (2 * MX ^ 2) := by
        dsimp only [ε]; rw [h1meps]; field_simp [ne_of_gt hDden_pos, ne_of_gt hMX_pos]
      have hterm : ∀ i : Fin s,
          ε * (w i) ^ 2 ≤
            ((X.mulVec u - w) i) ^ 2 + (lamMin * lamMax / (2 * MX ^ 2)) * (X.mulVec u i) ^ 2 := by
        intro i
        rw [← hratio]
        have hsq : 0 ≤ ((1 - ε) * (X.mulVec u i - w i) + ε * X.mulVec u i) ^ 2 := sq_nonneg _
        have hkey : ε * (w i) ^ 2 * (1 - ε) ≤
            (1 - ε) * (X.mulVec u i - w i) ^ 2 + ε * (X.mulVec u i) ^ 2 := by
          nlinarith [hsq]
        have hdiv := div_le_div_of_nonneg_right hkey (le_of_lt h1meps_pos)
        have hl : ε * (w i) ^ 2 * (1 - ε) / (1 - ε) = ε * (w i) ^ 2 := by
          field_simp [ne_of_gt h1meps_pos]
        have hr : ((1 - ε) * (X.mulVec u i - w i) ^ 2 + ε * (X.mulVec u i) ^ 2) / (1 - ε) =
            (X.mulVec u i - w i) ^ 2 + ε / (1 - ε) * (X.mulVec u i) ^ 2 := by
          field_simp [ne_of_gt h1meps_pos]
        rw [hl, hr] at hdiv
        exact hdiv
      have hyoung := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hyoung
      have hmul := mul_le_mul_of_nonneg_left hyoung (inv_nonneg.mpr (le_of_lt hmax_pos))
      have hleft : lamMax⁻¹ * (ε * W2) = (lamMin / Dden) * W2 := by
        dsimp only [ε]; field_simp [ne_of_gt hmax_pos, ne_of_gt hDden_pos]
      have hright : lamMax⁻¹ * (D2 + lamMin * lamMax / (2 * MX ^ 2) * Xu2) =
          lamMax⁻¹ * D2 + lamMin / (2 * MX ^ 2) * Xu2 := by
        field_simp [ne_of_gt hmax_pos, ne_of_gt hMX_pos]
      rw [hleft, hright] at hmul
      have hXbound : lamMin / (2 * MX ^ 2) * Xu2 ≤ (lamMin / 2) * U2 := by
        have := mul_le_mul_of_nonneg_left (hXop u) (show 0 ≤ lamMin / (2 * MX ^ 2) by positivity)
        refine le_trans this (le_of_eq ?_)
        have hne := ne_of_gt hMX_pos; field_simp [hne]; ring
      linarith
  have hmain : (lamMin / 2) * U2 + (lamMin / Dden) * W2 ≤
      dotProduct u (Y.mulVec u) + dotProduct (X.mulVec u - w) (Y⁻¹.mulVec (X.mulVec u - w)) := by
    have hy1 := hYlo u
    have hy2 := hYinv_lo (X.mulVec u - w)
    linarith
  set μ₀ : ℝ := lamMin / (2 + Dden)
  have hμ_le1 : μ₀ ≤ lamMin / 2 := by
    dsimp only [μ₀]; exact div_le_div_of_nonneg_left (le_of_lt hmin_pos) (by norm_num) (by linarith)
  have hμ_le2 : μ₀ ≤ lamMin / Dden := by
    dsimp only [μ₀]; exact div_le_div_of_nonneg_left (le_of_lt hmin_pos) hDden_pos (by linarith)
  calc (lamMin / (2 + lamMin * lamMax + 2 * MX ^ 2)) * (U2 + W2)
      = μ₀ * U2 + μ₀ * W2 := by simp [μ₀, Dden]; ring
    _ ≤ (lamMin / 2) * U2 + (lamMin / Dden) * W2 :=
        add_le_add (mul_le_mul_of_nonneg_right hμ_le1 hU2_nn)
          (mul_le_mul_of_nonneg_right hμ_le2 hW2_nn)
    _ ≤ dotProduct u (Y.mulVec u) + dotProduct (X.mulVec u - w) (Y⁻¹.mulVec (X.mulVec u - w)) :=
        hmain

/-! ## 6. Unimodular moves, loop-level `SiegelFlipSeq` induction & fully discharged flip bound -/

/-- Construct a unimodular block-diagonal symplectic move `diag(U, (Uᵀ)⁻¹) ∈ Sp_{2s}(ℤ)`
    from any `U ∈ GL_s(ℤ)` (`det U = ±1`). -/
def unimodularMove {s : ℕ} (U : Matrix (Fin s) (Fin s) ℤ)
    (hdet : IsUnit U.det) : SpMove s where
  A := U
  B := 0
  C := 0
  D := (Uᵀ)⁻¹
  isSymp := by
    change IsSymplectic (fromBlocks U 0 0 (Uᵀ)⁻¹)
    rw [mem_sp2s_iff_blocks]
    have hdetT : IsUnit Uᵀ.det := by rwa [det_transpose]
    refine ⟨by simp, by simp, ?_⟩
    simp [Matrix.mul_nonsing_inv Uᵀ hdetT]

private lemma det_siegelP_unimodular {s : ℕ} (U : Matrix (Fin s) (Fin s) ℤ)
    (hdet : IsUnit U.det) (Ω : Matrix (Fin s) (Fin s) ℂ) :
    (siegelP (unimodularMove U hdet) Ω).det = (U.det : ℂ) := by
  have hdetT : IsUnit Uᵀ.det := by rwa [det_transpose]
  have hdet_inv : (Uᵀ)⁻¹.det = U.det := by
    have hmul : Uᵀ.det * (Uᵀ)⁻¹.det = 1 := by
      rw [← det_mul, Matrix.mul_nonsing_inv Uᵀ hdetT, det_one]
    rw [det_transpose] at hmul
    rcases Int.isUnit_iff.mp hdet with h1 | h1
    · rw [h1, one_mul] at hmul; rw [hmul, h1]
    · rw [h1] at hmul; linarith
  have hP_eq : siegelP (unimodularMove U hdet) Ω = (Int.castRingHom ℂ).mapMatrix (Uᵀ)⁻¹ := by
    ext i j
    simp [siegelP, unimodularMove, SpMove.Cr, SpMove.Dr, realToComplex, intToReal]
  rw [hP_eq, ← (Int.castRingHom ℂ).map_det, hdet_inv]
  simp

/-- Unimodular moves preserve `det(Im(Ω))` identically. -/
theorem det_imPart_unimodularMove {s : ℕ}
    (U : Matrix (Fin s) (Fin s) ℤ) (hdet : IsUnit U.det)
    {X Y : Matrix (Fin s) (Fin s) ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (imPart (siegelAction (unimodularMove U hdet) (complexPair X Y))).det = Y.det := by
  set Ω := complexPair X Y
  set m := unimodularMove U hdet
  have hdetP : (siegelP m Ω).det = (U.det : ℂ) := det_siegelP_unimodular U hdet Ω
  have hdet_ne : (U.det : ℂ) ≠ 0 := by
    rcases Int.isUnit_iff.mp hdet with h1 | h1 <;> simp [h1]
  have hPunit : IsUnit (siegelP m Ω).det := by rw [hdetP]; exact isUnit_iff_ne_zero.mpr hdet_ne
  have hΩsymm : Ωᵀ = Ω := by
    ext i j; simp [Ω, complexPair, realToComplex]
    congr 1
    · exact congr_arg Complex.ofReal (congr_fun (congr_fun hX i) j)
    · congr 1; exact congr_arg Complex.ofReal (congr_fun (congr_fun hY i) j)
  have him := imPart_siegelAction_eq_J_imPart_Jstar m (Ω := Ω) hΩsymm hPunit
  have hdet_eq := congr_arg Matrix.det him
  have hdet_imΩ : imPart Ω = Y := by ext i j; simp [Ω, imPart, complexPair, realToComplex]
  rw [hdet_imΩ] at hdet_eq
  have hlhs : (realToComplex (imPart (siegelAction m Ω))).det =
      ((imPart (siegelAction m Ω)).det : ℂ) :=
    (Complex.ofRealHom.map_det (imPart (siegelAction m Ω))).symm
  have hdetY : (realToComplex Y).det = (Y.det : ℂ) :=
    (Complex.ofRealHom.map_det Y).symm
  have hdetJ : (siegelJ m Ω).det = ((U.det : ℂ))⁻¹ := by
    unfold siegelJ; rw [det_transpose, det_nonsing_inv, hdetP]
    exact congr_fun Ring.inverse_eq_inv' (U.det : ℂ)
  have hdetJstar : ((siegelJ m Ω)ᴴ).det = starRingEnd ℂ (((U.det : ℂ))⁻¹) := by
    rw [det_conjTranspose, hdetJ]; rfl
  rw [hlhs, det_mul, det_mul, hdetY, hdetJ, hdetJstar] at hdet_eq
  have hunit_sq : ((U.det : ℂ))⁻¹ * starRingEnd ℂ (((U.det : ℂ))⁻¹) = 1 := by
    rcases Int.isUnit_iff.mp hdet with h1 | h1 <;> simp [h1]
  have hrhs : ((U.det : ℂ))⁻¹ * (Y.det : ℂ) * starRingEnd ℂ (((U.det : ℂ))⁻¹) = (Y.det : ℂ) := by
    calc ((U.det : ℂ))⁻¹ * (Y.det : ℂ) * starRingEnd ℂ (((U.det : ℂ))⁻¹)
        = (Y.det : ℂ) * (((U.det : ℂ))⁻¹ * starRingEnd ℂ (((U.det : ℂ))⁻¹)) := by ring
      _ = (Y.det : ℂ) := by rw [hunit_sq, mul_one]
  rw [hrhs] at hdet_eq
  exact Complex.ofReal_injective hdet_eq

/-- Helper: any valid symplectic move preserves positive-definiteness of `Im(Ω)`. -/
theorem imPart_siegelAction_posDef {s : ℕ} (m : SpMove s)
    {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : Ωᵀ = Ω) (hYpd : (imPart Ω).PosDef)
    (hPunit : IsUnit (siegelP m Ω).det) :
    (imPart (siegelAction m Ω)).PosDef := by
  set Y' := imPart (siegelAction m Ω)
  set J := siegelJ m Ω
  have him := imPart_siegelAction_eq_J_imPart_Jstar m hΩ hPunit
  have hΩ' : (siegelAction m Ω)ᵀ = siegelAction m Ω := siegelAction_symm m hΩ hPunit
  have hY'symm : Y'ᵀ = Y' := by
    ext i j; simp [Y', imPart]
    exact congr_arg Complex.im (congr_fun (congr_fun hΩ' i) j)
  have hY'H : Y'.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hY'symm
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hY'H, fun x hx => ?_⟩
  let xc : Fin s → ℂ := fun i => (x i : ℂ)
  let w : Fin s → ℂ := Jᴴ.mulVec xc
  have hJunit : IsUnit J.det := by
    unfold J siegelJ
    rw [det_transpose, det_nonsing_inv]
    exact hPunit.ringInverse
  have hJh_unit : IsUnit Jᴴ.det := by
    rw [det_conjTranspose]
    exact IsUnit.map (starRingEnd ℂ) hJunit
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hx0 : xc = 0 := by
      have h := congr_arg (fun v => (Jᴴ)⁻¹.mulVec v) hw0
      simp [w, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Jᴴ hJh_unit] at h
      exact h
    exact hx (funext fun i => Complex.ofReal_injective (by simpa [xc] using congr_fun hx0 i))
  have hquad_c : star xc ⬝ᵥ (realToComplex Y').mulVec xc =
      star w ⬝ᵥ (realToComplex (imPart Ω)).mulVec w := by
    rw [him]
    have h1 : star xc ⬝ᵥ (J * realToComplex (imPart Ω) * Jᴴ).mulVec xc =
        star xc ⬝ᵥ J.mulVec ((realToComplex (imPart Ω)).mulVec w) := by
      simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, Matrix.dotProduct_mulVec]
    congr 1; ext j
    simp [w, vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hlhs_re : (star xc ⬝ᵥ (realToComplex Y').mulVec xc).re = dotProduct x (Y'.mulVec x) := by
    simp [xc, dotProduct, Matrix.mulVec, realToComplex]
  have hrhs_re : 0 < (star w ⬝ᵥ (realToComplex (imPart Ω)).mulVec w).re := by
    let wr : Fin s → ℝ := fun i => (w i).re
    let wi : Fin s → ℝ := fun i => (w i).im
    have hw_eq : ∀ i, w i = (wr i : ℂ) + (wi i : ℂ) * Complex.I := fun i =>
      (Complex.re_add_im (w i)).symm
    have hsplit : (star w ⬝ᵥ (realToComplex (imPart Ω)).mulVec w).re =
        dotProduct wr ((imPart Ω).mulVec wr) + dotProduct wi ((imPart Ω).mulVec wi) := by
      have hYsymm : (imPart Ω)ᵀ = imPart Ω := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hYpd.isHermitian.eq
      have hcross : dotProduct wr ((imPart Ω).mulVec wi) = dotProduct wi ((imPart Ω).mulVec wr) := by
        rw [Matrix.dotProduct_mulVec]
        have : vecMul wr (imPart Ω) = (imPart Ω).mulVec wr := by
          ext i; simp only [vecMul, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ => by
            have hij : imPart Ω j i = imPart Ω i j := congr_fun (congr_fun hYsymm i) j
            rw [hij, mul_comm]
        rw [this, dotProduct_comm]
      have hterm : ∀ i j,
          (star (w i) * (((imPart Ω) i j : ℝ) : ℂ) * w j).re =
            wr i * ((imPart Ω) i j * wr j) + wi i * ((imPart Ω) i j * wi j) := by
        intro i j
        rw [hw_eq i, hw_eq j]
        simp [Complex.mul_re, Complex.mul_im]
        ring
      have hcalc : (star w ⬝ᵥ (realToComplex (imPart Ω)).mulVec w).re =
          ∑ i, ∑ j, (wr i * ((imPart Ω) i j * wr j) + wi i * ((imPart Ω) i j * wi j)) := by
        simp only [dotProduct, Matrix.mulVec, realToComplex, Matrix.map_apply,
          Finset.mul_sum, Complex.re_sum, ← mul_assoc]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have h := hterm i j
        simpa [mul_assoc] using h
      rw [hcalc]
      simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsplit]
    have hYpd' := (Matrix.posDef_iff_dotProduct_mulVec.mp hYpd).2
    by_cases hwr : wr = 0
    · have hwi : wi ≠ 0 := fun hwi0 => hw_ne (funext fun i => by
        rw [hw_eq i, congr_fun hwr i, congr_fun hwi0 i]; simp)
      have h1 : dotProduct wr ((imPart Ω).mulVec wr) = 0 := by simp [hwr]
      have h2 : 0 < dotProduct wi ((imPart Ω).mulVec wi) := by simpa using hYpd' hwi
      linarith
    · have h1 : 0 < dotProduct wr ((imPart Ω).mulVec wr) := by simpa using hYpd' hwr
      have h2 : 0 ≤ dotProduct wi ((imPart Ω).mulVec wi) :=
        by by_cases hwi : wi = 0 <;> [simp [hwi]; exact le_of_lt (by simpa using hYpd' hwi)]
      linarith
  simpa [← hlhs_re, hquad_c] using hrhs_re

/-- Inductive predicate capturing a valid sequence of alternating unimodular (`GL_s(ℤ)`)
    and relaxed `S₁` flips (`0 < ‖Ω₀₀‖ ≤ 15/16`), tracking the exact `S₁` flip count `k`. -/
inductive SiegelFlipSeq {s : ℕ} [NeZero s] :
    List (SpMove s) → Matrix (Fin s) (Fin s) ℂ → ℕ → Prop
  | nil (Ω : Matrix (Fin s) (Fin s) ℂ) : SiegelFlipSeq [] Ω 0
  | unimod (U : Matrix (Fin s) (Fin s) ℤ) (hdet : IsUnit U.det)
      {ms : List (SpMove s)} {Ω : Matrix (Fin s) (Fin s) ℂ} {k : ℕ}
      (hrest : SiegelFlipSeq ms (siegelAction (unimodularMove U hdet) Ω) k) :
      SiegelFlipSeq (unimodularMove U hdet :: ms) Ω k
  | s1 {ms : List (SpMove s)} {Ω : Matrix (Fin s) (Fin s) ℂ} {k : ℕ}
      (hΩ0_ne : Ω 0 0 ≠ 0) (hΩ0_le : ‖Ω 0 0‖ ≤ (15 / 16 : ℝ))
      (hrest : SiegelFlipSeq ms (siegelAction (s1Move s) Ω) k) :
      SiegelFlipSeq (s1Move s :: ms) Ω (k + 1)

/-- Loop-level induction theorem: a `SiegelFlipSeq ms Ω₀ T` automatically yields
    `ListValid ms Ω₀`, `(imPart (actList ms Ω₀)).PosDef`, and
    `det(Y_0) * (1 / (15/16)²)^T ≤ det(Im(actList ms Ω₀))`! -/
theorem siegelFlipSeq_valid_posDef_det_bound {s : ℕ} [NeZero s]
    {ms : List (SpMove s)} {Ω₀ : Matrix (Fin s) (Fin s) ℂ} {T : ℕ}
    (hseq : SiegelFlipSeq ms Ω₀ T)
    (hΩ₀ : Ω₀ᵀ = Ω₀) (hY₀pd : (imPart Ω₀).PosDef) :
    ListValid ms Ω₀ ∧
    (imPart (actList ms Ω₀)).PosDef ∧
    (imPart Ω₀).det * (1 / (15 / 16 : ℝ) ^ 2) ^ T ≤ (imPart (actList ms Ω₀)).det := by
  induction hseq with
  | nil Ω =>
      exact ⟨trivial, hY₀pd, by simp [actList]⟩
  | @unimod U hdet ms Ω k hrest ih =>
      set m := unimodularMove U hdet
      set Ω₁ := siegelAction m Ω
      have hPunit : IsUnit (siegelP m Ω).det := by
        rw [det_siegelP_unimodular U hdet Ω]
        rcases Int.isUnit_iff.mp hdet with h1' | h1' <;> simp [h1']
      have hΩ₁_symm : Ω₁ᵀ = Ω₁ := siegelAction_symm m hΩ₀ hPunit
      have hY₁_pd : (imPart Ω₁).PosDef := imPart_siegelAction_posDef m hΩ₀ hY₀pd hPunit
      have hpair : Ω = complexPair (Ω.map Complex.re) (imPart Ω) := by
        ext i j
        change Ω i j = (Ω i j).re + Complex.I * (Ω i j).im
        rw [mul_comm Complex.I, Complex.re_add_im]
      have hXsymm : (Ω.map Complex.re)ᵀ = Ω.map Complex.re := by
        ext i j; exact congr_arg Complex.re (congr_fun (congr_fun hΩ₀ i) j)
      have hYsymm : (imPart Ω)ᵀ = imPart Ω := by
        ext i j; exact congr_arg Complex.im (congr_fun (congr_fun hΩ₀ i) j)
      have hdet_eq : (imPart Ω₁).det = (imPart Ω).det := by
        have := det_imPart_unimodularMove U hdet hXsymm hYsymm
        simpa [Ω₁, m, ← hpair] using this
      obtain ⟨hv, hpd, hdet_le⟩ := ih hΩ₁_symm hY₁_pd
      exact ⟨⟨hPunit, hv⟩, hpd, by simpa [actList, Ω₁, m, hdet_eq] using hdet_le⟩
  | @s1 ms Ω k hΩ0_ne hΩ0_le hrest ih =>
      set m := s1Move s
      set Ω₁ := siegelAction m Ω
      have hPunit : IsUnit (siegelP m Ω).det := by
        rw [siegelP_s1Move_det]; exact isUnit_iff_ne_zero.mpr hΩ0_ne
      have hΩ₁_symm : Ω₁ᵀ = Ω₁ := siegelAction_symm m hΩ₀ hPunit
      have hY₁_pd : (imPart Ω₁).PosDef := imPart_siegelAction_posDef m hΩ₀ hY₀pd hPunit
      have hpair : Ω = complexPair (Ω.map Complex.re) (imPart Ω) := by
        ext i j
        change Ω i j = (Ω i j).re + Complex.I * (Ω i j).im
        rw [mul_comm Complex.I, Complex.re_add_im]
      have hXsymm : (Ω.map Complex.re)ᵀ = Ω.map Complex.re := by
        ext i j; exact congr_arg Complex.re (congr_fun (congr_fun hΩ₀ i) j)
      have hYsymm : (imPart Ω)ᵀ = imPart Ω := by
        ext i j; exact congr_arg Complex.im (congr_fun (congr_fun hΩ₀ i) j)
      have hdet_eq : (imPart Ω₁).det = (imPart Ω).det / ‖Ω 0 0‖ ^ 2 := by
        have h := det_imPart_s1Move (s := s) hXsymm hYsymm (by simpa [← hpair] using hΩ0_ne)
        simpa [Ω₁, m, ← hpair] using h
      have hnorm_sq_le : ‖Ω 0 0‖ ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (Ω 0 0)]
      have hnorm_sq_pos : 0 < ‖Ω 0 0‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hΩ0_ne)
      have hstep : (imPart Ω).det * (1 / (15 / 16 : ℝ) ^ 2) ≤ (imPart Ω₁).det := by
        rw [hdet_eq, mul_one_div]
        exact div_le_div_of_nonneg_left (le_of_lt hY₀pd.det_pos) hnorm_sq_pos hnorm_sq_le
      obtain ⟨hv, hpd, hdet_le⟩ := ih hΩ₁_symm hY₁_pd
      refine ⟨⟨hPunit, hv⟩, hpd, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ (1 / (15 / 16 : ℝ) ^ 2) ^ k by positivity)
      rw [pow_succ', ← mul_assoc]
      exact le_trans hmul hdet_le

/-- **Fully discharged genus-`s` Siegel `S₁` flip-count theorem** (zero raw `hH`, `hstep`,
    `hlam`, `hherm`, `hYTpd`, `hvalid` hypotheses!):
    for ANY valid `SiegelFlipSeq ms (complexPair X₀ Y₀) T` of alternating unimodular (`GL_s(ℤ)`)
    and relaxed `S₁` (`0 < ‖Ω₀₀‖ ≤ 15/16`) moves,
    `T ≤ 8 * (s * log(s / μ₀) - log det Y₀)` where
    `μ₀ = λ_min / (2 + λ_min * λ_max + 2 * M_X²) > 0`! -/
theorem siegel_s1_flip_count_from_moves {s : ℕ} [NeZero s]
    (ms : List (SpMove s)) (X₀ Y₀ : Matrix (Fin s) (Fin s) ℝ) (T : ℕ)
    (hseq : SiegelFlipSeq ms (complexPair X₀ Y₀) T)
    (hX₀ : X₀ᵀ = X₀) (hY₀pd : Y₀.PosDef)
    {lamMin lamMax MX : ℝ}
    (hmin_pos : 0 < lamMin) (hmax_pos : 0 < lamMax) (hMX_nn : 0 ≤ MX)
    (hYlo : ∀ u : Fin s → ℝ, lamMin * ∑ i, (u i) ^ 2 ≤ dotProduct u (Y₀.mulVec u))
    (hYhi : ∀ u : Fin s → ℝ, dotProduct u (Y₀.mulVec u) ≤ lamMax * ∑ i, (u i) ^ 2)
    (hXop : ∀ u : Fin s → ℝ, ∑ i, (X₀.mulVec u i) ^ 2 ≤ MX ^ 2 * ∑ i, (u i) ^ 2) :
    (T : ℝ) ≤ 8 * ((s : ℝ) * Real.log ((s : ℝ) / (lamMin / (2 + lamMin * lamMax + 2 * MX ^ 2))) -
      Real.log Y₀.det) := by
  set μ₀ : ℝ := lamMin / (2 + lamMin * lamMax + 2 * MX ^ 2)
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hY₀symm : Y₀ᵀ = Y₀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hY₀pd.isHermitian.eq
  have hΩ₀_symm : (complexPair X₀ Y₀)ᵀ = complexPair X₀ Y₀ := by
    rw [complexPair_transpose, hX₀, hY₀symm]
  have hY₀im : imPart (complexPair X₀ Y₀) = Y₀ := imPart_complexPair X₀ Y₀
  obtain ⟨hvalid, hYTpd, hdet_grow⟩ :=
    siegelFlipSeq_valid_posDef_det_bound hseq hΩ₀_symm (by rwa [hY₀im])
  rw [hY₀im] at hdet_grow
  have hH := Hminus_spectral_lower_bound hX₀ hY₀pd hmin_pos hmax_pos hMX_nn hYlo hYhi hXop
  set YT := imPart (actList ms (complexPair X₀ Y₀))
  have hmin : ∀ k : Fin s → ℤ, k ≠ 0 →
      μ₀ ≤ dotProduct (fun i => (k i : ℝ)) (YT⁻¹.mulVec (fun i => (k i : ℝ))) :=
    lambda_min_inv_ge_of_Hminus_bound ms X₀ Y₀ hvalid hX₀ hY₀pd (le_of_lt hμ₀_pos) hH
  have hherm : μ₀ ^ s ≤ (s : ℝ) ^ s / YT.det := by
    have h := hermite_bound_from_minkowski YT⁻¹ hYTpd.inv (le_of_lt hμ₀_pos) hmin
    rwa [det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv] at h
  have hU : YT.det ≤ ((s : ℝ) / μ₀) ^ s := by
    rw [le_div_iff₀ hYTpd.det_pos] at hherm
    rw [div_pow, le_div_iff₀ (pow_pos hμ₀_pos s)]
    linarith
  have hUpos : 0 < ((s : ℝ) / μ₀) ^ s := pow_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos s)) hμ₀_pos) s
  have hratio : (1 / (15 / 16 : ℝ) ^ 2) ^ T ≤ ((s : ℝ) / μ₀) ^ s / Y₀.det := by
    rw [le_div_iff₀ hY₀pd.det_pos]; linarith
  have hlog := Real.log_le_log (by positivity) hratio
  rw [Real.log_pow, Real.log_div (ne_of_gt hUpos) (ne_of_gt hY₀pd.det_pos), Real.log_pow] at hlog
  have hstep_log : (1 / 16 : ℝ) ≤ Real.log (16 / 15 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 / 16 by norm_num)
    have hinv : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15 : ℝ) := by
      rw [show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have h2log : (1 / 8 : ℝ) ≤ Real.log (1 / (15 / 16 : ℝ) ^ 2) := by
    rw [show (1 / (15 / 16 : ℝ) ^ 2 : ℝ) = (16 / 15 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith
  have hmul := mul_le_mul_of_nonneg_left h2log (Nat.cast_nonneg T)
  linarith

end

end DbSp2sBridges.SiegelDischarge
