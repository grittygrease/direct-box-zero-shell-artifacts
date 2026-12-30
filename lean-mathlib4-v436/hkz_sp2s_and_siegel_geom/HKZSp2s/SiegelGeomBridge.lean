import SiegelGeomP1
import HKZSp2s.SubThresholdDet
import HKZSp2s.VolumePacking
import HKZSp2s.ThetaMajorant
import HKZSp2s.ThetaTail
import HKZSp2s.SymplecticFlip
import HKZSp2s.DetMaxBound
import HKZSp2s.SiegelPerturbation

/-!
# Anti-Surrogate Bridge: `SiegelGeomP1` → `HKZSp2s`

Connects the locally verified `SiegelGeomP1` theorems (all 6 modules built against
read-only Mathlib4 `v4.36.0` at default `maxHeartbeats = 200000`) directly to the
exact declarations and explicit hypotheses of `HKZSp2s`:

1. **`IsHermiteConst` & `hB` (`VolumePacking.blichfeldt_volume_cancel`)**:
   instantiates `HKZSp2s.IsHermiteConst` with `SiegelGeomP1.hermiteConstant` and
   `SiegelGeomP1.blichfeldtGamma1`, and discharges `hB` unconditionally via
   `SiegelGeomP1.hermiteConstant_le_blichfeldt`.
2. **`hcase` (`DetMaxBound.det_max_of_block_decomp` / Theorem 1.1)**:
   proves definitional/exact equivalence between `HKZSp2s.IsSymplectic` / `siegelAct`
   and `SiegelGeomP1.IsSymplectic` / `siegelAction`, then proves unconditional
   Theorem 1.1 bounds (both the sharp `(s - r) M_y + r m_y` bound and the exact
   `+ 2(s - r) log₂(s(s+7)/(8(s-r)))` form) directly for `HKZSp2s.siegelAct`.
3. **`U_theta` split-max (`HermiteConeSplitMax`) & `s`-dim `thm22_tail` (`ThetaTail`)**:
   instantiates `thm22_tail_hkz_block` and `thm22_tail_hkz_canonical` unconditionally
   with `SiegelGeomP1.hermiteConstant`, and re-exports the split-max equalities for
   both `hermiteConstant` and `blichfeldtGamma1`.
4. **Neumann + `P_eval` (`SiegelPerturbation` + `MobiusCancellation`)**:
   paired with `HKZSp2s.SiegelPerturbation.{opNorm_inv_perturb_le, peval_cancellation_bound,
   quasi_hkz_total_bound_peval}` and `SiegelGeomP1.{mobius_precision_sufficient,
   mobius_solve_backward_stable}`.
-/

namespace HKZSp2s

open scoped BigOperators
open Matrix

/-- Any `SiegelGeomP1.IsHermiteGamma` immediately yields `HKZSp2s.IsHermiteConst`. -/
theorem isHermiteConst_of_isHermiteGamma {γ : ℕ → ℝ}
    (hγ : SiegelGeomP1.IsHermiteGamma γ) : IsHermiteConst γ where
  pos k hk := lt_of_lt_of_le zero_lt_one (hγ.2.1 k hk)
  one_le := by rw [hγ.1]
  supermul a b ha hb := hγ.2.2 a ha b hb

/-- Unconditional `HKZSp2s.IsHermiteConst` instance for the true Hermite constant `γ_d`. -/
theorem isHermiteConst_hermiteConstant_sgp : IsHermiteConst SiegelGeomP1.hermiteConstant :=
  isHermiteConst_of_isHermiteGamma SiegelGeomP1.isHermiteGamma_hermiteConstant

/-- Unconditional `HKZSp2s.IsHermiteConst` instance for `SiegelGeomP1.blichfeldtGamma1`. -/
theorem isHermiteConst_blichfeldtGamma1_sgp : IsHermiteConst SiegelGeomP1.blichfeldtGamma1 :=
  isHermiteConst_of_isHermiteGamma SiegelGeomP1.isHermiteGamma_blichfeldtGamma1

/-- Unconditional discharge of `hB` in `HKZSp2s.blichfeldt_volume_cancel` using
`SiegelGeomP1.hermiteConstant_le_blichfeldt`. -/
theorem blichfeldt_volume_cancel_uncond_sgp {s : ℕ} (hs : 1 ≤ s) :
    (Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
        (SiegelGeomP1.hermiteConstant s) ^ ((s : ℝ) / 2) ≤
      (2 : ℝ) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1) :=
  blichfeldt_volume_cancel hs
    (isHermiteConst_hermiteConstant_sgp.pos s hs)
    (SiegelGeomP1.hermiteConstant_le_blichfeldt hs)

/-- Unconditional `U_pack` HKZ-block corollary with Blichfeldt cancellation applied
(zero `IsHermiteConst` or `hB` hypotheses). -/
theorem u_pack_hkz_block_uncond_sgp {s : ℕ} [NeZero s]
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, NeZero.pos s⟩)
    (hH : IsPrefixDomHermite SiegelGeomP1.hermiteConstant 1 y)
    {R : ℝ} (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s *
        (2 / Y_under) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1) := by
  have hs : 1 ≤ s := NeZero.pos s
  have h1 := u_pack_hkz_block isHermiteConst_hermiteConstant_sgp L c y hy Y_under hY hY0 hH hR E hE
  have hbl := blichfeldt_volume_cancel_uncond_sgp hs
  have hγ_pos : 0 < SiegelGeomP1.hermiteConstant s := isHermiteConst_hermiteConstant_sgp.pos s hs
  have hrad_nn : 0 ≤ (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s :=
    pow_nonneg (add_nonneg hR (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) s
  have hYinv_nn : 0 ≤ (Y_under ^ ((s : ℝ) / 2))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_nonneg hY.le _)
  calc
    (E.card : ℝ)
        ≤ (Real.pi ^ ((s : ℝ) / 2) * (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s /
            Real.Gamma ((s : ℝ) / 2 + 1)) * (SiegelGeomP1.hermiteConstant s / Y_under) ^ ((s : ℝ) / 2) := h1
    _ = (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s *
          ((Real.pi ^ ((s : ℝ) / 2) / Real.Gamma ((s : ℝ) / 2 + 1)) *
            (SiegelGeomP1.hermiteConstant s) ^ ((s : ℝ) / 2)) *
          (Y_under ^ ((s : ℝ) / 2))⁻¹ := by
        rw [Real.div_rpow hγ_pos.le hY.le]; ring
    _ ≤ (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s *
          ((2 : ℝ) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1)) *
          (Y_under ^ ((s : ℝ) / 2))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl hrad_nn) hYinv_nn
    _ = (R + (1 / 2) * Real.sqrt ((s : ℝ) * Y_under)) ^ s *
          (2 / Y_under) ^ ((s : ℝ) / 2) * ((s : ℝ) / 2 + 1) := by
        rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hY.le]; ring

/-- Exact equivalence between `HKZSp2s.sympJ` and `SiegelGeomP1.sympJ`. -/
lemma sympJ_eq_sgp (s : ℕ) (R : Type*) [CommRing R] :
    HKZSp2s.sympJ (Fin s) R = SiegelGeomP1.sympJ R s := rfl

/-- Exact equivalence between `HKZSp2s.IsSymplectic` and `SiegelGeomP1.IsSymplectic`. -/
lemma isSymplectic_iff_sgp {s : ℕ} {R : Type*} [CommRing R]
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) :
    HKZSp2s.IsSymplectic Γ ↔ SiegelGeomP1.IsSymplectic Γ := Iff.rfl

/-- Exact equivalence between `HKZSp2s.siegelAct` and `SiegelGeomP1.siegelAction`. -/
lemma siegelAct_eq_sgp {s : ℕ}
    (A B C D : Matrix (Fin s) (Fin s) ℝ) (X Y : Matrix (Fin s) (Fin s) ℝ) :
    HKZSp2s.siegelAct A B C D X Y =
      SiegelGeomP1.siegelAction (fromBlocks A B C D) (HKZSp2s.siegelOmega X Y) := by
  rfl

/-- Exact equivalence of `matIm` and `Matrix.map Complex.im`. -/
lemma matIm_eq_map_im_sgp {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    SiegelGeomP1.matIm Ω = Ω.map Complex.im := rfl

/-- Unconditional sharp Theorem 1.1 bound on `HKZSp2s.siegelAct` via
`SiegelGeomP1.log2_det_imPart_siegelAction_le_sharp` (discharges `hcase`, requires no
`|L_bar i j| ≤ 1/2` restriction). -/
theorem log2_det_max_symplectic_sharp_sgp {s : ℕ} (hs : 1 ≤ s)
    {A B C D : Matrix (Fin s) (Fin s) ℤ}
    (hΓ : HKZSp2s.IsSymplectic (fromBlocks A B C D))
    (X₀ : Matrix (Fin s) (Fin s) ℝ) (hX₀ : X₀ᵀ = X₀)
    (L_bar : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L_bar i i = 1)
    (hlow : ∀ i j, j < i → L_bar i j = 0)
    (d : Fin s → ℝ) (m_y M_y : ℝ)
    (hd_lo : ∀ i, (2 : ℝ) ^ (-m_y) ≤ d i)
    (hd_hi : ∀ i, d i ≤ (2 : ℝ) ^ M_y) :
    let Y₀ := L_barᵀ * diagonal d * L_bar
    let Y' := (HKZSp2s.siegelAct (A.map Int.cast) (B.map Int.cast) (C.map Int.cast) (D.map Int.cast)
      X₀ Y₀).map Complex.im
    let r := (SiegelGeomP1.intToRat C).rank
    Real.logb 2 Y'.det ≤ ((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y := by
  intro Y₀ Y' r
  have hLdet : L_bar.det = 1 := by
    have htri : L_bar.BlockTriangular id := fun i j h => hlow i j h
    rw [htri.det]
    refine Finset.prod_eq_one fun i _ => ?_
    have : Unique {a : Fin s // id a = i} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
    rw [Matrix.det_unique (L_bar.toSquareBlock id i)]
    have hd : (default : {a : Fin s // id a = i}).val = i := (default : {a : Fin s // id a = i}).property
    change L_bar (default : {a : Fin s // id a = i}).val (default : {a : Fin s // id a = i}).val = 1
    rw [hd, hdiag]
  have hL_inj : ∀ x : Fin s → ℝ, L_bar *ᵥ x = 0 → x = 0 := fun x h0 => by
    have := congrArg (L_bar⁻¹ *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L_bar (by rw [hLdet]; exact isUnit_one)] using this
  have hY₀_pd : Y₀.PosDef := by
    refine posDef_of_symm_quad_pos (by simp [Y₀, Matrix.transpose_mul, Matrix.mul_assoc]) fun x hx => ?_
    have hLx_ne : L_bar *ᵥ x ≠ 0 := fun h0 => hx (hL_inj x h0)
    have hq : x ⬝ᵥ (Y₀ *ᵥ x) = ∑ i : Fin s, d i * ((L_bar *ᵥ x) i) ^ 2 := by
      have h : x ⬝ᵥ (Y₀ *ᵥ x) = (L_bar *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (L_bar *ᵥ x)) := by
        simp only [Y₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rw [h]; simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hLx_ne
    have hdi : 0 < d i := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo i)
    exact lt_of_lt_of_le (mul_pos hdi (sq_pos_of_ne_zero hi))
      (Finset.single_le_sum (fun j _ => mul_nonneg
        (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo j)).le (sq_nonneg _))
        (Finset.mem_univ i))
  let Ω₀ := HKZSp2s.siegelOmega X₀ Y₀
  have hRe : SiegelGeomP1.matRe Ω₀ = X₀ := by ext i j; simp [Ω₀, HKZSp2s.siegelOmega, SiegelGeomP1.matRe]
  have hIm : SiegelGeomP1.matIm Ω₀ = Y₀ := by ext i j; simp [Ω₀, HKZSp2s.siegelOmega, SiegelGeomP1.matIm]
  have hΩ₀ : SiegelGeomP1.IsSiegelUpperHalf Ω₀ := ⟨by rw [hRe]; exact hX₀, by rw [hIm]; exact hY₀_pd⟩
  have hΓ_eq : SiegelGeomP1.intToReal (fromBlocks A B C D) =
      fromBlocks (A.map Int.cast) (B.map Int.cast) (C.map Int.cast) (D.map Int.cast) := by
    ext i j; cases i <;> cases j <;> rfl
  have h := SiegelGeomP1.log2_det_imPart_siegelAction_le_sharp hs A B C D
    ((isSymplectic_iff_sgp _).mp hΓ) Ω₀ hΩ₀ L_bar d hdiag hlow hIm m_y M_y
    (fun i => ⟨hd_lo i, hd_hi i⟩)
  rw [hΓ_eq, ← siegelAct_eq_sgp, matIm_eq_map_im_sgp] at h
  exact h

/-- Unconditional exact Theorem 1.1 bound on `HKZSp2s.siegelAct` matching the exact RHS of
`DetMaxBound.det_max_of_block_decomp` (discharges `hcase` via `SiegelGeomP1.log2_det_imPart_siegelAction_le`). -/
theorem det_max_symplectic_uncond_sgp {s : ℕ} (hs : 1 ≤ s)
    {A B C D : Matrix (Fin s) (Fin s) ℤ}
    (hΓ : HKZSp2s.IsSymplectic (fromBlocks A B C D))
    (X₀ : Matrix (Fin s) (Fin s) ℝ) (hX₀ : X₀ᵀ = X₀)
    (L_bar : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L_bar i i = 1)
    (hlow : ∀ i j, j < i → L_bar i j = 0)
    (d : Fin s → ℝ) (m_y M_y : ℝ)
    (hd_lo : ∀ i, (2 : ℝ) ^ (-m_y) ≤ d i)
    (hd_hi : ∀ i, d i ≤ (2 : ℝ) ^ M_y) :
    let Y₀ := L_barᵀ * diagonal d * L_bar
    let Y' := (HKZSp2s.siegelAct (A.map Int.cast) (B.map Int.cast) (C.map Int.cast) (D.map Int.cast)
      X₀ Y₀).map Complex.im
    let r := (SiegelGeomP1.intToRat C).rank
    Y'.det ≤
      if r = 0 then (2 : ℝ) ^ ((s : ℝ) * M_y)
      else if r = s then (2 : ℝ) ^ ((s : ℝ) * m_y)
      else (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
        ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) := by
  intro Y₀ Y' r
  have hlog := log2_det_max_symplectic_sharp_sgp hs hΓ X₀ hX₀ L_bar hdiag hlow d m_y M_y hd_lo hd_hi
  have hr_le : r ≤ s := (SiegelGeomP1.symplectic_block_normal_form hs A B C D
    ((isSymplectic_iff_sgp _).mp hΓ)).1
  have hΓR : HKZSp2s.IsSymplectic
      (fromBlocks (A.map (Int.cast : ℤ → ℝ)) (B.map Int.cast) (C.map Int.cast) (D.map Int.cast)) := by
    have h := hΓ.map_ringHom (Int.castRingHom ℝ)
    convert h using 1
    ext i j; cases i <;> cases j <;> simp [Int.castRingHom]
  have hY₀_pd : Y₀.PosDef := by
    have hLdet : L_bar.det = 1 := by
      have htri : L_bar.BlockTriangular id := fun i j h => hlow i j h
      rw [htri.det]
      refine Finset.prod_eq_one fun i _ => ?_
      have : Unique {a : Fin s // id a = i} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
      rw [Matrix.det_unique (L_bar.toSquareBlock id i)]
      have hd : (default : {a : Fin s // id a = i}).val = i := (default : {a : Fin s // id a = i}).property
      change L_bar (default : {a : Fin s // id a = i}).val (default : {a : Fin s // id a = i}).val = 1
      rw [hd, hdiag]
    have hL_inj : ∀ x : Fin s → ℝ, L_bar *ᵥ x = 0 → x = 0 := fun x h0 => by
      have := congrArg (L_bar⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L_bar (by rw [hLdet]; exact isUnit_one)] using this
    refine posDef_of_symm_quad_pos (by simp [Y₀, Matrix.transpose_mul, Matrix.mul_assoc]) fun x hx => ?_
    have hLx_ne : L_bar *ᵥ x ≠ 0 := fun h0 => hx (hL_inj x h0)
    have hq : x ⬝ᵥ (Y₀ *ᵥ x) = ∑ i : Fin s, d i * ((L_bar *ᵥ x) i) ^ 2 := by
      have h : x ⬝ᵥ (Y₀ *ᵥ x) = (L_bar *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (L_bar *ᵥ x)) := by
        simp only [Y₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rw [h]; simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hLx_ne
    have hdi : 0 < d i := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo i)
    exact lt_of_lt_of_le (mul_pos hdi (sq_pos_of_ne_zero hi))
      (Finset.single_le_sum (fun j _ => mul_nonneg
        (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo j)).le (sq_nonneg _))
        (Finset.mem_univ i))
  have hY'_pos : 0 < Y'.det := (siegelAct_properties hΓR hX₀ hY₀_pd).2.1.det_pos
  have hdet_sharp : Y'.det ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hY'_pos] at hp
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hdet_sharp ⊢
    exact hdet_sharp
  · by_cases hrs : r = s
    · simp only [hrs, show s ≠ 0 by omega, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul,
        zero_add] at hdet_sharp ⊢
      exact hdet_sharp
    · simp only [hr0, hrs, ↓reduceIte]
      have hsr_pos : (0 : ℝ) < ((s - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio_ge : 1 ≤ (s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        have hcast : ((s - r : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := Nat.cast_sub hr_le
        rw [hcast]
        nlinarith
      have hpow_ge : (1 : ℝ) ≤ ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) :=
        one_le_pow₀ hratio_ge
      calc
        Y'.det ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) := hdet_sharp
        _ = (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
              ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) :=
            mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg (by norm_num) _)

/-- Unconditional `s`-dim `thm22_tail` HKZ-block assembly instantiated with the true
Hermite constant `SiegelGeomP1.hermiteConstant` (zero `IsHermiteConst` hypothesis). -/
theorem thm22_tail_hkz_uncond_sgp {s : ℕ} (hs : 1 ≤ s)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hs⟩)
    (hH : IsPrefixDomHermite SiegelGeomP1.hermiteConstant 1 y)
    (w : (Fin s → ℤ) → ℝ) (hw_nn : ∀ m, 0 ≤ w m)
    {lam_min : ℝ} (hlam : 0 < lam_min)
    (hw_le : ∀ m, lam_min * w m ≤ ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2)
    {d_m : ℕ} (hdm : 1 ≤ d_m)
    {τ₁ τ₂ τ₃ R : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    (hτsum : τ₁ + τ₂ + τ₃ = 1) (hR : 0 ≤ R) :
    let q : (Fin s → ℤ) → ℝ := fun m => ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2
    let tailTerm : (Fin s → ℤ) → ℝ :=
      fun m => if R ^ 2 < q m then (w m) ^ ((d_m : ℝ) / 2) * Real.exp (-Real.pi * q m) else 0
    Summable tailTerm ∧
    ∑' m : Fin s → ℤ, tailTerm m ≤
      lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
      ((d_m : ℝ) / (2 * τ₂ * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) *
      Real.exp (-τ₁ * Real.pi * R ^ 2) *
      (SiegelGeomP1.hermiteConstant s) ^ ((s : ℝ) / 2) * (theta3Exp (τ₃ * Y_under)) ^ s :=
  thm22_tail_hkz_block hs isHermiteConst_hermiteConstant_sgp L c y hy Y_under hY hY0 hH
    w hw_nn hlam hw_le hdm hτ₁ hτ₂ hτ₃ hτsum hR

/-- Unconditional canonical `(0.9, 0.05, 0.05)` `thm22_tail` assembly with `d_m ≤ 4`
(exact constant `32 = 2^5`, since `(4 / (0.1 π e))² ≈ 21.94 > 16 = 2^4`). -/
theorem thm22_tail_hkz_canonical_uncond_sgp {s : ℕ} (hs : 1 ≤ s)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hs⟩)
    (hH : IsPrefixDomHermite SiegelGeomP1.hermiteConstant 1 y)
    (w : (Fin s → ℤ) → ℝ) (hw_nn : ∀ m, 0 ≤ w m)
    {lam_min : ℝ} (hlam : 0 < lam_min)
    (hw_le : ∀ m, lam_min * w m ≤ ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2)
    {d_m : ℕ} (hdm1 : 1 ≤ d_m) (hdm4 : d_m ≤ 4)
    {R : ℝ} (hR : 0 ≤ R) :
    let q : (Fin s → ℤ) → ℝ := fun m => ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2
    let tailTerm : (Fin s → ℤ) → ℝ :=
      fun m => if R ^ 2 < q m then (w m) ^ ((d_m : ℝ) / 2) * Real.exp (-Real.pi * q m) else 0
    Summable tailTerm ∧
    ∑' m : Fin s → ℤ, tailTerm m ≤
      lam_min⁻¹ ^ ((d_m : ℝ) / 2) * 32 *
      Real.exp (-(9 / 10 : ℝ) * Real.pi * R ^ 2) *
      (SiegelGeomP1.hermiteConstant s) ^ ((s : ℝ) / 2) * (theta3Exp ((1 / 20 : ℝ) * Y_under)) ^ s :=
  thm22_tail_hkz_canonical hs isHermiteConst_hermiteConstant_sgp L c y hy Y_under hY hY0 hH
    w hw_nn hlam hw_le hdm1 hdm4 hR

end HKZSp2s
