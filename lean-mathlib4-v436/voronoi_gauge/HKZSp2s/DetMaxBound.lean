import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import HKZSp2s.SubThresholdDet
import HKZSp2s.SymplecticFlip

/-!
# Global Symplectic Determinant Height Bound (`det_max`, Theorem 1.1 Core)

Pure-mathematics formalization of the linear-algebraic core of Theorem 1.1
(using the corrected terminology **Poincaré separation** rather than Ky Fan interlacing):
1. `babai_frob_norm_sq_le`: for any unit upper-triangular `L : Matrix (Fin s) (Fin s) ℝ`
   with `|L i j| ≤ 1/2` for `i < j`, `∑ i, ∑ j, (L i j)² ≤ s * (s + 7) / 8`.
2. `abs_det_symm_add_I_posDef_ge`: for real symmetric `M` and real SPD `Y₁₁`,
   `det Y₁₁ ≤ ‖det (M + i Y₁₁)‖` (via spectral square root `S` and real eigenvalues of `S⁻¹ M S⁻¹`).
3. `poincare_det_interlace`: for real SPD `Y : Matrix (Fin s) (Fin s) ℝ` with ascending
   eigenvalues `σ_0 ≤ ... ≤ σ_{s-1}` and any `P : Matrix (Fin s) (Fin r) ℝ` with `Pᵀ P = 1`,
   `∏ j : Fin r, σ_j ≤ det (Pᵀ Y P)` (proved cleanly by Courant–Fischer dimension intersection).
4. `det_gram_integer_sublattice_ge`: for full-rank integer `W₁ : Matrix (Fin s) (Fin r) ℤ`,
   `∏ j : Fin r, σ_j ≤ det (W₁ᵀ Y W₁)`.
5. `weyl_smul_lower` / `weyl_smul_upper`: Loewner scaling monotonicity for eigenvalues.
6. `det_max_core_ineq`, `det_max_of_block_decomp`, and `log2_det_max_bound`.
-/

namespace HKZSp2s

open scoped BigOperators Matrix
open Matrix

/-- Frobenius norm squared `∑ i, ∑ j, (A i j)²`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

/-- For any unit upper-triangular `L` with `|L i j| ≤ 1/2` for `i < j`,
`‖L‖_F² ≤ s (s + 7) / 8`. -/
theorem babai_frob_norm_sq_le {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L i i = 1)
    (hlow : ∀ i j, j < i → L i j = 0)
    (hup : ∀ i j, i < j → |L i j| ≤ 1 / 2) :
    frobNormSq L ≤ (s : ℝ) * ((s : ℝ) + 7) / 8 := by
  unfold frobNormSq
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j =>
    if i = j then 1 else if i < j then 1 / 4 else 0
  have hle : ∑ i : Fin s, ∑ j : Fin s, (L i j) ^ 2 ≤ ∑ i : Fin s, ∑ j : Fin s, B i j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [B, Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1; rw [hdiag]; norm_num
    · have := hup i j h2; nlinarith [abs_nonneg (L i j), sq_abs (L i j)]
    · have hlt : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
      rw [hlow i j hlt]; norm_num
  have hcard_lt : (Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2)).card =
      s * (s - 1) / 2 := by
    have hbij :
        2 * (Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2)).card + s = s * s := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun p : Fin s × Fin s => compare p.1 p.2)
        (s := (Finset.univ : Finset (Fin s × Fin s)))
        (t := (Finset.univ : Finset Ordering)) (fun _ _ => Finset.mem_univ _)
      have heq_sum :
          (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = Ordering.lt)).card +
          (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = Ordering.eq)).card +
          (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = Ordering.gt)).card =
          s * s := by
        have htot : ∑ o : Ordering,
            (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = o)).card = s * s := by
          simpa [Fintype.card_prod, Fintype.card_fin] using hpart.symm
        have : (Finset.univ : Finset Ordering) = {Ordering.lt, Ordering.eq, Ordering.gt} := by
          decide
        rw [this] at htot
        simpa [add_assoc] using htot
      have hlt_eq :
          (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = Ordering.lt)).card =
          (Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2)).card := by
        congr 1; ext p; simp [compare_lt_iff_lt]
      have hgt_eq :
          (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = Ordering.gt)).card =
          (Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2)).card := by
        refine Finset.card_nbij (fun p : Fin s × Fin s => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [compare_gt_iff_gt] using (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact compare_gt_iff_gt.mpr (Finset.mem_filter.mp hp).2
      have heq_card :
          (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = Ordering.eq)).card = s := by
        have h : (Finset.univ.filter (fun p : Fin s × Fin s => compare p.1 p.2 = Ordering.eq)).card =
            (Finset.univ : Finset (Fin s)).card := by
          refine Finset.card_nbij (fun p : Fin s × Fin s => p.1)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ h
            have e1 : p₁.1 = p₁.2 := compare_eq_iff_eq.mp (Finset.mem_filter.mp hp₁).2
            have e2 : p₂.1 = p₂.2 := compare_eq_iff_eq.mp (Finset.mem_filter.mp hp₂).2
            exact Prod.ext h (e1.symm.trans (h.trans e2))
          · intro i _
            exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
        simpa [Finset.card_fin] using h
      rw [hlt_eq, hgt_eq, heq_card] at heq_sum
      omega
    have hmul : s * (s - 1) = s * s - s := by
      cases s with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hB_sum : ∑ i : Fin s, ∑ j : Fin s, B i j = (s : ℝ) * ((s : ℝ) + 7) / 8 := by
    have hprod_sum : ∑ i : Fin s, ∑ j : Fin s, B i j = ∑ p : Fin s × Fin s, B p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin s × Fin s => B p.1 p.2)).symm
    have h1 : ∑ p : Fin s × Fin s, B p.1 p.2 =
        ∑ p : Fin s × Fin s, (if p.1 = p.2 then (1 : ℝ) else 0) +
        ∑ p : Fin s × Fin s, (if p.1 < p.2 then (1 / 4 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [B, Matrix.of_apply]
      split_ifs with ha hb
      · exfalso; exact (lt_irrefl p.2) (ha ▸ hb)
      · ring
      · ring
      · ring
    rw [hprod_sum, h1]
    have hd : ∑ p : Fin s × Fin s, (if p.1 = p.2 then (1 : ℝ) else 0) = (s : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h : (Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2)).card =
          (Finset.univ : Finset (Fin s)).card := by
        refine Finset.card_nbij (fun p : Fin s × Fin s => p.1)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2))
        · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have h' : (Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2)).card = s := by
        simpa [Finset.card_fin] using h
      exact_mod_cast h'
    have hu : ∑ p : Fin s × Fin s, (if p.1 < p.2 then (1 / 4 : ℝ) else 0) =
        (s * (s - 1) / 2 : ℕ) * (1 / 4 : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_lt]
    rw [hd, hu]
    have hcast : ((s * (s - 1) / 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
      cases s with
      | zero => simp
      | succ k =>
        have heven : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
        have hmul_eq : (2 : ℝ) * (((k + 1) * k / 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' heven
        push_cast at hmul_eq ⊢
        linarith
    rw [hcast]; ring
  linarith

private lemma diag_transpose_real {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (diagonal d)ᵀ = diagonal d := by
  ext i j; simp only [transpose_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma det_unit_upper_tri {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L i i = 1) (hlow : ∀ i j, j < i → L i j = 0) : L.det = 1 := by
  have htri : L.BlockTriangular id := fun i j h => hlow i j h
  rw [htri.det]
  refine Finset.prod_eq_one fun i _ => ?_
  have : Unique {a : Fin s // id a = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
  have hdet_u : (L.toSquareBlock id i).det = L.toSquareBlock id i default default :=
    Matrix.det_unique (L.toSquareBlock id i)
  rw [hdet_u]
  have hd : (default : {a : Fin s // id a = i}).val = i := (default : {a : Fin s // id a = i}).property
  change L (default : {a : Fin s // id a = i}).val (default : {a : Fin s // id a = i}).val = 1
  rw [hd]; exact hdiag i

/-- Symmetric positive definite square root constructed directly from the spectral theorem. -/
noncomputable def symSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ :=
  (hA.eigenvectorUnitary : Matrix n n ℝ) *
    diagonal (fun i => Real.sqrt (hA.eigenvalues i)) *
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ

/-- Inverse symmetric square root for a real SPD matrix. -/
noncomputable def symSqrtInv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ :=
  (hA.eigenvectorUnitary : Matrix n n ℝ) *
    diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) *
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ

private lemma real_unitary_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self U

private lemma real_transpose_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self U

theorem eigenvalues_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (i : n) :
    0 < hA.isHermitian.eigenvalues i := by
  have heq := hA.isHermitian.eigenvalues_eq i
  have hne : (⇑(hA.isHermitian.eigenvectorBasis i) : n → ℝ) ≠ 0 := by
    intro h0
    have hnorm := hA.isHermitian.eigenvectorBasis.orthonormal.1 i
    have : ‖hA.isHermitian.eigenvectorBasis i‖ = 0 := by
      apply norm_eq_zero.mpr; ext j; exact congrFun h0 j
    linarith
  have hpos : 0 < ⇑(hA.isHermitian.eigenvectorBasis i) ⬝ᵥ
      (A *ᵥ ⇑(hA.isHermitian.eigenvectorBasis i)) := posDef_quad_pos hA hne
  simpa [RCLike.re_to_real] using heq.symm ▸ hpos

theorem symSqrt_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : (symSqrt hA)ᵀ = symSqrt hA := by
  simp [symSqrt, transpose_mul, Matrix.mul_assoc]

theorem symSqrtInv_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : (symSqrtInv hA)ᵀ = symSqrtInv hA := by
  simp [symSqrtInv, transpose_mul, Matrix.mul_assoc]

private lemma real_spectral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * diagonal hA.eigenvalues *
        (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem

theorem symSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    symSqrt hA.isHermitian * symSqrt hA.isHermitian = A := by
  set U := hA.isHermitian.eigenvectorUnitary
  set d := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  have hUtU : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := real_transpose_mul_unitary U
  calc
    symSqrt hA.isHermitian * symSqrt hA.isHermitian
        = (U : Matrix n n ℝ) * diagonal d * ((U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ)) *
          diagonal d * (U : Matrix n n ℝ)ᵀ := by simp only [symSqrt, U, d, Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ) * (diagonal d * diagonal d) * (U : Matrix n n ℝ)ᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ) * diagonal hA.isHermitian.eigenvalues * (U : Matrix n n ℝ)ᵀ := by
            rw [diagonal_mul_diagonal]
            congr 2; ext i j; simp only [diagonal_apply, d]
            split_ifs
            · exact Real.mul_self_sqrt (eigenvalues_pos_of_posDef hA i).le
            · rfl
    _ = A := (real_spectral_eq hA.isHermitian).symm

theorem symSqrt_mul_symSqrtInv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    symSqrt hA.isHermitian * symSqrtInv hA.isHermitian = 1 := by
  set U := hA.isHermitian.eigenvectorUnitary
  set d := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  have hUtU : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := real_transpose_mul_unitary U
  calc
    symSqrt hA.isHermitian * symSqrtInv hA.isHermitian
        = (U : Matrix n n ℝ) * diagonal d * ((U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ)) *
          diagonal (fun i => (d i)⁻¹) * (U : Matrix n n ℝ)ᵀ := by
            simp only [symSqrt, symSqrtInv, U, d, Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ) * (diagonal d * diagonal (fun i => (d i)⁻¹)) * (U : Matrix n n ℝ)ᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ := by
            rw [diagonal_mul_diagonal]
            have hd : diagonal (fun i => d i * (d i)⁻¹) = 1 := by
              ext i j; simp only [diagonal_apply, Matrix.one_apply, d]
              split_ifs
              · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (eigenvalues_pos_of_posDef hA i)).ne'
              · rfl
            rw [hd, Matrix.mul_one]
    _ = 1 := real_unitary_mul_transpose U

theorem symSqrtInv_mul_symSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    symSqrtInv hA.isHermitian * symSqrt hA.isHermitian = 1 :=
  mul_eq_one_comm.mp (symSqrt_mul_symSqrtInv hA)

theorem det_symSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    (symSqrt hA.isHermitian).det ^ 2 = A.det := by
  rw [sq, ← det_mul, symSqrt_mul_self hA]

/-- Helper: for any real symmetric `H`, `1 ≤ ‖det (H + i I)‖`. -/
private lemma one_le_norm_det_symm_add_I_one {r : ℕ}
    {H : Matrix (Fin r) (Fin r) ℝ} (hH_sym : H.IsHermitian) :
    (1 : ℝ) ≤ ‖(H.map Complex.ofReal + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det‖ := by
  let U : Matrix (Fin r) (Fin r) ℝ := (hH_sym.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let Uc := U.map Complex.ofReal
  let UcT := Uᵀ.map Complex.ofReal
  let ev := hH_sym.eigenvalues
  have hspec : H = U * diagonal ev * Uᵀ := real_spectral_eq hH_sym
  have hUUT : Uc * UcT = 1 := by
    rw [ofReal_map_mul, real_unitary_mul_transpose hH_sym.eigenvectorUnitary, ofReal_map_one]
  have hd_map : (diagonal ev).map Complex.ofReal = diagonal (fun j => (ev j : ℂ)) := by
    ext i j; simp only [Matrix.map_apply, diagonal_apply]; split_ifs <;> simp
  have h1 : H.map Complex.ofReal = Uc * diagonal (fun j => (ev j : ℂ)) * UcT := by
    have : H.map Complex.ofReal = (U * diagonal ev * Uᵀ).map Complex.ofReal :=
      congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M.map Complex.ofReal) hspec
    rw [this, ← ofReal_map_mul, ← ofReal_map_mul, hd_map]
  have h2 : Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) =
      Uc * diagonal (fun _ : Fin r => Complex.I) * UcT := by
    have : diagonal (fun _ : Fin r => Complex.I) = Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext i j; simp only [diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUT]
  have hd_add : diagonal (fun j => (ev j : ℂ)) + diagonal (fun _ : Fin r => Complex.I) =
      diagonal (fun j => (ev j : ℂ) + Complex.I) := by
    ext i j; simp only [Matrix.add_apply, diagonal_apply]; split_ifs <;> simp
  have hdiag :
      H.map Complex.ofReal + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) =
        Uc * diagonal (fun j => (ev j : ℂ) + Complex.I) * UcT := by
    rw [h1, h2, ← hd_add, Matrix.mul_add, Matrix.add_mul]
  rw [hdiag, det_mul, det_mul, det_diagonal]
  have hdetU : Uc.det * UcT.det = 1 := by rw [← det_mul, hUUT, det_one]
  have hcomm : Uc.det * (∏ j : Fin r, ((ev j : ℂ) + Complex.I)) * UcT.det =
      ∏ j : Fin r, ((ev j : ℂ) + Complex.I) := by
    rw [mul_right_comm, hdetU, one_mul]
  rw [hcomm, norm_prod]
  calc
    (1 : ℝ) = ∏ _j : Fin r, (1 : ℝ) := by simp
    _ ≤ ∏ j : Fin r, ‖(ev j : ℂ) + Complex.I‖ := by
        refine real_prod_le_prod (fun _ _ => zero_le_one) fun j _ => ?_
        have hsq : ‖(ev j : ℂ) + Complex.I‖ ^ 2 = (ev j) ^ 2 + 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        nlinarith [norm_nonneg ((ev j : ℂ) + Complex.I), sq_nonneg (ev j)]

/-- For real symmetric `M` and real SPD `Y`, `det Y ≤ ‖det (M + i Y)‖`. -/
theorem abs_det_symm_add_I_posDef_ge {r : ℕ}
    {M Y : Matrix (Fin r) (Fin r) ℝ} (hM : Mᵀ = M) (hY : Y.PosDef) :
    Y.det ≤ ‖(M.map Complex.ofReal + Complex.I • Y.map Complex.ofReal).det‖ := by
  have hgen : ∀ (S Sinv : Matrix (Fin r) (Fin r) ℝ),
      Sinvᵀ = Sinv → S * Sinv = 1 → Sinv * S = 1 → S * S = Y → S.det ^ 2 = Y.det →
      Y.det ≤ ‖(M.map Complex.ofReal + Complex.I • Y.map Complex.ofReal).det‖ := by
    intro S Sinv hSinvT hS_inv hinv_S hS_sq hSdet
    let H := Sinv * M * Sinv
    have hH_sym : H.IsHermitian := by
      show Hᴴ = H
      rw [conjTranspose_eq_transpose_of_trivial]
      dsimp only [H]
      rw [transpose_mul, transpose_mul, hSinvT, hM, Matrix.mul_assoc]
    have hfactor :
        M.map Complex.ofReal + Complex.I • Y.map Complex.ofReal =
          S.map Complex.ofReal *
          (H.map Complex.ofReal + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) *
          S.map Complex.ofReal := by
      have h1 : S.map Complex.ofReal * H.map Complex.ofReal * S.map Complex.ofReal =
          M.map Complex.ofReal := by
        rw [ofReal_map_mul, ofReal_map_mul]
        have hM_eq : S * H * S = M := by
          dsimp only [H]
          calc
            S * (Sinv * M * Sinv) * S = (S * Sinv) * M * (Sinv * S) := by
              simp only [Matrix.mul_assoc]
            _ = M := by rw [hS_inv, hinv_S, Matrix.one_mul, Matrix.mul_one]
        rw [hM_eq]
      have h2 : S.map Complex.ofReal * S.map Complex.ofReal = Y.map Complex.ofReal := by
        rw [ofReal_map_mul, hS_sq]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1, h2]
    have hH_det_ge := one_le_norm_det_symm_add_I_one hH_sym
    rw [hfactor, det_mul, det_mul, norm_mul, norm_mul, ofReal_map_det S,
      Complex.norm_real, Real.norm_eq_abs]
    calc
      Y.det = |S.det| * 1 * |S.det| := by rw [mul_one, ← sq, sq_abs, hSdet]
      _ ≤ |S.det| * ‖(H.map Complex.ofReal + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det‖ *
          |S.det| := by gcongr
  exact hgen (symSqrt hY.isHermitian) (symSqrtInv hY.isHermitian)
    (symSqrtInv_transpose hY.isHermitian) (symSqrt_mul_symSqrtInv hY)
    (symSqrtInv_mul_symSqrt hY) (symSqrt_mul_self hY) (det_symSqrt_sq hY)

/-! ### Antitone eigenvalues indexed cleanly by `Fin s` -/

/-- Antitone eigenvalues of a real symmetric `s × s` matrix, indexed by `Fin s`. -/
noncomputable def finEigs {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.IsHermitian) : Fin s → ℝ :=
  fun i => hA.eigenvalues₀ (finCongr (Fintype.card_fin s).symm i)

lemma finEigs_antitone {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsHermitian) :
    Antitone (finEigs hA) := by
  intro i j hij
  exact hA.eigenvalues₀_antitone hij

lemma finEigs_pos_of_posDef {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.PosDef) (i : Fin s) : 0 < finEigs hA.isHermitian i := by
  let e : Fin (Fintype.card (Fin s)) ≃ Fin s :=
    Fintype.equivOfCardEq (by simp)
  have heq : finEigs hA.isHermitian i =
      hA.isHermitian.eigenvalues (e (finCongr (Fintype.card_fin s).symm i)) := by
    change hA.isHermitian.eigenvalues₀ _ = hA.isHermitian.eigenvalues₀ _
    congr 1
    exact (e.symm_apply_apply _).symm
  rw [heq]
  exact eigenvalues_pos_of_posDef hA _

lemma det_eq_prod_finEigs {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsHermitian) :
    A.det = ∏ i : Fin s, finEigs hA i := by
  have h1 : A.det = ∏ i : Fin s, hA.eigenvalues i := by simpa using hA.det_eq_prod_eigenvalues
  rw [h1]
  let e : Fin s ≃ Fin (Fintype.card (Fin s)) := (Fintype.equivOfCardEq (by simp)).symm
  have h2 : ∏ i : Fin s, hA.eigenvalues i = ∏ i : Fin (Fintype.card (Fin s)), hA.eigenvalues₀ i :=
    Equiv.prod_comp e hA.eigenvalues₀
  rw [h2]
  exact (Equiv.prod_comp (finCongr (Fintype.card_fin s).symm) hA.eigenvalues₀).symm

lemma trace_eq_sum_finEigs {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin s, finEigs hA i := by
  have h1 : A.trace = ∑ i : Fin s, hA.eigenvalues i := by simpa using hA.trace_eq_sum_eigenvalues
  rw [h1]
  let e : Fin s ≃ Fin (Fintype.card (Fin s)) := (Fintype.equivOfCardEq (by simp)).symm
  have h2 : ∑ i : Fin s, hA.eigenvalues i = ∑ i : Fin (Fintype.card (Fin s)), hA.eigenvalues₀ i :=
    Equiv.sum_comp e hA.eigenvalues₀
  rw [h2]
  exact (Equiv.sum_comp (finCongr (Fintype.card_fin s).symm) hA.eigenvalues₀).symm

private noncomputable def eigenBasis0 {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.IsHermitian) : OrthonormalBasis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    (by rw [finrank_euclideanSpace, Fintype.card_fin])).reindex
    (finCongr (Fintype.card_fin s))

private lemma eigenBasis0_finEigs {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.IsHermitian) (i : Fin s) :
    A *ᵥ ⇑(eigenBasis0 hA i) = (finEigs hA i) • ⇑(eigenBasis0 hA i) := by
  have h := (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) (finCongr (Fintype.card_fin s).symm i)
  have hfun : (toEuclideanLin A) (eigenBasis0 hA i) = (finEigs hA i) • (eigenBasis0 hA i) := by
    simp [eigenBasis0, finEigs, IsHermitian.eigenvalues₀, OrthonormalBasis.reindex_apply]
  ext j
  exact congrArg (fun u : EuclideanSpace ℝ (Fin s) => u j) hfun

private lemma quadForm_orthonormal_eigen_eq {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)
    (b : OrthonormalBasis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)))
    (μ : Fin s → ℝ) (hμ : ∀ i : Fin s, A *ᵥ ⇑(b i) = μ i • ⇑(b i))
    (x : EuclideanSpace ℝ (Fin s)) :
    (⇑x) ⬝ᵥ (A *ᵥ ⇑x) = ∑ i : Fin s, μ i * (b.repr x i) ^ 2 := by
  have hx : x = ∑ i : Fin s, (b.repr x i) • b i := (b.sum_repr x).symm
  have hAx_lp : WithLp.toLp 2 (A *ᵥ ⇑x) = ∑ i : Fin s, (b.repr x i * μ i) • b i := by
    have hxf : (⇑x : Fin s → ℝ) = ∑ i : Fin s, (b.repr x i) • (⇑(b i) : Fin s → ℝ) := by
      ext j
      have hj := congrArg (fun u : EuclideanSpace ℝ (Fin s) => u j) hx
      simpa using hj
    have hmv : A *ᵥ (⇑x : Fin s → ℝ) =
        ∑ i : Fin s, (b.repr x i * μ i) • (⇑(b i) : Fin s → ℝ) := by
      rw [hxf, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hμ i, smul_smul]
    ext j; simp [hmv]
  have hx_inner : (⇑x) ⬝ᵥ (A *ᵥ ⇑x) = inner ℝ x (WithLp.toLp 2 (A *ᵥ ⇑x)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hx_inner, hAx_lp, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum_i : inner ℝ x ((b.repr x i * μ i) • b i) =
      ∑ j : Fin s, inner ℝ ((b.repr x j) • b j) ((b.repr x i * μ i) • b i) := by
    calc
      inner ℝ x ((b.repr x i * μ i) • b i)
          = inner ℝ (∑ j : Fin s, (b.repr x j) • b j) ((b.repr x i * μ i) • b i) := by rw [← hx]
      _ = ∑ j : Fin s, inner ℝ ((b.repr x j) • b j) ((b.repr x i * μ i) • b i) :=
          sum_inner Finset.univ (fun j => (b.repr x j) • b j) ((b.repr x i * μ i) • b i)
  rw [hsum_i]
  have hterm : ∀ j : Fin s, inner ℝ ((b.repr x j) • b j) ((b.repr x i * μ i) • b i) =
      if j = i then μ i * (b.repr x i) ^ 2 else 0 := by
    intro j
    rw [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal j i]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp

private lemma quadForm_eigenBasis0_eq {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin s)) :
    (⇑x) ⬝ᵥ (A *ᵥ ⇑x) = ∑ i : Fin s, finEigs hA i * ((eigenBasis0 hA).repr x i) ^ 2 :=
  quadForm_orthonormal_eigen_eq A (eigenBasis0 hA) (finEigs hA) (eigenBasis0_finEigs hA) x

private lemma norm_sq_eigenBasis0_eq {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin s)) :
    (⇑x) ⬝ᵥ (⇑x) = ∑ i : Fin s, ((eigenBasis0 hA).repr x i) ^ 2 := by
  have h1 : (⇑x) ⬝ᵥ (⇑x) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [h1, ← (eigenBasis0 hA).repr.norm_map x, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma span_coord_zero {s : ℕ} (b : OrthonormalBasis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)))
    (I : Finset (Fin s)) {x : EuclideanSpace ℝ (Fin s)}
    (hx : x ∈ Submodule.span ℝ (I.image (fun i => b i) : Set (EuclideanSpace ℝ (Fin s))))
    {j : Fin s} (hj : j ∉ I) : b.repr x j = 0 := by
  have h0 : inner ℝ (b j) x = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a c _ _ ha hc => by simp [inner_add_right, ha, hc])
      (fun c a _ ha => by simp [real_inner_smul_right, ha]) hx
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (by simpa using hv)
    have hne : j ≠ k := fun h => hj (h ▸ hk)
    simp [hne]
  simpa [b.repr_apply_apply] using h0

private lemma finrank_orthonormal_span {s : ℕ}
    (b : OrthonormalBasis (Fin s) ℝ (EuclideanSpace ℝ (Fin s))) (I : Finset (Fin s)) :
    Module.finrank ℝ (Submodule.span ℝ (I.image (fun i => b i) : Set (EuclideanSpace ℝ (Fin s)))) =
      I.card := by
  have hli : LinearIndependent ℝ (fun i : I => b i.val) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have heq : (I.image (fun i => b i) : Set (EuclideanSpace ℝ (Fin s))) =
      Set.range (fun i : I => b i.val) := by
    ext v; simp
  rw [heq, finrank_span_eq_card hli, Fintype.card_coe]

/-- Courant–Fischer isometry inequality:
if `Pᵀ P = 1` and `∀ x, (P x)ᵀ Y (P x) ≤ xᵀ M x`, then for every `k < r ≤ s`,
the `(k+1)`-st smallest eigenvalue of `Y` is at most the `(k+1)`-st smallest eigenvalue of `M`. -/
theorem poincare_eigenvalue_ge {s r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.IsHermitian)
    (P : Matrix (Fin s) (Fin r) ℝ) (hP : Pᵀ * P = 1)
    (hquad_ge : ∀ x : Fin r → ℝ, (P *ᵥ x) ⬝ᵥ (Y *ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x))
    (k : ℕ) (hk : k < r) (hrs : r ≤ s) :
    finEigs hY ⟨s - 1 - k, by omega⟩ ≤ finEigs hM ⟨r - 1 - k, by omega⟩ := by
  let bM := eigenBasis0 hM
  let bY := eigenBasis0 hY
  let PLin : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
    Matrix.toEuclideanLin P
  have hP_dot : ∀ x : Fin r → ℝ, (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ x := by
    intro x
    calc
      (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ x)) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = x ⬝ᵥ ((Pᵀ * P) *ᵥ x) := by rw [mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hP, one_mulVec]
  have hPLin_inj : Function.Injective PLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hPx0 : P *ᵥ ⇑x = 0 := by
      ext j; exact congrArg (fun u : EuclideanSpace ℝ (Fin s) => u j) hx
    have hx0 : (⇑x) ⬝ᵥ (⇑x) = 0 := by rw [← hP_dot ⇑x, hPx0]; simp
    ext i
    have hsum : ∑ j : Fin r, (x j) ^ 2 = 0 := by simpa [dotProduct, sq] using hx0
    have hle := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    change x.ofLp i = 0
    nlinarith [sq_nonneg (x.ofLp i)]
  let I1 : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => r - 1 - k ≤ i.val)
  let I2 : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => j.val ≤ s - 1 - k)
  let U1 : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.span ℝ (I1.image (fun i => bM i) : Set (EuclideanSpace ℝ (Fin r)))
  let U2 : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
    Submodule.span ℝ (I2.image (fun j => bY j) : Set (EuclideanSpace ℝ (Fin s)))
  let W1 : Submodule ℝ (EuclideanSpace ℝ (Fin s)) := U1.map PLin
  have hI1_card : I1.card = k + 1 := by
    have h : I1.card = (Finset.range (k + 1)).card := by
      refine Finset.card_nbij (fun i : Fin r => i.val - (r - 1 - k)) ?_ ?_ ?_
      · intro i hi
        have hge : r - 1 - k ≤ i.val := (Finset.mem_filter.mp hi).2
        have hilt : i.val < r := i.isLt
        exact Finset.mem_range.mpr (show i.val - (r - 1 - k) < k + 1 by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : r - 1 - k ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
        have h2 : r - 1 - k ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
        have h1' : i₁.val < r := i₁.isLt; have h2' : i₂.val < r := i₂.isLt
        have he : i₁.val - (r - 1 - k) = i₂.val - (r - 1 - k) := heq
        exact Fin.ext (by omega)
      · intro t ht
        have htl : t < k + 1 := Finset.mem_range.mp ht
        refine ⟨⟨r - 1 - k + t, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show r - 1 - k ≤ r - 1 - k + t by omega⟩,
          show r - 1 - k + t - (r - 1 - k) = t by omega⟩
    simpa [Finset.card_range] using h
  have hI2_card : I2.card = s - k := by
    have h : I2.card = (Finset.range (s - k)).card := by
      refine Finset.card_nbij (fun j : Fin s => j.val) ?_ ?_ ?_
      · intro j hj
        have hle : j.val ≤ s - 1 - k := (Finset.mem_filter.mp hj).2
        have hjlt : j.val < s := j.isLt
        exact Finset.mem_range.mpr (show j.val < s - k by omega)
      · intro _ _ _ _ heq; exact Fin.ext heq
      · intro t ht
        have htl : t < s - k := Finset.mem_range.mp ht
        exact ⟨⟨t, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show t ≤ s - 1 - k by omega⟩, rfl⟩
    simpa [Finset.card_range] using h
  have hdim_W1 : Module.finrank ℝ W1 = k + 1 := by
    rw [← (Submodule.equivMapOfInjective PLin hPLin_inj U1).finrank_eq,
      finrank_orthonormal_span bM I1, hI1_card]
  have hdim_U2 : Module.finrank ℝ U2 = s - k := by
    rw [finrank_orthonormal_span bY I2, hI2_card]
  have hinf_ne_bot : W1 ⊓ U2 ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W1 U2
    rw [hbot, finrank_bot, add_zero, hdim_W1, hdim_U2] at hsum
    have hle : Module.finrank ℝ (W1 ⊔ U2 : Submodule ℝ (EuclideanSpace ℝ (Fin s))) ≤ s :=
      le_trans (Submodule.finrank_le _) (by simp [finrank_euclideanSpace])
    omega
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
  obtain ⟨⟨x, hx_U1, hx_eq⟩, hy_U2⟩ := hy_mem
  have hx_ne : x ≠ 0 := by intro h0; apply hy_ne; rw [← hx_eq, h0, map_zero]
  have hPx_eq : ⇑y = P *ᵥ ⇑x := by rw [← hx_eq]; rfl
  have hupper : (⇑x) ⬝ᵥ (M *ᵥ ⇑x) ≤ finEigs hM ⟨r - 1 - k, by omega⟩ * ((⇑x) ⬝ᵥ ⇑x) := by
    rw [quadForm_eigenBasis0_eq hM x, norm_sq_eigenBasis0_eq hM x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ I1
    · exact mul_le_mul_of_nonneg_right
        (finEigs_antitone hM ((Finset.mem_filter.mp hi).2)) (sq_nonneg _)
    · rw [span_coord_zero bM I1 hx_U1 hi]; simp
  have hlower : finEigs hY ⟨s - 1 - k, by omega⟩ * ((⇑y) ⬝ᵥ ⇑y) ≤ (⇑y) ⬝ᵥ (Y *ᵥ ⇑y) := by
    rw [quadForm_eigenBasis0_eq hY y, norm_sq_eigenBasis0_eq hY y, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ I2
    · exact mul_le_mul_of_nonneg_right
        (finEigs_antitone hY ((Finset.mem_filter.mp hj).2)) (sq_nonneg _)
    · rw [span_coord_zero bY I2 hy_U2 hj]; simp
  have hx_pos : 0 < (⇑x) ⬝ᵥ ⇑x := by
    have : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    rw [EuclideanSpace.norm_sq_eq] at this
    simpa [dotProduct, sq] using this
  have hxy_norm : (⇑y) ⬝ᵥ ⇑y = (⇑x) ⬝ᵥ ⇑x := by rw [hPx_eq, hP_dot]
  have hmid : (⇑y) ⬝ᵥ (Y *ᵥ ⇑y) ≤ (⇑x) ⬝ᵥ (M *ᵥ ⇑x) := by rw [hPx_eq]; exact hquad_ge ⇑x
  rw [hxy_norm] at hlower
  exact le_of_mul_le_mul_right (by linarith) hx_pos

/-- Weyl scaling lower bound: if `c ≥ 0` and `∀ x, c * (xᵀ A x) ≤ xᵀ B x`,
then `c * finEigs hA i ≤ finEigs hB i` for every `i : Fin s`. -/
theorem weyl_smul_lower {s : ℕ}
    {A B : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x : Fin s → ℝ, c * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (B *ᵥ x)) (i : Fin s) :
    c * finEigs hA i ≤ finEigs hB i := by
  let bA := eigenBasis0 hA
  let bB := eigenBasis0 hB
  let I1 : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => j.val ≤ i.val)
  let I2 : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => i.val ≤ j.val)
  let U1 : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
    Submodule.span ℝ (I1.image (fun j => bA j) : Set (EuclideanSpace ℝ (Fin s)))
  let U2 : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
    Submodule.span ℝ (I2.image (fun j => bB j) : Set (EuclideanSpace ℝ (Fin s)))
  have hI1 : I1.card = i.val + 1 := by
    have hilt : i.val < s := i.isLt
    have h : I1.card = (Finset.range (i.val + 1)).card :=
      Finset.card_nbij (fun j : Fin s => j.val)
        (fun j hj => Finset.mem_range.mpr (show j.val < i.val + 1 by
          have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2; omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => by
          have htl : t < i.val + 1 := Finset.mem_range.mp ht
          exact ⟨⟨t, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show t ≤ i.val by omega⟩, rfl⟩)
    simpa [Finset.card_range] using h
  have hI2 : I2.card = s - i.val := by
    have hilt : i.val < s := i.isLt
    have h : I2.card = (Finset.range (s - i.val)).card :=
      Finset.card_nbij (fun j : Fin s => j.val - i.val)
        (fun j hj => Finset.mem_range.mpr (show j.val - i.val < s - i.val by
          have hge : i.val ≤ j.val := (Finset.mem_filter.mp hj).2
          have hjlt : j.val < s := j.isLt
          omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 : i.val ≤ j₁.val := (Finset.mem_filter.mp hj₁).2
          have h2 : i.val ≤ j₂.val := (Finset.mem_filter.mp hj₂).2
          have he : j₁.val - i.val = j₂.val - i.val := h
          exact Fin.ext (by omega))
        (fun t ht => by
          have htl : t < s - i.val := Finset.mem_range.mp ht
          exact ⟨⟨i.val + t, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.val ≤ i.val + t by omega⟩,
            show i.val + t - i.val = t by omega⟩)
    simpa [Finset.card_range] using h
  have hne : U1 ⊓ U2 ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U1 U2
    rw [hbot, finrank_bot, add_zero, finrank_orthonormal_span bA I1,
      finrank_orthonormal_span bB I2, hI1, hI2] at hsum
    have hle' : Module.finrank ℝ (U1 ⊔ U2 : Submodule ℝ (EuclideanSpace ℝ (Fin s))) ≤ s :=
      le_trans (Submodule.finrank_le _) (by simp [finrank_euclideanSpace])
    omega
  obtain ⟨x, ⟨hx1, hx2⟩, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hlow : finEigs hA i * ((⇑x) ⬝ᵥ ⇑x) ≤ (⇑x) ⬝ᵥ (A *ᵥ ⇑x) := by
    rw [quadForm_eigenBasis0_eq hA x, norm_sq_eigenBasis0_eq hA x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ I1
    · exact mul_le_mul_of_nonneg_right
        (finEigs_antitone hA ((Finset.mem_filter.mp hj).2)) (sq_nonneg _)
    · rw [span_coord_zero bA I1 hx1 hj]; simp
  have hup : (⇑x) ⬝ᵥ (B *ᵥ ⇑x) ≤ finEigs hB i * ((⇑x) ⬝ᵥ ⇑x) := by
    rw [quadForm_eigenBasis0_eq hB x, norm_sq_eigenBasis0_eq hB x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ I2
    · exact mul_le_mul_of_nonneg_right
        (finEigs_antitone hB ((Finset.mem_filter.mp hj).2)) (sq_nonneg _)
    · rw [span_coord_zero bB I2 hx2 hj]; simp
  have hxpos : 0 < (⇑x) ⬝ᵥ ⇑x := by
    have : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
    rw [EuclideanSpace.norm_sq_eq] at this
    simpa [dotProduct, sq] using this
  have hmid := hle ⇑x
  have hmul := mul_le_mul_of_nonneg_left hlow hc
  exact le_of_mul_le_mul_right (by linarith) hxpos

/-- Weyl scaling upper bound: if `C > 0` and `∀ x, xᵀ B x ≤ C * (xᵀ A x)`,
then `finEigs hB i ≤ C * finEigs hA i` for every `i : Fin s`. -/
theorem weyl_smul_upper {s : ℕ}
    {A B : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {C : ℝ} (hC : 0 < C)
    (hle : ∀ x : Fin s → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ C * (x ⬝ᵥ (A *ᵥ x))) (i : Fin s) :
    finEigs hB i ≤ C * finEigs hA i := by
  have h := weyl_smul_lower hB hA (c := C⁻¹) (inv_nonneg.mpr hC.le)
    (fun x => by rw [inv_mul_le_iff₀ hC]; exact hle x) i
  rwa [inv_mul_le_iff₀ hC] at h

/-- **Poincaré separation determinant inequality** (correcting the "Ky Fan" misnomer):
for any real SPD `Y : Matrix (Fin s) (Fin s) ℝ` and any `P : Matrix (Fin s) (Fin r) ℝ`
with `Pᵀ P = 1`, `∏_{k=0}^{r-1} σ_k ≤ det (Pᵀ Y P)` where `σ_k = finEigs hY (s - 1 - k)`
are the ascending eigenvalues of `Y`. -/
theorem poincare_det_interlace {s r : ℕ} (hrs : r ≤ s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (P : Matrix (Fin s) (Fin r) ℝ) (hP : Pᵀ * P = 1) :
    ∏ k : Fin r, finEigs hY.isHermitian ⟨s - 1 - k.val, by omega⟩ ≤ (Pᵀ * Y * P).det := by
  set M := Pᵀ * Y * P
  have hYsym : Yᵀ = Y := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hY.isHermitian.eq
  have hM_posDef : M.PosDef := by
    have hMsym : Mᵀ = M := by simp [M, transpose_mul, hYsym, Matrix.mul_assoc]
    refine posDef_of_symm_quad_pos hMsym fun x hx => ?_
    have hPx_ne : P *ᵥ x ≠ 0 := by
      intro h0; apply hx
      have : Pᵀ *ᵥ (P *ᵥ x) = 0 := by rw [h0, mulVec_zero]
      rwa [mulVec_mulVec, hP, one_mulVec] at this
    have hquad : x ⬝ᵥ (M *ᵥ x) = (P *ᵥ x) ⬝ᵥ (Y *ᵥ (P *ᵥ x)) := by
      simp only [M, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hquad]; exact posDef_quad_pos hY hPx_ne
  have hdet_eq : M.det = ∏ k : Fin r, finEigs hM_posDef.isHermitian ⟨r - 1 - k.val, by omega⟩ := by
    rw [det_eq_prod_finEigs hM_posDef.isHermitian]
    refine (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin r)) (finEigs hM_posDef.isHermitian)).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1; exact Fin.ext (by simp [Fin.revPerm, Fin.val_rev]; omega)
  rw [hdet_eq]
  refine real_prod_le_prod (fun k _ => (finEigs_pos_of_posDef hY _).le) fun k _ => ?_
  exact poincare_eigenvalue_ge hM_posDef.isHermitian hY.isHermitian P hP
    (fun x => by simp only [M, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, le_refl])
    k.val k.isLt hrs

/-- Integer sublattice determinant bound: for any integer `W₁ : Matrix (Fin s) (Fin r) ℤ`
with `(W₁ᵀ W₁).det ≠ 0` and real SPD `Y : Matrix (Fin s) (Fin s) ℝ`,
`∏_{k=0}^{r-1} σ_k ≤ det (W₁ᵀ Y W₁)`. -/
theorem det_gram_integer_sublattice_ge {s r : ℕ} (hrs : r ≤ s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (W₁ : Matrix (Fin s) (Fin r) ℤ) (hdet_ne : (W₁ᵀ * W₁).det ≠ 0) :
    ∏ k : Fin r, finEigs hY.isHermitian ⟨s - 1 - k.val, by omega⟩ ≤
      ((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det := by
  set Wr : Matrix (Fin s) (Fin r) ℝ := W₁.map Int.cast
  set G : Matrix (Fin r) (Fin r) ℝ := Wrᵀ * Wr
  have hG_det_eq : G.det = ((W₁ᵀ * W₁).det : ℝ) := by
    have : G = (W₁ᵀ * W₁).map (Int.castRingHom ℝ) := by
      ext i j; simp [G, Wr, Matrix.mul_apply, transpose_apply]
    rw [this]
    simpa using (RingHom.map_det (Int.castRingHom ℝ) (W₁ᵀ * W₁)).symm
  have hG_posDef : G.PosDef := by
    have hGsym : Gᵀ = G := by simp [G, transpose_mul]
    have hGdet_ne : G.det ≠ 0 := by rw [hG_det_eq]; exact_mod_cast hdet_ne
    refine posDef_of_symm_quad_pos hGsym fun x hx => ?_
    have hWx_ne : Wr *ᵥ x ≠ 0 := by
      intro h0
      have hGx : G *ᵥ x = 0 := by simp only [G, ← mulVec_mulVec, h0, mulVec_zero]
      have hinv := isUnit_iff_ne_zero.mpr hGdet_ne
      have : x = 0 := by
        have := congrArg (G⁻¹ *ᵥ ·) hGx
        simpa [mulVec_mulVec, nonsing_inv_mul G hinv] using this
      exact hx this
    have hquad : x ⬝ᵥ (G *ᵥ x) = (Wr *ᵥ x) ⬝ᵥ (Wr *ᵥ x) := by
      simp only [G, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hquad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hWx_ne
    simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hG_det_ge_one : (1 : ℝ) ≤ G.det := by
    rw [hG_det_eq]
    have hpos : 0 < (W₁ᵀ * W₁).det := by
      have hgp : 0 < G.det := hG_posDef.det_pos
      rw [hG_det_eq] at hgp; exact_mod_cast hgp
    exact_mod_cast hpos
  set Sinv := symSqrtInv hG_posDef.isHermitian
  set S := symSqrt hG_posDef.isHermitian
  set P := Wr * Sinv
  have hP_orth : Pᵀ * P = 1 := by
    calc
      Pᵀ * P = Sinv * (Wrᵀ * Wr) * Sinv := by
          simp only [P, transpose_mul, show Sinvᵀ = Sinv from symSqrtInv_transpose hG_posDef.isHermitian,
            Matrix.mul_assoc]
      _ = Sinv * (S * S) * Sinv := by rw [symSqrt_mul_self hG_posDef]
      _ = (Sinv * S) * (S * Sinv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [symSqrtInv_mul_symSqrt hG_posDef, symSqrt_mul_symSqrtInv hG_posDef, Matrix.mul_one]
  have hdet_fac : (Wrᵀ * Y * Wr).det = G.det * (Pᵀ * Y * P).det := by
    have hEq : Wrᵀ * Y * Wr = S * (Pᵀ * Y * P) * S := by
      symm
      calc
        S * (Pᵀ * Y * P) * S
            = (S * Sinv) * Wrᵀ * Y * Wr * (Sinv * S) := by
                simp only [P, transpose_mul, show Sinvᵀ = Sinv from symSqrtInv_transpose hG_posDef.isHermitian,
                  Matrix.mul_assoc]
        _ = Wrᵀ * Y * Wr := by
              rw [symSqrt_mul_symSqrtInv hG_posDef, symSqrtInv_mul_symSqrt hG_posDef,
                Matrix.one_mul, Matrix.mul_one]
    rw [hEq, det_mul, det_mul]
    have hSsq : S.det * S.det = G.det := by rw [← sq, det_symSqrt_sq hG_posDef]
    calc
      S.det * (Pᵀ * Y * P).det * S.det = (S.det * S.det) * (Pᵀ * Y * P).det := by ring
      _ = G.det * (Pᵀ * Y * P).det := by rw [hSsq]
  have hinterlace := poincare_det_interlace hrs hY P hP_orth
  have hprod_nn : 0 ≤ ∏ k : Fin r, finEigs hY.isHermitian ⟨s - 1 - k.val, by omega⟩ :=
    Finset.prod_nonneg fun k _ => (finEigs_pos_of_posDef hY _).le
  rw [hdet_fac]
  calc
    ∏ k : Fin r, finEigs hY.isHermitian ⟨s - 1 - k.val, by omega⟩
        = 1 * ∏ k : Fin r, finEigs hY.isHermitian ⟨s - 1 - k.val, by omega⟩ := (one_mul _).symm
    _ ≤ G.det * (Pᵀ * Y * P).det := mul_le_mul hG_det_ge_one hinterlace hprod_nn hG_posDef.det_pos.le

/-- Pure scalar core of Theorem 1.1 (no matrix unfolding): given positive spectra `σ, α`,
Weyl bounds, `∏ α = 1`, `∑ α = frob ≤ s(s+7)/8`, and `Y11det ≥ ∏_{k<r} σ_k`,
bounds `(∏ σ) / Y11det²`. -/
private lemma det_max_of_eigs {s r : ℕ} (hrs : r < s)
    (σ α : Fin s → ℝ) (hσ_pos : ∀ k, 0 < σ k) (hα_pos : ∀ k, 0 < α k)
    (m_y M_y frob Y11det : ℝ)
    (hweyl_lo : ∀ k, (2 : ℝ) ^ (-m_y) * α k ≤ σ k)
    (hweyl_hi : ∀ k, σ k ≤ (2 : ℝ) ^ M_y * α k)
    (hdetA : ∏ k : Fin s, α k = 1)
    (htrA : ∑ k : Fin s, α k = frob)
    (hfrob : frob ≤ (s : ℝ) * ((s : ℝ) + 7) / 8)
    (hY11_ge : ∏ k : Fin r, σ ⟨k.val, by omega⟩ ≤ Y11det) :
    (∏ k : Fin s, σ k) / Y11det ^ 2 ≤
      (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
        ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) := by
  have hprod_lo_pos : 0 < ∏ k : Fin r, σ ⟨k.val, by omega⟩ := Finset.prod_pos fun k _ => hσ_pos _
  have hdetY_pos : 0 < ∏ k : Fin s, σ k := Finset.prod_pos fun k _ => hσ_pos _
  have hsplit : ∀ f : Fin s → ℝ, ∏ k : Fin s, f k =
      (∏ k : Fin r, f ⟨k.val, by omega⟩) * (∏ k : Fin (s - r), f ⟨r + k.val, by omega⟩) := by
    intro f
    let e : Fin r ⊕ Fin (s - r) ≃ Fin s :=
      { toFun := fun | Sum.inl k => ⟨k.val, by omega⟩ | Sum.inr k => ⟨r + k.val, by omega⟩
        invFun := fun i => if h : i.val < r then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - r, by omega⟩
        left_inv := fun
          | Sum.inl k => by simp [k.isLt]
          | Sum.inr k => by simp [show ¬(r + k.val < r) by omega]
        right_inv := fun i => by
          by_cases h : i.val < r
          · simp [h]
          · simp [h]; exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp e f, Fintype.prod_sum_type]; rfl
  have hstep1 :
      (∏ k : Fin s, σ k) / Y11det ^ 2 ≤
        (∏ k : Fin (s - r), σ ⟨r + k.val, by omega⟩) / (∏ k : Fin r, σ ⟨k.val, by omega⟩) := by
    calc
      (∏ k : Fin s, σ k) / Y11det ^ 2
          ≤ (∏ k : Fin s, σ k) / (∏ k : Fin r, σ ⟨k.val, by omega⟩) ^ 2 :=
            div_le_div_of_nonneg_left hdetY_pos.le (pow_pos hprod_lo_pos 2)
              (pow_le_pow_left₀ hprod_lo_pos.le hY11_ge 2)
      _ = (∏ k : Fin (s - r), σ ⟨r + k.val, by omega⟩) / (∏ k : Fin r, σ ⟨k.val, by omega⟩) := by
            rw [hsplit σ]; field_simp [hprod_lo_pos.ne']
  have hprod_α_hi : ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ =
      (∏ k : Fin r, α ⟨k.val, by omega⟩)⁻¹ := by
    have h := hsplit α; rw [hdetA] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hstep2 :
      (∏ k : Fin (s - r), σ ⟨r + k.val, by omega⟩) / (∏ k : Fin r, σ ⟨k.val, by omega⟩) ≤
        (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
          (∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩) ^ 2 := by
    have hnum : ∏ k : Fin (s - r), σ ⟨r + k.val, by omega⟩ ≤
        (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y) * ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ := by
      calc
        ∏ k : Fin (s - r), σ ⟨r + k.val, by omega⟩
            ≤ ∏ k : Fin (s - r), ((2 : ℝ) ^ M_y * α ⟨r + k.val, by omega⟩) :=
              real_prod_le_prod (fun k _ => (hσ_pos _).le) (fun k _ => hweyl_hi _)
        _ = ((2 : ℝ) ^ M_y) ^ (s - r) * ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ = (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y) * ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ := by
              congr 1
              rw [← Real.rpow_natCast ((2 : ℝ) ^ M_y) (s - r),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hden : (2 : ℝ) ^ (-(r : ℝ) * m_y) * ∏ k : Fin r, α ⟨k.val, by omega⟩ ≤
        ∏ k : Fin r, σ ⟨k.val, by omega⟩ := by
      calc
        (2 : ℝ) ^ (-(r : ℝ) * m_y) * ∏ k : Fin r, α ⟨k.val, by omega⟩
            = ((2 : ℝ) ^ (-m_y)) ^ r * ∏ k : Fin r, α ⟨k.val, by omega⟩ := by
                congr 1
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (-m_y)) r,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 1; ring
        _ = ∏ k : Fin r, ((2 : ℝ) ^ (-m_y) * α ⟨k.val, by omega⟩) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ k : Fin r, σ ⟨k.val, by omega⟩ :=
              real_prod_le_prod
                (fun k _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hα_pos _).le)
                (fun k _ => hweyl_lo _)
    have hden_pos : 0 < (2 : ℝ) ^ (-(r : ℝ) * m_y) * ∏ k : Fin r, α ⟨k.val, by omega⟩ :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Finset.prod_pos fun k _ => hα_pos _)
    have hnum_nn : 0 ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y) *
        ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Finset.prod_nonneg fun k _ => (hα_pos _).le)
    calc
      (∏ k : Fin (s - r), σ ⟨r + k.val, by omega⟩) / (∏ k : Fin r, σ ⟨k.val, by omega⟩)
          ≤ ((2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y) * ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩) /
            ((2 : ℝ) ^ (-(r : ℝ) * m_y) * ∏ k : Fin r, α ⟨k.val, by omega⟩) :=
            div_le_div₀ hnum_nn hnum hden_pos hden
      _ = (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
            (∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩) ^ 2 := by
            rw [hprod_α_hi, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have hpow_neg : (2 : ℝ) ^ (-(r : ℝ) * m_y) = ((2 : ℝ) ^ ((r : ℝ) * m_y))⁻¹ := by
              rw [show -(r : ℝ) * m_y = -((r : ℝ) * m_y) by ring, Real.rpow_neg (by norm_num)]
            rw [hpow_neg]
            have h2r : (2 : ℝ) ^ ((r : ℝ) * m_y) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
            have hαp : ∏ k : Fin r, α ⟨k.val, by omega⟩ ≠ 0 :=
              (Finset.prod_pos fun k _ => hα_pos _).ne'
            field_simp [h2r, hαp]
  have hsr_pos : 0 < ((s - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : ∑ k : Fin (s - r), α ⟨r + k.val, by omega⟩ ≤ frob := by
    rw [← htrA]
    let emb : Fin (s - r) ↪ Fin s := ⟨fun k => ⟨r + k.val, by omega⟩,
      fun a b h => Fin.ext (by have hv : r + a.val = r + b.val := congrArg Fin.val h; omega)⟩
    calc
      ∑ k : Fin (s - r), α ⟨r + k.val, by omega⟩ = ∑ i ∈ Finset.univ.map emb, α i :=
        (Finset.sum_map Finset.univ emb α).symm
      _ ≤ ∑ i : Fin s, α i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => (hα_pos i).le)
  have hprod_le_avg : ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ ≤
      ((∑ k : Fin (s - r), α ⟨r + k.val, by omega⟩) / ((s - r : ℕ) : ℝ)) ^ (s - r) := by
    have hw := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin (s - r) => ((s - r : ℕ) : ℝ)⁻¹)
      (fun k : Fin (s - r) => α ⟨r + k.val, by omega⟩)
      (fun _ _ => inv_nonneg.mpr hsr_pos.le)
      (by simp [hsr_pos.ne'])
      (fun k _ => (hα_pos _).le)
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hα_pos _).le _) hw (s - r)
    have hlhs : (∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ ^ (((s - r : ℕ) : ℝ)⁻¹)) ^ (s - r) =
        ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hα_pos _).le, inv_mul_cancel₀ hsr_pos.ne', Real.rpow_one]
    have hrhs : (∑ k : Fin (s - r), ((s - r : ℕ) : ℝ)⁻¹ * α ⟨r + k.val, by omega⟩) ^ (s - r) =
        ((∑ k : Fin (s - r), α ⟨r + k.val, by omega⟩) / ((s - r : ℕ) : ℝ)) ^ (s - r) := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    rwa [hlhs, hrhs] at hpow
  have havg_le : (∑ k : Fin (s - r), α ⟨r + k.val, by omega⟩) / ((s - r : ℕ) : ℝ) ≤
      (s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ)) := by
    rw [show (s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ)) =
      ((s : ℝ) * ((s : ℝ) + 7) / 8) / ((s - r : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right (le_trans hsum_le hfrob) hsr_pos.le
  have hprod_le : ∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩ ≤
      ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (s - r) :=
    le_trans hprod_le_avg
      (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun k _ => (hα_pos _).le) hsr_pos.le) havg_le _)
  have hstep3 :
      (∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩) ^ 2 ≤
        ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) := by
    calc
      (∏ k : Fin (s - r), α ⟨r + k.val, by omega⟩) ^ 2
          ≤ (((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (s - r)) ^ 2 :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun k _ => (hα_pos _).le) hprod_le 2
      _ = ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) := by
            rw [← pow_mul, Nat.mul_comm]
  exact le_trans hstep1 (le_trans hstep2 (mul_le_mul_of_nonneg_left hstep3 (Real.rpow_nonneg (by norm_num) _)))

private lemma prod_rev_eq {s : ℕ} (f : Fin s → ℝ) :
    ∏ k : Fin s, f (Fin.rev k) = ∏ i : Fin s, f i :=
  Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin s)) f

private lemma sum_rev_eq {s : ℕ} (f : Fin s → ℝ) :
    ∑ k : Fin s, f (Fin.rev k) = ∑ i : Fin s, f i :=
  Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin s)) f

private lemma prod_sub_eq_prod_rev {s r : ℕ} (hrs : r < s) (f : Fin s → ℝ) :
    ∏ k : Fin r, f ⟨s - 1 - k.val, by omega⟩ =
      ∏ k : Fin r, f (Fin.rev ⟨k.val, by omega⟩) := by
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1; exact Fin.ext (by simp [Fin.val_rev]; omega)

/-- Helper wrapping `det_max_of_eigs` for abstract SPD matrices `Y, A`. -/
private lemma det_max_of_posDef {s r : ℕ} (hrs : r < s)
    (Y A : Matrix (Fin s) (Fin s) ℝ) (hY : Y.PosDef) (hA : A.PosDef)
    (m_y M_y frob : ℝ)
    (hlo : ∀ x : Fin s → ℝ, (2 : ℝ) ^ (-m_y) * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (Y *ᵥ x))
    (hhi : ∀ x : Fin s → ℝ, x ⬝ᵥ (Y *ᵥ x) ≤ (2 : ℝ) ^ M_y * (x ⬝ᵥ (A *ᵥ x)))
    (hAdet : A.det = 1) (hAtr : A.trace = frob)
    (hfrob : frob ≤ (s : ℝ) * ((s : ℝ) + 7) / 8)
    (W₁ : Matrix (Fin s) (Fin r) ℤ) (hdet_ne : (W₁ᵀ * W₁).det ≠ 0) :
    Y.det / (((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det) ^ 2 ≤
      (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
        ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) := by
  have hY_det := det_eq_prod_finEigs hY.isHermitian
  have hA_det := det_eq_prod_finEigs hA.isHermitian
  have hA_tr := trace_eq_sum_finEigs hA.isHermitian
  have hY_pos := finEigs_pos_of_posDef hY
  have hA_pos := finEigs_pos_of_posDef hA
  have hW_lo := weyl_smul_lower hA.isHermitian hY.isHermitian (Real.rpow_nonneg (by norm_num) _) hlo
  have hW_hi := weyl_smul_upper hA.isHermitian hY.isHermitian (Real.rpow_pos_of_pos (by norm_num) _) hhi
  have hG_ge := det_gram_integer_sublattice_ge hrs.le hY W₁ hdet_ne
  rw [prod_sub_eq_prod_rev hrs] at hG_ge
  have hY_det_rev : Y.det = ∏ k : Fin s, finEigs hY.isHermitian (Fin.rev k) := by
    rw [hY_det, ← prod_rev_eq (finEigs hY.isHermitian)]
  have hA_det_rev : ∏ k : Fin s, finEigs hA.isHermitian (Fin.rev k) = 1 := by
    rw [prod_rev_eq (finEigs hA.isHermitian), ← hA_det, hAdet]
  have hA_tr_rev : ∑ k : Fin s, finEigs hA.isHermitian (Fin.rev k) = frob := by
    rw [sum_rev_eq (finEigs hA.isHermitian), ← hA_tr, hAtr]
  rw [hY_det_rev]
  have hres := det_max_of_eigs hrs
    (fun k => finEigs hY.isHermitian (Fin.rev k))
    (fun k => finEigs hA.isHermitian (Fin.rev k))
    (fun k => hY_pos (Fin.rev k))
    (fun k => hA_pos (Fin.rev k))
    m_y M_y frob (((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det)
    (fun k => hW_lo (Fin.rev k))
    (fun k => hW_hi (Fin.rev k))
    hA_det_rev hA_tr_rev hfrob hG_ge
  exact hres

/-- **Theorem 1.1 core linear-algebraic inequality** for `1 ≤ r < s`. -/
theorem det_max_core_ineq {s r : ℕ} (hr : 1 ≤ r) (hrs : r < s)
    (L_bar : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L_bar i i = 1)
    (hlow : ∀ i j, j < i → L_bar i j = 0)
    (hup : ∀ i j, i < j → |L_bar i j| ≤ 1 / 2)
    (d : Fin s → ℝ) (m_y M_y : ℝ)
    (hd_lo : ∀ i, (2 : ℝ) ^ (-m_y) ≤ d i)
    (hd_hi : ∀ i, d i ≤ (2 : ℝ) ^ M_y)
    (W₁ : Matrix (Fin s) (Fin r) ℤ) (hdet_ne : (W₁ᵀ * W₁).det ≠ 0) :
    let Y := L_barᵀ * diagonal d * L_bar
    Y.det / (((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det) ^ 2 ≤
      (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
        ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) := by
  intro Y
  set A := L_barᵀ * L_bar
  have hLdet : L_bar.det = 1 := det_unit_upper_tri L_bar hdiag hlow
  have hL_inj : ∀ x : Fin s → ℝ, L_bar *ᵥ x = 0 → x = 0 := by
    intro x h0
    have hunit : IsUnit L_bar.det := by rw [hLdet]; exact isUnit_one
    have := congrArg (L_bar⁻¹ *ᵥ ·) h0
    simpa [mulVec_mulVec, nonsing_inv_mul L_bar hunit] using this
  have hquad_A : ∀ x : Fin s → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin s, ((L_bar *ᵥ x) i) ^ 2 := by
    intro x
    have h : x ⬝ᵥ (A *ᵥ x) = (L_bar *ᵥ x) ⬝ᵥ (L_bar *ᵥ x) := by
      simp only [A, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [h]; simp [dotProduct, sq]
  have hquad_Y : ∀ x : Fin s → ℝ, x ⬝ᵥ (Y *ᵥ x) = ∑ i : Fin s, d i * ((L_bar *ᵥ x) i) ^ 2 := by
    intro x
    have h : x ⬝ᵥ (Y *ᵥ x) = (L_bar *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (L_bar *ᵥ x)) := by
      simp only [Y, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [h]; simp only [dotProduct, mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hA_posDef : A.PosDef := by
    refine posDef_of_symm_quad_pos (by simp [A, transpose_mul]) fun x hx => ?_
    have hLx_ne : L_bar *ᵥ x ≠ 0 := fun h0 => hx (hL_inj x h0)
    rw [hquad_A]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hLx_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hloewner_lo : ∀ x : Fin s → ℝ, (2 : ℝ) ^ (-m_y) * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (Y *ᵥ x) := by
    intro x; rw [hquad_Y, hquad_A, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd_lo i) (sq_nonneg _)
  have hloewner_hi : ∀ x : Fin s → ℝ, x ⬝ᵥ (Y *ᵥ x) ≤ (2 : ℝ) ^ M_y * (x ⬝ᵥ (A *ᵥ x)) := by
    intro x; rw [hquad_Y, hquad_A, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd_hi i) (sq_nonneg _)
  have hY_posDef : Y.PosDef := by
    have hYsym : Yᵀ = Y := by simp [Y, transpose_mul, Matrix.mul_assoc]
    refine posDef_of_symm_quad_pos hYsym fun x hx => ?_
    linarith [hloewner_lo x, mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-m_y))
      (posDef_quad_pos hA_posDef hx)]
  have hAdet : A.det = 1 := by simp [A, det_mul, det_transpose, hLdet]
  have hAtr : A.trace = frobNormSq L_bar := by
    simp [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, frobNormSq, sq]
    exact Finset.sum_comm
  exact det_max_of_posDef hrs Y A hY_posDef hA_posDef m_y M_y (frobNormSq L_bar)
    hloewner_lo hloewner_hi hAdet hAtr (babai_frob_norm_sq_le L_bar hdiag hlow hup) W₁ hdet_ne

/-- Exact `det_max` wrapper combining `abs_det_symm_add_I_posDef_ge` and `det_max_core_ineq`,
handling the block-form reduction output (`r = 0`, `1 ≤ r < s`, `r = s`). -/
theorem det_max_of_block_decomp {s r : ℕ} (_hrs : r ≤ s)
    (L_bar : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L_bar i i = 1)
    (hlow : ∀ i j, j < i → L_bar i j = 0)
    (hup : ∀ i j, i < j → |L_bar i j| ≤ 1 / 2)
    (d : Fin s → ℝ) (m_y M_y : ℝ)
    (hd_lo : ∀ i, (2 : ℝ) ^ (-m_y) ≤ d i)
    (hd_hi : ∀ i, d i ≤ (2 : ℝ) ^ M_y)
    (detY' : ℝ)
    (hcase :
      (r = 0 ∧ detY' ≤ (L_barᵀ * diagonal d * L_bar).det) ∨
      (r = s ∧ detY' ≤ ((L_barᵀ * diagonal d * L_bar).det)⁻¹) ∨
      (∃ (_hr1 : 1 ≤ r) (_hrlt : r < s)
         (W₁ : Matrix (Fin s) (Fin r) ℤ) (C11 : Matrix (Fin r) (Fin r) ℤ)
         (M : Matrix (Fin r) (Fin r) ℝ),
         (W₁ᵀ * W₁).det ≠ 0 ∧ C11.det ≠ 0 ∧ Mᵀ = M ∧
         let Y11 := (W₁.map Int.cast)ᵀ * (L_barᵀ * diagonal d * L_bar) * W₁.map Int.cast
         Y11.PosDef ∧
         detY' ≤ (L_barᵀ * diagonal d * L_bar).det /
           (((C11.det : ℝ) ^ 2) * ‖(M.map Complex.ofReal + Complex.I • Y11.map Complex.ofReal).det‖ ^ 2))) :
    detY' ≤
      if r = 0 then (2 : ℝ) ^ ((s : ℝ) * M_y)
      else if r = s then (2 : ℝ) ^ ((s : ℝ) * m_y)
      else (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
        ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) := by
  set Y := L_barᵀ * diagonal d * L_bar
  have hLdet : L_bar.det = 1 := det_unit_upper_tri L_bar hdiag hlow
  have hYdet : Y.det = ∏ i : Fin s, d i := by
    simp [Y, det_mul, det_transpose, det_diagonal, hLdet]
  have hd_pos : ∀ i : Fin s, 0 < d i := fun i =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo i)
  rcases hcase with ⟨hr0, h0⟩ | ⟨hreq, hs⟩ | ⟨hr1, hrlt, W₁, C11, M, hWne, hCne, hMsym, hY11_pd, hbd⟩
  · simp only [hr0, ↓reduceIte]
    calc
      detY' ≤ Y.det := h0
      _ = ∏ i : Fin s, d i := hYdet
      _ ≤ ∏ _i : Fin s, (2 : ℝ) ^ M_y :=
          real_prod_le_prod (fun i _ => (hd_pos i).le) (fun i _ => hd_hi i)
      _ = ((2 : ℝ) ^ M_y) ^ s := by simp
      _ = (2 : ℝ) ^ ((s : ℝ) * M_y) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ M_y) s,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  · by_cases hs0 : s = 0
    · have hr0 : r = 0 := by omega
      simp only [hr0, hs0, ↓reduceIte]
      have hdet1 : Y.det = 1 := by rw [hYdet]; simp [hs0]
      rw [hdet1, inv_one] at hs
      simpa using hs
    · simp only [hs0, hreq, ↓reduceIte]
      have hlo_prod : (2 : ℝ) ^ (-(s : ℝ) * m_y) ≤ Y.det := by
        rw [hYdet]
        calc
          (2 : ℝ) ^ (-(s : ℝ) * m_y) = ((2 : ℝ) ^ (-m_y)) ^ s := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-m_y)) s,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
          _ = ∏ _i : Fin s, (2 : ℝ) ^ (-m_y) := by simp
          _ ≤ ∏ i : Fin s, d i :=
              real_prod_le_prod (fun _ _ => Real.rpow_nonneg (by norm_num) _) (fun i _ => hd_lo i)
      calc
        detY' ≤ Y.det⁻¹ := hs
        _ ≤ ((2 : ℝ) ^ (-(s : ℝ) * m_y))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hlo_prod
        _ = (2 : ℝ) ^ ((s : ℝ) * m_y) := by
            rw [show -(s : ℝ) * m_y = -((s : ℝ) * m_y) by ring, Real.rpow_neg (by norm_num), inv_inv]
  · simp only [show r ≠ 0 by omega, show r ≠ s by omega, ↓reduceIte]
    set Y11 := (W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast
    have hC_ge_one : (1 : ℝ) ≤ (C11.det : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ C11.det ^ 2 := by
        have habs : (1 : ℤ) ≤ |C11.det| := Int.one_le_abs hCne
        nlinarith [sq_abs C11.det]
      exact_mod_cast this
    have hnorm_ge : Y11.det ≤ ‖(M.map Complex.ofReal + Complex.I • Y11.map Complex.ofReal).det‖ :=
      abs_det_symm_add_I_posDef_ge hMsym hY11_pd
    have hden_ge : Y11.det ^ 2 ≤
        ((C11.det : ℝ) ^ 2) * ‖(M.map Complex.ofReal + Complex.I • Y11.map Complex.ofReal).det‖ ^ 2 := by
      calc
        Y11.det ^ 2 = 1 * Y11.det ^ 2 := (one_mul _).symm
        _ ≤ ((C11.det : ℝ) ^ 2) *
            ‖(M.map Complex.ofReal + Complex.I • Y11.map Complex.ofReal).det‖ ^ 2 :=
            mul_le_mul hC_ge_one (pow_le_pow_left₀ hY11_pd.det_pos.le hnorm_ge 2)
              (pow_nonneg hY11_pd.det_pos.le 2) (by linarith)
    have hY_nn : 0 ≤ Y.det := by rw [hYdet]; exact Finset.prod_nonneg fun i _ => (hd_pos i).le
    calc
      detY' ≤ Y.det / (((C11.det : ℝ) ^ 2) *
                ‖(M.map Complex.ofReal + Complex.I • Y11.map Complex.ofReal).det‖ ^ 2) := hbd
      _ ≤ Y.det / Y11.det ^ 2 :=
          div_le_div_of_nonneg_left hY_nn (pow_pos hY11_pd.det_pos 2) hden_ge
      _ ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y) *
            ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) ^ (2 * (s - r)) :=
          det_max_core_ineq hr1 hrlt L_bar hdiag hlow hup d m_y M_y hd_lo hd_hi W₁ hWne

/-- `log₂` form of Theorem 1.1 matching
`max_{0 ≤ r ≤ s} [(s-r) M_y + r m_y + 2(s-r) log₂(s(s+7)/(8(s-r)))]`. -/
theorem log2_det_max_bound {s r : ℕ} (hr : 1 ≤ r) (hrs : r < s)
    (L_bar : Matrix (Fin s) (Fin s) ℝ)
    (hdiag : ∀ i, L_bar i i = 1)
    (hlow : ∀ i j, j < i → L_bar i j = 0)
    (hup : ∀ i j, i < j → |L_bar i j| ≤ 1 / 2)
    (d : Fin s → ℝ) (m_y M_y : ℝ)
    (hd_lo : ∀ i, (2 : ℝ) ^ (-m_y) ≤ d i)
    (hd_hi : ∀ i, d i ≤ (2 : ℝ) ^ M_y)
    (W₁ : Matrix (Fin s) (Fin r) ℤ) (hdet_ne : (W₁ᵀ * W₁).det ≠ 0) :
    let Y := L_barᵀ * diagonal d * L_bar
    Real.logb 2 (Y.det / (((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det) ^ 2) ≤
      ((s - r : ℕ) : ℝ) * M_y + (r : ℝ) * m_y +
        2 * ((s - r : ℕ) : ℝ) *
          Real.logb 2 ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) := by
  intro Y
  have hcore := det_max_core_ineq hr hrs L_bar hdiag hlow hup d m_y M_y hd_lo hd_hi W₁ hdet_ne
  have hLdet : L_bar.det = 1 := det_unit_upper_tri L_bar hdiag hlow
  have hYdet_pos : 0 < Y.det := by
    simp only [Y, det_mul, det_transpose, det_diagonal, hLdet, one_mul, mul_one]
    exact Finset.prod_pos fun i _ => lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo i)
  have hY11_ne : (((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det) ^ 2 ≠ 0 := by
    have hY_pd : Y.PosDef := by
      have hL_inj : ∀ x : Fin s → ℝ, L_bar *ᵥ x = 0 → x = 0 := by
        intro x h0
        have := congrArg (L_bar⁻¹ *ᵥ ·) h0
        simpa [mulVec_mulVec, nonsing_inv_mul L_bar (by rw [hLdet]; exact isUnit_one)] using this
      have hYsym : Yᵀ = Y := by simp [Y, transpose_mul, Matrix.mul_assoc]
      refine posDef_of_symm_quad_pos hYsym fun x hx => ?_
      have hLx_ne : L_bar *ᵥ x ≠ 0 := fun h0 => hx (hL_inj x h0)
      have hq : x ⬝ᵥ (Y *ᵥ x) = ∑ i : Fin s, d i * ((L_bar *ᵥ x) i) ^ 2 := by
        have h : x ⬝ᵥ (Y *ᵥ x) = (L_bar *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (L_bar *ᵥ x)) := by
          simp only [Y, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        rw [h]; simp only [dotProduct, mulVec_diagonal, sq]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hq]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hLx_ne
      exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo i))
        (sq_pos_of_ne_zero hi))
        (Finset.single_le_sum (fun j _ => mul_nonneg
          (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hd_lo j)).le (sq_nonneg _))
          (Finset.mem_univ i))
    have hge := det_gram_integer_sublattice_ge hrs.le hY_pd W₁ hdet_ne
    have hpos : 0 < ((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det :=
      lt_of_lt_of_le (Finset.prod_pos fun k _ => finEigs_pos_of_posDef hY_pd _) hge
    exact (pow_pos hpos 2).ne'
  have hlhs_pos : 0 < Y.det / (((W₁.map Int.cast)ᵀ * Y * W₁.map Int.cast).det) ^ 2 :=
    div_pos hYdet_pos (lt_of_le_of_ne (sq_nonneg _) hY11_ne.symm)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlhs_pos hcore
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hsr_pos : (0 : ℝ) < ((s - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < (s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ)) := by positivity
  rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (pow_pos hbase_pos _).ne',
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hlog
  push_cast at hlog
  linarith

end HKZSp2s
