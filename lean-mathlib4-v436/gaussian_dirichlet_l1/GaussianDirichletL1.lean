import Mathlib

/-!
# Gaussian–Dirichlet L¹ lower bound

Self-contained Lean 4 / Mathlib formalization of the Gaussian–Dirichlet L¹ bound:
Gaussian Fourier L¹ norm ≤ 1 (Poisson summation), the Dirichlet kernel L¹ lower
bound, and the resulting weight lower bound.
-/

open Complex Real MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace GaussianDirichletL1

/-! ## Core definitions -/

/-- The quadratic form `vᵀ Y v`. -/
def quadForm {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) : ℝ :=
  dotProduct v (Y.mulVec v)

/-- Complexification of a real matrix. -/
def toCMatrix {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Y.map Complex.ofReal

@[simp] lemma toCMatrix_apply {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    toCMatrix Y i j = (Y i j : ℂ) := rfl

/-- Complexified matrix-vector multiplication. -/
def mulVecC {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℂ) : Fin D → ℂ :=
  (toCMatrix M).mulVec v

/-- Complexification of `quadForm`. -/
def quadFormC {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℂ) : ℂ :=
  dotProduct v (mulVecC Y v)

/-- Pairing a real vector with a complex vector. -/
def dotRC {D : ℕ} (x : Fin D → ℝ) (ξ : Fin D → ℂ) : ℂ := ∑ i, (x i : ℂ) * ξ i

def gaussianAtom {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (c ξ : Fin D → ℝ)
    (z : Fin D → ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (quadForm Y (z - c) : ℂ) +
    2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (z - c) ξ : ℝ) : ℂ))

def gaussianFourierSeries {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (c ξ : Fin D → ℝ)
    (θ : Fin D → ℝ) : ℂ :=
  ∑' z : Fin D → ℤ, gaussianAtom Y c ξ (fun i => (z i : ℝ)) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))

def unitCube (D : ℕ) : Set (Fin D → ℝ) := Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1)

def dirichletKernel (B : ℕ) (θ : ℝ) : ℂ :=
  ∑ z ∈ Finset.range B, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))

def dirichletL1 (B : ℕ) : ℝ :=
  ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖dirichletKernel B θ‖

def boxIndicator {D : ℕ} (B : ℕ) (z : Fin D → ℤ) : ℂ :=
  if ∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ) then 1 else 0

def gaussianSuperposition {N D : ℕ} (w : Fin N → ℂ) (Y : Fin N → Matrix (Fin D) (Fin D) ℝ)
    (c ξ : Fin N → Fin D → ℝ) (z : Fin D → ℤ) : ℂ :=
  ∑ k : Fin N, w k * gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))

/-! ## Basic quadratic form lemmas -/

lemma quadFormC_ofReal {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    quadFormC Y (fun i => (v i : ℂ)) = (quadForm Y v : ℂ) := by
  simp only [quadFormC, quadForm, mulVecC, toCMatrix, Matrix.mulVec_apply, dotProduct]
  push_cast
  rfl

lemma quadForm_sub {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.IsHermitian)
    (x c : Fin D → ℝ) :
    quadForm Y (x - c) = quadForm Y x - 2 * dotProduct x (Y.mulVec c) + quadForm Y c := by
  have hsymm : ∀ i j, Y i j = Y j i := fun i j => by
    have := hY.apply i j
    simpa using this.symm
  have h1 : dotProduct c (Y.mulVec x) = dotProduct x (Y.mulVec c) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hsymm i j]
    ring
  calc quadForm Y (x - c)
      = dotProduct (x - c) (Y.mulVec x - Y.mulVec c) := by
          rw [quadForm, Matrix.mulVec_sub]
    _ = dotProduct x (Y.mulVec x) - dotProduct x (Y.mulVec c) -
          dotProduct c (Y.mulVec x) + dotProduct c (Y.mulVec c) := by
          simp only [sub_dotProduct, dotProduct_sub]
          ring
    _ = quadForm Y x - 2 * dotProduct x (Y.mulVec c) + quadForm Y c := by
          rw [h1]
          simp only [quadForm]
          ring

lemma dotProduct_mulVec_transpose_real {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (y z : Fin D → ℝ) :
    dotProduct (M.mulVec y) z = dotProduct y (M.transpose.mulVec z) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc ∑ i, (∑ j, M i j * y j) * z i
      = ∑ i, ∑ j, (M i j * y j) * z i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
    _ = ∑ j, ∑ i, (M i j * y j) * z i := Finset.sum_comm
    _ = ∑ j, y j * ∑ i, M i j * z i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring

lemma dotProduct_mulVec_transpose {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ)
    (y z : Fin D → ℂ) :
    dotProduct (M.mulVec y) z = dotProduct y (M.transpose.mulVec z) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc ∑ i, (∑ j, M i j * y j) * z i
      = ∑ i, ∑ j, (M i j * y j) * z i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
    _ = ∑ j, ∑ i, (M i j * y j) * z i := Finset.sum_comm
    _ = ∑ j, y j * ∑ i, M i j * z i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring

/-! ## Spectral decomposition of positive definite real matrices -/

lemma spectral_decomp {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef) :
    Y = (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) *
        Matrix.diagonal (fun i => (hY.isHermitian.eigenvalues i : ℝ)) *
        star (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) := by
  simpa [Unitary.conjStarAlgAut_apply] using hY.isHermitian.spectral_theorem

lemma star_eq_transpose {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    star M = M.transpose := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma unitary_mul_star {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef) :
    (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) *
      star (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) = 1 :=
  (Matrix.mem_unitaryGroup_iff).mp hY.isHermitian.eigenvectorUnitary.2

lemma star_mul_unitary {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef) :
    star (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) *
      (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp hY.isHermitian.eigenvectorUnitary.2

lemma det_eq_prod_eigenvalues {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef) :
    Y.det = ∏ i, hY.isHermitian.eigenvalues i := by
  set u : Matrix (Fin D) (Fin D) ℝ := ↑hY.isHermitian.eigenvectorUnitary
  set V : Matrix (Fin D) (Fin D) ℝ := star u
  set lam : Fin D → ℝ := hY.isHermitian.eigenvalues
  have hUV : u * V = 1 := unitary_mul_star Y hY
  have hdet : u.det * V.det = 1 := by
    have := congrArg Matrix.det hUV
    simpa [Matrix.det_mul] using this
  have hspec : Y = u * Matrix.diagonal lam * V := spectral_decomp Y hY
  have hdetEq : Y.det = (u * Matrix.diagonal lam * V).det := congrArg Matrix.det hspec
  rw [hdetEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc u.det * (∏ i, lam i) * V.det
      = (u.det * V.det) * (∏ i, lam i) := by ring
    _ = 1 * (∏ i, lam i) := by rw [hdet]
    _ = ∏ i, lam i := by rw [one_mul]

lemma quadForm_unitary_mul {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef)
    (y : Fin D → ℝ) :
    quadForm Y ((↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ).mulVec y) =
      ∑ i, hY.isHermitian.eigenvalues i * (y i) ^ 2 := by
  set u : Matrix (Fin D) (Fin D) ℝ := ↑hY.isHermitian.eigenvectorUnitary
  set V : Matrix (Fin D) (Fin D) ℝ := star u
  set lam : Fin D → ℝ := hY.isHermitian.eigenvalues
  have hspec : Y = u * Matrix.diagonal lam * V := spectral_decomp Y hY
  have hVu : V * u = 1 := star_mul_unitary Y hY
  have hVt : V = u.transpose := by
    simp [V, star_eq_transpose]
  have hmul : Y.mulVec (u.mulVec y) = u.mulVec ((Matrix.diagonal lam).mulVec y) := by
    rw [hspec]
    calc (u * Matrix.diagonal lam * V).mulVec (u.mulVec y)
        = ((u * Matrix.diagonal lam * V) * u).mulVec y := by
            rw [Matrix.mulVec_mulVec]
      _ = (u * Matrix.diagonal lam * (V * u)).mulVec y := by
            rw [Matrix.mul_assoc (u * Matrix.diagonal lam) V u]
      _ = (u * Matrix.diagonal lam).mulVec y := by rw [hVu, Matrix.mul_one]
      _ = u.mulVec ((Matrix.diagonal lam).mulVec y) :=
            (Matrix.mulVec_mulVec y u (Matrix.diagonal lam)).symm
  have hdot : dotProduct (u.mulVec y) (u.mulVec ((Matrix.diagonal lam).mulVec y)) =
      dotProduct y ((Matrix.diagonal lam).mulVec y) := by
    have h := dotProduct_mulVec_transpose_real u y
      (u.mulVec ((Matrix.diagonal lam).mulVec y))
    rw [h]
    have htu : u.transpose = V := hVt.symm
    rw [htu]
    rw [Matrix.mulVec_mulVec, hVu, Matrix.one_mulVec]
  rw [quadForm, hmul, hdot]
  simp only [Matrix.mulVec_diagonal, dotProduct, sq]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ## Complex matrix casts -/

lemma toCMatrix_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℝ) :
    toCMatrix (A * B) = toCMatrix A * toCMatrix B := by
  ext i j
  simp [toCMatrix, Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]

lemma toCMatrix_one {D : ℕ} :
    toCMatrix (1 : Matrix (Fin D) (Fin D) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [toCMatrix, Matrix.map_apply, Matrix.one_apply, h]

lemma toCMatrix_diagonal {D : ℕ} (d : Fin D → ℝ) :
    toCMatrix (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [toCMatrix, Matrix.map_apply, h]

lemma toCMatrix_transpose {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    toCMatrix A.transpose = (toCMatrix A).transpose := by
  ext i j
  simp [toCMatrix, Matrix.map_apply]

lemma continuous_finset_sum_apply {ι X E : Type*} [Fintype ι] [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X => (0 : E))
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma mulVecC_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℂ) :
    mulVecC (A * B) v = mulVecC A (mulVecC B v) := by
  simp only [mulVecC, toCMatrix_mul]
  exact (Matrix.mulVec_mulVec v (toCMatrix A) (toCMatrix B)).symm

/-! ## Spectral identity for the inverse -/

lemma diag_mul_inv_diag {D : ℕ} (lam : Fin D → ℝ) (hpos : ∀ i, 0 < lam i) :
    Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i => lam i * (lam i)⁻¹) = fun _ : Fin D => (1 : ℝ) := by
    funext i
    exact mul_inv_cancel₀ (ne_of_gt (hpos i))
  rw [hfun, Matrix.diagonal_one]

lemma inv_eq_spectral {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef) :
    Y⁻¹ = (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) *
        Matrix.diagonal (fun i => (hY.isHermitian.eigenvalues i)⁻¹) *
        star (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) := by
  set u : Matrix (Fin D) (Fin D) ℝ := ↑hY.isHermitian.eigenvectorUnitary
  set V : Matrix (Fin D) (Fin D) ℝ := star u
  set lam : Fin D → ℝ := hY.isHermitian.eigenvalues
  have hspec : Y = u * Matrix.diagonal lam * V := spectral_decomp Y hY
  have hVu : V * u = 1 := star_mul_unitary Y hY
  have huV : u * V = 1 := unitary_mul_star Y hY
  have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹) = 1 :=
    diag_mul_inv_diag lam hY.eigenvalues_pos
  apply Matrix.inv_eq_right_inv
  calc Y * (u * Matrix.diagonal (fun i => (lam i)⁻¹) * V)
      = (u * Matrix.diagonal lam * V) * (u * Matrix.diagonal (fun i => (lam i)⁻¹) * V) := by
          rw [hspec]
    _ = u * (Matrix.diagonal lam * (V * u) * Matrix.diagonal (fun i => (lam i)⁻¹)) * V := by
          noncomm_ring
    _ = u * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * V := by
          rw [hVu, Matrix.mul_one]
    _ = u * V := by rw [hdiag, Matrix.mul_one]
    _ = 1 := huV

lemma quadFormC_inv_eq {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef)
    (ξ : Fin D → ℂ) :
    quadFormC Y⁻¹ ξ =
      ∑ i, ((mulVecC (star (↑hY.isHermitian.eigenvectorUnitary :
          Matrix (Fin D) (Fin D) ℝ)) ξ) i) ^ 2 /
        (hY.isHermitian.eigenvalues i : ℂ) := by
  set u : Matrix (Fin D) (Fin D) ℝ := ↑hY.isHermitian.eigenvectorUnitary
  set V : Matrix (Fin D) (Fin D) ℝ := star u
  set lam : Fin D → ℝ := hY.isHermitian.eigenvalues
  have hlam : ∀ i, (lam i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast ne_of_gt (hY.eigenvalues_pos i)
  have hVt : u.transpose = V := by
    simp [V, star_eq_transpose]
  have hinv : Y⁻¹ = u * Matrix.diagonal (fun i => (lam i)⁻¹) * V := inv_eq_spectral Y hY
  let c : Fin D → ℂ := mulVecC V ξ
  have hdiagvec : ∀ w : Fin D → ℂ,
      mulVecC (Matrix.diagonal (fun i => (lam i)⁻¹)) w =
        fun i => (lam i : ℂ)⁻¹ * w i := by
    intro w
    funext i
    simp [mulVecC, toCMatrix_diagonal, Matrix.mulVec_diagonal, Complex.ofReal_inv]
  have hmulv : mulVecC Y⁻¹ ξ = mulVecC u (fun i => (lam i : ℂ)⁻¹ * c i) := by
    calc mulVecC Y⁻¹ ξ
        = mulVecC (u * Matrix.diagonal (fun i => (lam i)⁻¹) * V) ξ := by rw [hinv]
      _ = mulVecC (u * Matrix.diagonal (fun i => (lam i)⁻¹)) (mulVecC V ξ) := by
            rw [mulVecC_mul]
      _ = mulVecC u (mulVecC (Matrix.diagonal (fun i => (lam i)⁻¹)) (mulVecC V ξ)) := by
            rw [mulVecC_mul]
      _ = mulVecC u (fun i => (lam i : ℂ)⁻¹ * c i) := by
            rw [hdiagvec]
  have hdot : dotProduct ξ (mulVecC u (fun i => (lam i : ℂ)⁻¹ * c i)) =
      dotProduct (fun i => (lam i : ℂ)⁻¹ * c i) c := by
    change dotProduct ξ ((toCMatrix u).mulVec (fun i => (lam i : ℂ)⁻¹ * c i)) = _
    calc dotProduct ξ ((toCMatrix u).mulVec (fun i => (lam i : ℂ)⁻¹ * c i))
        = dotProduct ((toCMatrix u).mulVec (fun i => (lam i : ℂ)⁻¹ * c i)) ξ :=
            dotProduct_comm _ _
      _ = dotProduct (fun i => (lam i : ℂ)⁻¹ * c i) ((toCMatrix u).transpose.mulVec ξ) :=
            dotProduct_mulVec_transpose _ _ _
      _ = dotProduct (fun i => (lam i : ℂ)⁻¹ * c i) c := by
            rw [← toCMatrix_transpose, hVt]
            rfl
  rw [quadFormC, hmulv, hdot]
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hlam i]
  rfl

/-! ## Change of variables for orthogonal matrices -/

lemma abs_det_eq_one_of_mul_star {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (hM : M * star M = 1) : |M.det| = 1 := by
  have h1 : M.det * (star M).det = 1 := by
    have := congrArg Matrix.det hM
    simpa [Matrix.det_mul] using this
  have h2 : (star M).det = M.det := by
    rw [star_eq_transpose]
    exact Matrix.det_transpose M
  have h3 : M.det * M.det = 1 := by
    have h1' := h1
    rw [h2] at h1'
    exact h1'
  have h4 : |M.det| * |M.det| = 1 := by
    rw [← abs_mul, h3, abs_one]
  nlinarith [abs_nonneg M.det]

lemma det_ne_zero_of_mul_star {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (hM : M * star M = 1) : M.det ≠ 0 := by
  intro h
  have h2 := abs_det_eq_one_of_mul_star M hM
  rw [h, abs_zero] at h2
  norm_num at h2

lemma integral_comp_mulVec_eq_of_mul_star {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (hM : M * star M = 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin D → ℝ) → E} (hf : Continuous f) :
    ∫ x : Fin D → ℝ, f (M.mulVec x) = ∫ y : Fin D → ℝ, f y := by
  have hdet_ne : M.det ≠ 0 := det_ne_zero_of_mul_star M hM
  have habs : |M.det| = 1 := abs_det_eq_one_of_mul_star M hM
  have habs_inv : |M.det⁻¹| = 1 := by
    rw [abs_inv, habs]
    norm_num
  have hmap : Measure.map (Matrix.toLin' M) (volume : Measure (Fin D → ℝ)) = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, habs_inv]
    simp
  have hcont : Continuous (Matrix.toLin' M) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toLin' M)
  have h1 : ∫ y : Fin D → ℝ, f y = ∫ x : Fin D → ℝ, f (Matrix.toLin' M x) := by
    have h := MeasureTheory.integral_map_of_stronglyMeasurable
      (μ := (volume : Measure (Fin D → ℝ))) hcont.measurable hf.stronglyMeasurable
    rw [hmap] at h
    exact h
  calc ∫ x : Fin D → ℝ, f (M.mulVec x)
      = ∫ x : Fin D → ℝ, f (Matrix.toLin' M x) := by
          simp [Matrix.toLin'_apply]
    _ = ∫ y : Fin D → ℝ, f y := h1.symm

/-! ## Centered complex-frequency Gaussian integral -/

lemma dotRC_unitary_mul {D : ℕ} (u V : Matrix (Fin D) (Fin D) ℝ)
    (hVt : u.transpose = V) (y : Fin D → ℝ) (ξ : Fin D → ℂ) :
    dotRC (u.mulVec y) ξ = dotProduct (fun i => (y i : ℂ)) (mulVecC V ξ) := by
  have h1 : dotRC (u.mulVec y) ξ = dotProduct (mulVecC u (fun i => (y i : ℂ))) ξ := by
    simp [dotRC, mulVecC, toCMatrix, Matrix.mulVec_apply, dotProduct, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [h1]
  rw [show mulVecC u (fun i => (y i : ℂ)) = (toCMatrix u).mulVec (fun i => (y i : ℂ)) from rfl]
  rw [dotProduct_mulVec_transpose]
  rw [← toCMatrix_transpose, hVt]
  rfl

lemma cpow_half_div_pi_mul {a : ℝ} (ha : 0 < a) :
    ((Real.pi : ℂ) / ((Real.pi : ℂ) * (a : ℂ))) ^ (1 / 2 : ℂ) =
      (((Real.sqrt a)⁻¹ : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have h1 : (Real.pi : ℂ) / ((Real.pi : ℂ) * (a : ℂ)) = ((a⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    field_simp
  rw [h1]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, ← Complex.ofReal_cpow (inv_nonneg.mpr ha.le) (1 / 2)]
  congr 1
  rw [Real.inv_rpow ha.le (1 / 2), ← Real.sqrt_eq_rpow]

lemma gaussian_fourier_exp_arg (w : ℂ) {a : ℝ} (ha : 0 < a) :
    ((-2 * (Real.pi : ℂ) * Complex.I) * w) ^ 2 / (4 * ((Real.pi : ℂ) * (a : ℂ)))
      = -(Real.pi : ℂ) * w ^ 2 / (a : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp
  ring_nf
  rw [hI2]
  ring

lemma quadFormC_inv_eq_of_spectral {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (u V : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ)
    (hspec : Y = u * Matrix.diagonal lam * V)
    (huV : u * V = 1) (hVu : V * u = 1) (hVt : u.transpose = V)
    (hpos : ∀ i, 0 < lam i) (ξ : Fin D → ℂ) :
    quadFormC Y⁻¹ ξ = ∑ i, (mulVecC V ξ i) ^ 2 / (lam i : ℂ) := by
  have hlam : ∀ i, (lam i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast ne_of_gt (hpos i)
  have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹) = 1 :=
    diag_mul_inv_diag lam hpos
  have hinv : Y⁻¹ = u * Matrix.diagonal (fun i => (lam i)⁻¹) * V := by
    apply Matrix.inv_eq_right_inv
    calc Y * (u * Matrix.diagonal (fun i => (lam i)⁻¹) * V)
        = (u * Matrix.diagonal lam * V) * (u * Matrix.diagonal (fun i => (lam i)⁻¹) * V) := by
            rw [hspec]
      _ = u * (Matrix.diagonal lam * (V * u) * Matrix.diagonal (fun i => (lam i)⁻¹)) * V := by
            noncomm_ring
      _ = u * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * V := by
            rw [hVu, Matrix.mul_one]
      _ = u * V := by rw [hdiag, Matrix.mul_one]
      _ = 1 := huV
  let c : Fin D → ℂ := mulVecC V ξ
  have hdiagvec : ∀ w : Fin D → ℂ,
      mulVecC (Matrix.diagonal (fun i => (lam i)⁻¹)) w =
        fun i => (lam i : ℂ)⁻¹ * w i := by
    intro w
    funext i
    simp [mulVecC, toCMatrix_diagonal, Matrix.mulVec_diagonal, Complex.ofReal_inv]
  have hmulv : mulVecC Y⁻¹ ξ = mulVecC u (fun i => (lam i : ℂ)⁻¹ * c i) := by
    calc mulVecC Y⁻¹ ξ
        = mulVecC (u * Matrix.diagonal (fun i => (lam i)⁻¹) * V) ξ := by rw [hinv]
      _ = mulVecC (u * Matrix.diagonal (fun i => (lam i)⁻¹)) (mulVecC V ξ) := by
            rw [mulVecC_mul]
      _ = mulVecC u (mulVecC (Matrix.diagonal (fun i => (lam i)⁻¹)) (mulVecC V ξ)) := by
            rw [mulVecC_mul]
      _ = mulVecC u (fun i => (lam i : ℂ)⁻¹ * c i) := by rw [hdiagvec]
  have hdot : dotProduct ξ (mulVecC u (fun i => (lam i : ℂ)⁻¹ * c i)) =
      dotProduct (fun i => (lam i : ℂ)⁻¹ * c i) c := by
    change dotProduct ξ ((toCMatrix u).mulVec (fun i => (lam i : ℂ)⁻¹ * c i)) = _
    calc dotProduct ξ ((toCMatrix u).mulVec (fun i => (lam i : ℂ)⁻¹ * c i))
        = dotProduct ((toCMatrix u).mulVec (fun i => (lam i : ℂ)⁻¹ * c i)) ξ :=
            dotProduct_comm _ _
      _ = dotProduct (fun i => (lam i : ℂ)⁻¹ * c i) ((toCMatrix u).transpose.mulVec ξ) :=
            dotProduct_mulVec_transpose _ _ _
      _ = dotProduct (fun i => (lam i : ℂ)⁻¹ * c i) c := by
            rw [← toCMatrix_transpose, hVt]
            rfl
  rw [quadFormC, hmulv, hdot]
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hlam i]
  rfl

lemma det_eq_prod_of_spectral {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (u V : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ)
    (hspec : Y = u * Matrix.diagonal lam * V) (huV : u * V = 1) :
    Y.det = ∏ i, lam i := by
  have hdet : u.det * V.det = 1 := by
    have h := congrArg Matrix.det huV
    simpa [Matrix.det_mul] using h
  have hdetEq : Y.det = (u * Matrix.diagonal lam * V).det := congrArg Matrix.det hspec
  rw [hdetEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc u.det * (∏ i, lam i) * V.det
      = (u.det * V.det) * (∏ i, lam i) := by ring
    _ = 1 * (∏ i, lam i) := by rw [hdet]
    _ = ∏ i, lam i := by rw [one_mul]

lemma integral_cexp_quadForm_aux {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (u V : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ)
    (hspec : Y = u * Matrix.diagonal lam * V)
    (huV : u * V = 1) (hVu : V * u = 1) (hVt : u.transpose = V)
    (hus : u * star u = 1) (hpos : ∀ i, 0 < lam i)
    (hq : ∀ y : Fin D → ℝ, quadForm Y (u.mulVec y) = ∑ i, lam i * (y i) ^ 2)
    (ξ : Fin D → ℂ) :
    ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * dotRC y ξ)
      = ((Real.sqrt Y.det : ℂ)⁻¹) * Complex.exp (-(Real.pi : ℂ) * quadFormC Y⁻¹ ξ) := by
  have hqi := quadFormC_inv_eq_of_spectral Y u V lam hspec huV hVu hVt hpos ξ
  have hdetprod : Y.det = ∏ i, lam i := det_eq_prod_of_spectral Y u V lam hspec huV
  have hcont_mulVec : Continuous (fun y : Fin D → ℝ => Y.mulVec y) := by
    apply continuous_pi
    intro i
    have h := Continuous.dotProduct
      (A := fun _ : Fin D → ℝ => fun j => Y i j)
      (B := fun y : Fin D → ℝ => y) continuous_const continuous_id
    simpa [Matrix.mulVec_apply, Matrix.row] using h
  have hcont_quad : Continuous (fun y : Fin D → ℝ => quadForm Y y) := by
    unfold quadForm
    exact Continuous.dotProduct continuous_id hcont_mulVec
  have hcont_dot : Continuous (fun y : Fin D → ℝ => dotRC y ξ) := by
    have hA : Continuous (fun y : Fin D → ℝ => fun i => (y i : ℂ)) :=
      continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply i))
    unfold dotRC
    exact Continuous.dotProduct hA continuous_const
  have hcont : Continuous (fun y : Fin D → ℝ =>
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * dotRC y ξ)) := by
    refine Complex.continuous_exp.comp ?_
    exact (Continuous.mul continuous_const (Complex.continuous_ofReal.comp hcont_quad)).sub
      (Continuous.mul (Continuous.mul continuous_const continuous_const) hcont_dot)
  have hchange : ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * dotRC y ξ)
      = ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y (u.mulVec y) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * dotRC (u.mulVec y) ξ) :=
    (integral_comp_mulVec_eq_of_mul_star u hus hcont).symm
  have hstep : ∀ y : Fin D → ℝ,
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y (u.mulVec y) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * dotRC (u.mulVec y) ξ)
      = Complex.exp (-∑ i, ((Real.pi : ℂ) * (lam i : ℂ)) * (y i : ℂ) ^ 2
          + ∑ i, ((-2 * (Real.pi : ℂ) * Complex.I) * (mulVecC V ξ) i) * (y i : ℂ)) := by
    intro y
    apply congrArg Complex.exp
    rw [hq y, dotRC_unitary_mul u V hVt y ξ]
    simp only [dotProduct]
    have hcastq : ((∑ i, lam i * (y i) ^ 2 : ℝ) : ℂ) =
        ∑ i, (lam i : ℂ) * (y i : ℂ) ^ 2 := by
      push_cast
      rfl
    rw [hcastq]
    have hL : -(Real.pi : ℂ) * (∑ i, (lam i : ℂ) * (y i : ℂ) ^ 2) -
          2 * (Real.pi : ℂ) * Complex.I * (∑ i, (y i : ℂ) * (mulVecC V ξ) i)
        = ∑ i, (-(Real.pi : ℂ) * ((lam i : ℂ) * (y i : ℂ) ^ 2) -
            (2 * (Real.pi : ℂ) * Complex.I) * ((y i : ℂ) * (mulVecC V ξ) i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hR : -∑ i, ((Real.pi : ℂ) * (lam i : ℂ)) * (y i : ℂ) ^ 2
            + ∑ i, ((-2 * (Real.pi : ℂ) * Complex.I) * (mulVecC V ξ) i) * (y i : ℂ)
        = ∑ i, (-(((Real.pi : ℂ) * (lam i : ℂ)) * (y i : ℂ) ^ 2) +
            ((-2 * (Real.pi : ℂ) * Complex.I) * (mulVecC V ξ) i) * (y i : ℂ)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [hL, hR]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hb : ∀ i, 0 < (((Real.pi : ℂ) * (lam i : ℂ))).re := by
    intro i
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos Real.pi_pos (hpos i)
  have hgf := GaussianFourier.integral_cexp_neg_sum_mul_add
    (b := fun i => (Real.pi : ℂ) * (lam i : ℂ))
    (c := fun i => (-2 * (Real.pi : ℂ) * Complex.I) * (mulVecC V ξ) i) hb
  have hterm : ∀ i, ((Real.pi : ℂ) / ((Real.pi : ℂ) * (lam i : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp ((((-2 * (Real.pi : ℂ) * Complex.I) * (mulVecC V ξ) i) ^ 2) /
          (4 * ((Real.pi : ℂ) * (lam i : ℂ))))
      = ((Real.sqrt (lam i) : ℂ)⁻¹) *
        Complex.exp (-(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ)) := by
    intro i
    rw [cpow_half_div_pi_mul (hpos i), Complex.ofReal_inv]
    rw [gaussian_fourier_exp_arg (mulVecC V ξ i) (hpos i)]
  have hprod1 : ∏ i, ((Real.sqrt (lam i) : ℂ)⁻¹) = ((Real.sqrt Y.det : ℂ)⁻¹) := by
    have hlamprod : (∏ i, Real.sqrt (lam i)) = Real.sqrt Y.det := by
      rw [← Real.sqrt_prod Finset.univ (fun i _ => (hpos i).le)]
      rw [hdetprod]
    calc ∏ i, ((Real.sqrt (lam i) : ℂ)⁻¹)
        = ∏ i, (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) := by
            simp [Complex.ofReal_inv]
      _ = (((∏ i, Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_prod, Finset.prod_inv_distrib]
      _ = (((Real.sqrt Y.det)⁻¹ : ℝ) : ℂ) := by rw [hlamprod]
      _ = ((Real.sqrt Y.det : ℂ)⁻¹) := by rw [Complex.ofReal_inv]
  have hprod2 : (∑ i, -(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ))
      = -(Real.pi : ℂ) * quadFormC Y⁻¹ ξ := by
    rw [hqi]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hprod : ∏ i, ((Real.sqrt (lam i) : ℂ)⁻¹) *
        Complex.exp (-(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ))
      = ((Real.sqrt Y.det : ℂ)⁻¹) * Complex.exp (-(Real.pi : ℂ) * quadFormC Y⁻¹ ξ) := by
    calc ∏ i, ((Real.sqrt (lam i) : ℂ)⁻¹) *
          Complex.exp (-(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ))
        = (∏ i, ((Real.sqrt (lam i) : ℂ)⁻¹)) *
            (∏ i, Complex.exp (-(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ))) :=
            Finset.prod_mul_distrib
      _ = (∏ i, ((Real.sqrt (lam i) : ℂ)⁻¹)) *
            Complex.exp (∑ i, -(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ)) := by
            rw [← Complex.exp_sum]
      _ = ((Real.sqrt Y.det : ℂ)⁻¹) *
            Complex.exp (∑ i, -(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ)) := by
            rw [hprod1]
      _ = ((Real.sqrt Y.det : ℂ)⁻¹) * Complex.exp (-(Real.pi : ℂ) * quadFormC Y⁻¹ ξ) := by
            rw [hprod2]
  calc ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * dotRC y ξ)
      = ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y (u.mulVec y) : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * dotRC (u.mulVec y) ξ) := hchange
    _ = ∫ y : Fin D → ℝ, Complex.exp (-∑ i, ((Real.pi : ℂ) * (lam i : ℂ)) * (y i : ℂ) ^ 2
          + ∑ i, ((-2 * (Real.pi : ℂ) * Complex.I) * (mulVecC V ξ) i) * (y i : ℂ)) := by
          simp_rw [hstep]
    _ = ∏ i, ((Real.pi : ℂ) / ((Real.pi : ℂ) * (lam i : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp ((((-2 * (Real.pi : ℂ) * Complex.I) * (mulVecC V ξ) i) ^ 2) /
            (4 * ((Real.pi : ℂ) * (lam i : ℂ)))) := hgf
    _ = ∏ i, ((Real.sqrt (lam i) : ℂ)⁻¹) *
          Complex.exp (-(Real.pi : ℂ) * ((mulVecC V ξ) i) ^ 2 / (lam i : ℂ)) := by
          apply Finset.prod_congr rfl
          intro i _
          exact hterm i
    _ = ((Real.sqrt Y.det : ℂ)⁻¹) * Complex.exp (-(Real.pi : ℂ) * quadFormC Y⁻¹ ξ) := hprod

lemma integral_cexp_quadForm_complex {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (ξ : Fin D → ℂ) :
    ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * dotRC y ξ)
      = ((Real.sqrt Y.det : ℂ)⁻¹) * Complex.exp (-(Real.pi : ℂ) * quadFormC Y⁻¹ ξ) := by
  have hspec := spectral_decomp Y hY
  have huV := unitary_mul_star Y hY
  have hVu := star_mul_unitary Y hY
  have hVt : (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ).transpose =
      star (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) := by
    simp [star_eq_transpose]
  refine integral_cexp_quadForm_aux Y
    (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
    (star (↑hY.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ))
    hY.isHermitian.eigenvalues ?_ huV hVu hVt huV ?_ ?_ ξ
  · exact hspec
  · exact hY.eigenvalues_pos
  · intro y
    exact quadForm_unitary_mul Y hY y

lemma dotRC_ofReal {D : ℕ} (v η : Fin D → ℝ) :
    dotRC v (fun i => (η i : ℂ)) = ((dotProduct v η : ℝ) : ℂ) := by
  simp [dotRC, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

lemma dotProduct_add_right_real {D : ℕ} (v a b : Fin D → ℝ) :
    dotProduct v (a + b) = dotProduct v a + dotProduct v b := by
  simp [dotProduct, mul_add, Finset.sum_add_distrib]

lemma dotProduct_add_left_real {D : ℕ} (a b v : Fin D → ℝ) :
    dotProduct (a + b) v = dotProduct a v + dotProduct b v := by
  simp [dotProduct, add_mul, Finset.sum_add_distrib]

lemma gaussian_fourier_integral_posDef {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c η m : Fin D → ℝ) :
    ∫ x : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x m : ℝ) : ℂ))
      = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c m : ℝ) : ℂ)) *
          ((Real.sqrt Y.det : ℂ)⁻¹ *
            Complex.exp (-(Real.pi : ℂ) * (quadForm Y⁻¹ (m + η) : ℂ))) := by
  let F : (Fin D → ℝ) → ℂ := fun x =>
    Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x m : ℝ) : ℂ))
  change ∫ x : Fin D → ℝ, F x = _
  have hF : ∀ y : Fin D → ℝ, F (y + c) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c m : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I *
            dotRC y (fun i => ((η i + m i : ℝ) : ℂ))) := by
    intro y
    dsimp only [F]
    have hsub : y + c - c = y := by abel
    have hdotc : dotProduct (y + c) m = dotProduct y m + dotProduct c m :=
      dotProduct_add_left_real y c m
    have hmadd : dotProduct y (η + m) = dotProduct y η + dotProduct y m :=
      dotProduct_add_right_real y η m
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    rw [hsub, hdotc, dotRC_ofReal]
    have hfun : (fun i : Fin D => η i + m i) = η + m := rfl
    rw [hfun, hmadd]
    push_cast
    ring
  have hmain : ∫ x : Fin D → ℝ, F x = ∫ y : Fin D → ℝ, F (y + c) :=
    (integral_add_right_eq_self F c).symm
  have hstep : ∫ y : Fin D → ℝ, F (y + c) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c m : ℝ) : ℂ)) *
        ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I *
            dotRC y (fun i => ((η i + m i : ℝ) : ℂ))) := by
    simp_rw [hF]
    exact MeasureTheory.integral_const_mul _ _
  have hint := integral_cexp_quadForm_complex Y hY (fun i => ((η i + m i : ℝ) : ℂ))
  have hcastfun : (fun i => ((η i + m i : ℝ) : ℂ)) =
      fun i => (((m + η) i : ℝ) : ℂ) := by
    funext i
    simp [add_comm]
  have hint' : (∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I *
          dotRC y (fun i => ((η i + m i : ℝ) : ℂ))))
      = (Real.sqrt Y.det : ℂ)⁻¹ *
          Complex.exp (-(Real.pi : ℂ) * (quadForm Y⁻¹ (m + η) : ℂ)) := by
    rw [hint, hcastfun, quadFormC_ofReal]
  calc ∫ x : Fin D → ℝ, F x
      = ∫ y : Fin D → ℝ, F (y + c) := hmain
    _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c m : ℝ) : ℂ)) *
          ∫ y : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm Y y : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I *
              dotRC y (fun i => ((η i + m i : ℝ) : ℂ))) := hstep
    _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c m : ℝ) : ℂ)) *
          ((Real.sqrt Y.det : ℂ)⁻¹ *
            Complex.exp (-(Real.pi : ℂ) * (quadForm Y⁻¹ (m + η) : ℂ))) := by
          rw [hint']

/-! ## Part B: Dirichlet kernel L¹ lower bound -/

lemma dirichletKernel_eq_geom (B : ℕ) (θ : ℝ) :
    dirichletKernel B θ =
      ∑ z ∈ Finset.range B,
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) ^ z := by
  unfold dirichletKernel
  apply Finset.sum_congr rfl
  intro z _
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma norm_exp_neg_two_pi_I_mul_sub_one (x : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (-2 * Real.pi * x)
  have harg : Complex.I * ((-2 * Real.pi * x : ℝ) : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := by
    push_cast
    ring
  rw [harg] at h
  have hsin : |2 * Real.sin ((-2 * Real.pi * x) / 2)| = 2 * |Real.sin (Real.pi * x)| := by
    have hdiv : (-2 * Real.pi * x) / 2 = -(Real.pi * x) := by ring
    rw [hdiv, Real.sin_neg, abs_mul, abs_neg]
    norm_num
  have hnorm : ‖2 * Real.sin ((-2 * Real.pi * x) / 2)‖ =
      |2 * Real.sin ((-2 * Real.pi * x) / 2)| := Real.norm_eq_abs _
  rw [hnorm, hsin] at h
  exact h

theorem norm_dirichletKernel_eq_abs_sin_div {B : ℕ} {θ : ℝ}
    (h : Real.sin (Real.pi * θ) ≠ 0) :
    ‖dirichletKernel B θ‖ =
      |Real.sin (Real.pi * (B : ℝ) * θ) / Real.sin (Real.pi * θ)| := by
  set q : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  have hsum : dirichletKernel B θ = ∑ z ∈ Finset.range B, q ^ z :=
    dirichletKernel_eq_geom B θ
  have hqnorm : ‖q - 1‖ = 2 * |Real.sin (Real.pi * θ)| :=
    norm_exp_neg_two_pi_I_mul_sub_one θ
  have hq1 : q ≠ 1 := by
    intro hq
    have hzero : ‖q - 1‖ = 0 := by simp [hq]
    rw [hqnorm] at hzero
    have hsinzero : |Real.sin (Real.pi * θ)| = 0 := by
      have := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      exact this
    exact h (abs_eq_zero.mp hsinzero)
  rw [hsum, geom_sum_eq hq1 B]
  have hqB : q ^ B = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((B : ℝ) * θ : ℝ)) := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hqBnorm : ‖q ^ B - 1‖ = 2 * |Real.sin (Real.pi * (B : ℝ) * θ)| := by
    rw [hqB]
    have := norm_exp_neg_two_pi_I_mul_sub_one ((B : ℝ) * θ)
    simpa [mul_assoc] using this
  rw [norm_div, hqBnorm, hqnorm, abs_div]
  have habs : |Real.sin (Real.pi * θ)| ≠ 0 := abs_ne_zero.mpr h
  field_simp [habs]

lemma continuous_dirichletKernel (B : ℕ) :
    Continuous (fun θ : ℝ => dirichletKernel B θ) := by
  induction B with
  | zero =>
      simpa [dirichletKernel] using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  | succ B ih =>
      have hterm : Continuous (fun θ : ℝ =>
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (B : ℂ) * (θ : ℂ))) := by
        apply Complex.continuous_exp.comp
        exact continuous_const.mul Complex.continuous_ofReal
      have heq : (fun θ : ℝ => dirichletKernel (B + 1) θ) =
          fun θ => dirichletKernel B θ +
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (B : ℂ) * (θ : ℂ)) := by
        funext θ
        simp [dirichletKernel, Finset.sum_range_succ]
      rw [heq]
      exact ih.add hterm

lemma dirichletKernel_neg_conj (B : ℕ) (θ : ℝ) :
    dirichletKernel B (-θ) = starRingEnd ℂ (dirichletKernel B θ) := by
  unfold dirichletKernel
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  push_cast
  ring

lemma norm_dirichletKernel_neg (B : ℕ) (θ : ℝ) :
    ‖dirichletKernel B (-θ)‖ = ‖dirichletKernel B θ‖ := by
  rw [dirichletKernel_neg_conj, Complex.norm_conj]

lemma dirichletKernel_add_one (B : ℕ) (θ : ℝ) :
    dirichletKernel B (θ + 1) = dirichletKernel B θ := by
  unfold dirichletKernel
  apply Finset.sum_congr rfl
  intro z _
  have hzexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) = 1 := by
    have h1 : Complex.exp ((z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
      Complex.exp_nat_mul_two_pi_mul_I z
    calc Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))
        = Complex.exp (-((z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
            congr 1; ring
      _ = (Complex.exp ((z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))⁻¹ :=
            Complex.exp_neg _
      _ = 1 := by rw [h1, inv_one]
  calc Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * ((θ + 1 : ℝ) : ℂ))
      = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ) +
          (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))) := by
          congr 1
          push_cast
          ring
    _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) := Complex.exp_add _ _
    _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ)) := by
          rw [hzexp, mul_one]

lemma periodic_norm_dirichletKernel (B : ℕ) :
    Function.Periodic (fun θ : ℝ => ‖dirichletKernel B θ‖) 1 := by
  intro θ
  change ‖dirichletKernel B (θ + 1)‖ = ‖dirichletKernel B θ‖
  rw [dirichletKernel_add_one B θ]

lemma setIntegral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, f x = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le hab).symm

theorem dirichletL1_eq_Ico_zero_one (B : ℕ) :
    ∫ θ in Set.Ico (0 : ℝ) 1, ‖dirichletKernel B θ‖ = dirichletL1 B := by
  set f : ℝ → ℝ := fun θ => ‖dirichletKernel B θ‖
  have hper : Function.Periodic f 1 := periodic_norm_dirichletKernel B
  have hIco : ∫ θ in Set.Ico (0 : ℝ) 1, f θ = ∫ θ in Set.Ioc (0 : ℝ) 1, f θ :=
    MeasureTheory.integral_Ico_eq_integral_Ioc
  have hIoc : ∫ θ in Set.Ioc (0 : ℝ) 1, f θ = ∫ θ in (0 : ℝ)..1, f θ :=
    (intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)).symm
  have hperint : ∫ θ in (0 : ℝ)..1, f θ = ∫ θ in (-(1/2) : ℝ)..(1/2), f θ := by
    have h := hper.intervalIntegral_add_eq (-(1/2)) 0
    norm_num at h
    exact h.symm
  have hIoc2 : ∫ θ in (-(1/2) : ℝ)..(1/2), f θ =
      ∫ θ in Set.Ioc (-(1/2) : ℝ) (1/2), f θ :=
    intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)
  have hIcc : ∫ θ in Set.Ioc (-(1/2) : ℝ) (1/2), f θ =
      ∫ θ in Set.Icc (-(1/2) : ℝ) (1/2), f θ :=
    (MeasureTheory.integral_Icc_eq_integral_Ioc).symm
  calc ∫ θ in Set.Ico (0 : ℝ) 1, ‖dirichletKernel B θ‖
      = ∫ θ in Set.Ico (0 : ℝ) 1, f θ := rfl
    _ = ∫ θ in Set.Ioc (0 : ℝ) 1, f θ := hIco
    _ = ∫ θ in (0 : ℝ)..1, f θ := hIoc
    _ = ∫ θ in (-(1/2) : ℝ)..(1/2), f θ := hperint
    _ = ∫ θ in Set.Ioc (-(1/2) : ℝ) (1/2), f θ := hIoc2
    _ = ∫ θ in Set.Icc (-(1/2) : ℝ) (1/2), f θ := hIcc
    _ = dirichletL1 B := rfl

lemma dirichletL1_eq_two_mul_integral (B : ℕ) :
    dirichletL1 B = 2 * (∫ θ in (0 : ℝ)..(1/2 : ℝ), ‖dirichletKernel B θ‖) := by
  set f : ℝ → ℝ := fun θ => ‖dirichletKernel B θ‖
  have hcont : Continuous f := (continuous_dirichletKernel B).norm
  have hint_neg : IntervalIntegrable f volume (-(1/2):ℝ) 0 := hcont.intervalIntegrable _ _
  have hint_pos : IntervalIntegrable f volume (0:ℝ) (1/2) := hcont.intervalIntegrable _ _
  have hsplit : (∫ θ in (-(1/2):ℝ)..(1/2), f θ) =
      (∫ θ in (-(1/2):ℝ)..0, f θ) + (∫ θ in (0:ℝ)..(1/2), f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  have hneg : (∫ θ in (-(1/2):ℝ)..0, f θ) = (∫ θ in (0:ℝ)..(1/2), f θ) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := (0:ℝ)) (b := (1/2:ℝ))
    rw [neg_zero] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x hx
    exact norm_dirichletKernel_neg B x
  have hIcc : dirichletL1 B = (∫ θ in (-(1/2):ℝ)..(1/2), f θ) :=
    setIntegral_Icc_eq_intervalIntegral (by norm_num : (-(1/2):ℝ) ≤ 1/2)
  rw [hIcc, hsplit, hneg]
  ring

def absSinPiDiv (t : ℝ) : ℝ := |Real.sin (Real.pi * t)| / t

def dirichletMinorant (B : ℕ) (θ : ℝ) : ℝ :=
  |Real.sin (Real.pi * (B : ℝ) * θ)| / (Real.pi * θ)

lemma measurable_absSinPiDiv : Measurable absSinPiDiv := by
  unfold absSinPiDiv
  exact ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).abs).div
    measurable_id

lemma norm_absSinPiDiv_le_pi (t : ℝ) : ‖absSinPiDiv t‖ ≤ Real.pi := by
  unfold absSinPiDiv
  by_cases ht : t = 0
  · rw [ht]
    norm_num
    exact Real.pi_pos.le
  · rw [Real.norm_eq_abs, abs_div, abs_abs]
    have htabs : 0 < |t| := abs_pos.mpr ht
    have hsin : |Real.sin (Real.pi * t)| ≤ Real.pi * |t| := by
      have h := Real.abs_sin_le_abs (x := Real.pi * t)
      rwa [abs_mul, abs_of_pos Real.pi_pos] at h
    rw [div_le_iff₀ htabs]
    exact hsin

lemma integrableOn_absSinPiDiv_Ioc (a b : ℝ) :
    IntegrableOn absSinPiDiv (Set.Ioc a b) volume := by
  refine MeasureTheory.IntegrableOn.of_bound (μ := volume) (s := Set.Ioc a b)
    (f := absSinPiDiv) ?_ ?_ Real.pi ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  · exact measurable_absSinPiDiv.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x => norm_absSinPiDiv_le_pi x)

lemma intervalIntegrable_absSinPiDiv (a b : ℝ) :
    IntervalIntegrable absSinPiDiv volume a b :=
  ⟨integrableOn_absSinPiDiv_Ioc a b, integrableOn_absSinPiDiv_Ioc b a⟩

lemma measurable_dirichletMinorant (B : ℕ) : Measurable (dirichletMinorant B) := by
  unfold dirichletMinorant
  have harg : Measurable (fun θ : ℝ => Real.pi * (B : ℝ) * θ) :=
    measurable_const.mul measurable_id
  have hden : Measurable (fun θ : ℝ => Real.pi * θ) :=
    measurable_const.mul measurable_id
  exact (Real.measurable_sin.comp harg).abs.div hden

lemma dirichletMinorant_le_norm (B : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    dirichletMinorant B θ ≤ ‖dirichletKernel B θ‖ := by
  unfold dirichletMinorant
  by_cases h0 : θ = 0
  · subst h0
    simp only [mul_zero, Real.sin_zero, abs_zero, zero_div]
    exact norm_nonneg _
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
    have hpiθ_pos : 0 < Real.pi * θ := mul_pos Real.pi_pos hθpos
    have hpiθ_lt : Real.pi * θ < Real.pi := by nlinarith [hθ1, Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hpiθ_pos hpiθ_lt
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := ne_of_gt hsin_pos
    have hsin_le : Real.sin (Real.pi * θ) ≤ Real.pi * θ :=
      Real.sin_le (le_of_lt hpiθ_pos)
    have h1 : (Real.pi * θ)⁻¹ ≤ (Real.sin (Real.pi * θ))⁻¹ :=
      inv_anti₀ hsin_pos hsin_le
    have habs_nonneg : 0 ≤ |Real.sin (Real.pi * (B : ℝ) * θ)| := abs_nonneg _
    calc |Real.sin (Real.pi * (B : ℝ) * θ)| / (Real.pi * θ)
        = |Real.sin (Real.pi * (B : ℝ) * θ)| * (Real.pi * θ)⁻¹ := by
            rw [div_eq_mul_inv]
      _ ≤ |Real.sin (Real.pi * (B : ℝ) * θ)| * (Real.sin (Real.pi * θ))⁻¹ :=
            mul_le_mul_of_nonneg_left h1 habs_nonneg
      _ = |Real.sin (Real.pi * (B : ℝ) * θ)| / Real.sin (Real.pi * θ) := by
            rw [div_eq_mul_inv]
      _ = ‖dirichletKernel B θ‖ := by
            rw [norm_dirichletKernel_eq_abs_sin_div hsin_ne, abs_div, abs_of_pos hsin_pos]

lemma integrableOn_dirichletMinorant_Ioc (B : ℕ) (hB : 2 ≤ B) :
    IntegrableOn (dirichletMinorant B) (Set.Ioc (0 : ℝ) (1/2)) volume := by
  refine MeasureTheory.IntegrableOn.of_bound (μ := volume)
    (s := Set.Ioc (0 : ℝ) (1/2)) (f := dirichletMinorant B) ?_ ?_ (B : ℝ) ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  · exact (measurable_dirichletMinorant B).aestronglyMeasurable
  · apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro θ hθ
    have hpos : 0 < θ := hθ.1
    have hpiθ_pos : 0 < Real.pi * θ := mul_pos Real.pi_pos hpos
    unfold dirichletMinorant
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hpiθ_pos]
    have hnum : |Real.sin (Real.pi * (B : ℝ) * θ)| ≤ Real.pi * (B : ℝ) * θ := by
      have h := Real.abs_sin_le_abs (x := Real.pi * (B : ℝ) * θ)
      rwa [abs_of_nonneg (by positivity : 0 ≤ Real.pi * (B : ℝ) * θ)] at h
    rw [div_le_iff₀ hpiθ_pos]
    calc |Real.sin (Real.pi * (B : ℝ) * θ)| ≤ Real.pi * (B : ℝ) * θ := hnum
      _ = (B : ℝ) * (Real.pi * θ) := by ring

lemma intervalIntegrable_dirichletMinorant (B : ℕ) (hB : 2 ≤ B) :
    IntervalIntegrable (dirichletMinorant B) volume (0 : ℝ) (1/2) := by
  constructor
  · exact integrableOn_dirichletMinorant_Ioc B hB
  · have hempty : Set.Ioc (1/2 : ℝ) 0 = ∅ := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith
    rw [hempty]
    exact integrableOn_empty

lemma integral_dirichletMinorant_eq (B : ℕ) (hB : 2 ≤ B) :
    (∫ θ in (0 : ℝ)..(1/2), dirichletMinorant B θ) =
      (1 / Real.pi) * (∫ t in (0 : ℝ)..((B : ℝ)/2), absSinPiDiv t) := by
  have hBne : (B : ℝ) ≠ 0 := by
    have : B ≠ 0 := by omega
    exact_mod_cast this
  have hpt : ∀ θ : ℝ, dirichletMinorant B θ =
      ((B : ℝ) / Real.pi) * absSinPiDiv ((B : ℝ) * θ) := by
    intro θ
    unfold dirichletMinorant absSinPiDiv
    by_cases hθ : θ = 0
    · subst hθ
      simp
    · have harg : Real.pi * (B : ℝ) * θ = Real.pi * ((B : ℝ) * θ) := by ring
      rw [harg]
      field_simp [hθ, hBne, Real.pi_ne_zero]
  have hb0 : (B : ℝ) * 0 = 0 := by ring
  have hb1 : (B : ℝ) * (1/2) = (B : ℝ)/2 := by ring
  calc (∫ θ in (0 : ℝ)..(1/2), dirichletMinorant B θ)
      = ∫ θ in (0 : ℝ)..(1/2), ((B : ℝ) / Real.pi) * absSinPiDiv ((B : ℝ) * θ) := by
          apply intervalIntegral.integral_congr
          intro θ hθ
          exact hpt θ
    _ = ((B : ℝ) / Real.pi) * (∫ θ in (0 : ℝ)..(1/2), absSinPiDiv ((B : ℝ) * θ)) :=
          intervalIntegral.integral_const_mul _ _
    _ = ((B : ℝ) / Real.pi) * ((B : ℝ)⁻¹ *
          (∫ t in (0 : ℝ)..((B : ℝ)/2), absSinPiDiv t)) := by
          have hcomp := intervalIntegral.integral_comp_mul_left (f := absSinPiDiv)
            (a := (0 : ℝ)) (b := (1/2 : ℝ)) (c := (B : ℝ)) hBne
          simp only [smul_eq_mul] at hcomp
          rw [hb0, hb1] at hcomp
          rw [hcomp]
    _ = (1 / Real.pi) * (∫ t in (0 : ℝ)..((B : ℝ)/2), absSinPiDiv t) := by
          field_simp [hBne, Real.pi_ne_zero]

lemma integral_abs_sin_pi_nat (k : ℕ) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), |Real.sin (Real.pi * t)| = 2 / Real.pi := by
  have hper : Function.Periodic (fun t : ℝ => |Real.sin (Real.pi * t)|) 1 := by
    intro t
    change |Real.sin (Real.pi * (t + 1))| = |Real.sin (Real.pi * t)|
    have harg : Real.pi * (t + 1) = Real.pi * t + Real.pi := by ring
    rw [harg, Real.sin_add_pi, abs_neg]
  have h := hper.intervalIntegral_add_eq (k : ℝ) 0
  norm_num at h
  rw [h]
  have hcongr : (Set.Ioo (0:ℝ) 1).EqOn
      (fun t => |Real.sin (Real.pi * t)|) (fun t => Real.sin (Real.pi * t)) := by
    intro t ht
    have ht0 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht.1.le
    have htp : Real.pi * t ≤ Real.pi := by nlinarith [ht.2, Real.pi_pos]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htp)
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1) hcongr]
  have h2 : Real.pi * (∫ x in (0:ℝ)..1, Real.sin (Real.pi * x)) = 2 := by
    rw [intervalIntegral.mul_integral_comp_mul_left (f := Real.sin) (a := (0:ℝ)) (b := 1) Real.pi]
    norm_num
  field_simp [Real.pi_ne_zero]
  linarith

lemma harmonic_cast_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
  simp [harmonic, Rat.cast_sum, Rat.cast_inv]

lemma abs_sin_div_le_absSinPiDiv (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (k : ℝ) + 1) :
    |Real.sin (Real.pi * t)| * ((k : ℝ) + 1)⁻¹ ≤ absSinPiDiv t := by
  unfold absSinPiDiv
  rw [div_eq_mul_inv]
  by_cases h0 : t = 0
  · subst h0
    simp
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ t⁻¹ := inv_anti₀ htpos ht1
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)

lemma integral_absSinPiDiv_ge (k : ℕ) :
    (2 / Real.pi) * ((k : ℝ) + 1)⁻¹ ≤
      (∫ t in (k : ℝ)..((k : ℝ) + 1), absSinPiDiv t) := by
  let r : ℝ → ℝ := fun t => |Real.sin (Real.pi * t)| * ((k : ℝ) + 1)⁻¹
  have hr_cont : Continuous r := by
    have hsin : Continuous (fun t : ℝ => Real.sin (Real.pi * t)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact hsin.abs.mul continuous_const
  have hint_r : IntervalIntegrable r volume (k : ℝ) ((k : ℝ) + 1) :=
    hr_cont.intervalIntegrable _ _
  have hint_h : IntervalIntegrable absSinPiDiv volume (k : ℝ) ((k : ℝ) + 1) :=
    intervalIntegrable_absSinPiDiv _ _
  have hmono : (∫ t in (k : ℝ)..((k : ℝ) + 1), r t) ≤
      (∫ t in (k : ℝ)..((k : ℝ) + 1), absSinPiDiv t) := by
    apply intervalIntegral.integral_mono_on (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
      hint_r hint_h
    intro t ht
    exact abs_sin_div_le_absSinPiDiv k (le_trans (Nat.cast_nonneg k) ht.1) ht.2
  have hcalc : (∫ t in (k : ℝ)..((k : ℝ) + 1), r t) =
      (2 / Real.pi) * ((k : ℝ) + 1)⁻¹ := by
    dsimp only [r]
    rw [intervalIntegral.integral_mul_const, integral_abs_sin_pi_nat k]
  rw [hcalc] at hmono
  exact hmono

lemma integral_absSinPiDiv_zero_nat (n : ℕ) :
    (2 / Real.pi) * (harmonic n : ℝ) ≤
      (∫ t in (0 : ℝ)..(n : ℝ), absSinPiDiv t) := by
  have hint : ∀ k < n, IntervalIntegrable absSinPiDiv volume (k : ℝ) (((k + 1 : ℕ) : ℝ)) := by
    intro k _
    simpa only [Nat.cast_add, Nat.cast_one] using
      intervalIntegrable_absSinPiDiv (k : ℝ) ((k : ℝ) + 1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := absSinPiDiv) (a := fun k : ℕ => (k : ℝ)) (n := n) hint
  have hsum' : (∑ k ∈ Finset.range n, ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), absSinPiDiv x)
      = (∫ t in (0 : ℝ)..(n : ℝ), absSinPiDiv t) := by
    simpa using hsum
  rw [harmonic_cast_real, Finset.mul_sum, ← hsum']
  apply Finset.sum_le_sum
  intro k hk
  simpa only [Nat.cast_add, Nat.cast_one] using integral_absSinPiDiv_ge k

lemma integral_absSinPiDiv_zero_nat_le (B : ℕ) :
    (∫ t in (0 : ℝ)..(((B / 2 : ℕ) : ℝ)), absSinPiDiv t) ≤
      (∫ t in (0 : ℝ)..((B : ℝ)/2), absSinPiDiv t) := by
  have hn_le : ((B / 2 : ℕ) : ℝ) ≤ (B : ℝ)/2 := by
    have h := Nat.div_mul_le_self B 2
    have hcast : ((B / 2 : ℕ) : ℝ) * 2 ≤ (B : ℝ) := by exact_mod_cast h
    linarith
  have hnn : (0 : ℝ) ≤ ((B / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hint : IntervalIntegrable absSinPiDiv volume (0 : ℝ) ((B : ℝ)/2) :=
    intervalIntegrable_absSinPiDiv _ _
  have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) ((B : ℝ)/2))]
      absSinPiDiv := by
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    unfold absSinPiDiv
    exact div_nonneg (abs_nonneg _) (le_of_lt ht.1)
  exact intervalIntegral.integral_mono_interval (c := (0 : ℝ)) (d := (B : ℝ)/2)
    (by norm_num) hnn hn_le hnonneg hint

theorem dirichletL1_ge_harmonic {B : ℕ} (hB : 2 ≤ B) :
    (4 / Real.pi ^ 2) * (harmonic (B / 2) : ℝ) ≤ dirichletL1 B := by
  rw [dirichletL1_eq_two_mul_integral B]
  have hint_f : IntervalIntegrable (fun θ : ℝ => ‖dirichletKernel B θ‖) volume (0 : ℝ) (1/2) :=
    ((continuous_dirichletKernel B).norm).intervalIntegrable _ _
  have hint_g : IntervalIntegrable (dirichletMinorant B) volume (0 : ℝ) (1/2) :=
    intervalIntegrable_dirichletMinorant B hB
  have hmono : (∫ θ in (0 : ℝ)..(1/2), dirichletMinorant B θ) ≤
      (∫ θ in (0 : ℝ)..(1/2), ‖dirichletKernel B θ‖) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/2) hint_g hint_f
    intro θ hθ
    exact dirichletMinorant_le_norm B hθ.1 hθ.2
  have h1 : 2 * (∫ θ in (0 : ℝ)..(1/2), dirichletMinorant B θ) ≤
      2 * (∫ θ in (0 : ℝ)..(1/2), ‖dirichletKernel B θ‖) :=
    mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℝ) ≤ 2)
  rw [integral_dirichletMinorant_eq B hB] at h1
  have hsum := integral_absSinPiDiv_zero_nat (B / 2)
  have htail := integral_absSinPiDiv_zero_nat_le B
  have hmul : (2 / Real.pi) * ((2 / Real.pi) * (harmonic (B / 2) : ℝ)) ≤
      (2 / Real.pi) * (∫ t in (0 : ℝ)..(((B / 2 : ℕ) : ℝ)), absSinPiDiv t) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have htail' : (2 / Real.pi) * (∫ t in (0 : ℝ)..(((B / 2 : ℕ) : ℝ)), absSinPiDiv t) ≤
      (2 / Real.pi) * (∫ t in (0 : ℝ)..((B : ℝ)/2), absSinPiDiv t) :=
    mul_le_mul_of_nonneg_left htail (by positivity)
  have hI : (2 / Real.pi) * (∫ t in (0 : ℝ)..((B : ℝ)/2), absSinPiDiv t) =
      2 * ((1 / Real.pi) * (∫ t in (0 : ℝ)..((B : ℝ)/2), absSinPiDiv t)) := by
    field_simp [Real.pi_ne_zero]
  rw [hI] at htail'
  have hcoeff : (2 / Real.pi) * ((2 / Real.pi) * (harmonic (B / 2) : ℝ)) =
      (4 / Real.pi ^ 2) * (harmonic (B / 2) : ℝ) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hcoeff] at hmul
  exact le_trans (le_trans hmul htail') h1

lemma harmonic_cast_ge_log_add_euler (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) + Real.eulerMascheroniConstant ≤ (harmonic n : ℝ) := by
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn0 : n ≠ 0 := by omega
  unfold Real.eulerMascheroniSeq' at hlt
  simp only [hn0, ite_false] at hlt
  linarith

theorem dirichletL1_ge_log_add_eulerMascheroni {B : ℕ} (hB : 2 ≤ B) :
    (4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant) ≤
      dirichletL1 B := by
  have hn : 1 ≤ B / 2 := by omega
  have hharm : Real.log ((B / 2 : ℕ) : ℝ) + Real.eulerMascheroniConstant ≤
      (harmonic (B / 2) : ℝ) :=
    harmonic_cast_ge_log_add_euler (B / 2) hn
  have hcoeff_nonneg : 0 ≤ 4 / Real.pi ^ 2 := by positivity
  calc (4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant)
      ≤ (4 / Real.pi ^ 2) * (harmonic (B / 2) : ℝ) :=
        mul_le_mul_of_nonneg_left hharm hcoeff_nonneg
    _ ≤ dirichletL1 B := dirichletL1_ge_harmonic hB

theorem dirichletL1_ge_log_add_half {B : ℕ} (hB : 2 ≤ B) :
    (4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + 1 / 2) ≤ dirichletL1 B := by
  have hgamma : (1 / 2 : ℝ) < Real.eulerMascheroniConstant :=
    Real.one_half_lt_eulerMascheroniConstant
  have hle : Real.log ((B / 2 : ℕ) : ℝ) + 1 / 2 ≤
      Real.log ((B / 2 : ℕ) : ℝ) + Real.eulerMascheroniConstant := by
    linarith
  have hcoeff_nonneg : 0 ≤ 4 / Real.pi ^ 2 := by positivity
  calc (4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + 1 / 2)
      ≤ (4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant) :=
        mul_le_mul_of_nonneg_left hle hcoeff_nonneg
    _ ≤ dirichletL1 B := dirichletL1_ge_log_add_eulerMascheroni hB

/-! ## Part 1: absolute summability of lattice Gaussians -/

lemma sum_sq_eq_dotProduct {D : ℕ} (x : Fin D → ℝ) :
    dotProduct x x = ∑ i, (x i) ^ 2 := by
  simp [dotProduct, sq]

lemma sum_sq_mulVec_star_eq {D : ℕ} (u : Matrix (Fin D) (Fin D) ℝ)
    (hu : u * star u = 1) (v : Fin D → ℝ) :
    ∑ i, ((star u).mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 := by
  let M : Matrix (Fin D) (Fin D) ℝ := star u
  have hMt : M.transpose = u := by
    simp [M, star_eq_transpose]
  have hmat : M.transpose * M = 1 := by
    rw [hMt]
    exact hu
  have hdot : dotProduct (M.mulVec v) (M.mulVec v) = dotProduct v v := by
    rw [dotProduct_mulVec_transpose_real M v (M.mulVec v)]
    rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
  calc ∑ i, (M.mulVec v i) ^ 2
      = dotProduct (M.mulVec v) (M.mulVec v) := (sum_sq_eq_dotProduct _).symm
    _ = dotProduct v v := hdot
    _ = ∑ i, (v i) ^ 2 := sum_sq_eq_dotProduct v

lemma exists_pos_quadForm_lower_bound {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (hD : 0 < D) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : Fin D → ℝ, m * ∑ i, (v i) ^ 2 ≤ quadForm Y v := by
  classical
  let u : Matrix (Fin D) (Fin D) ℝ :=
    ↑hY.isHermitian.eigenvectorUnitary
  let V : Matrix (Fin D) (Fin D) ℝ := star u
  let lam : Fin D → ℝ := hY.isHermitian.eigenvalues
  let H : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' H lam
  have hmpos : 0 < m := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) H lam
    dsimp only [m]
    rw [hi0]
    exact hY.eigenvalues_pos i0
  have hmin : ∀ i : Fin D, m ≤ lam i := fun i =>
    Finset.inf'_le (s := Finset.univ) (f := lam) (b := i) (Finset.mem_univ i)
  have hsum_eq : ∀ v : Fin D → ℝ, ∑ i, (V.mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 :=
    fun v => sum_sq_mulVec_star_eq u (unitary_mul_star Y hY) v
  refine ⟨m, hmpos, fun v => ?_⟩
  let y : Fin D → ℝ := V.mulVec v
  have huv : u.mulVec y = v := by
    dsimp [y, V]
    rw [Matrix.mulVec_mulVec, unitary_mul_star Y hY, Matrix.one_mulVec]
  have hq : quadForm Y v = ∑ i, lam i * (y i) ^ 2 := by
    have h := quadForm_unitary_mul Y hY y
    dsimp [lam, u] at h ⊢
    rw [huv] at h
    exact h
  calc m * ∑ i, (v i) ^ 2
      = m * ∑ i, (y i) ^ 2 := by rw [← hsum_eq v]
    _ = ∑ i, m * (y i) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i, lam i * (y i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
    _ = quadForm Y v := hq.symm

lemma summable_one_dim_shifted_gaussian {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) - c) ^ 2)) := by
  let b : ℝ := a / 2
  have hb : 0 < b := by dsimp [b]; linarith
  let r : ℝ := Real.exp (-b)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  let C : ℝ := Real.exp (a * c ^ 2)
  have hgeomC : Summable (fun k : ℕ => C * r ^ k) := hgeom.mul_left C
  have hgeomC' : Summable (fun k : ℕ => C * r ^ (k + 1)) := by
    have h := hgeom.mul_left (C * r)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  have hreal_bound : ∀ x : ℝ, -a * (x - c) ^ 2 ≤ a * c ^ 2 - b * x ^ 2 := by
    intro x
    have hsq : 0 ≤ (x - 2 * c) ^ 2 := sq_nonneg _
    have hquad : x ^ 2 / 2 - c ^ 2 ≤ (x - c) ^ 2 := by nlinarith
    have hmul : a * (x ^ 2 / 2 - c ^ 2) ≤ a * (x - c) ^ 2 :=
      mul_le_mul_of_nonneg_left hquad ha.le
    dsimp [b]
    nlinarith
  have hle_sq : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast this
      nlinarith
  have hrpow : ∀ k : ℕ, r ^ k = Real.exp ((k : ℝ) * (-b)) := by
    intro k
    dsimp [r]
    rw [← Real.exp_nat_mul]
  have hbound_nat : ∀ k : ℕ,
      Real.exp (-a * (((k : ℕ) : ℝ) - c) ^ 2) ≤ C * r ^ k := by
    intro k
    have h1 := hreal_bound (k : ℝ)
    have h2 : a * c ^ 2 - b * (k : ℝ) ^ 2 ≤ a * c ^ 2 - b * (k : ℝ) := by
      nlinarith [hle_sq k, hb]
    have harg : -a * (((k : ℕ) : ℝ) - c) ^ 2 ≤ a * c ^ 2 + (k : ℝ) * (-b) := by
      have := le_trans h1 h2
      linarith
    calc Real.exp (-a * (((k : ℕ) : ℝ) - c) ^ 2)
        ≤ Real.exp (a * c ^ 2 + (k : ℝ) * (-b)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (a * c ^ 2) * Real.exp ((k : ℝ) * (-b)) := Real.exp_add _ _
      _ = C * r ^ k := by dsimp [C]; rw [← hrpow k]
  have hbound_neg : ∀ k : ℕ,
      Real.exp (-a * (((-(k + 1) : ℤ) : ℝ) - c) ^ 2) ≤ C * r ^ (k + 1) := by
    intro k
    have hx : (((-(k + 1) : ℤ) : ℝ)) = -(((k + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hx]
    set j : ℕ := k + 1
    have h1 := hreal_bound (-(j : ℝ))
    have hsqj : ((-(j : ℝ)) ^ 2) = (j : ℝ) ^ 2 := by ring
    rw [hsqj] at h1
    have h2 : a * c ^ 2 - b * (j : ℝ) ^ 2 ≤ a * c ^ 2 - b * (j : ℝ) := by
      nlinarith [hle_sq j, hb]
    have harg : -a * (-(j : ℝ) - c) ^ 2 ≤ a * c ^ 2 + (j : ℝ) * (-b) := by
      have := le_trans h1 h2
      linarith
    calc Real.exp (-a * (-(j : ℝ) - c) ^ 2)
        ≤ Real.exp (a * c ^ 2 + (j : ℝ) * (-b)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (a * c ^ 2) * Real.exp ((j : ℝ) * (-b)) := Real.exp_add _ _
      _ = C * r ^ j := by dsimp [C]; rw [← hrpow j]
  apply Summable.of_nat_of_neg_add_one
  · exact Summable.of_norm_bounded hgeomC (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hbound_nat k)
  · exact Summable.of_norm_bounded hgeomC' (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hbound_neg k)

lemma summable_fin_prod_of_summable {D : ℕ} {f : Fin D → ℤ → ℝ}
    (hf : ∀ i, Summable (f i)) (hnonneg : ∀ i n, 0 ≤ f i n) :
    Summable (fun z : Fin D → ℤ => ∏ i : Fin D, f i (z i)) := by
  revert f
  induction D with
  | zero =>
      intro f hf hnonneg
      exact Summable.of_finite
  | succ D ih =>
      intro f hf hnonneg
      let e : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
      let g : (Fin D → ℤ) → ℝ := fun z => ∏ i : Fin D, f i.succ (z i)
      have hrest : Summable g :=
        ih (fun i => hf i.succ) (fun i n => hnonneg i.succ n)
      have hgn : ∀ z, 0 ≤ g z := fun z =>
        Finset.prod_nonneg (fun i _ => hnonneg i.succ (z i))
      have hpair : Summable (fun p : ℤ × (Fin D → ℤ) => f 0 p.1 * g p.2) :=
        Summable.mul_of_nonneg (hf 0) hrest (fun n => hnonneg 0 n) hgn
      have hcomp : Summable ((fun p : ℤ × (Fin D → ℤ) =>
          f 0 p.1 * g p.2) ∘ e.symm) :=
        hpair.comp_injective e.symm.injective
      have hfun : ((fun p : ℤ × (Fin D → ℤ) =>
          f 0 p.1 * g p.2) ∘ e.symm) =
          (fun z : Fin (D + 1) → ℤ => ∏ i : Fin (D + 1), f i (z i)) := by
        funext z
        dsimp [e, g]
        rw [Fin.consEquiv_symm_apply]
        simp [Fin.tail, Fin.prod_univ_succ]
      rw [← hfun]
      exact hcomp

lemma norm_gaussianAtom_eq_exp {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (c ξ : Fin D → ℝ) (z : Fin D → ℝ) :
    ‖gaussianAtom Y c ξ z‖ = Real.exp (-Real.pi * quadForm Y (z - c)) := by
  unfold gaussianAtom
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

theorem norm_gaussianAtom_summable {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c ξ : Fin D → ℝ) :
    Summable (fun z : Fin D → ℤ => ‖gaussianAtom Y c ξ (fun i => (z i : ℝ))‖) := by
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · subst hD0
    exact Summable.of_finite
  · obtain ⟨m, hmpos, hlow⟩ := exists_pos_quadForm_lower_bound Y hY hDpos
    let a : ℝ := Real.pi * m
    have ha : 0 < a := mul_pos Real.pi_pos hmpos
    let f : Fin D → ℤ → ℝ := fun i n =>
      Real.exp (-a * (((n : ℝ) - c i) ^ 2))
    have hf : ∀ i, Summable (f i) := fun i =>
      summable_one_dim_shifted_gaussian ha (c i)
    have hnonneg : ∀ i n, 0 ≤ f i n := fun i n => (Real.exp_pos _).le
    have hprod : Summable (fun z : Fin D → ℤ => ∏ i : Fin D, f i (z i)) :=
      summable_fin_prod_of_summable hf hnonneg
    refine Summable.of_norm_bounded hprod (fun z => ?_)
    rw [norm_norm, norm_gaussianAtom_eq_exp]
    let v : Fin D → ℝ := fun i => (z i : ℝ) - c i
    have hvsum : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hquad : a * ∑ i, (v i) ^ 2 ≤ Real.pi * quadForm Y v := by
      have := hlow v
      have hpi : 0 < Real.pi := Real.pi_pos
      calc a * ∑ i, (v i) ^ 2
          = Real.pi * (m * ∑ i, (v i) ^ 2) := by
              dsimp [a]
              rw [mul_assoc]
        _ ≤ Real.pi * quadForm Y v := mul_le_mul_of_nonneg_left this hpi.le
    have hexp : -Real.pi * quadForm Y v ≤ -a * ∑ i, (v i) ^ 2 := by
      linarith
    calc Real.exp (-Real.pi * quadForm Y v)
        ≤ Real.exp (-a * ∑ i, (v i) ^ 2) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (∑ i, (-a * (v i) ^ 2)) := by
          congr 1
          rw [Finset.mul_sum]
      _ = ∏ i, Real.exp (-a * (v i) ^ 2) := Real.exp_sum _ _
      _ = ∏ i, f i (z i) := by
          apply Finset.prod_congr rfl
          intro i _
          simp [f, v]

/-! ## Part D: Poisson summation in arbitrary dimension -/

/-- The shifted Gaussian summand appearing in Poisson summation. -/
def g {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (c η x : Fin D → ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
    2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ))

private lemma g_eq_gaussianAtom {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (c η x : Fin D → ℝ) :
    g Y c η x = gaussianAtom Y c (-η) x := by
  unfold g gaussianAtom
  have hneg : dotProduct (x - c) (-η) = - dotProduct (x - c) η := by
    simp [dotProduct, Finset.sum_neg_distrib]
  rw [hneg]
  apply congrArg Complex.exp
  push_cast
  ring

private lemma g_mul_exp_eq {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (c η x m : Fin D → ℝ) :
    g Y c η x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct x m : ℝ) : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x m : ℝ) : ℂ)) := by
  unfold g
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  ring

private lemma norm_g_eq_exp {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (c η x : Fin D → ℝ) :
    ‖g Y c η x‖ = Real.exp (-Real.pi * quadForm Y (x - c)) := by
  rw [g_eq_gaussianAtom, norm_gaussianAtom_eq_exp]

/-! ### Auxiliary one-dimensional Poisson identity -/

private def poissonF1 (a s0 c0 η0 : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (((t + s0 : ℝ) : ℂ)) ^ 2 -
    2 * (Real.pi : ℂ) * Complex.I * ((((t - c0 : ℝ) : ℂ)) * (η0 : ℂ)))

private def poissonI1 (a s0 c0 η0 : ℝ) (m0 : ℤ) : ℂ :=
  (Real.sqrt a : ℂ)⁻¹ * Complex.exp (
    2 * (Real.pi : ℂ) * Complex.I * (((((m0 : ℝ) + η0) * s0 + c0 * η0 : ℝ) : ℂ)) -
      (Real.pi : ℂ) * (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ)))

private def poissonK (a c0 η0 : ℝ) (m0 : ℤ) : ℂ :=
  (Real.sqrt a : ℂ)⁻¹ * Complex.exp (
    -2 * (Real.pi : ℂ) * Complex.I * (((c0 * (m0 : ℝ) : ℝ) : ℂ)) -
      (Real.pi : ℂ) * (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ)))

private lemma inv_cpow_half_of_pos {a : ℝ} (ha : 0 < a) :
    1 / (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ)⁻¹ := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, ← Complex.ofReal_cpow ha.le, ← Real.sqrt_eq_rpow, one_div]

private lemma poisson_phase_core (P A S0 C0 E0 H : ℂ) (hA : A ≠ 0) :
    (-(P * A * S0 ^ 2) + 2 * P * Complex.I * C0 * E0) -
      (P / A) * (H - Complex.I * A * S0) ^ 2
    = 2 * P * Complex.I * (S0 * H + C0 * E0) - P * A⁻¹ * H ^ 2 := by
  have hsq : (H - Complex.I * A * S0) ^ 2 =
      H ^ 2 - 2 * Complex.I * A * S0 * H - A ^ 2 * S0 ^ 2 := by
    rw [show (H - Complex.I * A * S0) ^ 2 =
      H ^ 2 - 2 * H * (Complex.I * A * S0) + (Complex.I * A * S0) ^ 2 by ring]
    rw [show (Complex.I * A * S0) ^ 2 = Complex.I ^ 2 * (A * S0) ^ 2 by ring,
      Complex.I_sq]
    ring
  rw [hsq, div_eq_mul_inv]
  field_simp [hA]
  ring

private lemma poisson_sum_phase {a : ℝ} (ha : 0 < a) (s0 c0 η0 : ℝ) (m0 : ℤ) :
    (-((Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ) ^ 2) +
          2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (η0 : ℂ)) +
        (-(Real.pi : ℂ) / (a : ℂ)) *
          ((m0 : ℂ) + Complex.I * (-((a : ℂ) * (s0 : ℂ)) - Complex.I * (η0 : ℂ))) ^ 2
      = 2 * (Real.pi : ℂ) * Complex.I *
            ((s0 : ℂ) * ((m0 : ℂ) + (η0 : ℂ)) + (c0 : ℂ) * (η0 : ℂ)) -
          (Real.pi : ℂ) * ((a : ℂ)⁻¹) * ((m0 : ℂ) + (η0 : ℂ)) ^ 2 := by
  have hX : (m0 : ℂ) + Complex.I * (-((a : ℂ) * (s0 : ℂ)) - Complex.I * (η0 : ℂ)) =
      ((m0 : ℂ) + (η0 : ℂ)) - Complex.I * (a : ℂ) * (s0 : ℂ) := by
    rw [show Complex.I * (-((a : ℂ) * (s0 : ℂ)) - Complex.I * (η0 : ℂ)) =
        -(Complex.I * (a : ℂ) * (s0 : ℂ)) - Complex.I ^ 2 * (η0 : ℂ) by ring,
      Complex.I_sq]
    ring
  rw [hX, show (-(Real.pi : ℂ) / (a : ℂ)) *
        (((m0 : ℂ) + (η0 : ℂ)) - Complex.I * (a : ℂ) * (s0 : ℂ)) ^ 2 =
      -((Real.pi : ℂ) / (a : ℂ) *
        (((m0 : ℂ) + (η0 : ℂ)) - Complex.I * (a : ℂ) * (s0 : ℂ)) ^ 2) by ring,
    ← sub_eq_add_neg]
  exact poisson_phase_core (Real.pi : ℂ) (a : ℂ) (s0 : ℂ) (c0 : ℂ) (η0 : ℂ)
    ((m0 : ℂ) + (η0 : ℂ)) (by exact_mod_cast ne_of_gt ha)

private lemma poisson_integral_phase {a : ℝ} (ha : 0 < a) (s0 c0 η0 : ℝ) (m0 : ℤ) :
    (-((Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ) ^ 2) +
          2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (η0 : ℂ)) -
        (-(2 * (Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ)) -
            2 * (Real.pi : ℂ) * Complex.I * ((m0 : ℂ) + (η0 : ℂ))) ^ 2 /
          (4 * (-((Real.pi : ℂ) * (a : ℂ))))
      = 2 * (Real.pi : ℂ) * Complex.I *
            ((s0 : ℂ) * ((m0 : ℂ) + (η0 : ℂ)) + (c0 : ℂ) * (η0 : ℂ)) -
          (Real.pi : ℂ) * ((a : ℂ)⁻¹) * ((m0 : ℂ) + (η0 : ℂ)) ^ 2 := by
  let P : ℂ := (Real.pi : ℂ)
  let A : ℂ := (a : ℂ)
  let S0 : ℂ := (s0 : ℂ)
  let C0 : ℂ := (c0 : ℂ)
  let E0 : ℂ := (η0 : ℂ)
  let H : ℂ := (m0 : ℂ) + E0
  let X : ℂ := H - Complex.I * A * S0
  have hAne : A ≠ 0 := by dsimp [A]; exact_mod_cast ne_of_gt ha
  have hPne : P ≠ 0 := by dsimp [P]; exact_mod_cast Real.pi_ne_zero
  have hB : -(2 * P * A * S0) - 2 * P * Complex.I * H = -2 * P * Complex.I * X := by
    dsimp [X]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsqI : (-2 * P * Complex.I * X) ^ 2 = -(4 * P ^ 2 * X ^ 2) := by
    rw [show (-2 * P * Complex.I * X) ^ 2 = 4 * P ^ 2 * Complex.I ^ 2 * X ^ 2 by ring,
      Complex.I_sq]
    ring
  have hdiv : (-(2 * (Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * ((m0 : ℂ) + (η0 : ℂ))) ^ 2 /
        (4 * (-((Real.pi : ℂ) * (a : ℂ)))) =
      ((Real.pi : ℂ) / (a : ℂ)) *
        ((m0 : ℂ) + (η0 : ℂ) - Complex.I * (a : ℂ) * (s0 : ℂ)) ^ 2 := by
    dsimp [P, A, S0, E0, H, X] at hB hsqI
    rw [hB, hsqI]
    field_simp [hAne, hPne]
  rw [hdiv]
  exact poisson_phase_core (Real.pi : ℂ) (a : ℂ) (s0 : ℂ) (c0 : ℂ) (η0 : ℂ)
    ((m0 : ℂ) + (η0 : ℂ)) (by exact_mod_cast ne_of_gt ha)

private lemma gaussF1_mul_fourier_eq_exp (a s0 c0 η0 : ℝ) (m0 : ℤ) (t : ℝ) :
    poissonF1 a s0 c0 η0 t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((t * (m0 : ℝ) : ℝ) : ℂ))) =
      Complex.exp ((-((Real.pi : ℂ) * (a : ℂ))) * (t : ℂ) ^ 2 +
        (-(2 * (Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ)) -
            2 * (Real.pi : ℂ) * Complex.I * ((m0 : ℂ) + (η0 : ℂ))) * (t : ℂ) +
        (-((Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ) ^ 2) +
            2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (η0 : ℂ))) := by
  unfold poissonF1
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring_nf

private lemma cpow_coef_poisson {a : ℝ} (ha : 0 < a) :
    ((Real.pi : ℂ) / -(-((Real.pi : ℂ) * (a : ℂ)))) ^ (1 / 2 : ℂ) =
      (Real.sqrt a : ℂ)⁻¹ := by
  have hneg : -(-((Real.pi : ℂ) * (a : ℂ))) = (Real.pi : ℂ) * (a : ℂ) := by ring
  rw [hneg]
  have h := cpow_half_div_pi_mul (a := a) ha
  rw [h]
  simp [Complex.ofReal_inv]

private lemma bq2_re_neg_poisson {a : ℝ} (ha : 0 < a) :
    ((-((Real.pi : ℂ) * (a : ℂ)))).re < 0 := by
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  nlinarith [Real.pi_pos, ha]

private lemma integral_poissonF1_fourier {a : ℝ} (ha : 0 < a) (s0 c0 η0 : ℝ) (m0 : ℤ) :
    (∫ t : ℝ, poissonF1 a s0 c0 η0 t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((t * (m0 : ℝ) : ℝ) : ℂ)))) = poissonI1 a s0 c0 η0 m0 := by
  have hb : ((-((Real.pi : ℂ) * (a : ℂ)))).re < 0 := bq2_re_neg_poisson ha
  have hstep1 : (∫ t : ℝ, poissonF1 a s0 c0 η0 t * Complex.exp (-2 * (Real.pi : ℂ) *
        Complex.I * (((t * (m0 : ℝ) : ℝ) : ℂ))))
      = ∫ t : ℝ, Complex.exp ((-((Real.pi : ℂ) * (a : ℂ))) * (t : ℂ) ^ 2 +
        (-(2 * (Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ)) -
            2 * (Real.pi : ℂ) * Complex.I * ((m0 : ℂ) + (η0 : ℂ))) * (t : ℂ) +
        (-((Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ) ^ 2) +
            2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (η0 : ℂ))) := by
    apply integral_congr_ae
    filter_upwards with t
    exact gaussF1_mul_fourier_eq_exp a s0 c0 η0 m0 t
  rw [hstep1]
  rw [integral_cexp_quadratic (b := (-((Real.pi : ℂ) * (a : ℂ)))) hb
    (c := (-(2 * (Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ)) -
      2 * (Real.pi : ℂ) * Complex.I * ((m0 : ℂ) + (η0 : ℂ))))
    (d := (-((Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ) ^ 2) +
      2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (η0 : ℂ)))]
  rw [cpow_coef_poisson ha]
  rw [poisson_integral_phase (a := a) ha s0 c0 η0 m0]
  unfold poissonI1
  rw [show 2 * (Real.pi : ℂ) * Complex.I *
          ((s0 : ℂ) * ((m0 : ℂ) + (η0 : ℂ)) + (c0 : ℂ) * (η0 : ℂ)) -
        (Real.pi : ℂ) * ((a : ℂ)⁻¹) * ((m0 : ℂ) + (η0 : ℂ)) ^ 2 =
      2 * (Real.pi : ℂ) * Complex.I * (((((m0 : ℝ) + η0) * s0 + c0 * η0 : ℝ) : ℂ)) -
        (Real.pi : ℂ) * (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ)) by
    push_cast
    ring]

private lemma poisson_1d {a : ℝ} (ha : 0 < a) (s0 c0 η0 : ℝ) :
    (∑' n : ℤ, poissonF1 a s0 c0 η0 (n : ℝ)) =
      ∑' m0 : ℤ, poissonI1 a s0 c0 η0 m0 := by
  let P : ℂ := (Real.pi : ℂ)
  let A : ℂ := (a : ℂ)
  let S0 : ℂ := (s0 : ℂ)
  let C0 : ℂ := (c0 : ℂ)
  let E0 : ℂ := (η0 : ℂ)
  let bq : ℂ := -(A * S0) - Complex.I * E0
  let dconst : ℂ := -(P * A * S0 ^ 2) + 2 * P * Complex.I * C0 * E0
  have hterm : ∀ n : ℤ, poissonF1 a s0 c0 η0 (n : ℝ) =
      Complex.exp dconst *
        Complex.exp (-P * A * (n : ℂ) ^ 2 + 2 * P * bq * (n : ℂ)) := by
    intro n
    unfold poissonF1
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    dsimp [bq, dconst, P, A, S0, C0, E0]
    push_cast
    ring_nf
  have htsum : (∑' n : ℤ, poissonF1 a s0 c0 η0 (n : ℝ)) =
      Complex.exp dconst *
        (∑' n : ℤ, Complex.exp (-P * A * (n : ℂ) ^ 2 + 2 * P * bq * (n : ℂ))) := by
    simp_rw [hterm]
    exact tsum_mul_left
  rw [htsum]
  have haC : 0 < A.re := by dsimp [A]; simpa using ha
  have htheta := Complex.tsum_exp_neg_quadratic (a := A) haC bq
  rw [htheta]
  have hsqrt : 1 / A ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ)⁻¹ := by
    simpa [A] using inv_cpow_half_of_pos ha
  rw [hsqrt]
  calc Complex.exp dconst *
        ((Real.sqrt a : ℂ)⁻¹ *
          ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / A * ((n : ℂ) + Complex.I * bq) ^ 2))
      = (Real.sqrt a : ℂ)⁻¹ *
          (Complex.exp dconst *
            ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / A *
              ((n : ℂ) + Complex.I * bq) ^ 2)) := by ring
    _ = (Real.sqrt a : ℂ)⁻¹ *
          (∑' n : ℤ, Complex.exp dconst *
            Complex.exp (-(Real.pi : ℂ) / A * ((n : ℂ) + Complex.I * bq) ^ 2)) := by
          rw [← tsum_mul_left]
    _ = (∑' n : ℤ, (Real.sqrt a : ℂ)⁻¹ *
          (Complex.exp dconst *
            Complex.exp (-(Real.pi : ℂ) / A * ((n : ℂ) + Complex.I * bq) ^ 2))) := by
          rw [← tsum_mul_left]
    _ = ∑' m0 : ℤ, poissonI1 a s0 c0 η0 m0 := by
        apply tsum_congr
        intro m0
        unfold poissonI1
        rw [← Complex.exp_add]
        dsimp [dconst, bq, P, A, S0, C0, E0]
        rw [show (-((Real.pi : ℂ) * (a : ℂ) * (s0 : ℂ) ^ 2) +
              2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (η0 : ℂ)) +
            (-(Real.pi : ℂ) / (a : ℂ)) *
              ((m0 : ℂ) + Complex.I * (-((a : ℂ) * (s0 : ℂ)) - Complex.I * (η0 : ℂ))) ^ 2
            = 2 * (Real.pi : ℂ) * Complex.I *
                ((s0 : ℂ) * ((m0 : ℂ) + (η0 : ℂ)) + (c0 : ℂ) * (η0 : ℂ)) -
              (Real.pi : ℂ) * ((a : ℂ)⁻¹) * ((m0 : ℂ) + (η0 : ℂ)) ^ 2 from
              poisson_sum_phase ha s0 c0 η0 m0]
        rw [show 2 * (Real.pi : ℂ) * Complex.I *
              ((s0 : ℂ) * ((m0 : ℂ) + (η0 : ℂ)) + (c0 : ℂ) * (η0 : ℂ)) -
                (Real.pi : ℂ) * ((a : ℂ)⁻¹) * ((m0 : ℂ) + (η0 : ℂ)) ^ 2
            = 2 * (Real.pi : ℂ) * Complex.I * (((((m0 : ℝ) + η0) * s0 + c0 * η0 : ℝ) : ℂ)) -
                (Real.pi : ℂ) * (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ)) by
              push_cast
              ring]

private lemma norm_poissonK {a : ℝ} (ha : 0 < a) (c0 η0 : ℝ) (m0 : ℤ) :
    ‖poissonK a c0 η0 m0‖ =
      (Real.sqrt a)⁻¹ * Real.exp (-Real.pi * a⁻¹ * ((m0 : ℝ) + η0) ^ 2) := by
  unfold poissonK
  rw [norm_mul]
  have hsqrt : ‖(Real.sqrt a : ℂ)⁻¹‖ = (Real.sqrt a)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr ha)]
  rw [hsqrt, Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (((c0 * (m0 : ℝ) : ℝ) : ℂ)) -
      (Real.pi : ℂ) * (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ))).re =
        -Real.pi * a⁻¹ * ((m0 : ℝ) + η0) ^ 2 := by
    rw [Complex.sub_re]
    have h1 : (-2 * (Real.pi : ℂ) * Complex.I *
        (((c0 * (m0 : ℝ) : ℝ) : ℂ))).re = 0 := by
      have hI : -2 * (Real.pi : ℂ) * Complex.I =
          Complex.I * (-2 * (Real.pi : ℂ)) := by ring
      rw [hI, mul_assoc, Complex.I_mul_re]
      simp [Complex.mul_im, Complex.ofReal_im]
    have h2 : ((Real.pi : ℂ) *
        (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ))).re =
        Real.pi * (a⁻¹ * ((m0 : ℝ) + η0) ^ 2) := by
      rw [Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [h1, h2]
    ring_nf
  rw [hre]

private lemma summable_norm_poissonK {a : ℝ} (ha : 0 < a) (c0 η0 : ℝ) :
    Summable (fun m0 : ℤ => ‖poissonK a c0 η0 m0‖) := by
  have h := summable_one_dim_shifted_gaussian
    (a := Real.pi * a⁻¹) (mul_pos Real.pi_pos (inv_pos.mpr ha)) (-η0)
  have hfun : (fun m0 : ℤ => ‖poissonK a c0 η0 m0‖) =
      fun m0 : ℤ => (Real.sqrt a)⁻¹ *
        Real.exp (-(Real.pi * a⁻¹) * ((m0 : ℝ) - (-η0)) ^ 2) := by
    funext m0
    rw [norm_poissonK ha]
    have hsq : ((m0 : ℝ) - (-η0)) ^ 2 = ((m0 : ℝ) + η0) ^ 2 := by ring
    rw [hsq]
    ring_nf
  rw [hfun]
  exact h.mul_left (Real.sqrt a)⁻¹

private lemma summable_exp_quadForm {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c : Fin D → ℝ) :
    Summable (fun z : Fin D → ℤ =>
      Real.exp (-Real.pi * quadForm Y ((fun i => (z i : ℝ)) - c))) := by
  have h := norm_gaussianAtom_summable Y hY c 0
  refine h.congr (fun z => ?_)
  rw [norm_gaussianAtom_eq_exp]

/-! ### Schur complement along the first coordinate -/

private def tailRow {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => Y 0 j.succ

private def tailMat {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Y.submatrix Fin.succ Fin.succ

private def schur {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  tailMat Y - (Y 0 0)⁻¹ • Matrix.vecMulVec (tailRow Y) (tailRow Y)

private lemma row_zero_succ_eq {n : ℕ} {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : Y.IsHermitian) (j : Fin n) :
    Y j.succ 0 = Y 0 j.succ := by
  simpa using (hY.apply j.succ 0).symm

private lemma quadForm_cons_real {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hY : Y.IsHermitian) (x0 : ℝ) (x' : Fin n → ℝ) :
    quadForm Y (Fin.cons x0 x') =
      Y 0 0 * x0 ^ 2 + 2 * x0 * dotProduct (tailRow Y) x' +
        quadForm (tailMat Y) x' := by
  let v : Fin (n + 1) → ℝ := Fin.cons x0 x'
  have hv0 : v 0 = x0 := by simp [v]
  have hvsucc : ∀ j : Fin n, v j.succ = x' j := fun j => by simp [v]
  have hsym : ∀ j : Fin n, Y j.succ 0 = Y 0 j.succ := fun j => row_zero_succ_eq hY j
  have hmul0 : (Y.mulVec v) 0 =
      Y 0 0 * x0 + ∑ j : Fin n, Y 0 j.succ * x' j := by
    simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_succ, hv0, hvsucc]
  have hmul_succ : ∀ j : Fin n, (Y.mulVec v) j.succ =
      Y j.succ 0 * x0 + ∑ i : Fin n, Y j.succ i.succ * x' i := by
    intro j
    simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_succ, hv0, hvsucc]
  change dotProduct v (Y.mulVec v) = _
  unfold tailRow tailMat
  rw [dotProduct, Fin.sum_univ_succ]
  rw [hmul0, hv0]
  have hsum : ∑ j : Fin n, v j.succ * (Y.mulVec v) j.succ =
      ∑ j : Fin n, x' j *
        (Y j.succ 0 * x0 + ∑ i : Fin n, Y j.succ i.succ * x' i) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hvsucc, hmul_succ j]
  rw [hsum]
  simp only [hsym]
  have hsplit : ∑ j : Fin n, x' j * (Y 0 j.succ * x0 +
        ∑ i : Fin n, Y j.succ i.succ * x' i) =
      (∑ j : Fin n, x' j * (Y 0 j.succ * x0)) +
        ∑ j : Fin n, x' j * ∑ i : Fin n, Y j.succ i.succ * x' i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  have h1 : ∑ j : Fin n, x' j * (Y 0 j.succ * x0) =
      x0 * ∑ j : Fin n, Y 0 j.succ * x' j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∑ j : Fin n, x' j * ∑ i : Fin n, Y j.succ i.succ * x' i =
      quadForm (tailMat Y) x' := by
    simp [quadForm, tailMat, dotProduct, Matrix.mulVec_apply]
  rw [h1, h2]
  simp only [dotProduct, tailMat]
  ring

private lemma dotProduct_smul_real {D : ℕ} (c : ℝ) (v w : Fin D → ℝ) :
    dotProduct v (c • w) = c * dotProduct v w := by
  rw [dotProduct, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma dotProduct_vecMulVec_mulVec {n : ℕ} (b x : Fin n → ℝ) :
    dotProduct x ((Matrix.vecMulVec b b).mulVec x) = (dotProduct b x) ^ 2 := by
  have hvec : ∀ i : Fin n, ((Matrix.vecMulVec b b).mulVec x) i =
      b i * (∑ j, b j * x j) := by
    intro i
    simp only [Matrix.mulVec_apply, Matrix.row_apply, Matrix.vecMulVec_apply,
      dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc dotProduct x ((Matrix.vecMulVec b b).mulVec x)
      = ∑ i, x i * (b i * (∑ j, b j * x j)) := by
        simp only [dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        rw [hvec i]
    _ = (∑ i, x i * b i) * (∑ j, b j * x j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = (dotProduct b x) ^ 2 := by
        have hcomm : (∑ i, x i * b i) = dotProduct b x := by
          simp only [dotProduct]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have hsum : (∑ j, b j * x j) = dotProduct b x := rfl
        rw [hcomm, hsum, pow_two]

private lemma quadForm_schur {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : Fin n → ℝ) :
    quadForm (schur Y) x =
      quadForm (tailMat Y) x - (Y 0 0)⁻¹ * (dotProduct (tailRow Y) x) ^ 2 := by
  have hmul : (schur Y).mulVec x = (tailMat Y).mulVec x -
      (Y 0 0)⁻¹ • (Matrix.vecMulVec (tailRow Y) (tailRow Y)).mulVec x := by
    rw [schur, Matrix.sub_mulVec, Matrix.smul_mulVec]
  calc quadForm (schur Y) x
      = dotProduct x ((tailMat Y).mulVec x -
          (Y 0 0)⁻¹ • (Matrix.vecMulVec (tailRow Y) (tailRow Y)).mulVec x) := by
        rw [quadForm, hmul]
    _ = dotProduct x ((tailMat Y).mulVec x) -
          dotProduct x ((Y 0 0)⁻¹ •
            (Matrix.vecMulVec (tailRow Y) (tailRow Y)).mulVec x) := by
        rw [dotProduct_sub]
    _ = quadForm (tailMat Y) x -
          (Y 0 0)⁻¹ *
            dotProduct x ((Matrix.vecMulVec (tailRow Y) (tailRow Y)).mulVec x) := by
        rw [dotProduct_smul_real]
        rfl
    _ = quadForm (tailMat Y) x - (Y 0 0)⁻¹ * (dotProduct (tailRow Y) x) ^ 2 := by
        rw [dotProduct_vecMulVec_mulVec]

private lemma quadForm_schur_eq_cons {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hY : Y.PosDef) (x : Fin n → ℝ) :
    quadForm (schur Y) x =
      quadForm Y (Fin.cons (-(Y 0 0)⁻¹ * dotProduct (tailRow Y) x) x) := by
  have ha : Y 0 0 ≠ 0 := (hY.diag_pos (i := 0)).ne'
  rw [quadForm_cons_real Y hY.isHermitian, quadForm_schur]
  field_simp [ha]
  ring

private lemma schur_posDef {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hY : Y.PosDef) : (schur Y).PosDef := by
  have hHerm : (schur Y).IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    simp only [star_trivial]
    unfold schur tailMat tailRow
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    have hsym : Y j.succ i.succ = Y i.succ j.succ := by
      have h := hY.isHermitian.apply i.succ j.succ
      simpa using h
    rw [hsym]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  let v : Fin (n + 1) → ℝ :=
    Fin.cons (-(Y 0 0)⁻¹ * dotProduct (tailRow Y) x) x
  have hvne : v ≠ 0 := by
    intro hv
    apply hx
    funext j
    have h := congrFun hv j.succ
    simpa [v] using h
  have hpos : 0 < quadForm Y v := by
    have h := hY.dotProduct_mulVec_pos hvne
    have hstar : star v = v := by funext i; simp
    rw [hstar] at h
    simpa [quadForm, v] using h
  have hq : quadForm (schur Y) x = quadForm Y v := by
    simpa [v] using quadForm_schur_eq_cons Y hY x
  have hpos2 : 0 < quadForm (schur Y) x := by rwa [hq]
  have hstarx : star x = x := by funext i; simp
  rw [hstarx]
  simpa [quadForm] using hpos2

private lemma fin_cons_sub_real {D : ℕ} (c : Fin (D + 1) → ℝ) (t : ℝ) (x' : Fin D → ℝ) :
    Fin.cons t x' - c = Fin.cons (t - c 0) (x' - fun j => c j.succ) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

private lemma dotProduct_cons_sub_real {D : ℕ} (c η : Fin (D + 1) → ℝ)
    (t : ℝ) (x' : Fin D → ℝ) :
    dotProduct (Fin.cons t x' - c) η =
      (t - c 0) * η 0 +
        dotProduct (x' - fun j => c j.succ) (fun j => η j.succ) := by
  rw [fin_cons_sub_real]
  simp only [dotProduct]
  rw [Fin.sum_univ_succ]
  simp

private lemma quadForm_cons_sub_schur {D : ℕ} (Y : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hY : Y.PosDef) (c : Fin (D + 1) → ℝ) (t : ℝ) (x' : Fin D → ℝ) :
    quadForm Y (Fin.cons t x' - c) =
      (Y 0 0) *
          (t + ((Y 0 0)⁻¹ * dotProduct (tailRow Y) (x' - fun j => c j.succ) - c 0)) ^ 2 +
        quadForm (schur Y) (x' - fun j => c j.succ) := by
  rw [fin_cons_sub_real, quadForm_cons_real Y hY.isHermitian, quadForm_schur]
  have hne : Y 0 0 ≠ 0 := ne_of_gt (hY.diag_pos (i := 0))
  field_simp [hne]
  ring

private lemma g_cons_eq_mul_F1 {D : ℕ} (Y : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hY : Y.PosDef) (c η : Fin (D + 1) → ℝ) (t : ℝ) (x' : Fin D → ℝ) :
    g Y c η (Fin.cons t x') =
      g (schur Y) (fun j => c j.succ) (fun j => η j.succ) x' *
        poissonF1 (Y 0 0)
          ((Y 0 0)⁻¹ * dotProduct (tailRow Y) (x' - fun j => c j.succ) - c 0)
          (c 0) (η 0) t := by
  unfold g poissonF1
  rw [quadForm_cons_sub_schur Y hY, dotProduct_cons_sub_real]
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

/-! ### Integrability of Gaussian exponentials -/

private lemma integrable_gaussian_complex {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hA : A.PosDef) (ξ : Fin D → ℝ) :
    Integrable (fun x : Fin D → ℝ =>
      Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ)))
      (volume : Measure (Fin D → ℝ)) := by
  by_contra h
  have h0 : ∫ x : Fin D → ℝ,
      Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ)) = 0 :=
    integral_undef h
  have hax := gaussian_fourier_integral_posDef A hA ξ (fun _ => 0) (fun _ => 0)
  have hfun : (fun x : Fin D → ℝ =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - ξ) (fun _ => 0) : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x (fun _ => 0) : ℝ) : ℂ)))
      = fun x : Fin D → ℝ =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ)) := by
    funext x
    simp
  rw [hfun] at hax
  have hrhs : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct ξ (fun _ => 0) : ℝ) : ℂ)) *
        ((Real.sqrt A.det : ℂ)⁻¹ * Complex.exp (-(Real.pi : ℂ) *
          (quadForm A⁻¹ ((fun _ => 0) + (fun _ => 0)) : ℂ))) =
      (Real.sqrt A.det : ℂ)⁻¹ := by
    simp [dotProduct, quadForm, Matrix.mulVec]
  rw [hrhs] at hax
  have hdet : 0 < A.det := hA.det_pos
  have hsqrt : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hdet
  have hsqrtC : (Real.sqrt A.det : ℂ) ≠ 0 := by exact_mod_cast hsqrt.ne'
  have hne : (Real.sqrt A.det : ℂ)⁻¹ ≠ 0 := inv_ne_zero hsqrtC
  rw [h0] at hax
  exact hne hax.symm

private lemma norm_complex_gaussian_eq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (ξ x : Fin D → ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ))‖ =
      Real.exp (-Real.pi * quadForm A (x - ξ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

private lemma integrable_gaussian_real {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hA : A.PosDef) (ξ : Fin D → ℝ) :
    Integrable (fun x : Fin D → ℝ => Real.exp (-Real.pi * quadForm A (x - ξ)))
      (volume : Measure (Fin D → ℝ)) := by
  have hc := integrable_gaussian_complex A hA ξ
  have hnorm := hc.norm
  refine hnorm.congr (Filter.Eventually.of_forall ?_)
  intro x
  exact norm_complex_gaussian_eq A ξ x

private lemma continuous_finset_sum_fun {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X => (0 : ℝ))
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma continuous_quadForm {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) :
    Continuous (fun v : Fin D → ℝ => quadForm Y v) := by
  have hfun : (fun v : Fin D → ℝ => quadForm Y v) =
      fun v => ∑ i ∈ Finset.univ, v i * ∑ j ∈ Finset.univ, Y i j * v j := by
    funext v
    simp [quadForm, dotProduct, Matrix.mulVec_apply]
  rw [hfun]
  exact continuous_finset_sum_fun Finset.univ _ (fun i _ =>
    (continuous_apply i).mul (continuous_finset_sum_fun Finset.univ _ (fun j _ =>
      continuous_const.mul (continuous_apply j))))

private lemma integrable_gaussian_fourier {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c η m : Fin D → ℝ) :
    Integrable (fun x : Fin D → ℝ =>
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x m : ℝ) : ℂ)))
      (volume : Measure (Fin D → ℝ)) := by
  have hdom : Integrable (fun x : Fin D → ℝ =>
      Real.exp (-Real.pi * quadForm Y (x - c))) volume :=
    integrable_gaussian_real Y hY c
  have hsub : Continuous (fun x : Fin D → ℝ => x - c) :=
    continuous_id.sub continuous_const
  have hquad : Continuous (fun x : Fin D → ℝ => quadForm Y (x - c)) :=
    (continuous_quadForm Y).comp hsub
  have hdot : ∀ η : Fin D → ℝ, Continuous (fun x : Fin D → ℝ => dotProduct x η) := by
    intro η
    have hfun : (fun x : Fin D → ℝ => dotProduct x η) =
        fun x => ∑ i ∈ Finset.univ, x i * η i := by
      funext x
      simp [dotProduct]
    rw [hfun]
    exact continuous_finset_sum_fun Finset.univ _ (fun i _ =>
      (continuous_apply i).mul continuous_const)
  have hFcont : Continuous (fun x : Fin D → ℝ =>
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x m : ℝ) : ℂ))) := by
    refine Complex.continuous_exp.comp ?_
    have h1 : Continuous (fun x : Fin D → ℝ =>
        -(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hquad)
    have h2 : Continuous (fun x : Fin D → ℝ =>
        2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct (x - c) η : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp ((hdot η).comp hsub))
    have h3 : Continuous (fun x : Fin D → ℝ =>
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x m : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (hdot m))
    exact (h1.sub h2).sub h3
  have hnorm_eq : ∀ x : Fin D → ℝ,
      ‖Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x m : ℝ) : ℂ))‖ =
        Real.exp (-Real.pi * quadForm Y (x - c)) := by
    intro x
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  exact MeasureTheory.Integrable.mono' hdom hFcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => le_of_eq (hnorm_eq x)))

private lemma gaussian_shift_exp_identity {D : ℕ} (lam z y : Fin D → ℝ) (dotcm : ℝ) :
    (-(Real.pi : ℂ) * ((∑ i, lam i * (y i) ^ 2 : ℝ) : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * ((∑ i, y i * z i : ℝ) : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * (dotcm : ℂ))
    = (-2 * (Real.pi : ℂ) * Complex.I * (dotcm : ℂ)) +
      (-∑ i, ((Real.pi : ℂ) * (lam i : ℂ)) * (y i : ℂ) ^ 2 +
        ∑ i, ((-2 * (Real.pi : ℂ) * Complex.I) * (z i : ℂ)) * (y i : ℂ)) := by
  push_cast
  rw [show (∑ x : Fin D, (y x : ℂ) * (z x : ℂ)) =
      ∑ x : Fin D, (z x : ℂ) * (y x : ℂ) by
    apply Finset.sum_congr rfl
    intro i _
    ring]
  have hT1 : (∑ i : Fin D, ((Real.pi : ℂ) * (lam i : ℂ)) * (y i : ℂ) ^ 2) =
      (Real.pi : ℂ) * (∑ i : Fin D, (lam i : ℂ) * (y i : ℂ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hT2 : (∑ i : Fin D, ((-2 * (Real.pi : ℂ) * Complex.I) * (z i : ℂ)) *
        (y i : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I *
        (∑ i : Fin D, (z i : ℂ) * (y i : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hT1, hT2]
  ring

private lemma dotProduct_comm_real {D : ℕ} (v w : Fin D → ℝ) :
    dotProduct v w = dotProduct w v := by
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma poissonI1_mul_g_eq {D : ℕ} (S : Matrix (Fin D) (Fin D) ℝ)
    (c' η' b : Fin D → ℝ) {a : ℝ} (ha : 0 < a) (c0 η0 : ℝ) (m0 : ℤ) (x' : Fin D → ℝ) :
    g S c' η' x' *
        poissonI1 a (a⁻¹ * dotProduct b (x' - c') - c0) c0 η0 m0 =
      poissonK a c0 η0 m0 *
        g S c' (fun j => η' j - (a⁻¹ * ((m0 : ℝ) + η0)) * b j) x' := by
  let A : ℂ := -(Real.pi : ℂ) * (quadForm S (x' - c') : ℂ) -
    2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x' - c') η' : ℝ) : ℂ)
  let B : ℂ := 2 * (Real.pi : ℂ) * Complex.I *
        (((((m0 : ℝ) + η0) * (a⁻¹ * dotProduct b (x' - c') - c0) + c0 * η0 : ℝ) : ℂ)) -
      (Real.pi : ℂ) * (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ))
  let C : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (((c0 * (m0 : ℝ) : ℝ) : ℂ)) -
      (Real.pi : ℂ) * (((a⁻¹ * ((m0 : ℝ) + η0) ^ 2 : ℝ) : ℂ))
  let E : ℂ := -(Real.pi : ℂ) * (quadForm S (x' - c') : ℂ) -
    2 * (Real.pi : ℂ) * Complex.I *
      ((dotProduct (x' - c') (fun j => η' j - (a⁻¹ * ((m0 : ℝ) + η0)) * b j) : ℝ) : ℂ)
  have hdot : dotProduct (x' - c') (fun j => η' j - (a⁻¹ * ((m0 : ℝ) + η0)) * b j) =
      dotProduct (x' - c') η' -
        (a⁻¹ * ((m0 : ℝ) + η0)) * dotProduct b (x' - c') := by
    have hfun : (fun j : Fin D => η' j - (a⁻¹ * ((m0 : ℝ) + η0)) * b j) =
        η' - (a⁻¹ * ((m0 : ℝ) + η0)) • b := by
      funext j
      simp [Pi.smul_apply]
    rw [hfun, dotProduct_sub, dotProduct_smul_real, dotProduct_comm_real (x' - c') b]
  have hL : g S c' η' x' *
        poissonI1 a (a⁻¹ * dotProduct b (x' - c') - c0) c0 η0 m0 =
      (Real.sqrt a : ℂ)⁻¹ * Complex.exp (A + B) := by
    unfold g poissonI1
    rw [show Complex.exp A * ((Real.sqrt a : ℂ)⁻¹ * Complex.exp B) =
        (Real.sqrt a : ℂ)⁻¹ * (Complex.exp A * Complex.exp B) by ring]
    rw [← Complex.exp_add]
  have hR : poissonK a c0 η0 m0 *
        g S c' (fun j => η' j - (a⁻¹ * ((m0 : ℝ) + η0)) * b j) x' =
      (Real.sqrt a : ℂ)⁻¹ * Complex.exp (C + E) := by
    unfold poissonK g
    rw [mul_assoc, ← Complex.exp_add]
  have hAB : A + B = C + E := by
    dsimp [A, B, C, E]
    rw [hdot]
    push_cast
    field_simp [ne_of_gt ha]
    ring
  calc g S c' η' x' *
        poissonI1 a (a⁻¹ * dotProduct b (x' - c') - c0) c0 η0 m0
      = (Real.sqrt a : ℂ)⁻¹ * Complex.exp (A + B) := hL
    _ = (Real.sqrt a : ℂ)⁻¹ * Complex.exp (C + E) := by rw [hAB]
    _ = poissonK a c0 η0 m0 *
        g S c' (fun j => η' j - (a⁻¹ * ((m0 : ℝ) + η0)) * b j) x' := hR.symm

private lemma integral_g_mul_fourier_eq {D : ℕ} (Y : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hY : Y.PosDef) (c η : Fin (D + 1) → ℝ) (m0 : ℤ) (x' : Fin D → ℝ) :
    (∫ t : ℝ, g Y c η (Fin.cons t x') *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((t * (m0 : ℝ) : ℝ) : ℂ))))
      = poissonK (Y 0 0) (c 0) (η 0) m0 *
        g (schur Y) (fun j => c j.succ)
          (fun j => η j.succ - ((Y 0 0)⁻¹ * ((m0 : ℝ) + η 0)) * tailRow Y j) x' := by
  have ha : 0 < Y 0 0 := hY.diag_pos (i := 0)
  let s0 : ℝ := (Y 0 0)⁻¹ * dotProduct (tailRow Y) (x' - fun j => c j.succ) - c 0
  have hfun : ∀ t : ℝ, g Y c η (Fin.cons t x') *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((t * (m0 : ℝ) : ℝ) : ℂ)))
      = g (schur Y) (fun j => c j.succ) (fun j => η j.succ) x' *
        (poissonF1 (Y 0 0) s0 (c 0) (η 0) t *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((t * (m0 : ℝ) : ℝ) : ℂ)))) := by
    intro t
    rw [g_cons_eq_mul_F1 Y hY c η t x']
    ring
  calc (∫ t : ℝ, g Y c η (Fin.cons t x') *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((t * (m0 : ℝ) : ℝ) : ℂ))))
      = ∫ t : ℝ, g (schur Y) (fun j => c j.succ) (fun j => η j.succ) x' *
          (poissonF1 (Y 0 0) s0 (c 0) (η 0) t *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (((t * (m0 : ℝ) : ℝ) : ℂ)))) := by
          apply integral_congr_ae
          filter_upwards with t
          exact hfun t
    _ = g (schur Y) (fun j => c j.succ) (fun j => η j.succ) x' *
          ∫ t : ℝ, poissonF1 (Y 0 0) s0 (c 0) (η 0) t *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (((t * (m0 : ℝ) : ℝ) : ℂ))) := by
          rw [MeasureTheory.integral_const_mul]
    _ = g (schur Y) (fun j => c j.succ) (fun j => η j.succ) x' *
          poissonI1 (Y 0 0) s0 (c 0) (η 0) m0 := by
          rw [integral_poissonF1_fourier ha s0 (c 0) (η 0) m0]
    _ = poissonK (Y 0 0) (c 0) (η 0) m0 *
          g (schur Y) (fun j => c j.succ)
            (fun j => η j.succ - ((Y 0 0)⁻¹ * ((m0 : ℝ) + η 0)) * tailRow Y j) x' := by
          simpa [s0] using poissonI1_mul_g_eq (schur Y) (fun j => c j.succ)
            (fun j => η j.succ) (tailRow Y) ha (c 0) (η 0) m0 x'

private lemma integral_fourier_eq {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c η : Fin D → ℝ) (m : Fin D → ℤ) :
    (∫ x : Fin D → ℝ, g Y c η x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ)))
      = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct c (fun i => (m i : ℝ)) : ℝ) : ℂ)) *
        ((Real.sqrt Y.det : ℂ)⁻¹ * Complex.exp (-(Real.pi : ℂ) *
          (quadForm Y⁻¹ ((fun i => (m i : ℝ)) + η) : ℂ))) := by
  have hfun : (fun x : Fin D → ℝ => g Y c η x * Complex.exp (-2 * (Real.pi : ℂ) *
        Complex.I * ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ))) =
      fun x : Fin D → ℝ => Complex.exp (-(Real.pi : ℂ) * (quadForm Y (x - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - c) η : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ)) := by
    funext x
    exact g_mul_exp_eq Y c η x (fun i => (m i : ℝ))
  rw [hfun]
  exact gaussian_fourier_integral_posDef Y hY c η (fun i => (m i : ℝ))

private lemma summable_integral_fourier {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c η : Fin D → ℝ) :
    Summable (fun m : Fin D → ℤ =>
      ∫ x : Fin D → ℝ, g Y c η x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ))) := by
  have hnorm := norm_gaussianAtom_summable Y⁻¹ hY.inv (-η) 0
  have hprod : Summable (fun m : Fin D → ℤ =>
      (Real.sqrt Y.det)⁻¹ *
        ‖gaussianAtom Y⁻¹ (-η) 0 (fun i => (m i : ℝ))‖) :=
    hnorm.mul_left (Real.sqrt Y.det)⁻¹
  have hnorm_int : Summable (fun m : Fin D → ℤ =>
      ‖∫ x : Fin D → ℝ, g Y c η x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ))‖) := by
    refine hprod.congr (fun m => ?_)
    rw [integral_fourier_eq Y hY c η m]
    rw [norm_mul, norm_mul]
    have h1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct c (fun i => (m i : ℝ)) : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have h2 : ‖(Real.sqrt Y.det : ℂ)⁻¹‖ = (Real.sqrt Y.det)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hY.det_pos)]
    have h3 : ‖Complex.exp (-(Real.pi : ℂ) *
        (quadForm Y⁻¹ ((fun i => (m i : ℝ)) + η) : ℂ))‖ =
        Real.exp (-Real.pi * quadForm Y⁻¹ ((fun i => (m i : ℝ)) + η)) := by
      rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) *
          (quadForm Y⁻¹ ((fun i => (m i : ℝ)) + η) : ℂ)).re =
          -Real.pi * quadForm Y⁻¹ ((fun i => (m i : ℝ)) + η) := by
        rw [Complex.mul_re]
        simp [Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
    rw [h1, h2, h3, one_mul]
    rw [norm_gaussianAtom_eq_exp]
    have harg : (fun i : Fin D => (m i : ℝ)) - (-η) =
        (fun i : Fin D => (m i : ℝ)) + η := by
      funext i
      simp
    rw [harg]
  exact Summable.of_norm hnorm_int

private lemma real_cons_fun {D : ℕ} (n : ℤ) (z' : Fin D → ℤ) :
    (fun i : Fin (D + 1) =>
        ((Fin.cons (α := fun _ : Fin (D + 1) => ℤ) n z' i : ℤ) : ℝ)) =
      Fin.cons (α := fun _ : Fin (D + 1) => ℝ) (n : ℝ) (fun j => (z' j : ℝ)) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

private lemma dotProduct_cons_real {D : ℕ} (t : ℝ) (x' : Fin D → ℝ)
    (m0 : ℝ) (m' : Fin D → ℝ) :
    dotProduct (Fin.cons t x') (Fin.cons m0 m') = t * m0 + dotProduct x' m' := by
  simp only [dotProduct]
  rw [Fin.sum_univ_succ]
  simp

private lemma integral_piFinSuccAbove {D : ℕ} (F : (Fin (D + 1) → ℝ) → ℂ)
    (hF : Integrable F (volume : Measure (Fin (D + 1) → ℝ))) :
    (∫ x : Fin (D + 1) → ℝ, F x) =
      ∫ x' : Fin D → ℝ, ∫ t : ℝ, F (Fin.cons t x') := by
  let e : (Fin (D + 1) → ℝ) ≃ᵐ ℝ × (Fin D → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0
  have hesym : ∀ p : ℝ × (Fin D → ℝ), e.symm p = Fin.cons p.1 p.2 := by
    intro p
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hpres : MeasurePreserving (⇑e) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0
  have hpres_symm : MeasurePreserving (⇑e.symm) volume volume := hpres.symm
  have hFp' : Integrable (F ∘ e.symm) (volume.prod volume) :=
    (hpres_symm.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hFp : Integrable (fun p : ℝ × (Fin D → ℝ) => F (Fin.cons p.1 p.2))
      (volume.prod volume) := by
    convert hFp' using 1
    funext p
    simp [Function.comp, hesym p]
  have hcomp := MeasureTheory.MeasurePreserving.integral_comp' hpres_symm F
  rw [← hcomp]
  have hsymm_fun : (fun p : ℝ × (Fin D → ℝ) => F (e.symm p)) =
      fun p => F (Fin.cons p.1 p.2) := by
    funext p
    rw [hesym p]
  rw [hsymm_fun]
  exact MeasureTheory.integral_prod_symm
    (fun p : ℝ × (Fin D → ℝ) => F (Fin.cons p.1 p.2)) hFp

private lemma integral_cons_eq {D : ℕ} (Y : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hY : Y.PosDef) (c η : Fin (D + 1) → ℝ) (m0 : ℤ) (m' : Fin D → ℤ) :
    let m : Fin (D + 1) → ℤ := Fin.cons m0 m'
    (∫ x : Fin (D + 1) → ℝ, g Y c η x *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ)))
      = poissonK (Y 0 0) (c 0) (η 0) m0 *
        ∫ x' : Fin D → ℝ, g (schur Y) (fun j => c j.succ)
          (fun j => η j.succ - ((Y 0 0)⁻¹ * ((m0 : ℝ) + η 0)) * tailRow Y j) x' *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct x' (fun j => (m' j : ℝ)) : ℝ) : ℂ)) := by
  intro m
  let mR : Fin (D + 1) → ℝ := fun i => (m i : ℝ)
  let m'R : Fin D → ℝ := fun j => (m' j : ℝ)
  let F : (Fin (D + 1) → ℝ) → ℂ := fun x => g Y c η x *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x mR : ℝ) : ℂ))
  have hFint : Integrable F volume := by
    refine (integrable_gaussian_fourier Y hY c η mR).congr ?_
    filter_upwards with x
    dsimp [F]
    exact (g_mul_exp_eq Y c η x mR).symm
  have hiter := integral_piFinSuccAbove F hFint
  have hFcons : ∀ (t : ℝ) (x' : Fin D → ℝ),
      F (Fin.cons t x') =
        (g Y c η (Fin.cons t x') *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (((t * (m0 : ℝ) : ℝ) : ℂ)))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct x' m'R : ℝ) : ℂ)) := by
    intro t x'
    dsimp [F]
    have hm : mR = Fin.cons (m0 : ℝ) m'R := by
      funext i
      refine Fin.cases ?_ ?_ i <;> simp [mR, m, m'R]
    rw [hm, dotProduct_cons_real]
    have hexp : -2 * (Real.pi : ℂ) * Complex.I *
          (((t * (m0 : ℝ) + dotProduct x' m'R : ℝ) : ℂ)) =
        (-2 * (Real.pi : ℂ) * Complex.I * (((t * (m0 : ℝ) : ℝ) : ℂ))) +
        (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x' m'R : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add]
    ring
  have htint : ∀ x' : Fin D → ℝ,
      (∫ t : ℝ, F (Fin.cons t x')) =
        (∫ t : ℝ, g Y c η (Fin.cons t x') *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (((t * (m0 : ℝ) : ℝ) : ℂ)))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct x' m'R : ℝ) : ℂ)) := by
    intro x'
    simp_rw [hFcons]
    exact MeasureTheory.integral_mul_const _ _
  have hxint : ∀ x' : Fin D → ℝ,
      (∫ t : ℝ, F (Fin.cons t x')) =
        (poissonK (Y 0 0) (c 0) (η 0) m0 *
          g (schur Y) (fun j => c j.succ)
            (fun j => η j.succ - ((Y 0 0)⁻¹ * ((m0 : ℝ) + η 0)) * tailRow Y j) x') *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct x' m'R : ℝ) : ℂ)) := by
    intro x'
    rw [htint x', integral_g_mul_fourier_eq Y hY c η m0 x']
  rw [hiter]
  simp_rw [hxint]
  simp_rw [show ∀ x' : Fin D → ℝ,
      (poissonK (Y 0 0) (c 0) (η 0) m0 *
        g (schur Y) (fun j => c j.succ)
          (fun j => η j.succ - ((Y 0 0)⁻¹ * ((m0 : ℝ) + η 0)) * tailRow Y j) x') *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct x' m'R : ℝ) : ℂ)) =
      poissonK (Y 0 0) (c 0) (η 0) m0 *
        (g (schur Y) (fun j => c j.succ)
          (fun j => η j.succ - ((Y 0 0)⁻¹ * ((m0 : ℝ) + η 0)) * tailRow Y j) x' *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct x' m'R : ℝ) : ℂ))) from fun x' => by ring]
  rw [MeasureTheory.integral_const_mul]

private lemma summable_prod_poissonK_g {D : ℕ} (S : Matrix (Fin D) (Fin D) ℝ)
    (c' : Fin D → ℝ) (η' : ℤ → Fin D → ℝ) (K : ℤ → ℂ)
    (hK : Summable (fun m0 : ℤ => ‖K m0‖))
    (hE : Summable (fun z' : Fin D → ℤ =>
      Real.exp (-Real.pi * quadForm S ((fun j => (z' j : ℝ)) - c')))) :
    Summable (fun p : ℤ × (Fin D → ℤ) =>
      K p.1 * g S c' (η' p.1) (fun j => (p.2 j : ℝ))) := by
  have hprod : Summable (fun p : ℤ × (Fin D → ℤ) =>
      ‖K p.1‖ * Real.exp (-Real.pi *
        quadForm S ((fun j => (p.2 j : ℝ)) - c'))) :=
    Summable.mul_of_nonneg (f := fun m0 : ℤ => ‖K m0‖)
      (g := fun z' : Fin D → ℤ =>
        Real.exp (-Real.pi * quadForm S ((fun j => (z' j : ℝ)) - c')))
      hK hE (fun _ => norm_nonneg _)
      (fun _ => (Real.exp_pos _).le)
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  rw [norm_mul, norm_g_eq_exp]

private lemma tsum_comm_prod {D : ℕ} {H : ℤ → (Fin D → ℤ) → ℂ}
    (hH : Summable (fun p : ℤ × (Fin D → ℤ) => H p.1 p.2)) :
    (∑' z' : Fin D → ℤ, ∑' m0 : ℤ, H m0 z') =
      ∑' m0 : ℤ, ∑' z' : Fin D → ℤ, H m0 z' :=
  hH.tsum_comm

theorem gaussian_poisson_eq_tsum_integral : ∀ {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (_hY : Y.PosDef) (c η : Fin D → ℝ),
    (∑' z : Fin D → ℤ, g Y c η (fun i => (z i : ℝ))) =
    ∑' m : Fin D → ℤ, ∫ x : Fin D → ℝ,
      g Y c η x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ)) := by
  intro D
  induction D with
  | zero =>
      intro Y hY c η
      have hg : ∀ (x : Fin 0 → ℝ), g Y c η x = 1 := by
        intro x
        unfold g
        simp [quadForm, dotProduct, Matrix.mulVec]
      have hsumZ : (∑' z : Fin 0 → ℤ, g Y c η (fun i => (z i : ℝ))) = 1 := by
        have hz : ∀ z : Fin 0 → ℤ, g Y c η (fun i => (z i : ℝ)) = 1 :=
          fun z => hg _
        simp_rw [hz]
        rw [tsum_eq_single (fun i : Fin 0 => i.elim0)
          (fun z hz' => absurd (funext fun i => i.elim0) hz')]
      have hsumR : (∑' m : Fin 0 → ℤ, ∫ x : Fin 0 → ℝ, g Y c η x *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ))) = 1 := by
        have hint : ∀ m : Fin 0 → ℤ, (∫ x : Fin 0 → ℝ, g Y c η x *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ))) = 1 := by
          intro m
          have hfun : ∀ x : Fin 0 → ℝ, g Y c η x *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ)) = 1 := by
            intro x
            simp [hg x, dotProduct]
          simp_rw [hfun]
          rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_of_empty]
          simp
        simp_rw [hint]
        rw [tsum_eq_single (fun i : Fin 0 => i.elim0)
          (fun z hz' => absurd (funext fun i => i.elim0) hz')]
      rw [hsumZ, hsumR]
  | succ D ih =>
      intro Y hY c η
      let a : ℝ := Y 0 0
      let b : Fin D → ℝ := tailRow Y
      let S : Matrix (Fin D) (Fin D) ℝ := schur Y
      let c0 : ℝ := c 0
      let c' : Fin D → ℝ := fun j => c j.succ
      let η0 : ℝ := η 0
      let η' : Fin D → ℝ := fun j => η j.succ
      let K : ℤ → ℂ := fun m0 => poissonK a c0 η0 m0
      let ηmod : ℤ → Fin D → ℝ := fun m0 j =>
        η j.succ - (a⁻¹ * ((m0 : ℝ) + η0)) * b j
      have ha : 0 < a := by dsimp [a]; exact hY.diag_pos (i := 0)
      have hS : S.PosDef := by dsimp [S]; exact schur_posDef Y hY
      let I : (Fin (D + 1) → ℤ) → ℂ := fun m =>
        ∫ x : Fin (D + 1) → ℝ, g Y c η x *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ))
      have hIsum : Summable I := by
        dsimp [I]
        exact summable_integral_fourier Y hY c η
      let eZ : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
      have hIsumP : Summable (fun p : ℤ × (Fin D → ℤ) => I (eZ p)) :=
        (Equiv.summable_iff eZ).mpr hIsum
      let H : ℤ → (Fin D → ℤ) → ℂ := fun m0 z' =>
        K m0 * g S c' (ηmod m0) (fun j => (z' j : ℝ))
      have hRHS1 : (∑' m : Fin (D + 1) → ℤ, I m) =
          ∑' m0 : ℤ, ∑' m' : Fin D → ℤ, K m0 *
            ∫ x' : Fin D → ℝ, g S c' (ηmod m0) x' *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                ((dotProduct x' (fun j => (m' j : ℝ)) : ℝ) : ℂ)) := by
        rw [← Equiv.tsum_eq eZ I, hIsumP.tsum_prod]
        apply tsum_congr
        intro m0
        apply tsum_congr
        intro m'
        have heZ : eZ (m0, m') = Fin.cons m0 m' := by
          simp [eZ, Fin.consEquiv_apply]
        rw [heZ]
        have hice := integral_cons_eq Y hY c η m0 m'
        simpa [I, K, ηmod, a, b, S, c0, c', η0, η'] using hice
      have hRHS2 : (∑' m0 : ℤ, ∑' m' : Fin D → ℤ, K m0 *
            ∫ x' : Fin D → ℝ, g S c' (ηmod m0) x' *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                ((dotProduct x' (fun j => (m' j : ℝ)) : ℝ) : ℂ))) =
          ∑' m0 : ℤ, K m0 * ∑' z' : Fin D → ℤ,
            g S c' (ηmod m0) (fun i => (z' i : ℝ)) := by
        apply tsum_congr
        intro m0
        rw [tsum_mul_left]
        rw [← ih S hS c' (ηmod m0)]
      let Gsum : (Fin (D + 1) → ℤ) → ℂ := fun z =>
        g Y c η (fun i => (z i : ℝ))
      have hGsum : Summable Gsum := by
        have h := norm_gaussianAtom_summable Y hY c (-η)
        have hg : Summable (fun z : Fin (D + 1) → ℤ =>
            gaussianAtom Y c (-η) (fun i => (z i : ℝ))) := Summable.of_norm h
        refine hg.congr (fun z => ?_)
        exact (g_eq_gaussianAtom Y c η (fun i => (z i : ℝ))).symm
      have hGsumP : Summable (fun p : ℤ × (Fin D → ℤ) => Gsum (eZ p)) :=
        (Equiv.summable_iff eZ).mpr hGsum
      let L : ℤ → (Fin D → ℤ) → ℂ := fun n z' =>
        g Y c η (Fin.cons (n : ℝ) (fun j => (z' j : ℝ)))
      have hLsum : Summable (fun p : ℤ × (Fin D → ℤ) => L p.1 p.2) := by
        refine hGsumP.congr (fun p => ?_)
        rcases p with ⟨n, z'⟩
        dsimp [Gsum, L, eZ]
        rw [real_cons_fun]
      have hLHSre : (∑' z : Fin (D + 1) → ℤ, Gsum z) =
          ∑' z' : Fin D → ℤ, ∑' n : ℤ, L n z' := by
        rw [← Equiv.tsum_eq eZ Gsum]
        have h1 : (∑' p : ℤ × (Fin D → ℤ), Gsum (eZ p)) =
            ∑' p : ℤ × (Fin D → ℤ), L p.1 p.2 := by
          apply tsum_congr
          rintro ⟨n, z'⟩
          dsimp [Gsum, L, eZ]
          rw [real_cons_fun]
        rw [h1, hLsum.tsum_prod]
        exact (hLsum.prod_symm).tsum_comm
      have hLHSz : ∀ z' : Fin D → ℤ,
          (∑' n : ℤ, L n z') =
            ∑' m0 : ℤ, H m0 z' := by
        intro z'
        let x' : Fin D → ℝ := fun j => (z' j : ℝ)
        let s0 : ℝ := a⁻¹ * dotProduct b (x' - c') - c0
        have hfun : ∀ n : ℤ, L n z' =
            g S c' η' x' * poissonF1 a s0 c0 η0 (n : ℝ) := by
          intro n
          simpa [L, x', s0, a, b, S, c', η', c0, η0] using
            g_cons_eq_mul_F1 Y hY c η (n : ℝ) x'
        calc (∑' n : ℤ, L n z')
            = ∑' n : ℤ, g S c' η' x' * poissonF1 a s0 c0 η0 (n : ℝ) := by
                apply tsum_congr
                intro n
                exact hfun n
          _ = g S c' η' x' * ∑' n : ℤ, poissonF1 a s0 c0 η0 (n : ℝ) :=
                tsum_mul_left
          _ = g S c' η' x' * ∑' m0 : ℤ, poissonI1 a s0 c0 η0 m0 := by
                rw [poisson_1d ha s0 c0 η0]
          _ = ∑' m0 : ℤ, g S c' η' x' * poissonI1 a s0 c0 η0 m0 := by
                rw [← tsum_mul_left]
          _ = ∑' m0 : ℤ, H m0 z' := by
                apply tsum_congr
                intro m0
                have h := poissonI1_mul_g_eq S c' η' b ha c0 η0 m0 x'
                have hH : H m0 z' =
                    poissonK a c0 η0 m0 *
                      g S c' (fun j => η' j - (a⁻¹ * ((m0 : ℝ) + η0)) * b j) x' := by
                  dsimp [H, K, ηmod, η', x']
                rw [hH]
                exact h
      have hLHS_H : (∑' z : Fin (D + 1) → ℤ, Gsum z) =
          ∑' z' : Fin D → ℤ, ∑' m0 : ℤ, H m0 z' := by
        rw [hLHSre]
        apply tsum_congr
        intro z'
        exact hLHSz z'
      have hKsum : Summable (fun m0 : ℤ => ‖K m0‖) := by
        dsimp [K]
        exact summable_norm_poissonK ha c0 η0
      have hEsum : Summable (fun z' : Fin D → ℤ =>
          Real.exp (-Real.pi * quadForm S ((fun j => (z' j : ℝ)) - c'))) :=
        summable_exp_quadForm S hS c'
      have hHsum : Summable (fun p : ℤ × (Fin D → ℤ) => H p.1 p.2) :=
        summable_prod_poissonK_g S c' ηmod K hKsum hEsum
      have hHcomm : (∑' z' : Fin D → ℤ, ∑' m0 : ℤ, H m0 z') =
          ∑' m0 : ℤ, ∑' z' : Fin D → ℤ, H m0 z' := tsum_comm_prod hHsum
      have hHpull : (∑' m0 : ℤ, ∑' z' : Fin D → ℤ, H m0 z') =
          ∑' m0 : ℤ, K m0 * ∑' z' : Fin D → ℤ,
            g S c' (ηmod m0) (fun i => (z' i : ℝ)) := by
        apply tsum_congr
        intro m0
        exact tsum_mul_left
      rw [show (∑' z : Fin (D + 1) → ℤ, g Y c η (fun i => (z i : ℝ))) =
          ∑' z : Fin (D + 1) → ℤ, Gsum z from rfl]
      rw [show (∑' m : Fin (D + 1) → ℤ, ∫ x : Fin (D + 1) → ℝ,
          g Y c η x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct x (fun i => (m i : ℝ)) : ℝ) : ℂ))) =
          ∑' m : Fin (D + 1) → ℤ, I m from rfl]
      rw [hRHS1, hRHS2, hLHS_H, hHcomm, hHpull]

theorem gaussian_poisson_summation_posDef {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c η : Fin D → ℝ) :
    (∑' z : Fin D → ℤ, Complex.exp (-(Real.pi : ℂ) *
        (quadForm Y ((fun i => (z i : ℝ)) - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct ((fun i => (z i : ℝ)) - c) η : ℝ) : ℂ)))
      = ∑' m : Fin D → ℤ,
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((dotProduct c (fun i => (m i : ℝ)) : ℝ) : ℂ)) *
            ((Real.sqrt Y.det : ℂ)⁻¹ *
              Complex.exp (-(Real.pi : ℂ) *
                (quadForm Y⁻¹ ((fun i => (m i : ℝ)) + η) : ℂ))) := by
  have hleft : (∑' z : Fin D → ℤ, Complex.exp (-(Real.pi : ℂ) *
        (quadForm Y ((fun i => (z i : ℝ)) - c) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct ((fun i => (z i : ℝ)) - c) η : ℝ) : ℂ))) =
      ∑' z : Fin D → ℤ, g Y c η (fun i => (z i : ℝ)) := rfl
  rw [hleft, gaussian_poisson_eq_tsum_integral Y hY c η]
  apply tsum_congr
  intro m
  rw [integral_fourier_eq Y hY c η m]

/-! ## Part E: Gaussian Fourier L¹ bound -/

private def intVec {D : ℕ} (z : Fin D → ℤ) : Fin D → ℝ := fun i => (z i : ℝ)

@[simp] private lemma intVec_eq {D : ℕ} (z : Fin D → ℤ) :
    intVec z = fun i => (z i : ℝ) := rfl

private instance intVecVAdd (D : ℕ) : VAdd (Fin D → ℤ) (Fin D → ℝ) :=
  ⟨fun m x => x + intVec m⟩

private instance intVecAddAction (D : ℕ) : AddAction (Fin D → ℤ) (Fin D → ℝ) where
  zero_vadd := by
    intro x
    funext i
    change x i + (((0 : Fin D → ℤ) i) : ℝ) = x i
    simp
  add_vadd := by
    intro a b x
    funext i
    change x i + ((a i + b i : ℤ) : ℝ) =
      x i + ((b i : ℤ) : ℝ) + ((a i : ℤ) : ℝ)
    push_cast
    ring

private instance intVecMeasurableConstVAdd (D : ℕ) :
    MeasurableConstVAdd (Fin D → ℤ) (Fin D → ℝ) where
  measurable_const_vadd := fun m => by
    change Measurable (fun x : Fin D → ℝ => x + intVec m)
    exact (continuous_id.add continuous_const).measurable

private instance intVecVAddInvariantMeasure (D : ℕ) :
    VAddInvariantMeasure (Fin D → ℤ) (Fin D → ℝ) (volume : Measure (Fin D → ℝ)) where
  measure_preimage_vadd := by
    intro m s hs
    have h : (fun x : Fin D → ℝ => m +ᵥ x) = fun x => x + intVec m := rfl
    rw [h]
    exact measure_preimage_add_right volume (intVec m) s

private lemma volume_unitCube (D : ℕ) : volume (unitCube D) = 1 := by
  unfold unitCube
  rw [volume_pi_pi]
  simp [Real.volume_Ico]

private lemma measurableSet_unitCube (D : ℕ) : MeasurableSet (unitCube D) := by
  unfold unitCube
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

private lemma existsUnique_vadd_mem_unitCube {D : ℕ} (x : Fin D → ℝ) :
    ∃! m : Fin D → ℤ, m +ᵥ x ∈ unitCube D := by
  refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
  · change (fun i => -⌊x i⌋) +ᵥ x ∈ unitCube D
    have hv : (fun i => -⌊x i⌋) +ᵥ x = fun i => x i - (⌊x i⌋ : ℝ) := by
      funext i
      change x i + ((-⌊x i⌋ : ℤ) : ℝ) = x i - (⌊x i⌋ : ℝ)
      push_cast
      ring
    rw [hv]
    unfold unitCube
    rw [Set.mem_pi]
    intro i _
    have h0 : (0 : ℝ) ≤ x i - (⌊x i⌋ : ℝ) := by
      have := Int.floor_le (x i)
      linarith
    have h1 : x i - (⌊x i⌋ : ℝ) < 1 := by
      have := Int.lt_floor_add_one (x i)
      linarith
    exact ⟨h0, h1⟩
  · intro m hm
    have hv : m +ᵥ x = fun i => x i + (m i : ℝ) := by
      funext j
      rfl
    rw [hv] at hm
    unfold unitCube at hm
    rw [Set.mem_pi] at hm
    funext i
    have hmi : x i + (m i : ℝ) ∈ Set.Ico (0 : ℝ) 1 := hm i (Set.mem_univ i)
    have h0 : (0 : ℝ) ≤ x i + (m i : ℝ) := hmi.1
    have h1 : x i + (m i : ℝ) < 1 := hmi.2
    have hfloor : ⌊x i⌋ = -(m i) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hfloor]
    ring

private lemma isAddFundamentalDomain_unitCube (D : ℕ) :
    IsAddFundamentalDomain (Fin D → ℤ) (unitCube D) (volume : Measure (Fin D → ℝ)) :=
  IsAddFundamentalDomain.mk'
    (measurableSet_unitCube D).nullMeasurableSet
    existsUnique_vadd_mem_unitCube

private lemma integral_eq_tsum_unitCube {D : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin D → ℝ) → E} (hf : Integrable f volume) :
    ∫ x : Fin D → ℝ, f x =
      ∑' m : Fin D → ℤ, ∫ θ in unitCube D, f (m +ᵥ θ) :=
  (isAddFundamentalDomain_unitCube D).integral_eq_tsum'' f hf

/-! ## Positivity and Gaussian lower bounds -/

private lemma quadForm_add_smul {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.IsHermitian) (u w : Fin D → ℝ) (t : ℝ) :
    quadForm Y (u + t • w) =
      quadForm Y u + 2 * t * dotProduct u (Y.mulVec w) + t ^ 2 * quadForm Y w := by
  have hsymm : ∀ i j, Y i j = Y j i := fun i j => by
    have := hY.apply i j
    simpa using this.symm
  have hwu : dotProduct w (Y.mulVec u) = dotProduct u (Y.mulVec w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hsymm i j]
    ring
  have hmul : Y.mulVec (u + t • w) = Y.mulVec u + t • Y.mulVec w := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [quadForm, hmul]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hwu]
  simp only [quadForm]
  ring

private lemma quadForm_cauchy_schwarz {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (u w : Fin D → ℝ) :
    (dotProduct u (Y.mulVec w)) ^ 2 ≤ quadForm Y u * quadForm Y w := by
  have hC0 : 0 ≤ quadForm Y w := by
    by_cases hw : w = 0
    · subst hw
      simp [quadForm, Matrix.mulVec_zero, dotProduct]
    · have hpos := hY.dotProduct_mulVec_pos hw
      simpa [quadForm] using le_of_lt hpos
  by_cases hC : quadForm Y w = 0
  · have hw : w = 0 := by
      by_contra hw
      have hpos := hY.dotProduct_mulVec_pos hw
      have : 0 < quadForm Y w := by simpa [quadForm] using hpos
      linarith
    subst hw
    simp [quadForm, Matrix.mulVec_zero, dotProduct]
  · have hCpos : 0 < quadForm Y w := lt_of_le_of_ne hC0 (Ne.symm hC)
    set B := dotProduct u (Y.mulVec w)
    set Qw := quadForm Y w
    have hQw : Qw = quadForm Y w := rfl
    have hquad := quadForm_add_smul Y hY.isHermitian u w (-B / Qw)
    have hnonneg : 0 ≤ quadForm Y (u + (-B / Qw) • w) := by
      by_cases h : u + (-B / Qw) • w = 0
      · rw [h]
        simp [quadForm, Matrix.mulVec_zero, dotProduct]
      · exact le_of_lt (hY.dotProduct_mulVec_pos h)
    rw [hquad] at hnonneg
    have hQwpos : 0 < Qw := by simpa [hQw] using hCpos
    have hprod : 0 ≤ Qw * (quadForm Y u + 2 * (-B / Qw) * B + (-B / Qw) ^ 2 * Qw) :=
      mul_nonneg (le_of_lt hQwpos) hnonneg
    have heq : Qw * (quadForm Y u + 2 * (-B / Qw) * B + (-B / Qw) ^ 2 * Qw) =
        Qw * quadForm Y u - B ^ 2 := by
      field_simp [ne_of_gt hQwpos]
      ring
    rw [heq] at hprod
    rw [mul_comm]
    linarith

private lemma dotProduct_self_nonneg {D : ℕ} (v : Fin D → ℝ) : 0 ≤ dotProduct v v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

private lemma dotProduct_self_eq_zero {D : ℕ} {v : Fin D → ℝ}
    (h : dotProduct v v = 0) : v = 0 := by
  funext i
  have hsum := h
  simp only [dotProduct] at hsum
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin D)), 0 ≤ v i * v i :=
    fun i _ => mul_self_nonneg (v i)
  have hi : v i * v i = 0 := by
    have := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum i (Finset.mem_univ i)
    exact this
  exact mul_self_eq_zero.mp hi

private lemma quadForm_le_mul_dotProduct_self {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (v : Fin D → ℝ) :
    quadForm Y v ≤ (1 + ∑ i, ∑ j, |Y i j|) * dotProduct v v := by
  set S := dotProduct v v
  have hS : 0 ≤ S := dotProduct_self_nonneg v
  have hterm : ∀ i j : Fin D, v i * (Y i j * v j) ≤ |Y i j| * S := by
    intro i j
    have h1 : v i * (Y i j * v j) ≤ |v i * (Y i j * v j)| := le_abs_self _
    have h2 : |v i * (Y i j * v j)| = |Y i j| * |v i * v j| := by
      rw [show v i * (Y i j * v j) = Y i j * (v i * v j) by ring, abs_mul]
    have hvi : v i ^ 2 ≤ S := by
      have := Finset.single_le_sum (f := fun k => v k ^ 2)
        (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
      simpa [S, dotProduct, sq] using this
    have hvj : v j ^ 2 ≤ S := by
      have := Finset.single_le_sum (f := fun k => v k ^ 2)
        (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
      simpa [S, dotProduct, sq] using this
    have hamgm : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      have hnonneg : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
      have hsq : |v i| ^ 2 = v i ^ 2 := sq_abs _
      have hsq' : |v j| ^ 2 = v j ^ 2 := sq_abs _
      rw [abs_mul]
      nlinarith
    have h3 : |v i * v j| ≤ S := by linarith
    calc v i * (Y i j * v j) ≤ |v i * (Y i j * v j)| := h1
      _ = |Y i j| * |v i * v j| := h2
      _ ≤ |Y i j| * S := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have hq : quadForm Y v = ∑ i, ∑ j, v i * (Y i j * v j) := by
    simp [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hq]
  calc ∑ i, ∑ j, v i * (Y i j * v j)
      ≤ ∑ i, ∑ j, |Y i j| * S :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ = (∑ i, ∑ j, |Y i j|) * S := by
        calc ∑ i, ∑ j, |Y i j| * S
            = ∑ i, (∑ j, |Y i j|) * S := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_mul]
          _ = (∑ i, ∑ j, |Y i j|) * S := by rw [Finset.sum_mul]
    _ ≤ (1 + ∑ i, ∑ j, |Y i j|) * S := by
        have h0 : 0 ≤ ∑ i, ∑ j, |Y i j| :=
          Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
        nlinarith

private lemma quadForm_inv_lower_bound {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : Fin D → ℝ, lam * dotProduct v v ≤ quadForm Y⁻¹ v := by
  set M := 1 + ∑ i, ∑ j, |Y i j|
  have hMpos : 0 < M := by
    have h0 : 0 ≤ ∑ i, ∑ j, |Y i j| :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
    linarith
  refine ⟨M⁻¹, inv_pos.mpr hMpos, ?_⟩
  intro v
  set S := dotProduct v v
  have hS : 0 ≤ S := dotProduct_self_nonneg v
  have hscaled : M⁻¹ * S ≤ quadForm Y⁻¹ v := by
    by_cases hS0 : S = 0
    · have hv0 : v = 0 := dotProduct_self_eq_zero hS0
      subst hv0
      have hS' : S = 0 := by simp [S]
      rw [hS']
      simp [quadForm, Matrix.mulVec_zero, dotProduct]
    · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
      have hunit : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
      have hYY : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hunit
      set w := Y⁻¹.mulVec v
      have hYw : Y.mulVec w = v := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec, hYY, Matrix.one_mulVec]
      have hB : dotProduct v (Y.mulVec w) = S := by rw [hYw]
      have hcs := quadForm_cauchy_schwarz Y hY v w
      rw [hB] at hcs
      have hQYw : quadForm Y w = quadForm Y⁻¹ v := by
        dsimp [quadForm]
        rw [hYw]
        simp only [w]
        rw [dotProduct_comm]
      rw [hQYw] at hcs
      have hQinv_nonneg : 0 ≤ quadForm Y⁻¹ v := by
        rw [← hQYw]
        by_cases hw : w = 0
        · rw [hw]
          simp [quadForm, Matrix.mulVec_zero, dotProduct]
        · simpa [quadForm] using le_of_lt (hY.dotProduct_mulVec_pos hw)
      have hle := quadForm_le_mul_dotProduct_self Y v
      have hS2 : S ≤ M * quadForm Y⁻¹ v := by
        have : S ^ 2 ≤ (M * S) * quadForm Y⁻¹ v := by
          calc S ^ 2 ≤ quadForm Y v * quadForm Y⁻¹ v := hcs
            _ ≤ (M * S) * quadForm Y⁻¹ v := by
                apply mul_le_mul_of_nonneg_right hle
                exact hQinv_nonneg
        have hmul : S * S ≤ S * (M * quadForm Y⁻¹ v) := by
          nlinarith [this]
        exact le_of_mul_le_mul_left hmul hSpos
      calc M⁻¹ * S ≤ M⁻¹ * (M * quadForm Y⁻¹ v) := by
            exact mul_le_mul_of_nonneg_left hS2 (le_of_lt (inv_pos.mpr hMpos))
        _ = quadForm Y⁻¹ v := by
            field_simp [ne_of_gt hMpos]
  exact hscaled

/-! ## Summability of lattice Gaussians -/

private lemma dotProduct_add_add_sq_ge {D : ℕ} (x y : Fin D → ℝ) :
    (1 / 2 : ℝ) * dotProduct x x - dotProduct y y ≤
      dotProduct (x + y) (x + y) := by
  simp only [dotProduct, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x i + 2 * y i)]

private lemma summable_exp_neg_sq_int {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) := by
      apply summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      rw [Real.exp_lt_one_iff]
      linarith
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_ hgeom
    intro n
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast
        nlinarith
    have hle : -a * (n : ℝ) ^ 2 ≤ -a * (n : ℝ) := by
      have hsub : 0 ≤ (n : ℝ) ^ 2 - (n : ℝ) := sub_nonneg.mpr hsq
      have hmul : 0 ≤ a * ((n : ℝ) ^ 2 - (n : ℝ)) := mul_nonneg ha.le hsub
      nlinarith
    calc Real.exp (-a * (n : ℝ) ^ 2) ≤ Real.exp (-a * (n : ℝ)) :=
          Real.exp_le_exp.mpr hle
      _ = (Real.exp (-a)) ^ n := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  exact ⟨hnat, by simpa [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

private lemma summable_prod_exp_sq (D : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun m : Fin D → ℤ =>
      ∏ i : Fin D, Real.exp (-a * ((m i : ℝ) ^ 2))) := by
  induction D with
  | zero =>
      exact Summable.of_finite
  | succ D ih =>
      let f : (Fin (D + 1) → ℤ) → ℝ :=
        fun m => ∏ i : Fin (D + 1), Real.exp (-a * ((m i : ℝ) ^ 2))
      let e : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
      have hfun : ∀ p : ℤ × (Fin D → ℤ),
          (f ∘ e) p = Real.exp (-a * ((p.1 : ℝ) ^ 2)) *
            ∏ i : Fin D, Real.exp (-a * ((p.2 i : ℝ) ^ 2)) := by
        intro p
        simp [f, e, Fin.consEquiv_apply, Fin.prod_univ_succ]
      let F : ℤ × (Fin D → ℤ) → ℝ := fun p =>
        Real.exp (-a * ((p.1 : ℝ) ^ 2)) *
          ∏ i : Fin D, Real.exp (-a * ((p.2 i : ℝ) ^ 2))
      have hF_nonneg : 0 ≤ F := by
        intro p
        exact mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))
      have h_inner : ∀ k : ℤ, Summable (fun m : Fin D → ℤ => F (k, m)) := by
        intro k
        exact ih.mul_left (Real.exp (-a * ((k : ℝ) ^ 2)))
      have h_outer : Summable (fun k : ℤ => ∑' m : Fin D → ℤ, F (k, m)) := by
        have hEq : (fun k : ℤ => ∑' m : Fin D → ℤ, F (k, m)) =
            fun k : ℤ => Real.exp (-a * ((k : ℝ) ^ 2)) *
              (∑' m : Fin D → ℤ,
                ∏ i : Fin D, Real.exp (-a * ((m i : ℝ) ^ 2))) := by
          funext k
          simp only [F]
          exact tsum_mul_left
        rw [hEq]
        exact (summable_exp_neg_sq_int ha).mul_right _
      have hF : Summable F := by
        exact (summable_prod_of_nonneg hF_nonneg).mpr ⟨h_inner, h_outer⟩
      have hcomp : Summable (f ∘ e) := by
        rw [show f ∘ e = F from funext hfun]
        exact hF
      exact (e.summable_iff (f := f)).mp hcomp

private def latticeGaussian {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (ξ θ : Fin D → ℝ)
    (m : Fin D → ℤ) : ℝ :=
  Real.exp (-Real.pi * quadForm Y⁻¹ (intVec m + (θ - ξ)))

private lemma summable_latticeGaussian {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (ξ θ : Fin D → ℝ) :
    Summable (latticeGaussian Y ξ θ) := by
  obtain ⟨lam, hlampos, hlam⟩ := quadForm_inv_lower_bound Y hY
  have hprodSumm : Summable (fun m : Fin D → ℤ =>
      ∏ i : Fin D, Real.exp (-(Real.pi * lam / 2) * ((m i : ℝ) ^ 2))) :=
    summable_prod_exp_sq D (by positivity)
  have hbound : ∀ m : Fin D → ℤ,
      latticeGaussian Y ξ θ m ≤
        Real.exp (Real.pi * lam * dotProduct (θ - ξ) (θ - ξ)) *
          ∏ i : Fin D, Real.exp (-(Real.pi * lam / 2) * ((m i : ℝ) ^ 2)) := by
    intro m
    have hdot := dotProduct_add_add_sq_ge (intVec m) (θ - ξ)
    have hq := hlam (intVec m + (θ - ξ))
    have h1 : lam * ((1 / 2 : ℝ) * dotProduct (intVec m) (intVec m) -
        dotProduct (θ - ξ) (θ - ξ)) ≤ quadForm Y⁻¹ (intVec m + (θ - ξ)) :=
      le_trans (mul_le_mul_of_nonneg_left hdot (le_of_lt hlampos)) hq
    have h2a : -(Real.pi) * quadForm Y⁻¹ (intVec m + (θ - ξ)) ≤
        -(Real.pi) * (lam * ((1 / 2 : ℝ) * dotProduct (intVec m) (intVec m) -
          dotProduct (θ - ξ) (θ - ξ))) :=
      mul_le_mul_of_nonpos_left h1 (by linarith [Real.pi_pos])
    have h2b : -(Real.pi) * (lam * ((1 / 2 : ℝ) * dotProduct (intVec m) (intVec m) -
        dotProduct (θ - ξ) (θ - ξ))) =
        Real.pi * lam * dotProduct (θ - ξ) (θ - ξ) -
          (Real.pi * lam / 2) * dotProduct (intVec m) (intVec m) := by
      ring
    have h2 : -(Real.pi) * quadForm Y⁻¹ (intVec m + (θ - ξ)) ≤
        Real.pi * lam * dotProduct (θ - ξ) (θ - ξ) -
          (Real.pi * lam / 2) * dotProduct (intVec m) (intVec m) := by
      linarith [h2a, h2b]
    have hexp : latticeGaussian Y ξ θ m ≤
        Real.exp (Real.pi * lam * dotProduct (θ - ξ) (θ - ξ)) *
          Real.exp (-(Real.pi * lam / 2) * dotProduct (intVec m) (intVec m)) := by
      unfold latticeGaussian
      rw [← Real.exp_add]
      simpa [sub_eq_add_neg] using Real.exp_le_exp.mpr h2
    refine le_trans hexp (le_of_eq ?_)
    congr 1
    have hdotx : dotProduct (intVec m) (intVec m) =
        ∑ i : Fin D, ((m i : ℝ) ^ 2) := by
      simp [dotProduct, intVec, sq]
    rw [hdotx, Finset.mul_sum, Real.exp_sum]
  exact Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) hbound (hprodSumm.mul_left _)

/-! ## Integrability and total integrals of Gaussians -/

private lemma integral_gaussian_complex {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hA : A.PosDef) (ξ : Fin D → ℝ) :
    ∫ x : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ)) =
      (Real.sqrt A.det : ℂ)⁻¹ := by
  have hax := gaussian_fourier_integral_posDef A hA ξ (fun _ => 0) (fun _ => 0)
  have hfun : (fun x : Fin D → ℝ =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (x - ξ) (fun _ => 0) : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * ((dotProduct x (fun _ => 0) : ℝ) : ℂ)))
      = fun x : Fin D → ℝ =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ)) := by
    funext x
    simp
  rw [hfun] at hax
  have hrhs : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct ξ (fun _ => 0) : ℝ) : ℂ)) *
        ((Real.sqrt A.det : ℂ)⁻¹ * Complex.exp (-(Real.pi : ℂ) *
          (quadForm A⁻¹ ((fun _ => 0) + (fun _ => 0)) : ℂ))) =
      (Real.sqrt A.det : ℂ)⁻¹ := by
    simp [dotProduct, quadForm, Matrix.mulVec]
  rw [hrhs] at hax
  exact hax

private lemma integral_gaussian_real {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hA : A.PosDef) (ξ : Fin D → ℝ) :
    ∫ x : Fin D → ℝ, Real.exp (-Real.pi * quadForm A (x - ξ)) =
      (Real.sqrt A.det)⁻¹ := by
  have hc := integral_gaussian_complex A hA ξ
  have hcast : ((∫ x : Fin D → ℝ, Real.exp (-Real.pi * quadForm A (x - ξ)) : ℝ) : ℂ) =
      ∫ x : Fin D → ℝ, Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ)) := by
    have hpt : (fun x : Fin D → ℝ =>
          Complex.exp (-(Real.pi : ℂ) * (quadForm A (x - ξ) : ℂ))) =
        fun x : Fin D → ℝ => ((Real.exp (-Real.pi * quadForm A (x - ξ)) : ℝ) : ℂ) := by
      funext x
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hpt]
    exact (integral_ofReal).symm
  rw [hc] at hcast
  exact_mod_cast hcast

private lemma sqrt_det_inv {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef) :
    Real.sqrt (Y⁻¹).det = (Real.sqrt Y.det)⁻¹ := by
  have hunit : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hYY : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hunit
  have hdetmul : Y.det * (Y⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hYY, Matrix.det_one]
  have hdetinv : (Y⁻¹).det = Y.det⁻¹ := eq_inv_of_mul_eq_one_right hdetmul
  rw [hdetinv, Real.sqrt_inv]

/-! ## Poisson dual representation and norm bound -/

private lemma norm_exp_neg_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
      ((-2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_pi_mul_real (q : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (q : ℂ))‖ = Real.exp (-Real.pi * q) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

private lemma norm_inv_sqrt_det {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef) :
    ‖((Real.sqrt Y.det : ℂ)⁻¹)‖ = (Real.sqrt Y.det)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hY.det_pos))]

private def poissonTerm {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (c ξ θ : Fin D → ℝ)
    (m : Fin D → ℤ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c (intVec m) : ℝ) : ℂ)) *
    ((Real.sqrt Y.det : ℂ)⁻¹ *
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y⁻¹ (intVec m + (θ - ξ)) : ℂ)))

private lemma gaussianFourierSeries_eq_poisson {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c ξ θ : Fin D → ℝ) :
    gaussianFourierSeries Y c ξ θ =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c θ : ℝ) : ℂ)) *
        ∑' m : Fin D → ℤ, poissonTerm Y c ξ θ m := by
  let e : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c θ : ℝ) : ℂ))
  let A : (Fin D → ℤ) → ℂ := fun z =>
    gaussianAtom Y c ξ (intVec z) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct (intVec z) θ : ℝ) : ℂ))
  let B : (Fin D → ℤ) → ℂ := fun z =>
    Complex.exp (-(Real.pi : ℂ) * (quadForm Y (intVec z - c) : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (intVec z - c) (θ - ξ) : ℝ) : ℂ))
  have hBA : ∀ z, B z = e * A z := by
    intro z
    have hdot2 : dotProduct (intVec z - c) (θ - ξ) =
        dotProduct (intVec z) θ - dotProduct (intVec z) ξ - dotProduct c θ +
          dotProduct c ξ := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
      ring
    have hdot3 : dotProduct (intVec z - c) ξ =
        dotProduct (intVec z) ξ - dotProduct c ξ := by
      rw [sub_dotProduct]
    dsimp only [B, A, e, gaussianAtom]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hdot2, hdot3]
    push_cast
    ring
  have hpoisson := gaussian_poisson_summation_posDef Y hY c (θ - ξ)
  have hpsum : (∑' z : Fin D → ℤ, B z) = ∑' m : Fin D → ℤ, poissonTerm Y c ξ θ m := by
    simpa [B, poissonTerm] using hpoisson
  have htsum : (∑' z : Fin D → ℤ, B z) = e * ∑' z : Fin D → ℤ, A z := by
    calc ∑' z : Fin D → ℤ, B z = ∑' z : Fin D → ℤ, e * A z := by simp_rw [hBA]
      _ = e * ∑' z : Fin D → ℤ, A z := tsum_mul_left
  have hseries_def : (∑' z : Fin D → ℤ, A z) = gaussianFourierSeries Y c ξ θ := by
    simp [A, gaussianFourierSeries]
  have hene : e ≠ 0 := Complex.exp_ne_zero _
  have heinv : e⁻¹ =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c θ : ℝ) : ℂ)) := by
    dsimp only [e]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hseries : (∑' z : Fin D → ℤ, A z) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c θ : ℝ) : ℂ)) *
        ∑' m : Fin D → ℤ, poissonTerm Y c ξ θ m := by
    calc ∑' z : Fin D → ℤ, A z
        = e⁻¹ * (e * ∑' z : Fin D → ℤ, A z) := by
          rw [← mul_assoc, inv_mul_cancel₀ hene, one_mul]
      _ = e⁻¹ * (∑' m : Fin D → ℤ, poissonTerm Y c ξ θ m) := by
          rw [← htsum, hpsum]
      _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((dotProduct c θ : ℝ) : ℂ)) *
            ∑' m : Fin D → ℤ, poissonTerm Y c ξ θ m := by
          rw [heinv]
  rw [← hseries_def]
  exact hseries

private lemma norm_poissonTerm {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef)
    (c ξ θ : Fin D → ℝ) (m : Fin D → ℤ) :
    ‖poissonTerm Y c ξ θ m‖ =
      (Real.sqrt Y.det)⁻¹ * latticeGaussian Y ξ θ m := by
  unfold poissonTerm latticeGaussian
  rw [Complex.norm_mul, Complex.norm_mul,
    norm_exp_neg_two_pi_I_mul_real, norm_inv_sqrt_det Y hY, norm_exp_neg_pi_mul_real]
  ring

private lemma norm_gaussianFourierSeries_le {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c ξ θ : Fin D → ℝ) :
    ‖gaussianFourierSeries Y c ξ θ‖ ≤
      (Real.sqrt Y.det)⁻¹ * ∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m := by
  rw [gaussianFourierSeries_eq_poisson Y hY c ξ θ]
  rw [Complex.norm_mul, norm_exp_neg_two_pi_I_mul_real, one_mul]
  have hsumm : Summable (fun m : Fin D → ℤ => ‖poissonTerm Y c ξ θ m‖) := by
    have hEq : (fun m : Fin D → ℤ => ‖poissonTerm Y c ξ θ m‖) =
        fun m : Fin D → ℤ => (Real.sqrt Y.det)⁻¹ * latticeGaussian Y ξ θ m := by
      funext m
      exact norm_poissonTerm Y hY c ξ θ m
    rw [hEq]
    exact (summable_latticeGaussian Y hY ξ θ).mul_left _
  have hbound := norm_tsum_le_tsum_norm hsumm
  refine le_trans hbound (le_of_eq ?_)
  have htsum_norm : (∑' m : Fin D → ℤ, ‖poissonTerm Y c ξ θ m‖) =
      (Real.sqrt Y.det)⁻¹ * ∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m := by
    rw [show (fun m : Fin D → ℤ => ‖poissonTerm Y c ξ θ m‖) =
        fun m : Fin D → ℤ => (Real.sqrt Y.det)⁻¹ * latticeGaussian Y ξ θ m by
      funext m; exact norm_poissonTerm Y hY c ξ θ m]
    exact tsum_mul_left
  exact htsum_norm

private lemma continuous_quadForm_inv_affine {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (ξ : Fin D → ℝ) (m : Fin D → ℤ) :
    Continuous (fun θ : Fin D → ℝ => quadForm Y⁻¹ (intVec m + (θ - ξ))) := by
  have hg : Continuous (fun θ : Fin D → ℝ => intVec m + (θ - ξ)) :=
    continuous_const.add (continuous_id.sub continuous_const)
  have hmulvec : Continuous (fun θ : Fin D → ℝ =>
      Y⁻¹.mulVec (intVec m + (θ - ξ))) := by
    apply continuous_pi
    intro i
    have h := Continuous.dotProduct
      (A := fun _ : Fin D → ℝ => fun j => Y⁻¹ i j)
      (B := fun θ : Fin D → ℝ => intVec m + (θ - ξ))
      continuous_const hg
    simpa [Matrix.mulVec, Matrix.row] using h
  unfold quadForm
  exact Continuous.dotProduct hg hmulvec

private lemma continuous_latticeGaussian {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (ξ : Fin D → ℝ) (m : Fin D → ℤ) :
    Continuous (fun θ : Fin D → ℝ => latticeGaussian Y ξ θ m) := by
  unfold latticeGaussian
  apply Real.continuous_exp.comp
  exact Continuous.mul continuous_const (continuous_quadForm_inv_affine Y ξ m)

private lemma continuous_poissonTerm {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (c ξ : Fin D → ℝ) (m : Fin D → ℤ) :
    Continuous (fun θ : Fin D → ℝ => poissonTerm Y c ξ θ m) := by
  unfold poissonTerm
  have hq := continuous_quadForm_inv_affine Y ξ m
  have hexp : Continuous (fun θ : Fin D → ℝ =>
      Complex.exp (-(Real.pi : ℂ) *
        (quadForm Y⁻¹ (intVec m + (θ - ξ)) : ℂ))) := by
    apply Complex.continuous_exp.comp
    apply Continuous.mul continuous_const
    exact Complex.continuous_ofReal.comp hq
  exact continuous_const.mul (continuous_const.mul hexp)

private lemma latticeGaussian_le_exp_prod {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    {lam : ℝ} (hlampos : 0 < lam)
    (hlam : ∀ v : Fin D → ℝ, lam * dotProduct v v ≤ quadForm Y⁻¹ v)
    (ξ θ : Fin D → ℝ) (m : Fin D → ℤ) :
    latticeGaussian Y ξ θ m ≤
      Real.exp (Real.pi * lam * dotProduct (θ - ξ) (θ - ξ)) *
        ∏ i : Fin D, Real.exp (-(Real.pi * lam / 2) * ((m i : ℝ) ^ 2)) := by
  have hdot := dotProduct_add_add_sq_ge (intVec m) (θ - ξ)
  have hq := hlam (intVec m + (θ - ξ))
  have h1 : lam * ((1 / 2 : ℝ) * dotProduct (intVec m) (intVec m) -
      dotProduct (θ - ξ) (θ - ξ)) ≤ quadForm Y⁻¹ (intVec m + (θ - ξ)) :=
    le_trans (mul_le_mul_of_nonneg_left hdot (le_of_lt hlampos)) hq
  have h2a : -(Real.pi) * quadForm Y⁻¹ (intVec m + (θ - ξ)) ≤
      -(Real.pi) * (lam * ((1 / 2 : ℝ) * dotProduct (intVec m) (intVec m) -
        dotProduct (θ - ξ) (θ - ξ))) :=
    mul_le_mul_of_nonpos_left h1 (by linarith [Real.pi_pos])
  have h2b : -(Real.pi) * (lam * ((1 / 2 : ℝ) * dotProduct (intVec m) (intVec m) -
      dotProduct (θ - ξ) (θ - ξ))) =
      Real.pi * lam * dotProduct (θ - ξ) (θ - ξ) -
        (Real.pi * lam / 2) * dotProduct (intVec m) (intVec m) := by
    ring
  have h2 : -(Real.pi) * quadForm Y⁻¹ (intVec m + (θ - ξ)) ≤
      Real.pi * lam * dotProduct (θ - ξ) (θ - ξ) -
        (Real.pi * lam / 2) * dotProduct (intVec m) (intVec m) := by
    linarith [h2a, h2b]
  have hexp : latticeGaussian Y ξ θ m ≤
      Real.exp (Real.pi * lam * dotProduct (θ - ξ) (θ - ξ)) *
        Real.exp (-(Real.pi * lam / 2) * dotProduct (intVec m) (intVec m)) := by
    unfold latticeGaussian
    rw [← Real.exp_add]
    simpa [sub_eq_add_neg] using Real.exp_le_exp.mpr h2
  refine le_trans hexp (le_of_eq ?_)
  congr 1
  have hdotx : dotProduct (intVec m) (intVec m) =
      ∑ i : Fin D, ((m i : ℝ) ^ 2) := by
    simp [dotProduct, intVec, sq]
  rw [hdotx, Finset.mul_sum, Real.exp_sum]

private lemma latticeGaussian_uniform_bound {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (ξ : Fin D → ℝ) :
    ∃ (Bconst : ℝ) (prodExp : (Fin D → ℤ) → ℝ),
      0 ≤ Bconst ∧ Summable prodExp ∧ (∀ m, 0 ≤ prodExp m) ∧
      ∀ θ ∈ unitCube D, ∀ m : Fin D → ℤ,
        latticeGaussian Y ξ θ m ≤ Bconst * prodExp m := by
  obtain ⟨lam, hlampos, hlam⟩ := quadForm_inv_lower_bound Y hY
  let prodExp : (Fin D → ℤ) → ℝ := fun m =>
    ∏ i : Fin D, Real.exp (-(Real.pi * lam / 2) * ((m i : ℝ) ^ 2))
  refine ⟨Real.exp (Real.pi * lam * ∑ i : Fin D, (|ξ i| + 1) ^ 2), prodExp,
    (Real.exp_pos _).le, summable_prod_exp_sq D (by positivity), ?_, ?_⟩
  · intro m
    exact Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)
  · intro θ hθ m
    have hpt := latticeGaussian_le_exp_prod Y hlampos hlam ξ θ m
    refine le_trans hpt ?_
    apply mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left ?_
      (mul_nonneg Real.pi_pos.le (le_of_lt hlampos))
    have hmem : ∀ i : Fin D, θ i ∈ Set.Ico (0 : ℝ) 1 :=
      Set.mem_univ_pi.mp (show θ ∈ Set.univ.pi (fun _ : Fin D => Set.Ico (0 : ℝ) 1) from hθ)
    have hdot : dotProduct (θ - ξ) (θ - ξ) ≤ ∑ i : Fin D, (|ξ i| + 1) ^ 2 := by
      have hsq : dotProduct (θ - ξ) (θ - ξ) =
          ∑ i : Fin D, (θ i - ξ i) ^ 2 := by
        simp [dotProduct, Pi.sub_apply, sq]
      rw [hsq]
      apply Finset.sum_le_sum
      intro i _
      have h0 : 0 ≤ θ i := (hmem i).1
      have h1 : θ i < 1 := (hmem i).2
      have hθabs : |θ i| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hdiff : |θ i - ξ i| ≤ |ξ i| + 1 := by
        have hle := abs_add_le (θ i) (-ξ i)
        rw [abs_neg] at hle
        rw [sub_eq_add_neg]
        linarith
      rw [← sq_abs (θ i - ξ i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    exact hdot

private lemma volume_real_unitCube (D : ℕ) : (volume : Measure (Fin D → ℝ)).real (unitCube D) = 1 := by
  rw [Measure.real_def, volume_unitCube D]
  simp

private lemma integral_latticeGaussian_unitCube {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (ξ : Fin D → ℝ) :
    ∫ θ in unitCube D, (∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m) =
      Real.sqrt Y.det := by
  let f : (Fin D → ℝ) → ℝ := fun x => Real.exp (-Real.pi * quadForm Y⁻¹ (x - ξ))
  have hf_int : Integrable f volume := integrable_gaussian_real Y⁻¹ hY.inv ξ
  have hf_eq : ∀ m : Fin D → ℤ, (fun θ : Fin D → ℝ => f (m +ᵥ θ)) =
      fun θ : Fin D → ℝ => latticeGaussian Y ξ θ m := by
    intro m
    funext θ
    have harg : (θ + intVec m) - ξ = intVec m + (θ - ξ) := by abel
    change Real.exp (-Real.pi * quadForm Y⁻¹ ((θ + intVec m) - ξ)) =
      Real.exp (-Real.pi * quadForm Y⁻¹ (intVec m + (θ - ξ)))
    rw [harg]
  have hfd : ∫ x : Fin D → ℝ, f x =
      ∑' m : Fin D → ℤ, ∫ θ in unitCube D, latticeGaussian Y ξ θ m := by
    rw [integral_eq_tsum_unitCube hf_int]
    apply tsum_congr
    intro m
    rw [hf_eq m]
  have hf_val : ∫ x : Fin D → ℝ, f x = Real.sqrt Y.det := by
    dsimp only [f]
    rw [integral_gaussian_real Y⁻¹ hY.inv ξ, sqrt_det_inv Y hY]
    simp
  obtain ⟨Bconst, prodExp, hBnonneg, hprodSumm, hprodNonneg, hbound⟩ :=
    latticeGaussian_uniform_bound Y hY ξ
  have hInt : ∀ m : Fin D → ℤ, Integrable (fun θ : Fin D → ℝ => latticeGaussian Y ξ θ m)
      (volume.restrict (unitCube D)) := by
    intro m
    have hcont : ContinuousOn (fun θ : Fin D → ℝ => latticeGaussian Y ξ θ m)
        (unitCube D) :=
      (continuous_latticeGaussian Y ξ m).continuousOn
    refine IntegrableOn.of_bound (μ := volume) (s := unitCube D) ?_
      (hcont.aestronglyMeasurable (measurableSet_unitCube D)) (Bconst * prodExp m) ?_
    · rw [volume_unitCube D]; simp
    · exact ae_restrict_of_forall_mem (measurableSet_unitCube D) (fun θ hθ => by
        unfold latticeGaussian
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hbound θ hθ m)
  have hsumm_int : Summable (fun m : Fin D → ℤ =>
      ∫ θ, ‖latticeGaussian Y ξ θ m‖ ∂(volume.restrict (unitCube D))) := by
    have hle : ∀ m : Fin D → ℤ,
        ∫ θ, ‖latticeGaussian Y ξ θ m‖ ∂(volume.restrict (unitCube D)) ≤
          Bconst * prodExp m := by
      intro m
      have hconstInt : IntegrableOn (fun _ : Fin D → ℝ => Bconst * prodExp m)
          (unitCube D) volume := by
        refine IntegrableOn.of_bound (μ := volume) (s := unitCube D) ?_
          continuous_const.aestronglyMeasurable |Bconst * prodExp m| ?_
        · rw [volume_unitCube D]; simp
        · exact ae_restrict_of_forall_mem (measurableSet_unitCube D) (fun θ _ => le_rfl)
      have hmono := setIntegral_mono_on (hInt m).norm hconstInt (measurableSet_unitCube D)
        (fun θ hθ => by
          unfold latticeGaussian
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hbound θ hθ m)
      rw [setIntegral_const, volume_real_unitCube D, one_smul] at hmono
      exact hmono
    exact Summable.of_nonneg_of_le
      (fun m => integral_nonneg (f := fun θ => ‖latticeGaussian Y ξ θ m‖)
        (fun θ => norm_nonneg _))
      hle (hprodSumm.mul_left Bconst)
  have hswap := integral_tsum_of_summable_integral_norm hInt hsumm_int
  calc ∫ θ in unitCube D, (∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m)
      = ∑' m : Fin D → ℤ, ∫ θ in unitCube D, latticeGaussian Y ξ θ m := hswap.symm
    _ = ∫ x : Fin D → ℝ, f x := hfd.symm
    _ = Real.sqrt Y.det := hf_val

theorem gaussianAtom_fourier_L1_le_one {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c ξ : Fin D → ℝ) :
    ∫ θ in unitCube D, ‖gaussianFourierSeries Y c ξ θ‖ ≤ 1 := by
  obtain ⟨Bconst, prodExp, hBnonneg, hprodSumm, hprodNonneg, hbound⟩ :=
    latticeGaussian_uniform_bound Y hY ξ
  let Psum : ℝ := ∑' m : Fin D → ℤ, prodExp m
  have hPsum_nonneg : 0 ≤ Psum := by
    dsimp only [Psum]
    exact tsum_nonneg (fun m => hprodNonneg m)
  have hG_nonneg : ∀ θ : Fin D → ℝ,
      0 ≤ (∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m) :=
    fun θ => tsum_nonneg (fun m => (Real.exp_pos _).le)
  have hG_bound : ∀ θ ∈ unitCube D,
      (∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m) ≤ Bconst * Psum := by
    intro θ hθ
    have hle : (fun m : Fin D → ℤ => latticeGaussian Y ξ θ m) ≤
        fun m => Bconst * prodExp m := fun m => hbound θ hθ m
    have hts := Summable.tsum_le_tsum hle (summable_latticeGaussian Y hY ξ θ)
      (hprodSumm.mul_left Bconst)
    calc (∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m)
        ≤ ∑' m : Fin D → ℤ, Bconst * prodExp m := hts
      _ = Bconst * Psum := by
        rw [tsum_mul_left]
  have hG_cont : ContinuousOn (fun θ : Fin D → ℝ =>
      ∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m) (unitCube D) := by
    refine continuousOn_tsum (fun m => (continuous_latticeGaussian Y ξ m).continuousOn)
      (hprodSumm.mul_left Bconst) ?_
    intro m θ hθ
    unfold latticeGaussian
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hbound θ hθ m
  have hG_int : Integrable (fun θ : Fin D → ℝ =>
      ∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m) (volume.restrict (unitCube D)) := by
    refine IntegrableOn.of_bound (μ := volume) (s := unitCube D) ?_
      (hG_cont.aestronglyMeasurable (measurableSet_unitCube D)) (Bconst * Psum) ?_
    · rw [volume_unitCube D]; simp
    · exact ae_restrict_of_forall_mem (measurableSet_unitCube D) (fun θ hθ => by
        rw [Real.norm_of_nonneg (hG_nonneg θ)]
        exact hG_bound θ hθ)
  have hCG_int : Integrable (fun θ : Fin D → ℝ =>
      (Real.sqrt Y.det)⁻¹ * (∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m))
      (volume.restrict (unitCube D)) := by
    simpa [smul_eq_mul] using hG_int.const_mul (Real.sqrt Y.det)⁻¹
  have hpois_cont : ContinuousOn (fun θ : Fin D → ℝ =>
      ∑' m : Fin D → ℤ, poissonTerm Y c ξ θ m) (unitCube D) := by
    refine continuousOn_tsum (fun m => (continuous_poissonTerm Y c ξ m).continuousOn)
      (hprodSumm.mul_left ((Real.sqrt Y.det)⁻¹ * Bconst)) ?_
    intro m θ hθ
    rw [norm_poissonTerm Y hY c ξ θ m]
    have hC : 0 ≤ (Real.sqrt Y.det)⁻¹ :=
      le_of_lt (inv_pos.mpr (Real.sqrt_pos.mpr hY.det_pos))
    calc (Real.sqrt Y.det)⁻¹ * latticeGaussian Y ξ θ m
        ≤ (Real.sqrt Y.det)⁻¹ * (Bconst * prodExp m) :=
          mul_le_mul_of_nonneg_left (hbound θ hθ m) hC
      _ = ((Real.sqrt Y.det)⁻¹ * Bconst) * prodExp m := by ring
  have hseries_cont : ContinuousOn (fun θ : Fin D → ℝ =>
      gaussianFourierSeries Y c ξ θ) (unitCube D) := by
    have hEq : (fun θ : Fin D → ℝ => gaussianFourierSeries Y c ξ θ) =
        fun θ => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct c θ : ℝ) : ℂ)) *
          ∑' m : Fin D → ℤ, poissonTerm Y c ξ θ m := by
      funext θ
      exact gaussianFourierSeries_eq_poisson Y hY c ξ θ
    rw [hEq]
    apply ContinuousOn.mul ?_ hpois_cont
    apply Continuous.continuousOn
    apply Complex.continuous_exp.comp
    apply Continuous.mul (Continuous.mul continuous_const continuous_const)
    exact Complex.continuous_ofReal.comp
      (Continuous.dotProduct continuous_const continuous_id)
  have hseries_norm_int : Integrable (fun θ : Fin D → ℝ =>
      ‖gaussianFourierSeries Y c ξ θ‖) (volume.restrict (unitCube D)) := by
    have haesm : AEStronglyMeasurable (fun θ : Fin D → ℝ =>
        ‖gaussianFourierSeries Y c ξ θ‖) (volume.restrict (unitCube D)) :=
      (hseries_cont.aestronglyMeasurable (measurableSet_unitCube D)).norm
    refine hCG_int.mono' haesm ?_
    exact ae_restrict_of_forall_mem (measurableSet_unitCube D) (fun θ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_gaussianFourierSeries_le Y hY c ξ θ)
  have hmono : ∫ θ in unitCube D, ‖gaussianFourierSeries Y c ξ θ‖ ≤
      ∫ θ in unitCube D, (Real.sqrt Y.det)⁻¹ *
        (∑' m : Fin D → ℤ, latticeGaussian Y ξ θ m) := by
    apply integral_mono_ae (μ := volume.restrict (unitCube D)) hseries_norm_int hCG_int
    exact ae_restrict_of_forall_mem (measurableSet_unitCube D)
      (fun θ _ => norm_gaussianFourierSeries_le Y hY c ξ θ)
  refine le_trans hmono ?_
  rw [integral_const_mul, integral_latticeGaussian_unitCube Y hY ξ]
  have hsqrtpos : 0 < Real.sqrt Y.det := Real.sqrt_pos.mpr hY.det_pos
  rw [inv_mul_cancel₀ hsqrtpos.ne']

/-! ## Part F: Weight sum lower bounds -/

lemma boxIndicator_fourier_eq_prod_dirichlet {D : ℕ} (B : ℕ) (θ : Fin D → ℝ) :
    (∑' z : Fin D → ℤ, boxIndicator B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))) =
      ∏ i : Fin D, dirichletKernel B (θ i) := by
  classical
  let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
  let s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => sℤ)
  have hmemℤ : ∀ x : ℤ, x ∈ sℤ ↔ 0 ≤ x ∧ x < (B : ℤ) := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      have hlt : n < B := Finset.mem_range.mp hn
      omega
    · intro hx
      refine Finset.mem_image.mpr ⟨x.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have h0 : 0 ≤ x := hx.1
        have hto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
        omega
      · exact Int.toNat_of_nonneg hx.1
  have hmem : ∀ z : Fin D → ℤ, z ∈ s ↔ ∀ i, 0 ≤ z i ∧ z i < (B : ℤ) := by
    intro z
    rw [show s = Fintype.piFinset (fun _ : Fin D => sℤ) from rfl]
    rw [Fintype.mem_piFinset]
    exact ⟨fun h i => (hmemℤ (z i)).mp (h i),
      fun h i => (hmemℤ (z i)).mpr (h i)⟩
  have hzero : ∀ z ∉ s, boxIndicator B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ)) = 0 := by
    intro z hz
    have hnot : ¬ (∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ)) := by
      intro h
      exact hz ((hmem z).mpr h)
    simp [boxIndicator, hnot]
  rw [tsum_eq_sum hzero]
  have hval : ∀ z ∈ s, boxIndicator B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ)) := by
    intro z hz
    have hbox : boxIndicator B z = 1 := by
      have h := (hmem z).mp hz
      simp [boxIndicator, h]
    rw [hbox, one_mul]
  have hexp_prod : ∀ z : Fin D → ℤ,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ)) =
      ∏ i : Fin D, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((z i : ℝ) : ℂ) * (θ i : ℂ)) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct]
    rw [Complex.ofReal_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hfac : ∀ i : Fin D,
      ∑ w ∈ sℤ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((w : ℝ) : ℂ) * (θ i : ℂ)) = dirichletKernel B (θ i) := by
    intro i
    have himg : sℤ = (Finset.range B).image (fun n : ℕ => (n : ℤ)) := rfl
    rw [himg]
    rw [Finset.sum_image (by
      intro a _ b _ h
      exact Nat.cast_injective h)]
    unfold dirichletKernel
    apply Finset.sum_congr rfl
    intro n _
    push_cast; ring
  calc
    ∑ z ∈ s, boxIndicator B z *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))
        = ∑ z ∈ s, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact hval z hz
    _ = ∑ z ∈ s, ∏ i : Fin D, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((z i : ℝ) : ℂ) * (θ i : ℂ)) := by
          apply Finset.sum_congr rfl
          intro z _
          exact hexp_prod z
    _ = ∏ i : Fin D, ∑ w ∈ sℤ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((w : ℝ) : ℂ) * (θ i : ℂ)) := by
          exact Finset.sum_prod_piFinset sℤ
            (fun i w => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((w : ℝ) : ℂ) * (θ i : ℂ)))
    _ = ∏ i : Fin D, dirichletKernel B (θ i) := by
          apply Finset.prod_congr rfl
          intro i _
          exact hfac i

/-! ## Part 2: integral of the product of Dirichlet kernels -/

lemma integral_prod_dirichlet_unitCube {D : ℕ} (B : ℕ) :
    ∫ θ in unitCube D, ‖∏ i : Fin D, dirichletKernel B (θ i)‖ =
      (dirichletL1 B) ^ D := by
  let f : ℝ → ℝ := fun t => ‖dirichletKernel B t‖
  have hmeas : MeasurableSet (unitCube D) := by
    apply MeasurableSet.univ_pi
    intro i
    exact measurableSet_Ico
  have hprod_norm : ∀ θ : Fin D → ℝ,
      ‖∏ i : Fin D, dirichletKernel B (θ i)‖ = ∏ i : Fin D, f (θ i) := by
    intro θ
    rw [norm_prod]
  have hind : (unitCube D).indicator (fun θ : Fin D → ℝ => ∏ i : Fin D, f (θ i)) =
      fun θ : Fin D → ℝ => ∏ i : Fin D, (Set.Ico (0 : ℝ) 1).indicator f (θ i) := by
    funext θ
    by_cases hθ : θ ∈ unitCube D
    · have hall : ∀ i, θ i ∈ Set.Ico (0 : ℝ) 1 := by
        intro i
        exact hθ i (Set.mem_univ i)
      have hind_all : ∀ i, (Set.Ico (0 : ℝ) 1).indicator f (θ i) = f (θ i) :=
        fun i => Set.indicator_of_mem (hall i) f
      simp [Set.indicator_of_mem hθ, hind_all]
    · have hnot : ∃ i, θ i ∉ Set.Ico (0 : ℝ) 1 := by
        by_contra h
        push Not at h
        exact hθ (by intro i _; exact h i)
      obtain ⟨i0, hi0⟩ := hnot
      have hpi : θ ∉ unitCube D := by
        intro h
        exact hi0 (h i0 (Set.mem_univ i0))
      rw [Set.indicator_of_notMem hpi]
      have hzero : (Set.Ico (0 : ℝ) 1).indicator f (θ i0) = 0 :=
        Set.indicator_of_notMem hi0 f
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) hzero]
  calc
    ∫ θ in unitCube D, ‖∏ i : Fin D, dirichletKernel B (θ i)‖
        = ∫ θ in unitCube D, ∏ i : Fin D, f (θ i) := by
          apply MeasureTheory.setIntegral_congr_fun hmeas
          intro θ _
          exact hprod_norm θ
    _ = ∫ θ, (unitCube D).indicator (fun θ : Fin D → ℝ => ∏ i : Fin D, f (θ i)) θ := by
          rw [MeasureTheory.integral_indicator hmeas]
    _ = ∫ θ : Fin D → ℝ, ∏ i : Fin D, (Set.Ico (0 : ℝ) 1).indicator f (θ i) := by
          rw [hind]
    _ = (∫ x : ℝ, (Set.Ico (0 : ℝ) 1).indicator f x) ^ D := by
          rw [MeasureTheory.integral_fintype_prod_volume_eq_pow
            (fun x : ℝ => (Set.Ico (0 : ℝ) 1).indicator f x)]
          norm_num
    _ = (∫ x : ℝ in Set.Ico (0 : ℝ) 1, f x) ^ D := by
          rw [MeasureTheory.integral_indicator measurableSet_Ico]
    _ = (dirichletL1 B) ^ D := by
          rw [dirichletL1_eq_Ico_zero_one]

/-! ## Part 3 helpers -/

lemma summable_finset_sum {ι β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → β → E} (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : Summable (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Summable (fun b => ∑ i ∈ s, f i b) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1.add h2

lemma summable_gaussianAtom_mul_exp {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c ξ : Fin D → ℝ) (θ : Fin D → ℝ) :
    Summable (fun z : Fin D → ℤ => gaussianAtom Y c ξ (fun i => (z i : ℝ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))) := by
  apply Summable.of_norm
  have hEq : (fun z : Fin D → ℤ =>
      ‖gaussianAtom Y c ξ (fun i => (z i : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))‖) =
      fun z : Fin D → ℤ => ‖gaussianAtom Y c ξ (fun i => (z i : ℝ))‖ := by
    funext z
    rw [norm_mul, show ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))‖ = 1 from
        norm_exp_neg_two_pi_I_mul_real (dotProduct (fun i => (z i : ℝ)) θ), mul_one]
  rw [hEq]
  exact norm_gaussianAtom_summable Y hY c ξ

lemma summable_norm_gaussianAtom_mul_exp {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c ξ : Fin D → ℝ) (θ : Fin D → ℝ) :
    Summable (fun z : Fin D → ℤ =>
      ‖gaussianAtom Y c ξ (fun i => (z i : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))‖) := by
  have hEq : (fun z : Fin D → ℤ =>
      ‖gaussianAtom Y c ξ (fun i => (z i : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))‖) =
      fun z : Fin D → ℤ => ‖gaussianAtom Y c ξ (fun i => (z i : ℝ))‖ := by
    funext z
    rw [norm_mul, show ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))‖ = 1 from
        norm_exp_neg_two_pi_I_mul_real (dotProduct (fun i => (z i : ℝ)) θ), mul_one]
  rw [hEq]
  exact norm_gaussianAtom_summable Y hY c ξ

lemma summable_boxIndicator_mul_exp {D : ℕ} (B : ℕ) (θ : Fin D → ℝ) :
    Summable (fun z : Fin D → ℤ => boxIndicator B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))) := by
  classical
  let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
  let s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => sℤ)
  apply summable_of_ne_finset_zero (s := s)
  intro z hz
  have hnot : ¬ (∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ)) := by
    intro h
    apply hz
    change z ∈ Fintype.piFinset (fun _ : Fin D => sℤ)
    rw [Fintype.mem_piFinset]
    intro i
    have hi := h i
    refine Finset.mem_image.mpr ⟨(z i).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hto : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hi.1
      omega
    · exact Int.toNat_of_nonneg hi.1
  simp [boxIndicator, hnot]

lemma continuous_gaussianFourierSeries {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ)
    (hY : Y.PosDef) (c ξ : Fin D → ℝ) :
    Continuous (gaussianFourierSeries Y c ξ) := by
  have hcont : ∀ z : Fin D → ℤ, Continuous (fun θ : Fin D → ℝ =>
      gaussianAtom Y c ξ (fun i => (z i : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))) := by
    intro z
    apply Continuous.mul continuous_const
    apply Complex.continuous_exp.comp
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    change Continuous (fun θ : Fin D → ℝ => ∑ i : Fin D, (z i : ℝ) * θ i)
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  change Continuous (fun θ : Fin D → ℝ => ∑' z : Fin D → ℤ,
    gaussianAtom Y c ξ (fun i => (z i : ℝ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ)))
  exact continuous_tsum hcont (norm_gaussianAtom_summable Y hY c ξ)
    (fun z θ => by
      rw [norm_mul, show ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))‖ = 1 from
          norm_exp_neg_two_pi_I_mul_real (dotProduct (fun i => (z i : ℝ)) θ), mul_one])

lemma gaussianSuperposition_fourier_eq {N D : ℕ} (w : Fin N → ℂ)
    (Y : Fin N → Matrix (Fin D) (Fin D) ℝ) (hY : ∀ k, (Y k).PosDef)
    (c ξ : Fin N → Fin D → ℝ) (θ : Fin D → ℝ) :
    (∑' z : Fin D → ℤ, gaussianSuperposition w Y c ξ z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))) =
      ∑ k : Fin N, w k * gaussianFourierSeries (Y k) (c k) (ξ k) θ := by
  let E : (Fin D → ℤ) → ℂ := fun z =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))
  have hsum_atom : ∀ k : Fin N, Summable (fun z : Fin D → ℤ =>
      gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z) := by
    intro k
    exact summable_gaussianAtom_mul_exp (Y k) (hY k) (c k) (ξ k) θ
  calc
    ∑' z, gaussianSuperposition w Y c ξ z * E z
        = ∑' z, ∑ k : Fin N,
            w k * (gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z) := by
          apply tsum_congr
          intro z
          rw [gaussianSuperposition, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = ∑ k : Fin N, ∑' z,
          w k * (gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z) := by
          exact Summable.tsum_finsetSum (s := Finset.univ)
            (f := fun k z => w k *
              (gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z))
            (fun k _ => (hsum_atom k).mul_left (w k))
    _ = ∑ k : Fin N, w k *
          ∑' z, gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z := by
          apply Finset.sum_congr rfl
          intro k _
          exact tsum_mul_left
    _ = ∑ k : Fin N, w k * gaussianFourierSeries (Y k) (c k) (ξ k) θ := by
          apply Finset.sum_congr rfl
          intro k _
          rfl

/-! ## Part 3: weight sum lower bound -/

lemma summable_norm_gaussianSuperposition_sub_box {N D : ℕ} (w : Fin N → ℂ)
    (Y : Fin N → Matrix (Fin D) (Fin D) ℝ) (hY : ∀ k, (Y k).PosDef)
    (c ξ : Fin N → Fin D → ℝ) (B : ℕ) :
    Summable (fun z : Fin D → ℤ =>
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖) := by
  classical
  have hG : Summable (fun z : Fin D → ℤ =>
      ∑ k : Fin N, ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
    apply summable_finset_sum Finset.univ
    intro k _
    exact (norm_gaussianAtom_summable (Y k) (hY k) (c k) (ξ k)).mul_left (‖w k‖)
  have hbox : Summable (fun z : Fin D → ℤ => ‖boxIndicator B z‖) := by
    let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
    let s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => sℤ)
    apply summable_of_ne_finset_zero (s := s)
    intro z hz
    have hnot : ¬ (∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ)) := by
      intro h
      apply hz
      change z ∈ Fintype.piFinset (fun _ : Fin D => sℤ)
      rw [Fintype.mem_piFinset]
      intro i
      have hi := h i
      refine Finset.mem_image.mpr ⟨(z i).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hto : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hi.1
        omega
      · exact Int.toNat_of_nonneg hi.1
    simp [boxIndicator, hnot]
  have hbound : Summable (fun z : Fin D → ℤ =>
      (∑ k : Fin N, ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) +
        ‖boxIndicator B z‖) := hG.add hbox
  apply Summable.of_nonneg_of_le (f := fun z : Fin D → ℤ =>
    (∑ k : Fin N, ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) +
      ‖boxIndicator B z‖)
  · intro z
    positivity
  · intro z
    have hG' : ‖gaussianSuperposition w Y c ξ z‖ ≤
        ∑ k : Fin N,
          ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
      calc
        ‖gaussianSuperposition w Y c ξ z‖
            = ‖∑ k : Fin N,
                w k * gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := rfl
        _ ≤ ∑ k : Fin N,
              ‖w k * gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ :=
              norm_sum_le _ _
        _ = ∑ k : Fin N,
              ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
              apply Finset.sum_congr rfl
              intro k _
              rw [norm_mul]
    calc
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖
          ≤ ‖gaussianSuperposition w Y c ξ z‖ + ‖boxIndicator B z‖ := norm_sub_le _ _
      _ ≤ (∑ k : Fin N, ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) +
            ‖boxIndicator B z‖ := by
          linarith
  · exact hbound

lemma norm_gaussianSuperposition_fourier_sub_prod_le {N D : ℕ} (w : Fin N → ℂ)
    (Y : Fin N → Matrix (Fin D) (Fin D) ℝ) (hY : ∀ k, (Y k).PosDef)
    (c ξ : Fin N → Fin D → ℝ) (B : ℕ) (θ : Fin D → ℝ) :
    ‖(∑' z : Fin D → ℤ, gaussianSuperposition w Y c ξ z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))) -
      ∏ i : Fin D, dirichletKernel B (θ i)‖ ≤
      ∑' z : Fin D → ℤ, ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ := by
  let E : (Fin D → ℤ) → ℂ := fun z =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))
  have hsumG : Summable (fun z : Fin D → ℤ => gaussianSuperposition w Y c ξ z * E z) := by
    have hEq : (fun z : Fin D → ℤ => gaussianSuperposition w Y c ξ z * E z) =
        fun z => ∑ k : Fin N,
          w k * (gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z) := by
      funext z
      rw [gaussianSuperposition, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hEq]
    apply summable_finset_sum Finset.univ
    intro k _
    exact (summable_gaussianAtom_mul_exp (Y k) (hY k) (c k) (ξ k) θ).mul_left (w k)
  have hsumBox : Summable (fun z : Fin D → ℤ => boxIndicator B z * E z) :=
    summable_boxIndicator_mul_exp B θ
  have hsumNorm : Summable (fun z : Fin D → ℤ =>
      ‖(gaussianSuperposition w Y c ξ z - boxIndicator B z) * E z‖) := by
    have hEq : (fun z : Fin D → ℤ =>
        ‖(gaussianSuperposition w Y c ξ z - boxIndicator B z) * E z‖) =
        fun z => ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ := by
      funext z
      rw [norm_mul, show ‖E z‖ = 1 from
        norm_exp_neg_two_pi_I_mul_real (dotProduct (fun i => (z i : ℝ)) θ), mul_one]
    rw [hEq]
    exact summable_norm_gaussianSuperposition_sub_box w Y hY c ξ B
  have hdiff : (∑' z : Fin D → ℤ, gaussianSuperposition w Y c ξ z * E z) -
      ∏ i : Fin D, dirichletKernel B (θ i) =
      ∑' z : Fin D → ℤ, (gaussianSuperposition w Y c ξ z - boxIndicator B z) * E z := by
    rw [← boxIndicator_fourier_eq_prod_dirichlet B θ]
    rw [← Summable.tsum_sub hsumG hsumBox]
    apply tsum_congr
    intro z
    ring
  rw [hdiff]
  calc
    ‖∑' z : Fin D → ℤ, (gaussianSuperposition w Y c ξ z - boxIndicator B z) * E z‖
        ≤ ∑' z : Fin D → ℤ,
            ‖(gaussianSuperposition w Y c ξ z - boxIndicator B z) * E z‖ :=
          norm_tsum_le_tsum_norm hsumNorm
    _ = ∑' z : Fin D → ℤ, ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ := by
          apply tsum_congr
          intro z
          rw [norm_mul, show ‖E z‖ = 1 from
            norm_exp_neg_two_pi_I_mul_real (dotProduct (fun i => (z i : ℝ)) θ), mul_one]

theorem weight_sum_ge_dirichlet_pow_sub_eps {D N : ℕ} {B : ℕ} {ε : ℝ}
    {w : Fin N → ℂ} {Y : Fin N → Matrix (Fin D) (Fin D) ℝ}
    (hY : ∀ k, (Y k).PosDef) {c ξ : Fin N → Fin D → ℝ}
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε) :
    (dirichletL1 B) ^ D - ε ≤ ∑ k, ‖w k‖ := by
  let E : (Fin D → ℤ) → (Fin D → ℝ) → ℂ := fun z θ =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((dotProduct (fun i => (z i : ℝ)) θ : ℝ) : ℂ))
  let F : (Fin D → ℝ) → ℂ := fun θ =>
    ∑' z : Fin D → ℤ, gaussianSuperposition w Y c ξ z * E z θ
  let Gk : Fin N → (Fin D → ℝ) → ℂ := fun k θ =>
    gaussianFourierSeries (Y k) (c k) (ξ k) θ
  have hF_eq : ∀ θ : Fin D → ℝ, F θ = ∑ k : Fin N, w k * Gk k θ := by
    intro θ
    exact gaussianSuperposition_fourier_eq w Y hY c ξ θ
  have hF_cont : Continuous F := by
    have hfun : F = fun θ => ∑ k : Fin N, w k * Gk k θ := funext hF_eq
    rw [hfun]
    exact continuous_finsetSum Finset.univ
      (fun k _ => continuous_const.mul
        (continuous_gaussianFourierSeries (Y k) (hY k) (c k) (ξ k)))
  have hF_bound : ∀ θ : Fin D → ℝ, ‖F θ‖ ≤ ∑ k : Fin N, ‖w k‖ * ‖Gk k θ‖ := by
    intro θ
    rw [hF_eq θ]
    calc
      ‖∑ k : Fin N, w k * Gk k θ‖ ≤ ∑ k : Fin N, ‖w k * Gk k θ‖ := norm_sum_le _ _
      _ = ∑ k : Fin N, ‖w k‖ * ‖Gk k θ‖ := by
            apply Finset.sum_congr rfl
            intro k _
            rw [norm_mul]
  have hGk_bound : ∀ (k : Fin N) (θ : Fin D → ℝ), ‖Gk k θ‖ ≤
      ∑' z : Fin D → ℤ, ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
    intro k θ
    calc
      ‖Gk k θ‖ = ‖∑' z : Fin D → ℤ,
          gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z θ‖ := rfl
      _ ≤ ∑' z : Fin D → ℤ,
            ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ)) * E z θ‖ :=
          norm_tsum_le_tsum_norm
            (summable_norm_gaussianAtom_mul_exp (Y k) (hY k) (c k) (ξ k) θ)
      _ = ∑' z : Fin D → ℤ,
            ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
          apply tsum_congr
          intro z
          rw [norm_mul, show ‖E z θ‖ = 1 from
            norm_exp_neg_two_pi_I_mul_real (dotProduct (fun i => (z i : ℝ)) θ), mul_one]
  have : IsFiniteMeasure (volume.restrict (unitCube D)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict, volume_unitCube]
    simp
  have hGk_int : ∀ k : Fin N, Integrable (fun θ : Fin D → ℝ => ‖Gk k θ‖)
      (volume.restrict (unitCube D)) := by
    intro k
    have hcont : Continuous (fun θ : Fin D → ℝ => ‖Gk k θ‖) :=
      (continuous_gaussianFourierSeries (Y k) (hY k) (c k) (ξ k)).norm
    refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
      (∑' z : Fin D → ℤ, ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) ?_
    filter_upwards with θ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hGk_bound k θ
  have hg_int : Integrable (fun θ : Fin D → ℝ =>
      ∑ k : Fin N, ‖w k‖ * ‖Gk k θ‖) (volume.restrict (unitCube D)) := by
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro k _
    exact (hGk_int k).const_mul (‖w k‖)
  have hF_int : Integrable (fun θ : Fin D → ℝ => ‖F θ‖) (volume.restrict (unitCube D)) := by
    refine MeasureTheory.Integrable.mono' hg_int hF_cont.norm.aestronglyMeasurable ?_
    filter_upwards with θ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hF_bound θ
  have hIntF_le : ∫ θ in unitCube D, ‖F θ‖ ≤ ∑ k : Fin N, ‖w k‖ := by
    have h1 : ∫ θ in unitCube D, ‖F θ‖ ≤
        ∫ θ in unitCube D, ∑ k : Fin N, ‖w k‖ * ‖Gk k θ‖ := by
      refine MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun θ => norm_nonneg (F θ))) hg_int ?_
      exact Filter.Eventually.of_forall hF_bound
    have h2 : ∫ θ in unitCube D, ∑ k : Fin N, ‖w k‖ * ‖Gk k θ‖ =
        ∑ k : Fin N, ∫ θ in unitCube D, ‖w k‖ * ‖Gk k θ‖ := by
      exact MeasureTheory.integral_finsetSum Finset.univ
        (fun k _ => (hGk_int k).const_mul (‖w k‖))
    have h3 : ∀ k : Fin N, ∫ θ in unitCube D, ‖w k‖ * ‖Gk k θ‖ =
        ‖w k‖ * ∫ θ in unitCube D, ‖Gk k θ‖ := by
      intro k
      exact MeasureTheory.integral_const_mul (‖w k‖) (fun θ => ‖Gk k θ‖)
    have h4 : ∀ k : Fin N, ∫ θ in unitCube D, ‖Gk k θ‖ ≤ 1 := by
      intro k
      exact gaussianAtom_fourier_L1_le_one (Y k) (hY k) (c k) (ξ k)
    calc
      ∫ θ in unitCube D, ‖F θ‖
          ≤ ∫ θ in unitCube D, ∑ k : Fin N, ‖w k‖ * ‖Gk k θ‖ := h1
      _ = ∑ k : Fin N, ∫ θ in unitCube D, ‖w k‖ * ‖Gk k θ‖ := h2
      _ = ∑ k : Fin N, ‖w k‖ * ∫ θ in unitCube D, ‖Gk k θ‖ := by
            apply Finset.sum_congr rfl
            intro k _
            exact h3 k
      _ ≤ ∑ k : Fin N, ‖w k‖ * 1 := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (h4 k) (norm_nonneg _)
      _ = ∑ k : Fin N, ‖w k‖ := by simp
  have hDiff : ∀ θ : Fin D → ℝ,
      ‖F θ - ∏ i : Fin D, dirichletKernel B (θ i)‖ ≤
        ∑' z : Fin D → ℤ, ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ := by
    intro θ
    exact norm_gaussianSuperposition_fourier_sub_prod_le w Y hY c ξ B θ
  have hErr' : ∀ θ : Fin D → ℝ,
      ‖F θ - ∏ i : Fin D, dirichletKernel B (θ i)‖ ≤ ε := by
    intro θ
    exact le_trans (hDiff θ) hErr
  have hvol : volume.real (unitCube D) = 1 := by
    rw [MeasureTheory.Measure.real_def, volume_unitCube]
    simp
  have hbase : (dirichletL1 B) ^ D ≤ ∑ k : Fin N, ‖w k‖ + ε := by
    calc
      (dirichletL1 B) ^ D
          = ∫ θ in unitCube D, ‖∏ i : Fin D, dirichletKernel B (θ i)‖ := by
              rw [integral_prod_dirichlet_unitCube]
      _ ≤ ∫ θ in unitCube D, (‖F θ‖ + ε) := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall (fun θ => norm_nonneg _)) ?_ ?_
            · exact hF_int.add
                (MeasureTheory.integrable_const (μ := volume.restrict (unitCube D)) ε)
            · filter_upwards with θ
              calc
                ‖∏ i : Fin D, dirichletKernel B (θ i)‖
                    = ‖F θ + (∏ i : Fin D, dirichletKernel B (θ i) - F θ)‖ := by
                        congr 1
                        ring
                _ ≤ ‖F θ‖ + ‖∏ i : Fin D, dirichletKernel B (θ i) - F θ‖ :=
                      norm_add_le _ _
                _ = ‖F θ‖ + ‖F θ - ∏ i : Fin D, dirichletKernel B (θ i)‖ := by
                      rw [norm_sub_rev]
                _ ≤ ‖F θ‖ + ε := by
                      linarith [hErr' θ]
      _ = (∫ θ in unitCube D, ‖F θ‖) + ∫ θ in unitCube D, (ε : ℝ) := by
            rw [MeasureTheory.integral_add hF_int
              (MeasureTheory.integrable_const (μ := volume.restrict (unitCube D)) ε)]
      _ = (∫ θ in unitCube D, ‖F θ‖) + ε := by
            rw [MeasureTheory.setIntegral_const, hvol]
            simp
      _ ≤ (∑ k : Fin N, ‖w k‖) + ε := by
            linarith [hIntF_le]
  linarith

theorem weight_sum_ge_log_eulerMascheroni_bound {D N : ℕ} {B : ℕ} {ε : ℝ}
    {w : Fin N → ℂ} {Y : Fin N → Matrix (Fin D) (Fin D) ℝ}
    (hY : ∀ k, (Y k).PosDef) {c ξ : Fin N → Fin D → ℝ} (hB : 2 ≤ B)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε) :
    ((4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant)) ^ D - ε ≤
      ∑ k, ‖w k‖ := by
  have hbase_nonneg : 0 ≤ (4 / Real.pi ^ 2) *
      (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant) := by
    apply mul_nonneg (by positivity)
    have h1 : (1 : ℝ) ≤ (B / 2 : ℕ) := by
      have h2 : 1 ≤ B / 2 := by omega
      exact_mod_cast h2
    have hlog : 0 ≤ Real.log (B / 2 : ℕ) := Real.log_nonneg h1
    have hgamma : (0 : ℝ) ≤ Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    linarith
  have hpow : ((4 / Real.pi ^ 2) *
      (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant)) ^ D ≤
      (dirichletL1 B) ^ D :=
    pow_le_pow_left₀ hbase_nonneg (dirichletL1_ge_log_add_eulerMascheroni hB) D
  have h3 := weight_sum_ge_dirichlet_pow_sub_eps hY hErr
  linarith

theorem weight_sum_ge_log_half_bound {D N : ℕ} {B : ℕ} {ε : ℝ}
    {w : Fin N → ℂ} {Y : Fin N → Matrix (Fin D) (Fin D) ℝ}
    (hY : ∀ k, (Y k).PosDef) {c ξ : Fin N → Fin D → ℝ} (hB : 2 ≤ B)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε) :
    ((4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + 1 / 2)) ^ D - ε ≤
      ∑ k, ‖w k‖ := by
  have hbase_nonneg : 0 ≤ (4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + 1 / 2) := by
    apply mul_nonneg (by positivity)
    have h1 : (1 : ℝ) ≤ (B / 2 : ℕ) := by
      have h2 : 1 ≤ B / 2 := by omega
      exact_mod_cast h2
    have hlog : 0 ≤ Real.log (B / 2 : ℕ) := Real.log_nonneg h1
    linarith
  have hpow : ((4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + 1 / 2)) ^ D ≤
      (dirichletL1 B) ^ D :=
    pow_le_pow_left₀ hbase_nonneg (dirichletL1_ge_log_add_half hB) D
  have h3 := weight_sum_ge_dirichlet_pow_sub_eps hY hErr
  linarith

lemma summable_weighted_one_dim {a : ℝ} (ha : 0 < a) {B : ℕ} (hB : 1 ≤ B) (c : ℝ) :
    Summable (fun n : ℤ =>
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-a * ((n : ℝ) - c) ^ 2)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  have hshift : ∀ n : ℝ, -a * (n - c) ^ 2 ≤ a * c ^ 2 - (a / 2) * n ^ 2 := by
    intro n
    nlinarith [sq_nonneg (n - 2 * c)]
  have hpoly : ∀ n : ℝ, 4 * |n| ≤ (a / 4) * n ^ 2 + 16 / a := by
    intro n
    have hsq : 0 ≤ (a / 4) * (|n| - 8 / a) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hexpand : (a / 4) * (|n| - 8 / a) ^ 2 =
        (a / 4) * n ^ 2 - 4 * |n| + 16 / a := by
      have h1 : (|n| - 8 / a) ^ 2 = |n| ^ 2 - 16 / a * |n| + 64 / a ^ 2 := by ring
      rw [h1, sq_abs n]
      field_simp [ha.ne']
      ring
    linarith
  have hbound : ∀ n : ℤ,
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-a * ((n : ℝ) - c) ^ 2) ≤
        Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * (n : ℝ) ^ 2) := by
    intro n
    have h1 : (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 ≤ Real.exp (4 * |(n : ℝ)|) := by
      have hle : 1 + |(n : ℝ)| / (B : ℝ) ≤ 1 + |(n : ℝ)| := by
        have hdiv : |(n : ℝ)| / (B : ℝ) ≤ |(n : ℝ)| := by
          rw [div_le_iff₀ hBpos]
          have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          nlinarith [abs_nonneg (n : ℝ)]
        linarith
      have hle2 : (1 : ℝ) + |(n : ℝ)| ≤ Real.exp |(n : ℝ)| := by
        have := Real.add_one_le_exp |(n : ℝ)|
        linarith
      calc
        (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 ≤ (Real.exp |(n : ℝ)|) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (le_trans hle hle2) 4
        _ = Real.exp (4 * |(n : ℝ)|) := by
          rw [← Real.exp_nat_mul]
          norm_num
    have h2 : Real.exp (-a * ((n : ℝ) - c) ^ 2) ≤
        Real.exp (a * c ^ 2 - (a / 2) * (n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (hshift (n : ℝ))
    have h4 := hpoly (n : ℝ)
    calc
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-a * ((n : ℝ) - c) ^ 2)
          ≤ Real.exp (4 * |(n : ℝ)|) *
              Real.exp (a * c ^ 2 - (a / 2) * (n : ℝ) ^ 2) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (4 * |(n : ℝ)| + (a * c ^ 2 - (a / 2) * (n : ℝ) ^ 2)) := by
            rw [← Real.exp_add]
      _ ≤ Real.exp (a * c ^ 2 + 16 / a + (-(a / 4) * (n : ℝ) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            linarith
      _ = Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * (n : ℝ) ^ 2) := by
            rw [Real.exp_add]
  have hsum_base : Summable (fun n : ℤ =>
      Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * ((n : ℝ) - 0) ^ 2)) := by
    have h := summable_one_dim_shifted_gaussian (by linarith : 0 < a / 4) 0
    exact h.mul_left (Real.exp (a * c ^ 2 + 16 / a))
  apply Summable.of_nonneg_of_le (f := fun n : ℤ =>
    Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * ((n : ℝ) - 0) ^ 2))
  · intro n
    positivity
  · intro n
    simpa using hbound n
  · exact hsum_base

theorem weight_sum_ge_dirichlet_pow_sub_eps_of_weighted_l1 {D N : ℕ} (hD : 1 ≤ D)
    {B : ℕ} (hB : 1 ≤ B) {ε : ℝ} {w : Fin N → ℂ}
    {Y : Fin N → Matrix (Fin D) (Fin D) ℝ} (hY : ∀ k, (Y k).PosDef)
    {c ξ : Fin N → Fin D → ℝ}
    (hErr : ∑' z : Fin D → ℤ,
      (1 + (Finset.univ.sup'
        (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
        (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
        ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε) :
    (dirichletL1 B) ^ D - ε ≤ ∑ k, ‖w k‖ := by
  classical
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  let H : (Finset.univ : Finset (Fin D)).Nonempty :=
    ⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩
  let wt : (Fin D → ℤ) → ℝ := fun z =>
    (1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4
  have hwt_ge_one : ∀ z : Fin D → ℤ, 1 ≤ wt z := by
    intro z
    have hsup : 0 ≤ Finset.univ.sup' H (fun i => |(z i : ℝ)|) := by
      have h := Finset.le_sup' (s := Finset.univ) (f := fun i : Fin D => |(z i : ℝ)|)
        (b := (⟨0, by omega⟩ : Fin D)) (Finset.mem_univ _)
      exact le_trans (abs_nonneg _) h
    have hbase : (1 : ℝ) ≤
        1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ) := by
      have hnn : 0 ≤ (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ) :=
        div_nonneg hsup hBpos.le
      linarith
    calc
      (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ (1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hbase 4
  have hwt_le_prod : ∀ z : Fin D → ℤ, wt z ≤
      ∏ i : Fin D, (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 := by
    intro z
    obtain ⟨i0, _, hi0eq⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.univ) H (fun i => |(z i : ℝ)|)
    have hwt_eq : wt z = (1 + |(z i0 : ℝ)| / (B : ℝ)) ^ 4 := by
      dsimp [wt]
      rw [hi0eq]
    have hfac : ∀ i : Fin D, 1 ≤ (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 := by
      intro i
      have hbase : (1 : ℝ) ≤ 1 + |(z i : ℝ)| / (B : ℝ) := by
        have hnn : 0 ≤ |(z i : ℝ)| / (B : ℝ) := div_nonneg (abs_nonneg _) hBpos.le
        linarith
      calc
        (1 : ℝ) = 1 ^ 4 := by norm_num
        _ ≤ (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by norm_num) hbase 4
    rw [hwt_eq]
    have hprod_erase : 1 ≤ ∏ i ∈ Finset.univ.erase i0,
        (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 :=
      Finset.one_le_prod₀ (fun i _ => hfac i)
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin D => (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4) (Finset.mem_univ i0)]
    exact le_mul_of_one_le_right (by positivity) hprod_erase
  have hlow_exists : ∀ k : Fin N, ∃ m : ℝ, 0 < m ∧
      ∀ v : Fin D → ℝ, m * ∑ i, (v i) ^ 2 ≤ quadForm (Y k) v := by
    intro k
    exact exists_pos_quadForm_lower_bound (Y k) (hY k) (by omega)
  choose m hm hlow using hlow_exists
  have hsum_atom_weighted : ∀ k : Fin N, Summable (fun z : Fin D → ℤ =>
      wt z * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
    intro k
    have ha : 0 < Real.pi * m k := mul_pos Real.pi_pos (hm k)
    let F : Fin D → ℤ → ℝ := fun i n =>
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 *
        Real.exp (-(Real.pi * m k) * ((n : ℝ) - c k i) ^ 2)
    have hFsum : ∀ i, Summable (F i) := fun i =>
      summable_weighted_one_dim ha hB (c k i)
    have hFnonneg : ∀ i n, 0 ≤ F i n := fun i n => by
      dsimp [F]
      positivity
    have hprodsum : Summable (fun z : Fin D → ℤ => ∏ i : Fin D, F i (z i)) :=
      summable_fin_prod_of_summable hFsum hFnonneg
    have hbound : ∀ z : Fin D → ℤ,
        wt z * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ ≤
          ∏ i : Fin D, F i (z i) := by
      intro z
      have hwt := hwt_le_prod z
      have hnorm : ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ ≤
          ∏ i : Fin D, Real.exp (-(Real.pi * m k) * (((z i : ℝ) - c k i) ^ 2)) := by
        rw [norm_gaussianAtom_eq_exp]
        let v : Fin D → ℝ := fun i => (z i : ℝ) - c k i
        have hq := hlow k v
        have hpi : 0 < Real.pi := Real.pi_pos
        have hle : Real.pi * m k * ∑ i, (v i) ^ 2 ≤ Real.pi * quadForm (Y k) v := by
          have := mul_le_mul_of_nonneg_left hq hpi.le
          linarith
        have hexp : -Real.pi * quadForm (Y k) v ≤
            -(Real.pi * m k) * ∑ i, (v i) ^ 2 := by
          linarith
        calc
          Real.exp (-Real.pi * quadForm (Y k) v)
              ≤ Real.exp (-(Real.pi * m k) * ∑ i, (v i) ^ 2) :=
                Real.exp_le_exp.mpr hexp
          _ = Real.exp (∑ i, (-(Real.pi * m k) * (v i) ^ 2)) := by
                congr 1
                rw [Finset.mul_sum]
          _ = ∏ i : Fin D, Real.exp (-(Real.pi * m k) * (v i) ^ 2) :=
                Real.exp_sum _ _
      calc
        wt z * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖
            ≤ (∏ i : Fin D, (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4) *
                (∏ i : Fin D,
                  Real.exp (-(Real.pi * m k) * (((z i : ℝ) - c k i) ^ 2))) :=
              mul_le_mul hwt hnorm (norm_nonneg _)
                (Finset.prod_nonneg (fun i _ => by positivity))
        _ = ∏ i : Fin D, F i (z i) := by
              rw [← Finset.prod_mul_distrib]
    apply Summable.of_nonneg_of_le
      (f := fun z : Fin D → ℤ => ∏ i : Fin D, F i (z i))
    · intro z
      exact mul_nonneg (le_trans zero_le_one (hwt_ge_one z)) (norm_nonneg _)
    · intro z
      exact hbound z
    · exact hprodsum
  have hsum_G_weighted : Summable (fun z : Fin D → ℤ =>
      wt z * ‖gaussianSuperposition w Y c ξ z‖) := by
    have hbound : ∀ z : Fin D → ℤ,
        wt z * ‖gaussianSuperposition w Y c ξ z‖ ≤
          ∑ k : Fin N, ‖w k‖ * (wt z *
            ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
      intro z
      have hnorm : ‖gaussianSuperposition w Y c ξ z‖ ≤
          ∑ k : Fin N,
            ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
        calc
          ‖gaussianSuperposition w Y c ξ z‖
              = ‖∑ k : Fin N,
                  w k * gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := rfl
          _ ≤ ∑ k : Fin N,
                ‖w k * gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ :=
                norm_sum_le _ _
          _ = ∑ k : Fin N,
                ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
                apply Finset.sum_congr rfl
                intro k _
                rw [norm_mul]
      calc
        wt z * ‖gaussianSuperposition w Y c ξ z‖
            ≤ wt z * (∑ k : Fin N,
                ‖w k‖ * ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) :=
              mul_le_mul_of_nonneg_left hnorm (le_trans zero_le_one (hwt_ge_one z))
        _ = ∑ k : Fin N, ‖w k‖ * (wt z *
              ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
    have hRHS : Summable (fun z : Fin D → ℤ =>
        ∑ k : Fin N, ‖w k‖ * (wt z *
          ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖)) := by
      apply summable_finset_sum Finset.univ
      intro k _
      exact (hsum_atom_weighted k).mul_left (‖w k‖)
    apply Summable.of_nonneg_of_le (f := fun z : Fin D → ℤ =>
      ∑ k : Fin N, ‖w k‖ * (wt z *
        ‖gaussianAtom (Y k) (c k) (ξ k) (fun i => (z i : ℝ))‖))
    · intro z
      exact mul_nonneg (le_trans zero_le_one (hwt_ge_one z)) (norm_nonneg _)
    · intro z
      exact hbound z
    · exact hRHS
  have hsum_box_weighted : Summable (fun z : Fin D → ℤ =>
      wt z * ‖boxIndicator B z‖) := by
    let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
    let s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => sℤ)
    apply summable_of_ne_finset_zero (s := s)
    intro z hz
    have hnot : ¬ (∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ)) := by
      intro h
      apply hz
      change z ∈ Fintype.piFinset (fun _ : Fin D => sℤ)
      rw [Fintype.mem_piFinset]
      intro i
      have hi := h i
      refine Finset.mem_image.mpr ⟨(z i).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hto : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hi.1
        omega
      · exact Int.toNat_of_nonneg hi.1
    simp [boxIndicator, hnot]
  have hsum_diff_weighted : Summable (fun z : Fin D → ℤ =>
      wt z * ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖) := by
    have hbound : ∀ z : Fin D → ℤ,
        wt z * ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤
          wt z * ‖gaussianSuperposition w Y c ξ z‖ + wt z * ‖boxIndicator B z‖ := by
      intro z
      have hwtnn : 0 ≤ wt z := le_trans zero_le_one (hwt_ge_one z)
      calc
        wt z * ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖
            ≤ wt z * (‖gaussianSuperposition w Y c ξ z‖ + ‖boxIndicator B z‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) hwtnn
        _ = wt z * ‖gaussianSuperposition w Y c ξ z‖ + wt z * ‖boxIndicator B z‖ := by
              ring
    have hRHS : Summable (fun z : Fin D → ℤ =>
        wt z * ‖gaussianSuperposition w Y c ξ z‖ + wt z * ‖boxIndicator B z‖) :=
      hsum_G_weighted.add hsum_box_weighted
    apply Summable.of_nonneg_of_le (f := fun z : Fin D → ℤ =>
      wt z * ‖gaussianSuperposition w Y c ξ z‖ + wt z * ‖boxIndicator B z‖)
    · intro z
      exact mul_nonneg (le_trans zero_le_one (hwt_ge_one z)) (norm_nonneg _)
    · intro z
      exact hbound z
    · exact hRHS
  have hsum_unweighted : Summable (fun z : Fin D → ℤ =>
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖) :=
    summable_norm_gaussianSuperposition_sub_box w Y hY c ξ B
  have hle : ∀ z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤
        wt z * ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ := by
    intro z
    calc
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖
          = 1 * ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ := by ring
      _ ≤ wt z * ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ :=
            mul_le_mul_of_nonneg_right (hwt_ge_one z) (norm_nonneg _)
  have hsum_le : ∑' z : Fin D → ℤ,
        ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤
      ∑' z : Fin D → ℤ,
        wt z * ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ :=
    Summable.tsum_le_tsum hle hsum_unweighted hsum_diff_weighted
  have hErr_unweighted : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε := by
    refine le_trans hsum_le ?_
    simpa [wt, H] using hErr
  exact weight_sum_ge_dirichlet_pow_sub_eps hY hErr_unweighted

end GaussianDirichletL1

#print axioms GaussianDirichletL1.gaussian_fourier_integral_posDef
#print axioms GaussianDirichletL1.norm_gaussianAtom_summable
#print axioms GaussianDirichletL1.gaussian_poisson_summation_posDef
#print axioms GaussianDirichletL1.gaussianAtom_fourier_L1_le_one
#print axioms GaussianDirichletL1.norm_dirichletKernel_eq_abs_sin_div
#print axioms GaussianDirichletL1.dirichletL1_eq_Ico_zero_one
#print axioms GaussianDirichletL1.dirichletL1_ge_harmonic
#print axioms GaussianDirichletL1.dirichletL1_ge_log_add_eulerMascheroni
#print axioms GaussianDirichletL1.dirichletL1_ge_log_add_half
#print axioms GaussianDirichletL1.weight_sum_ge_dirichlet_pow_sub_eps
#print axioms GaussianDirichletL1.weight_sum_ge_dirichlet_pow_sub_eps_of_weighted_l1
#print axioms GaussianDirichletL1.weight_sum_ge_log_eulerMascheroni_bound
#print axioms GaussianDirichletL1.weight_sum_ge_log_half_bound
