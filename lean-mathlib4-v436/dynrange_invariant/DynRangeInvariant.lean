import SiegelLLLFull

/-!
# Multi-Pass Dynamic-Range Invariant for Siegel-LLL Congruence Steps

Compiler-verified Lean 4 (`v4.36.0`) formalization matching `SiegelLLLFull`:
1. Initial Loewner sandwich `2^{-m₀} I ⪯ Y₀ ⪯ 2^{M₀} I` implies `2^{-m₀} ≤ d_k(Y₀) ≤ 2^{M₀}`
   and `det(Y₀) = ∏_k d_k(Y₀)`.
2. Exact preservation of `det(Y_t) = det(Y₀)` and `d_k(Y_t) ∈ [d_min, d_max] ⊆ [2^{-m₀}, 2^{M₀}]`
   across arbitrary `T`-step chains of prefix size-reduction transvections `U = I - q E_{ij}` (`i < j`)
   and valid Siegel/Lovász adjacent swaps `S_k` (`d'_k ≤ d_k`).
3. Closed-form Babai cascade and pre- and post-subtraction entry bounds during multi-column row sweeps
   with `m_y = m₀` and `M_y = 2 M₀ + m₀ + 2 (s - 1)`.
-/

namespace SiegelLLLFull

open scoped BigOperators Matrix

noncomputable section

/-- Closed-form lower `LDLᵀ` exponent invariant `m_y = m₀`. -/
def myClosed (m₀ : ℕ) : ℕ := m₀

/-- Closed-form log-free upper dynamic-range exponent `M_y = 2 M₀ + m₀ + 2 (s - 1)`
    absorbing intermediate multi-column Babai `q²` spikes before subtraction. -/
def MyClosed (m₀ M₀ s : ℕ) : ℕ := 2 * M₀ + m₀ + 2 * (s - 1)

/-- Babai descending-sweep multiplier envelope `B_k = (3/2)^k (Λ₀ + 1/2) - 1/2`. -/
def babaiBound (Λ₀ : ℝ) (k : ℕ) : ℝ :=
  (3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2) - 1 / 2

/-- Pre-subtraction absolute summand magnitude in `(Uᵀ Ŷ U)_{ab}` for `U = I - q E_{ij}`. -/
def preSubBound {s : ℕ} (Yhat : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) (q : ℝ)
    (a b : Fin s) : ℝ :=
  |Yhat a b| +
    (if a = j then |q| * |Yhat i b| else 0) +
    (if b = j then |q| * |Yhat a i| else 0) +
    (if a = j ∧ b = j then q ^ 2 * |Yhat i i| else 0)

/-- Triangle inequality linking post-subtraction `(Uᵀ Ŷ U)_{ab}` to `preSubBound`. -/
lemma abs_elemTrans_congruence_le_preSubBound {s : ℕ}
    (Yhat : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) (q : ℝ) (a b : Fin s) :
    |((elemTrans s i j q)ᵀ * Yhat * elemTrans s i j q) a b| ≤ preSubBound Yhat i j q a b := by
  have hU_apply : ∀ r c : Fin s, elemTrans s i j q r c =
      (if r = c then 1 else 0) - (if r = i ∧ c = j then q else 0) := fun _ _ => rfl
  have hleft : ∀ c : Fin s, ((elemTrans s i j q)ᵀ * Yhat) a c =
      Yhat a c - (if a = j then q * Yhat i c else 0) := by
    intro c
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hU_apply, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin s, (if x = a then (1 : ℝ) else 0) * Yhat x c) = Yhat a c := by simp
    have h2 : (∑ x : Fin s, (if x = i ∧ a = j then q else 0) * Yhat x c) =
        if a = j then q * Yhat i c else 0 := by
      by_cases haj : a = j <;> simp [haj]
    rw [h1, h2]
  have hexpand : ((elemTrans s i j q)ᵀ * Yhat * elemTrans s i j q) a b =
      Yhat a b - (if a = j then q * Yhat i b else 0) -
      (if b = j then q * Yhat a i else 0) +
      (if a = j ∧ b = j then q ^ 2 * Yhat i i else 0) := by
    rw [Matrix.mul_apply]
    simp_rw [hleft, hU_apply, mul_sub, Finset.sum_sub_distrib]
    have hA : (∑ x : Fin s, (Yhat a x - if a = j then q * Yhat i x else 0) *
        if x = b then (1 : ℝ) else 0) =
        Yhat a b - if a = j then q * Yhat i b else 0 := by simp
    have hB : (∑ x : Fin s, (Yhat a x - if a = j then q * Yhat i x else 0) *
        if x = i ∧ b = j then q else 0) =
        (if b = j then q * Yhat a i else 0) -
        (if a = j ∧ b = j then q ^ 2 * Yhat i i else 0) := by
      by_cases hbj : b = j
      · simp only [hbj, and_true]
        rw [Finset.sum_eq_single i]
        · by_cases haj : a = j <;> simp [haj] <;> ring
        · intro x _ hxi; simp [hxi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp [hbj]
    rw [hA, hB]; ring
  rw [hexpand]
  unfold preSubBound
  by_cases haj : a = j <;> by_cases hbj : b = j
  · simp only [haj, hbj, and_self, ite_true]
    have h1 := abs_add_le (Yhat j j - q * Yhat i j - q * Yhat j i) (q ^ 2 * Yhat i i)
    have h2 := abs_sub (Yhat j j - q * Yhat i j) (q * Yhat j i)
    have h3 := abs_sub (Yhat j j) (q * Yhat i j)
    rw [abs_mul, abs_of_nonneg (sq_nonneg q)] at h1
    rw [abs_mul] at h2 h3
    linarith
  · simp only [haj, hbj, and_false, ite_true, ite_false, sub_zero, add_zero]
    have h1 := abs_sub (Yhat j b) (q * Yhat i b)
    rw [abs_mul] at h1; linarith
  · simp only [haj, hbj, false_and, ite_true, ite_false, sub_zero, add_zero]
    have h1 := abs_sub (Yhat a j) (q * Yhat a i)
    rw [abs_mul] at h1; linarith
  · simp [haj, hbj]

/-- Diagonal decomposition `Y_{ii} = ∑_k L_{ik}² d_k` for `IsLDLT Y L d`. -/
lemma diag_eq_ldlt_sum_pub {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (i : Fin s) :
    Y i i = ∑ k : Fin s, (L i k) ^ 2 * d k := by
  rw [hY]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Off-diagonal Cauchy-Schwarz bound `|Y_{ab}| ≤ √(Y_{aa} · Y_{bb})` for positive-semidefinite `LDLᵀ`. -/
lemma abs_entry_le_sqrt_diag_mul {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hd : ∀ k : Fin s, 0 ≤ d k) (a b : Fin s) :
    |Y a b| ≤ Real.sqrt (Y a a) * Real.sqrt (Y b b) := by
  have hab : Y a b = ∑ k : Fin s, (L a k * Real.sqrt (d k)) * (L b k * Real.sqrt (d k)) := by
    rw [hY]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : Real.sqrt (d k) * Real.sqrt (d k) = d k := Real.mul_self_sqrt (hd k)
    calc L a k * d k * L b k = L a k * L b k * (Real.sqrt (d k) * Real.sqrt (d k)) := by
          rw [hsq]; ring
      _ = (L a k * Real.sqrt (d k)) * (L b k * Real.sqrt (d k)) := by ring
  have haa : Y a a = ∑ k : Fin s, (L a k * Real.sqrt (d k)) ^ 2 := by
    rw [diag_eq_ldlt_sum_pub hY a]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hd k)]
  have hbb : Y b b = ∑ k : Fin s, (L b k * Real.sqrt (d k)) ^ 2 := by
    rw [diag_eq_ldlt_sum_pub hY b]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hd k)]
  have hcs := abs_dotProduct_le (fun k => L a k * Real.sqrt (d k))
    (fun k => L b k * Real.sqrt (d k))
  simpa only [dotProduct, normSq, hab, haa, hbb] using hcs

/-- Entrywise perturbation bound `|A_{ab}| ≤ opNorm2 A`. -/
lemma abs_entry_le_opNorm2 {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s) :
    |A a b| ≤ opNorm2 A := by
  let eb : Fin s → ℝ := fun k => if k = b then 1 else 0
  have hnb : normSq eb ≤ 1 := by simp [normSq, eb]
  have hmem : Real.sqrt (normSq (A.mulVec eb)) ∈
      { r : ℝ | ∃ v : Fin s → ℝ, normSq v ≤ 1 ∧ r = Real.sqrt (normSq (A.mulVec eb)) } :=
    ⟨eb, hnb, rfl⟩
  have hset_bdd : BddAbove
      { r : ℝ | ∃ v : Fin s → ℝ, normSq v ≤ 1 ∧ r = Real.sqrt (normSq (A.mulVec v)) } := by
    refine ⟨Real.sqrt (frobNormSq A), ?_⟩
    rintro r ⟨v, hv, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    calc normSq (A.mulVec v) ≤ frobNormSq A * normSq v := normSq_mulVec_le_frobNormSq A v
      _ ≤ frobNormSq A * 1 := mul_le_mul_of_nonneg_left hv (frobNormSq_nonneg A)
      _ = frobNormSq A := mul_one _
  have hle_sup : Real.sqrt (normSq (A.mulVec eb)) ≤ opNorm2 A :=
    le_csSup hset_bdd ⟨eb, hnb, rfl⟩
  have hcomp : (A.mulVec eb) a = A a b := by simp [Matrix.mulVec, dotProduct, eb]
  have hsq : (A a b) ^ 2 ≤ normSq (A.mulVec eb) := by
    rw [← hcomp]
    exact Finset.single_le_sum (f := fun i : Fin s => ((A.mulVec eb) i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  calc |A a b| = Real.sqrt ((A a b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (normSq (A.mulVec eb)) := Real.sqrt_le_sqrt hsq
    _ ≤ opNorm2 A := hle_sup

/-- **Initial `LDLᵀ` diagonal & determinant bounds from Loewner sandwich `2^{-m₀} I ⪯ Y₀ ⪯ 2^{M₀} I`**. -/
theorem init_ldlt_diag_bounds_of_loewner {s m₀ M₀ : ℕ}
    {Y₀ L₀ : Matrix (Fin s) (Fin s) ℝ} {d₀ : Fin s → ℝ}
    (hY : IsLDLT Y₀ L₀ d₀) (hL : IsUnitLowerTri L₀)
    (hlo : ∀ v : Fin s → ℝ, (2 : ℝ) ^ (-(m₀ : ℤ)) * normSq v ≤ quadForm Y₀ v)
    (hhi : ∀ v : Fin s → ℝ, quadForm Y₀ v ≤ (2 : ℝ) ^ M₀ * normSq v) :
    Y₀.det = (∏ k : Fin s, d₀ k) ∧
    ∀ k : Fin s, (2 : ℝ) ^ (-(m₀ : ℤ)) ≤ d₀ k ∧ d₀ k ≤ (2 : ℝ) ^ M₀ := by
  have hd_lo : ∀ k : Fin s, (2 : ℝ) ^ (-(m₀ : ℤ)) ≤ d₀ k :=
    ldlt_diag_ge_lambda_min hY hL hlo (by positivity)
  have hL_det : L₀.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L₀ (fun i j hij => hL.2 i j (Fin.lt_def.mpr hij))]
    exact Finset.prod_eq_one fun i _ => hL.1 i
  have hdet : Y₀.det = ∏ k : Fin s, d₀ k := by
    rw [hY, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det,
      one_mul, mul_one, Matrix.det_diagonal]
  refine ⟨hdet, fun k => ⟨hd_lo k, ?_⟩⟩
  let ek : Fin s → ℝ := fun a => if a = k then 1 else 0
  have hqk : quadForm Y₀ ek = Y₀ k k := by simp [quadForm, ek]
  have hnk : normSq ek = 1 := by simp [normSq, ek]
  have hYkk : Y₀ k k ≤ (2 : ℝ) ^ M₀ := by
    have h := hhi ek; rw [hqk, hnk, mul_one] at h; exact h
  have hdk_le : d₀ k ≤ Y₀ k k := by
    rw [diag_eq_ldlt_sum_pub hY k]
    have hterm := Finset.single_le_sum (f := fun r : Fin s => (L₀ k r) ^ 2 * d₀ r)
      (fun r _ => mul_nonneg (sq_nonneg _) (le_trans (by positivity) (hd_lo r)))
      (Finset.mem_univ k)
    rw [hL.1 k, one_pow, one_mul] at hterm
    exact hterm
  exact hdk_le.trans hYkk

/-- **Prefix size-reduction invariance (`i < j`)**: `U = I - q E_{ij}` preserves `IsUnitLowerTri`,
    leaves the entire `LDLᵀ` diagonal vector `d` unchanged, and preserves `det(Y)`. -/
theorem prefix_sizeRed_ldlt_invariant {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) {i j : Fin s} (hij : i < j) (q : ℝ) :
    let U := elemTrans s i j q
    IsUnitLowerTri (Uᵀ * L) ∧
    IsLDLT (Uᵀ * Y * U) (Uᵀ * L) d ∧
    (Uᵀ * Y * U).det = Y.det := by
  intro U
  have hUt_apply : ∀ a b : Fin s, Uᵀ a b =
      (if a = b then 1 else 0) - (if a = j ∧ b = i then q else 0) := by
    intro a b; simp [U, elemTrans, eq_comm, and_comm]
  have hUt_tri : IsUnitLowerTri Uᵀ := by
    constructor
    · intro a; rw [hUt_apply]
      have : ¬(a = j ∧ a = i) := by rintro ⟨rfl, h⟩; exact ne_of_lt hij h.symm
      simp [this]
    · intro a b hab; rw [hUt_apply]
      have hne : a ≠ b := ne_of_lt hab
      have hnot : ¬(a = j ∧ b = i) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hij hab
      simp [hne, hnot]
  have hUtL : IsUnitLowerTri (Uᵀ * L) := by
    constructor
    · intro a
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [hUt_tri.1 a, hL.1 a, mul_one]
      · intro x _ hxa
        rcases lt_or_gt_of_ne hxa with hlt | hgt
        · rw [hL.2 x a hlt, mul_zero]
        · rw [hUt_tri.2 a x hgt, zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro a b hab
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hax : a < x
      · rw [hUt_tri.2 a x hax, zero_mul]
      · have hxb : x < b := lt_of_le_of_lt (not_lt.mp hax) hab
        rw [hL.2 x b hxb, mul_zero]
  have hLDLT' : IsLDLT (Uᵀ * Y * U) (Uᵀ * L) d := by
    unfold IsLDLT at hY ⊢
    rw [hY]
    simp [Matrix.mul_assoc]
  have hUt_det : Uᵀ.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Uᵀ (fun a b hab => hUt_tri.2 a b (Fin.lt_def.mpr hab))]
    exact Finset.prod_eq_one fun a _ => hUt_tri.1 a
  have hdet : (Uᵀ * Y * U).det = Y.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hUt_det]
    have hU_det : U.det = 1 := by rw [← Matrix.det_transpose, hUt_det]
    rw [hU_det]; ring
  exact ⟨hUtL, hLDLT', hdet⟩

/-- **Valid Siegel/Lovász swap invariance**: if `(swapDiag L d k hk) k ≤ d k` and `d_r > 0`,
    then `S_kᵀ Y S_k` preserves `det(Y)` and keeps all `LDLᵀ` pivots inside `[dMin, dMax]`. -/
theorem valid_swap_ldlt_envelope_and_det {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    {dMin dMax : ℝ} (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L)
    (hd_pos : ∀ r : Fin s, 0 < d r)
    (hd_env : ∀ r : Fin s, dMin ≤ d r ∧ d r ≤ dMax)
    (k : Fin s) (hk : k.val + 1 < s)
    (hswap : (swapDiag L d k hk) k ≤ d k) :
    let S := swapMat s k hk
    let d' := swapDiag L d k hk
    (Sᵀ * Y * S).det = Y.det ∧
    (∃ L' : Matrix (Fin s) (Fin s) ℝ,
      IsUnitLowerTri L' ∧ IsLDLT (Sᵀ * Y * S) L' d' ∧ ∀ r : Fin s, 0 < d' r) ∧
    ∀ r : Fin s, dMin ≤ d' r ∧ d' r ≤ dMax := by
  intro S d'
  obtain ⟨L', hL', hLDLT', hd'_pos⟩ := swap_ldlt_factorization hY hL hd_pos k hk
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun a b hab => hL.2 a b (Fin.lt_def.mpr hab))]
    exact Finset.prod_eq_one fun a _ => hL.1 a
  have hL'_det : L'.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L' (fun a b hab => hL'.2 a b (Fin.lt_def.mpr hab))]
    exact Finset.prod_eq_one fun a _ => hL'.1 a
  have hdet : (Sᵀ * Y * S).det = Y.det := by
    have h1 := leadingMinorProd_swap L d hd_pos k hk s
    have hnot : s ≠ k.val + 1 := by omega
    simp only [hnot, ite_false] at h1
    have hprod_eq : ∀ c : Fin s → ℝ, leadingMinorProd c s = ∏ j : Fin s, c j := by
      intro c; unfold leadingMinorProd
      refine Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    rw [hprod_eq, hprod_eq] at h1
    rw [hLDLT', hY, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL'_det,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det,
      Matrix.det_diagonal, Matrix.det_diagonal]
    linarith
  refine ⟨hdet, ⟨L', hL', hLDLT', hd'_pos⟩, fun r => ?_⟩
  let kp : Fin s := ⟨k.val + 1, hk⟩
  have hdk_pos : 0 < d k := hd_pos k
  have hdkp_pos : 0 < d kp := hd_pos kp
  have ha'_pos : 0 < d kp + (L kp k) ^ 2 * d k := by nlinarith [sq_nonneg (L kp k)]
  have ha'_ge : d kp ≤ d kp + (L kp k) ^ 2 * d k := by nlinarith [sq_nonneg (L kp k)]
  have hswap' : d kp + (L kp k) ^ 2 * d k ≤ d k := by
    simpa [d', swapDiag] using hswap
  dsimp only [d', swapDiag]
  split_ifs with h1 h2
  · exact ⟨(hd_env kp).1.trans ha'_ge, hswap'.trans (hd_env k).2⟩
  · constructor
    · have hge : d kp ≤ d k * d kp / (d kp + (L kp k) ^ 2 * d k) := by
        rw [le_div_iff₀ ha'_pos]; nlinarith
      exact (hd_env kp).1.trans hge
    · have hle : d k * d kp / (d kp + (L kp k) ^ 2 * d k) ≤ d k := by
        rw [div_le_iff₀ ha'_pos]; nlinarith
      exact hle.trans (hd_env k).2
  · exact hd_env r

/-- Inductive exact Siegel-LLL congruence step preserving the `LDLᵀ` pivot envelope. -/
inductive ExactSiegelDynStep (s : ℕ) :
    Matrix (Fin s) (Fin s) ℝ → (Fin s → ℝ) →
    Matrix (Fin s) (Fin s) ℝ → (Fin s → ℝ) → Prop
  | sizeRed {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
      (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L)
      {i j : Fin s} (hij : i < j) (q : ℝ) :
      ExactSiegelDynStep s Y d ((elemTrans s i j q)ᵀ * Y * elemTrans s i j q) d
  | swap {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
      (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L)
      (hd_pos : ∀ r : Fin s, 0 < d r)
      (k : Fin s) (hk : k.val + 1 < s)
      (hswap : (swapDiag L d k hk) k ≤ d k) :
      ExactSiegelDynStep s Y d
        ((swapMat s k hk)ᵀ * Y * swapMat s k hk) (swapDiag L d k hk)

lemma exactSiegelDynStep_preserve {s : ℕ} {dMin dMax : ℝ}
    {Y Y' : Matrix (Fin s) (Fin s) ℝ} {d d' : Fin s → ℝ}
    (hst : ExactSiegelDynStep s Y d Y' d')
    (henv : ∀ k : Fin s, dMin ≤ d k ∧ d k ≤ dMax) :
    Y'.det = Y.det ∧ ∀ k : Fin s, dMin ≤ d' k ∧ d' k ≤ dMax := by
  cases hst with
  | sizeRed hY hL hij q =>
      obtain ⟨_, _, hdet⟩ := prefix_sizeRed_ldlt_invariant hY hL hij q
      exact ⟨hdet, henv⟩
  | swap hY hL hd_pos k hk hswap =>
      obtain ⟨hdet, _, henv'⟩ := valid_swap_ldlt_envelope_and_det hY hL hd_pos henv k hk hswap
      exact ⟨hdet, henv'⟩

/-- **Multi-pass `T`-step determinant & `LDLᵀ` diagonal dynamic-range invariant**:
    given `2^{-m₀} I ⪯ Y₀ ⪯ 2^{M₀} I`, across ANY `T` prefix size-reduction and valid
    Siegel/Lovász swap steps, `det(Y_T) = det(Y₀)` and `2^{-m₀} ≤ d_T(k) ≤ 2^{M₀}`. -/
theorem multi_pass_ldlt_diag_and_det_invariant {s m₀ M₀ T : ℕ}
    (Y : ℕ → Matrix (Fin s) (Fin s) ℝ) (d : ℕ → Fin s → ℝ)
    {L₀ : Matrix (Fin s) (Fin s) ℝ}
    (hY0 : IsLDLT (Y 0) L₀ (d 0)) (hL0 : IsUnitLowerTri L₀)
    (hlo : ∀ v : Fin s → ℝ, (2 : ℝ) ^ (-(m₀ : ℤ)) * normSq v ≤ quadForm (Y 0) v)
    (hhi : ∀ v : Fin s → ℝ, quadForm (Y 0) v ≤ (2 : ℝ) ^ M₀ * normSq v)
    (hsteps : ∀ t : ℕ, t < T → ExactSiegelDynStep s (Y t) (d t) (Y (t + 1)) (d (t + 1))) :
    (Y T).det = (Y 0).det ∧
    ∀ k : Fin s, (2 : ℝ) ^ (-(m₀ : ℤ)) ≤ d T k ∧ d T k ≤ (2 : ℝ) ^ M₀ := by
  obtain ⟨_, h0_env⟩ := init_ldlt_diag_bounds_of_loewner hY0 hL0 hlo hhi
  induction T with
  | zero => exact ⟨rfl, h0_env⟩
  | succ t ih =>
      obtain ⟨hdet_t, henv_t⟩ := ih (fun r hr => hsteps r (Nat.lt_succ_of_lt hr))
      obtain ⟨hdet_s, henv_s⟩ :=
        exactSiegelDynStep_preserve (hsteps t (Nat.lt_succ_self t)) henv_t
      exact ⟨hdet_s.trans hdet_t, henv_s⟩

/-! ## Babai Descending-Sweep Cascade & Closed-Form `(m_y, M_y)` Step Bounds -/

/-- One step of row `j`'s descending Babai sweep (`i < j`): reducing `L_{ji}` by
    `q = ⌊L_{ji} + 1/2⌋` keeps columns `> i` unchanged, sets `|L'_{ji}| ≤ 1/2`,
    and advances the bound on columns `< i` from `babaiBound Λ₀ k` to `babaiBound Λ₀ (k + 1)`. -/
theorem babai_row_cascade_step {s : ℕ} {L : Matrix (Fin s) (Fin s) ℝ}
    (hL : IsUnitLowerTri L) {i j : Fin s} (_hij : i < j) {Λ₀ : ℝ} {k : ℕ}
    (hearlier : ∀ r : Fin s, r < i → |L i r| ≤ 1 / 2)
    (hdone : ∀ r : Fin s, i < r → r < j → |L j r| ≤ 1 / 2)
    (hpend : ∀ r : Fin s, r ≤ i → |L j r| ≤ babaiBound Λ₀ k) :
    let q : ℤ := ⌊L j i + 1 / 2⌋
    let L' := (elemTrans s i j (q : ℝ))ᵀ * L
    |(q : ℝ)| ≤ (3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2) ∧
    (∀ a b : Fin s, a ≠ j → L' a b = L a b) ∧
    (∀ r : Fin s, i ≤ r → r < j → |L' j r| ≤ 1 / 2) ∧
    (∀ r : Fin s, r < i → |L' j r| ≤ babaiBound Λ₀ (k + 1)) := by
  intro q L'
  have hL'_row : ∀ a b : Fin s, L' a b = L a b - (if a = j then (q : ℝ) * L i b else 0) := by
    intro a b
    dsimp only [L']
    rw [Matrix.mul_apply]
    have hUt : ∀ x : Fin s, (elemTrans s i j (q : ℝ))ᵀ a x =
        (if a = x then 1 else 0) - (if a = j ∧ x = i then (q : ℝ) else 0) := by
      intro x; simp [elemTrans, eq_comm, and_comm]
    simp_rw [hUt, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin s, (if a = x then (1 : ℝ) else 0) * L x b) = L a b := by simp
    have h2 : (∑ x : Fin s, (if a = j ∧ x = i then (q : ℝ) else 0) * L x b) =
        if a = j then (q : ℝ) * L i b else 0 := by
      by_cases haj : a = j <;> simp [haj]
    rw [h1, h2]
  have hlo : L j i + 1 / 2 - 1 < (q : ℝ) := Int.sub_one_lt_floor (L j i + 1 / 2)
  have hhi : (q : ℝ) ≤ L j i + 1 / 2 := Int.floor_le (L j i + 1 / 2)
  have hji_le : |L j i| ≤ babaiBound Λ₀ k := hpend i le_rfl
  have hq_abs : |(q : ℝ)| ≤ (3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2) := by
    have h1 : |(q : ℝ)| ≤ |L j i| + 1 / 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hji_le).1, neg_abs_le (L j i)],
       by linarith [(abs_le.mp hji_le).2, le_abs_self (L j i)]⟩
    unfold babaiBound at hji_le
    linarith
  refine ⟨hq_abs, fun a b haj => by rw [hL'_row]; simp [haj], ?_, ?_⟩
  · intro r hir hrj
    rw [hL'_row]; simp only [ite_true]
    rcases eq_or_lt_of_le hir with rfl | hlt
    · rw [hL.1 i, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hL.2 i r hlt, mul_zero, sub_zero]
      exact hdone r hlt hrj
  · intro r hri
    rw [hL'_row]; simp only [ite_true]
    have h1 := abs_sub (L j r) ((q : ℝ) * L i r)
    rw [abs_mul] at h1
    have h2 : |L j r| ≤ babaiBound Λ₀ k := hpend r (le_of_lt hri)
    have h3 : |(q : ℝ)| * |L i r| ≤ ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) * (1 / 2) :=
      mul_le_mul hq_abs (hearlier r hri) (abs_nonneg _)
        (le_trans (abs_nonneg (q : ℝ)) hq_abs)
    calc |L j r - (q : ℝ) * L i r|
        ≤ |L j r| + |(q : ℝ)| * |L i r| := h1
      _ ≤ babaiBound Λ₀ k + ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) * (1 / 2) := add_le_add h2 h3
      _ = babaiBound Λ₀ (k + 1) := by unfold babaiBound; rw [pow_succ]; ring

private lemma nat_le_nine_fourths_pow_pred : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (9 / 4 : ℝ) ^ (m - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := nat_le_nine_fourths_pow_pred (n + 1) (by omega)
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub2 : n + 2 - 1 = n + 1 := by omega
      rw [hsub1] at ih
      rw [hsub2, pow_succ]
      push_cast at ih ⊢
      nlinarith

private lemma preSub_const_le_four_pow : ∀ s : ℕ, 2 ≤ s →
    (2 * Bs s + 1 / 2) + 2 * Bs s * (Bs s + 1) * (9 / 4 : ℝ) ^ (s - 1) ≤ (4 : ℝ) ^ s
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by unfold Bs; norm_num
  | n + 3, _ => by
      have ih := preSub_const_le_four_pow (n + 2) (by omega)
      have hsub1 : n + 2 - 1 = n + 1 := by omega
      have hsub2 : n + 3 - 1 = n + 2 := by omega
      rw [hsub1] at ih
      rw [hsub2]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hB1 : Bs (n + 3) ≤ (6 / 5 : ℝ) * Bs (n + 2) := by
        unfold Bs; push_cast; linarith
      have hB2 : Bs (n + 3) + 1 ≤ (10 / 9 : ℝ) * (Bs (n + 2) + 1) := by
        unfold Bs; push_cast; linarith
      have hB_nn : 0 ≤ Bs (n + 2) := by unfold Bs; positivity
      have hprod : Bs (n + 3) * (Bs (n + 3) + 1) ≤
          (4 / 3 : ℝ) * (Bs (n + 2) * (Bs (n + 2) + 1)) := by
        calc Bs (n + 3) * (Bs (n + 3) + 1)
            ≤ ((6 / 5 : ℝ) * Bs (n + 2)) * ((10 / 9 : ℝ) * (Bs (n + 2) + 1)) :=
              mul_le_mul hB1 hB2 (by unfold Bs; positivity) (by positivity)
          _ = (4 / 3 : ℝ) * (Bs (n + 2) * (Bs (n + 2) + 1)) := by ring
      have hpow_nn : 0 ≤ (9 / 4 : ℝ) ^ (n + 1) := by positivity
      have hterm2 : 2 * Bs (n + 3) * (Bs (n + 3) + 1) * (9 / 4 : ℝ) ^ (n + 2) ≤
          3 * (2 * Bs (n + 2) * (Bs (n + 2) + 1) * (9 / 4 : ℝ) ^ (n + 1)) := by
        rw [pow_succ (9 / 4 : ℝ) (n + 1)]
        have hm := mul_le_mul_of_nonneg_right hprod hpow_nn
        linarith
      have hterm1 : 2 * Bs (n + 3) + 1 / 2 ≤ 4 * (2 * Bs (n + 2) + 1 / 2) := by
        unfold Bs; push_cast; linarith
      have hterm2_nn : 0 ≤ 2 * Bs (n + 2) * (Bs (n + 2) + 1) * (9 / 4 : ℝ) ^ (n + 1) := by
        positivity
      rw [pow_succ (4 : ℝ) (n + 2)]
      linarith

/-- **Main Closed-Form Dynamic-Range Step Theorem (`m_y = m₀`, `M_y = 2 M₀ + m₀ + 2(s - 1)`)**:
    at any step `k ≤ s - 2` (`i < j`, with `(i.val + 1)` pending columns and `k` reduced columns
    on row `j`, `i.val + 1 + k = j.val`) during multi-pass Siegel-LLL size reduction,
    `q = ⌊L_{ji} + 1/2⌋` satisfies:
    1. `|(q : ℝ)| ≤ Qs s M_y m_y`,
    2. `preSubBound Yhat i j (q : ℝ) a b ≤ 2^{M_y + 2}` (absorbing intermediate `q²` spikes!),
    3. `|((elemTrans s i j (q : ℝ))ᵀ * Yhat * elemTrans s i j (q : ℝ)) a b| ≤ 2^{M_y + 2}`. -/
theorem closed_form_multipass_step_bounds {s m₀ M₀ k : ℕ} (hs : 2 ≤ s)
    {Y Yhat L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L)
    (hd : ∀ r : Fin s, (2 : ℝ) ^ (-(m₀ : ℤ)) ≤ d r ∧ d r ≤ (2 : ℝ) ^ M₀)
    {i j : Fin s} (hij : i < j) (hk_eq : i.val + 1 + k = j.val)
    (hinact : ∀ a : Fin s, a ≠ j → Y a a ≤ Bs s * (2 : ℝ) ^ M₀)
    (hdone : ∀ r : Fin s, i < r → r < j → |L j r| ≤ 1 / 2)
    (hpend : ∀ r : Fin s, r ≤ i →
      |L j r| ≤ babaiBound (Real.sqrt (Bs s * (2 : ℝ) ^ (M₀ + m₀))) k)
    (herr : gStepExact s (MyClosed m₀ M₀ s) (myClosed m₀) * opNorm2 (Yhat - Y) ≤ 1 / 4) :
    let q : ℤ := ⌊L j i + 1 / 2⌋
    let M_y := MyClosed m₀ M₀ s
    let m_y := myClosed m₀
    |(q : ℝ)| ≤ (Qs s M_y m_y : ℝ) ∧
    (∀ a b : Fin s, preSubBound Yhat i j (q : ℝ) a b ≤ (2 : ℝ) ^ (M_y + 2)) ∧
    (∀ a b : Fin s,
      |((elemTrans s i j (q : ℝ))ᵀ * Yhat * elemTrans s i j (q : ℝ)) a b| ≤
        (2 : ℝ) ^ (M_y + 2)) := by
  intro q M_y m_y
  set Λ₀ : ℝ := Real.sqrt (Bs s * (2 : ℝ) ^ (M₀ + m₀))
  have hBs_ge1 : 1 ≤ Bs s := by
    unfold Bs
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (M₀ + m₀) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hΛ_ge1 : 1 ≤ Λ₀ := by
    dsimp only [Λ₀]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hΛ_half : Λ₀ + 1 / 2 ≤ (3 / 2 : ℝ) * Λ₀ := by linarith
  have hk_le : k ≤ s - 2 := by have := j.isLt; omega
  have hlo_q : L j i + 1 / 2 - 1 < (q : ℝ) := Int.sub_one_lt_floor (L j i + 1 / 2)
  have hhi_q : (q : ℝ) ≤ L j i + 1 / 2 := Int.floor_le (L j i + 1 / 2)
  have hji_le : |L j i| ≤ babaiBound Λ₀ k := hpend i le_rfl
  have hq_k : |(q : ℝ)| ≤ (3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2) := by
    have h1 : |(q : ℝ)| ≤ |L j i| + 1 / 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hji_le).1, neg_abs_le (L j i)],
       by linarith [(abs_le.mp hji_le).2, le_abs_self (L j i)]⟩
    unfold babaiBound at hji_le
    linarith
  have hpow_32 : (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (s - 2) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hk_le
  have hq_s : |(q : ℝ)| ≤ (3 / 2 : ℝ) ^ (s - 1) * Λ₀ := by
    have h1 : (3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2) ≤ (3 / 2 : ℝ) ^ (s - 2) * ((3 / 2 : ℝ) * Λ₀) :=
      mul_le_mul hpow_32 hΛ_half (by linarith) (by positivity)
    have h2 : (3 / 2 : ℝ) ^ (s - 2) * ((3 / 2 : ℝ) * Λ₀) = (3 / 2 : ℝ) ^ (s - 1) * Λ₀ := by
      have hsub : s - 2 + 1 = s - 1 := by omega
      rw [← mul_assoc, ← pow_succ, hsub]
    linarith
  have hΛ_sq : Λ₀ ^ 2 = Bs s * (2 : ℝ) ^ (M₀ + m₀) :=
    Real.sq_sqrt (by positivity)
  have hq_sq : (q : ℝ) ^ 2 ≤ (9 / 4 : ℝ) ^ (s - 1) * (Bs s * (2 : ℝ) ^ (M₀ + m₀)) := by
    have h1 : |(q : ℝ)| ^ 2 ≤ ((3 / 2 : ℝ) ^ (s - 1) * Λ₀) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hq_s 2
    rw [sq_abs, mul_pow, ← pow_mul, hΛ_sq] at h1
    have h94 : ((3 / 2 : ℝ) ^ 2) ^ (s - 1) = (9 / 4 : ℝ) ^ (s - 1) := by norm_num
    rw [pow_mul'] at h1
    rwa [h94] at h1
  -- 1. Prove |(q : ℝ)| ≤ Qs s M_y m_y
  have hq_Qs : |(q : ℝ)| ≤ (Qs s M_y m_y : ℝ) := by
    have h94_le_4 : (9 / 4 : ℝ) ^ (s - 1) ≤ (2 : ℝ) ^ (2 * (s - 1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (9 / 4 : ℝ) ≤ 2 ^ 2) (s - 1)
    have hMy_ge : M₀ + 2 * (s - 1) + m₀ ≤ M_y + m_y := by
      dsimp only [M_y, m_y, MyClosed, myClosed]; omega
    have hq_sq_My : (q : ℝ) ^ 2 ≤ Bs s * (2 : ℝ) ^ (M_y + m_y) := by
      calc (q : ℝ) ^ 2
          ≤ (9 / 4 : ℝ) ^ (s - 1) * (Bs s * (2 : ℝ) ^ (M₀ + m₀)) := hq_sq
        _ ≤ (2 : ℝ) ^ (2 * (s - 1)) * (Bs s * (2 : ℝ) ^ (M₀ + m₀)) :=
            mul_le_mul_of_nonneg_right h94_le_4 (by positivity)
        _ = Bs s * ((2 : ℝ) ^ (M₀ + m₀) * (2 : ℝ) ^ (2 * (s - 1))) := by ring
        _ = Bs s * (2 : ℝ) ^ (M₀ + 2 * (s - 1) + m₀) := by
            rw [← pow_add]; congr 2; omega
        _ ≤ Bs s * (2 : ℝ) ^ (M_y + m_y) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hMy_ge) (by positivity)
    have hq_le_sqrt : |(q : ℝ)| ≤ Real.sqrt (Bs s * (2 : ℝ) ^ (M_y + m_y)) + 1 / 2 := by
      have := Real.sqrt_le_sqrt hq_sq_My
      rw [Real.sqrt_sq_eq_abs] at this
      linarith
    have hnat_eq : (q.natAbs : ℝ) = |(q : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hnat : q.natAbs ≤ Qs s M_y m_y := by
      unfold Qs; refine Nat.le_floor ?_; rwa [hnat_eq]
    have hcast : (q.natAbs : ℝ) ≤ (Qs s M_y m_y : ℝ) := by exact_mod_cast hnat
    rwa [hnat_eq] at hcast
  -- 2. Bound Y j j via Babai cascade
  have hd_nn : ∀ r : Fin s, 0 ≤ d r := fun r => le_trans (by positivity) (hd r).1
  have hYjj : Y j j ≤ Bs s * (2 : ℝ) ^ M₀ +
      (9 / 4 : ℝ) ^ (s - 1) * Bs s * (2 : ℝ) ^ (2 * M₀ + m₀) := by
    rw [diag_eq_ldlt_sum_pub hY j]
    have hterm_bound : ∀ r : Fin s, (L j r) ^ 2 * d r ≤
        (if r = j then (1 : ℝ)
         else if i < r ∧ r < j then 1 / 4
         else if r ≤ i then ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2
         else 0) * (2 : ℝ) ^ M₀ := by
      intro r
      by_cases hrj : r = j
      · subst hrj; simp only [ite_true]; rw [hL.1 r, one_pow, one_mul, one_mul]; exact (hd r).2
      · simp only [hrj, ite_false]
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · by_cases hir : i < r
          · simp only [hir, hlt, and_self, ite_true]
            have hm := hdone r hir hlt
            have hsq : (L j r) ^ 2 ≤ 1 / 4 := by
              rw [← sq_abs]
              have := pow_le_pow_left₀ (abs_nonneg _) hm 2
              linarith
            exact mul_le_mul hsq (hd r).2 (hd_nn r) (by norm_num)
          · have hri : r ≤ i := not_lt.mp hir
            simp only [hir, false_and, ite_false, hri, ite_true]
            have hm := hpend r hri
            have hBk : |L j r| ≤ (3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2) := by
              unfold babaiBound at hm; linarith
            have hsq : (L j r) ^ 2 ≤ ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hBk 2
            exact mul_le_mul hsq (hd r).2 (hd_nn r) (by positivity)
        · have hni : ¬(i < r ∧ r < j) := fun h => lt_asymm hgt h.2
          have hnle : ¬(r ≤ i) := fun h => not_lt_of_ge h (lt_trans hij hgt)
          simp [hni, hnle, hL.2 j r hgt]
    calc ∑ r : Fin s, (L j r) ^ 2 * d r
        ≤ ∑ r : Fin s, (if r = j then (1 : ℝ)
            else if i < r ∧ r < j then 1 / 4
            else if r ≤ i then ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2
            else 0) * (2 : ℝ) ^ M₀ := Finset.sum_le_sum fun r _ => hterm_bound r
      _ = ((∑ r : Fin s, if r = j then (1 : ℝ) else 0) +
           (∑ r : Fin s, if i < r ∧ r < j then (1 / 4 : ℝ) else 0) +
           (∑ r : Fin s, if r ≤ i then ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 else 0)) *
            (2 : ℝ) ^ M₀ := by
          rw [← Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h1 : r = j
          · subst h1
            have hn2 : ¬(r ≤ i) := not_le_of_gt hij
            simp [hn2]
          · by_cases h2 : i < r ∧ r < j
            · have hn2 : ¬(r ≤ i) := not_le_of_gt h2.1
              simp [h1, h2, hn2]
            · by_cases h3 : r ≤ i <;> simp [h1, h2, h3]
      _ ≤ (Bs s + (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2) * (2 : ℝ) ^ M₀ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hs1 : (∑ r : Fin s, if r = j then (1 : ℝ) else 0) = 1 := by simp
          have hs2 : (∑ r : Fin s, if i < r ∧ r < j then (1 / 4 : ℝ) else 0) ≤ Bs s - 1 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter (fun r : Fin s => i < r ∧ r < j)).card ≤ s - 1 := by
              have hsub : Finset.univ.filter (fun r : Fin s => i < r ∧ r < j) ⊆
                  Finset.univ.erase j := by
                intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                exact Finset.mem_erase.mpr ⟨ne_of_lt hr.2, Finset.mem_univ r⟩
              have := Finset.card_le_card hsub
              simp [Finset.card_erase_of_mem (Finset.mem_univ j)] at this
              exact this
            have hcr : ((Finset.univ.filter (fun r : Fin s => i < r ∧ r < j)).card : ℝ) ≤
                (s : ℝ) - 1 := by
              have h1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := Nat.cast_sub (by omega)
              rw [← h1]; exact_mod_cast hcard
            unfold Bs; linarith
          have hs3 : (∑ r : Fin s, if r ≤ i then ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 else 0) ≤
              (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter (fun r : Fin s => r ≤ i)).card ≤ i.val + 1 := by
              have hinj : ∀ r ∈ Finset.univ.filter (fun r : Fin s => r ≤ i),
                  r.val ∈ Finset.range (i.val + 1) := by
                intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hr
                exact Finset.mem_range.mpr (by omega)
              have hbij : (Finset.univ.filter (fun r : Fin s => r ≤ i)).card ≤
                  (Finset.range (i.val + 1)).card :=
                Finset.card_le_card_of_injOn Fin.val hinj (fun _ _ _ _ h => Fin.ext h)
              simpa using hbij
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
          linarith
      _ ≤ Bs s * (2 : ℝ) ^ M₀ +
            (9 / 4 : ℝ) ^ (s - 1) * Bs s * (2 : ℝ) ^ (2 * M₀ + m₀) := by
          have hm_bound := nat_le_nine_fourths_pow_pred (i.val + 1) (by omega)
          have hsub : i.val + 1 - 1 = i.val := by omega
          rw [hsub] at hm_bound
          push_cast at hm_bound
          have h1 : (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k) ^ 2 ≤ (9 / 4 : ℝ) ^ (s - 2) := by
            have h94k : ((3 / 2 : ℝ) ^ k) ^ 2 = (9 / 4 : ℝ) ^ k := by
              rw [← pow_mul, pow_mul']; norm_num
            rw [h94k]
            calc (i.val + 1 : ℝ) * (9 / 4 : ℝ) ^ k
                ≤ (9 / 4 : ℝ) ^ i.val * (9 / 4 : ℝ) ^ k :=
                  mul_le_mul_of_nonneg_right hm_bound (by positivity)
              _ = (9 / 4 : ℝ) ^ (i.val + k) := (pow_add _ _ _).symm
              _ ≤ (9 / 4 : ℝ) ^ (s - 2) :=
                  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9 / 4) (by have := j.isLt; omega)
          have h2 : (Λ₀ + 1 / 2) ^ 2 ≤ (9 / 4 : ℝ) * (Bs s * (2 : ℝ) ^ (M₀ + m₀)) := by
            have := pow_le_pow_left₀ (by positivity) hΛ_half 2
            rw [mul_pow, hΛ_sq] at this
            linarith
          have h3 : (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 ≤
              (9 / 4 : ℝ) ^ (s - 1) * (Bs s * (2 : ℝ) ^ (M₀ + m₀)) := by
            rw [mul_pow, ← mul_assoc]
            calc ((i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k) ^ 2) * (Λ₀ + 1 / 2) ^ 2
                ≤ (9 / 4 : ℝ) ^ (s - 2) * ((9 / 4 : ℝ) * (Bs s * (2 : ℝ) ^ (M₀ + m₀))) :=
                  mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
              _ = (9 / 4 : ℝ) ^ (s - 1) * (Bs s * (2 : ℝ) ^ (M₀ + m₀)) := by
                  have hss : s - 2 + 1 = s - 1 := by omega
                  rw [← mul_assoc, ← pow_succ, hss]
          have hpow_combine : (2 : ℝ) ^ (M₀ + m₀) * (2 : ℝ) ^ M₀ = (2 : ℝ) ^ (2 * M₀ + m₀) := by
            rw [← pow_add]; congr 1; omega
          have hmul : (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 * (2 : ℝ) ^ M₀ ≤
              (9 / 4 : ℝ) ^ (s - 1) * Bs s * (2 : ℝ) ^ (2 * M₀ + m₀) := by
            calc (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 * (2 : ℝ) ^ M₀
                ≤ ((9 / 4 : ℝ) ^ (s - 1) * (Bs s * (2 : ℝ) ^ (M₀ + m₀))) * (2 : ℝ) ^ M₀ :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = (9 / 4 : ℝ) ^ (s - 1) * Bs s * ((2 : ℝ) ^ (M₀ + m₀) * (2 : ℝ) ^ M₀) := by ring
              _ = (9 / 4 : ℝ) ^ (s - 1) * Bs s * (2 : ℝ) ^ (2 * M₀ + m₀) := by rw [hpow_combine]
          have hsplit : (Bs s + (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2) * (2 : ℝ) ^ M₀ =
              Bs s * (2 : ℝ) ^ M₀ +
                (i.val + 1 : ℝ) * ((3 / 2 : ℝ) ^ k * (Λ₀ + 1 / 2)) ^ 2 * (2 : ℝ) ^ M₀ := by ring
          linarith
  -- 3. Bound preSubBound for all (a, b)
  have hpre : ∀ a b : Fin s, preSubBound Yhat i j (q : ℝ) a b ≤ (2 : ℝ) ^ (M_y + 2) := by
    intro a b
    set ε : ℝ := opNorm2 (Yhat - Y)
    have hε_nn : 0 ≤ ε := opNorm2_nonneg _
    have hg_ge : (q : ℝ) ^ 2 + 1 ≤ gStepExact s M_y m_y :=
      (gAmp_ge_sq_add_one (q : ℝ)).trans (by
        unfold gStepExact; refine gAmp_mono_abs ?_
        have hQs_abs : |(Qs s M_y m_y : ℝ)| = (Qs s M_y m_y : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg (Qs s M_y m_y))
        rw [hQs_abs]
        exact hq_Qs)
    have hq_ε : ((q : ℝ) ^ 2 + 1) * ε ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hg_ge hε_nn).trans herr
    have h1q_ε : (1 + |(q : ℝ)|) ^ 2 * ε ≤ 1 / 2 := by
      have hsq2 : (1 + |(q : ℝ)|) ^ 2 ≤ 2 * ((q : ℝ) ^ 2 + 1) := by
        have hdiff := sq_nonneg (|(q : ℝ)| - 1)
        have hqa := sq_abs (q : ℝ)
        linarith
      have hm := mul_le_mul_of_nonneg_right hsq2 hε_nn
      linarith
    have hentry_err : ∀ r c : Fin s, |Yhat r c| ≤ |Y r c| + ε := by
      intro r c
      have h1 : Yhat r c = Y r c + (Yhat - Y) r c := by simp
      rw [h1]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_entry_le_opNorm2 (Yhat - Y) r c))
    have hY_nn : ∀ r : Fin s, 0 ≤ Y r r := fun r => by
      rw [diag_eq_ldlt_sum_pub hY r]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hd_nn x)
    have hWii : Y i i ≤ Bs s * (2 : ℝ) ^ M₀ := hinact i (ne_of_lt hij)
    set Wj : ℝ := Bs s * (2 : ℝ) ^ M₀ +
      (9 / 4 : ℝ) ^ (s - 1) * Bs s * (2 : ℝ) ^ (2 * M₀ + m₀)
    have hWj_ge : Bs s * (2 : ℝ) ^ M₀ ≤ Wj := by
      dsimp only [Wj]
      have hextra : (0 : ℝ) ≤ (9 / 4 : ℝ) ^ (s - 1) * Bs s * (2 : ℝ) ^ (2 * M₀ + m₀) := by positivity
      linarith
    have hWj_nn : 0 ≤ Wj := le_trans (by positivity) hWj_ge
    have hBsM0_nn : 0 ≤ Bs s * (2 : ℝ) ^ M₀ := by positivity
    have hY_diag_le : ∀ r : Fin s, Y r r ≤ Wj := by
      intro r; by_cases hrj : r = j
      · rw [hrj]; exact hYjj
      · exact (hinact r hrj).trans hWj_ge
    have hY_ab_le : ∀ r c : Fin s, |Y r c| ≤ Real.sqrt (Y r r) * Real.sqrt (Y c c) :=
      abs_entry_le_sqrt_diag_mul hY hd_nn
    have hY_ab_Wj : ∀ r c : Fin s, |Y r c| ≤ Wj := fun r c => by
      calc |Y r c| ≤ Real.sqrt (Y r r) * Real.sqrt (Y c c) := hY_ab_le r c
        _ ≤ Real.sqrt Wj * Real.sqrt Wj :=
            mul_le_mul (Real.sqrt_le_sqrt (hY_diag_le r)) (Real.sqrt_le_sqrt (hY_diag_le c))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Wj := Real.mul_self_sqrt hWj_nn
    have hY_inact_le : ∀ r c : Fin s, r ≠ j → c ≠ j → |Y r c| ≤ Bs s * (2 : ℝ) ^ M₀ :=
      fun r c hr hc => by
        calc |Y r c| ≤ Real.sqrt (Y r r) * Real.sqrt (Y c c) := hY_ab_le r c
          _ ≤ Real.sqrt (Bs s * (2 : ℝ) ^ M₀) * Real.sqrt (Bs s * (2 : ℝ) ^ M₀) :=
              mul_le_mul (Real.sqrt_le_sqrt (hinact r hr)) (Real.sqrt_le_sqrt (hinact c hc))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Bs s * (2 : ℝ) ^ M₀ := Real.mul_self_sqrt hBsM0_nn
    have hq_le_qsq : |(q : ℝ)| ≤ (q : ℝ) ^ 2 := by
      rcases eq_or_ne q 0 with hq0 | hq0
      · simp [hq0]
      · have h1 : (1 : ℕ) ≤ q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq0)
        have h1r : (1 : ℝ) ≤ |(q : ℝ)| := by
          have hnat_eq : (q.natAbs : ℝ) = |(q : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [← hnat_eq]; exact_mod_cast h1
        rw [← sq_abs]
        have hm := mul_le_mul_of_nonneg_right h1r (abs_nonneg (q : ℝ))
        simpa [sq] using hm
    have hε_1q_sub : ε + |(q : ℝ)| * ε ≤ (1 + |(q : ℝ)|) ^ 2 * ε := by
      have h1 : 1 + |(q : ℝ)| ≤ (1 + |(q : ℝ)|) ^ 2 := by
        have hqnn := abs_nonneg (q : ℝ)
        have hqsq := sq_nonneg (|(q : ℝ)|)
        linarith [show (1 + |(q : ℝ)|) ^ 2 = 1 + 2 * |(q : ℝ)| + |(q : ℝ)| ^ 2 by ring]
      have hm := mul_le_mul_of_nonneg_right h1 hε_nn
      linarith
    have hε_sub : ε ≤ (1 + |(q : ℝ)|) ^ 2 * ε := by
      have hqnn : 0 ≤ |(q : ℝ)| * ε := mul_nonneg (abs_nonneg _) hε_nn
      linarith
    have hq_Bs_le : |(q : ℝ)| * (Bs s * (2 : ℝ) ^ M₀) ≤
        (q : ℝ) ^ 2 * (Bs s * (2 : ℝ) ^ M₀) :=
      mul_le_mul_of_nonneg_right hq_le_qsq hBsM0_nn
    have hqsq_Bs_nn : 0 ≤ (q : ℝ) ^ 2 * (Bs s * (2 : ℝ) ^ M₀) :=
      mul_nonneg (sq_nonneg _) hBsM0_nn
    have hpre_raw : preSubBound Yhat i j (q : ℝ) a b ≤
        2 * Wj + 2 * (q : ℝ) ^ 2 * (Bs s * (2 : ℝ) ^ M₀) + 1 / 2 := by
      unfold preSubBound
      by_cases haj : a = j <;> by_cases hbj : b = j
      · rw [haj, hbj]
        simp only [and_self, ite_true]
        have hjj : |Yhat j j| ≤ Wj + ε := by
          have := hentry_err j j; rw [abs_of_nonneg (hY_nn j)] at this; linarith [hYjj]
        have hij1 : |Yhat i j| ≤ Real.sqrt (Y i i) * Real.sqrt (Y j j) + ε :=
          (hentry_err i j).trans (add_le_add (hY_ab_le i j) le_rfl)
        have hij2 : |Yhat j i| ≤ Real.sqrt (Y j j) * Real.sqrt (Y i i) + ε :=
          (hentry_err j i).trans (add_le_add (hY_ab_le j i) le_rfl)
        have hii : |Yhat i i| ≤ Y i i + ε := by
          have := hentry_err i i; rwa [abs_of_nonneg (hY_nn i)] at this
        have h_amgm : 2 * (|(q : ℝ)| * (Real.sqrt (Y i i) * Real.sqrt (Y j j))) ≤
            Y j j + (q : ℝ) ^ 2 * Y i i := by
          have hsq := sq_nonneg (Real.sqrt (Y j j) - |(q : ℝ)| * Real.sqrt (Y i i))
          rw [sub_sq, Real.sq_sqrt (hY_nn j), mul_pow, Real.sq_sqrt (hY_nn i), sq_abs] at hsq
          linarith
        have h1 : |(q : ℝ)| * |Yhat i j| ≤
            |(q : ℝ)| * (Real.sqrt (Y i i) * Real.sqrt (Y j j)) + |(q : ℝ)| * ε := by
          have hm := mul_le_mul_of_nonneg_left hij1 (abs_nonneg (q : ℝ))
          linarith
        have h2 : |(q : ℝ)| * |Yhat j i| ≤
            |(q : ℝ)| * (Real.sqrt (Y i i) * Real.sqrt (Y j j)) + |(q : ℝ)| * ε := by
          have hm := mul_le_mul_of_nonneg_left hij2 (abs_nonneg (q : ℝ))
          linarith [show Real.sqrt (Y j j) * Real.sqrt (Y i i) =
            Real.sqrt (Y i i) * Real.sqrt (Y j j) from mul_comm _ _]
        have h3 : (q : ℝ) ^ 2 * |Yhat i i| ≤ (q : ℝ) ^ 2 * Y i i + (q : ℝ) ^ 2 * ε := by
          have hm := mul_le_mul_of_nonneg_left hii (sq_nonneg (q : ℝ))
          linarith
        have h4 : (q : ℝ) ^ 2 * Y i i ≤ (q : ℝ) ^ 2 * (Bs s * (2 : ℝ) ^ M₀) :=
          mul_le_mul_of_nonneg_left hWii (sq_nonneg _)
        have h5 : ε + 2 * (|(q : ℝ)| * ε) + (q : ℝ) ^ 2 * ε ≤ 1 / 2 := by
          have hrew : (1 + |(q : ℝ)|) ^ 2 * ε =
              ε + 2 * (|(q : ℝ)| * ε) + |(q : ℝ)| ^ 2 * ε := by ring
          rw [sq_abs] at hrew
          linarith
        linarith [hYjj]
      · simp only [haj, hbj, and_false, ite_true, ite_false, add_zero]
        have h1 : |Yhat j b| ≤ Wj + ε := (hentry_err j b).trans (add_le_add (hY_ab_Wj j b) le_rfl)
        have hib := hY_inact_le i b (ne_of_lt hij) hbj
        have h2 : |(q : ℝ)| * |Yhat i b| ≤
            |(q : ℝ)| * (Bs s * (2 : ℝ) ^ M₀) + |(q : ℝ)| * ε := by
          have hm := mul_le_mul_of_nonneg_left
            ((hentry_err i b).trans (add_le_add hib le_rfl)) (abs_nonneg (q : ℝ))
          linarith
        linarith
      · simp only [haj, hbj, false_and, ite_true, ite_false, add_zero]
        have h1 : |Yhat a j| ≤ Wj + ε := (hentry_err a j).trans (add_le_add (hY_ab_Wj a j) le_rfl)
        have hai := hY_inact_le a i haj (ne_of_lt hij)
        have h2 : |(q : ℝ)| * |Yhat a i| ≤
            |(q : ℝ)| * (Bs s * (2 : ℝ) ^ M₀) + |(q : ℝ)| * ε := by
          have hm := mul_le_mul_of_nonneg_left
            ((hentry_err a i).trans (add_le_add hai le_rfl)) (abs_nonneg (q : ℝ))
          linarith
        linarith
      · simp only [haj, hbj, and_self, ite_false, add_zero]
        have h1 : |Yhat a b| ≤ Wj + ε := (hentry_err a b).trans (add_le_add (hY_ab_Wj a b) le_rfl)
        linarith
    -- Combine Wj and q^2 bounds with preSub_const_le_four_pow
    have hpow_2M0 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * M₀ + m₀) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hM0_le : (2 : ℝ) ^ M₀ ≤ (2 : ℝ) ^ (2 * M₀ + m₀) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hBsM0_le : Bs s * (2 : ℝ) ^ M₀ ≤ Bs s * (2 : ℝ) ^ (2 * M₀ + m₀) :=
      mul_le_mul_of_nonneg_left hM0_le (by positivity)
    have hpow_comb : (2 : ℝ) ^ (M₀ + m₀) * (2 : ℝ) ^ M₀ = (2 : ℝ) ^ (2 * M₀ + m₀) := by
      rw [← pow_add]; congr 1; omega
    have hq_term : 2 * (q : ℝ) ^ 2 * (Bs s * (2 : ℝ) ^ M₀) ≤
        2 * (Bs s) ^ 2 * (9 / 4 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (2 * M₀ + m₀) := by
      calc 2 * (q : ℝ) ^ 2 * (Bs s * (2 : ℝ) ^ M₀)
          = (q : ℝ) ^ 2 * (2 * (Bs s * (2 : ℝ) ^ M₀)) := by ring
        _ ≤ ((9 / 4 : ℝ) ^ (s - 1) * (Bs s * (2 : ℝ) ^ (M₀ + m₀))) *
              (2 * (Bs s * (2 : ℝ) ^ M₀)) :=
            mul_le_mul_of_nonneg_right hq_sq (by positivity)
        _ = 2 * (Bs s) ^ 2 * (9 / 4 : ℝ) ^ (s - 1) *
              ((2 : ℝ) ^ (M₀ + m₀) * (2 : ℝ) ^ M₀) := by ring
        _ = 2 * (Bs s) ^ 2 * (9 / 4 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (2 * M₀ + m₀) := by
            rw [hpow_comb]
    have hMy_pow : (2 : ℝ) ^ (M_y + 2) = (4 : ℝ) ^ s * (2 : ℝ) ^ (2 * M₀ + m₀) := by
      dsimp only [M_y, MyClosed]
      have hexp : 2 * M₀ + m₀ + 2 * (s - 1) + 2 = 2 * s + (2 * M₀ + m₀) := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    have hc_le : ((2 * Bs s + 1 / 2) + 2 * Bs s * (Bs s + 1) * (9 / 4 : ℝ) ^ (s - 1)) *
        (2 : ℝ) ^ (2 * M₀ + m₀) ≤ (4 : ℝ) ^ s * (2 : ℝ) ^ (2 * M₀ + m₀) :=
      mul_le_mul_of_nonneg_right (preSub_const_le_four_pow s hs) (by positivity)
    have hlin_expand : ((2 * Bs s + 1 / 2) + 2 * Bs s * (Bs s + 1) * (9 / 4 : ℝ) ^ (s - 1)) *
        (2 : ℝ) ^ (2 * M₀ + m₀) =
        2 * (Bs s * (2 : ℝ) ^ (2 * M₀ + m₀)) + (1 / 2) * (2 : ℝ) ^ (2 * M₀ + m₀) +
        2 * ((9 / 4 : ℝ) ^ (s - 1) * Bs s * (2 : ℝ) ^ (2 * M₀ + m₀)) +
        2 * (Bs s) ^ 2 * (9 / 4 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (2 * M₀ + m₀) := by ring
    rw [hMy_pow]
    dsimp only [Wj] at hpre_raw
    linarith
  exact ⟨hq_Qs, hpre, fun a b =>
    (abs_elemTrans_congruence_le_preSubBound Yhat i j (q : ℝ) a b).trans (hpre a b)⟩

end

end SiegelLLLFull
