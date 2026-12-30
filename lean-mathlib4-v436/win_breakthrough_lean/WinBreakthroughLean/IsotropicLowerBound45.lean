import Mathlib

/-!
# Isotropic Lower Bound via the 45-Degree Parallelogram-Rank Matrix

This module formalizes an unconditional lower bound on the number of terms `N`
in any finite complex-modulated isotropic Gaussian superposition on `ℤ^D`
approximating the discrete hypercube indicator `I_{B, D} = 1_{{0, …, B-1}^D}`
in weighted `ℓ¹` norm (and in fact already in unweighted `ℓ¹` norm):

  A(z) = ∑_{t=1}^N w_t exp(-π y_t ∑_{j=1}^D (z_j - c_{t,j})² + 2π i ∑_{j=1}^D (z_j - c_{t,j}) ξ_{t,j}),

with arbitrary `w_t ∈ ℂ`, `y_t ∈ ℝ` (in particular `y_t > 0`), and `c_t, ξ_t ∈ ℝ^D`.

For every `D ≥ 2`, `B ≥ 1`, and `ε ∈ [0, 1)`, embedding `(p, q) ∈ {0, …, m-1}^k × {0, …, m-1}^k`
(where `k = ⌊D/2⌋`, `m = ⌊(B+1)/2⌋`) via the 45-degree pairing
`(z_{2r}, z_{2r+1}) = (p_r + q_r, p_r - q_r)` (and `z_{D-1} = 0` when `D` is odd) yields:

1. Exact injectivity into `ℤ^D`.
2. Exact restriction of `I_{B, D}` to the `k`-fold Kronecker power `C_m^{⊗ k}` of the
   `m × m` lower-triangular matrix of ones `C_m(p, q) = 1_{q ≤ p}`.
3. Exact rank-1 factorization of each isotropic Gaussian term via the parallelogram identity
   `(p + q - c₁)² + (p - q - c₂)² = (2 p² - 2 p (c₁ + c₂) + c₁² + c₂²) + (2 q² - 2 q (c₁ - c₂))`,
   forcing `rank(M_A) ≤ N`.
4. Exact explicit inverse `C_k⁻¹` (tensor power of the bidiagonal difference operator) with
   row-wise disjoint-entry `ℓ^∞ → ℓ^∞` bound `‖C_k⁻¹ (M_A - C_k)‖_{∞→∞} ≤ ε < 1`, forcing
   `M_A = C_k (I + C_k⁻¹ E)` to be nonsingular and hence `m ^ k ≤ N`.
5. Concrete `log₂` bounds at the four benchmark regimes A–D (`111.35`, `236.11`, `336.00`,
   `509.96` bits) and strict separation below the isotropic floor on regimes B, C, and D,
   establishing strict necessity of anisotropic precision matrices.
-/

namespace WinBreakthroughLean.IsotropicLowerBound45

open scoped BigOperators
open Matrix

/-- Discrete hypercube indicator `1_{{0, …, B-1}^D}` on `ℤ^D` taking values in `ℂ`. -/
def hypercubeIndicator (B D : ℕ) (z : Fin D → ℤ) : ℂ :=
  if ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) then 1 else 0

/-- Weighted `ℓ¹` polynomial weight `(1 + ‖z‖_∞ / B)^4` on `ℤ^D`. -/
noncomputable def polyWeight (B : ℕ) {D : ℕ} (z : Fin D → ℤ) : ℝ :=
  if hD : 0 < D then
    (1 + (Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (fun j => |(z j : ℝ)|)) / (B : ℝ)) ^ 4
  else
    1

lemma one_le_polyWeight (B : ℕ) {D : ℕ} (z : Fin D → ℤ) : 1 ≤ polyWeight B z := by
  unfold polyWeight
  split_ifs with hD
  · have hsup_nonneg :
        0 ≤ Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (fun j => |(z j : ℝ)|) := by
      have h0 := Finset.le_sup' (f := fun j : Fin D => |(z j : ℝ)|)
        (Finset.mem_univ (⟨0, hD⟩ : Fin D))
      exact le_trans (abs_nonneg _) h0
    have hdiv_nonneg :
        0 ≤ (Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (fun j => |(z j : ℝ)|)) / (B : ℝ) :=
      div_nonneg hsup_nonneg (Nat.cast_nonneg B)
    have hbase :
        (1 : ℝ) ≤ 1 + (Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩
          (fun j => |(z j : ℝ)|)) / (B : ℝ) := by linarith
    calc (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hbase 4
  · exact le_rfl

/-- Parameter tuple for a single complex-modulated isotropic Gaussian term on `ℝ^D`. -/
structure IsotropicGaussianTerm (D : ℕ) where
  w : ℂ
  y : ℝ
  c : Fin D → ℝ
  ξ : Fin D → ℝ

/-- Evaluation of a single complex-modulated isotropic Gaussian term at `z ∈ ℤ^D`. -/
noncomputable def evalTerm {D : ℕ} (g : IsotropicGaussianTerm D) (z : Fin D → ℤ) : ℂ :=
  g.w * Complex.exp
    (((-Real.pi * g.y * ∑ j : Fin D, ((z j : ℝ) - g.c j) ^ 2 : ℝ) : ℂ) +
      ((2 * Real.pi * ∑ j : Fin D, ((z j : ℝ) - g.c j) * g.ξ j : ℝ) : ℂ) * Complex.I)

/-- Finite linear combination of `N` complex-modulated isotropic Gaussian terms on `ℤ^D`. -/
noncomputable def evalSum {D N : ℕ} (terms : Fin N → IsotropicGaussianTerm D)
    (z : Fin D → ℤ) : ℂ :=
  ∑ t : Fin N, evalTerm (terms t) z

/-- 45-degree pairing embedding `(Fin k → Fin m) × (Fin k → Fin m) → (Fin D → ℤ)`
with `k = D / 2` and `m = (B + 1) / 2`. Even/odd slots receive `p_r + q_r` and `p_r - q_r`;
an unpaired trailing slot (when `D` is odd) is set to `0`. -/
def embed45 (B D : ℕ) (p q : Fin (D / 2) → Fin ((B + 1) / 2)) (j : Fin D) : ℤ :=
  if hj : j.val / 2 < D / 2 then
    let r : Fin (D / 2) := ⟨j.val / 2, hj⟩
    if j.val % 2 = 0 then
      (p r).val + (q r).val
    else
      (p r).val - (q r).val
  else
    0

lemma embed45_even (B D : ℕ) (p q : Fin (D / 2) → Fin ((B + 1) / 2)) (r : Fin (D / 2)) :
    embed45 B D p q ⟨2 * r.val, by omega⟩ = (p r).val + (q r).val := by
  unfold embed45
  have hdiv : 2 * r.val / 2 = r.val := by omega
  have hlt : 2 * r.val / 2 < D / 2 := by omega
  simp [hlt, hdiv]

lemma embed45_odd (B D : ℕ) (p q : Fin (D / 2) → Fin ((B + 1) / 2)) (r : Fin (D / 2)) :
    embed45 B D p q ⟨2 * r.val + 1, by omega⟩ = (p r).val - (q r).val := by
  unfold embed45
  have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
  have hlt : (2 * r.val + 1) / 2 < D / 2 := by omega
  simp [hlt, hdiv]

/-- The 45-degree embedding is injective on `(Fin k → Fin m) × (Fin k → Fin m)`. -/
lemma embed45_injective (B D : ℕ) :
    Function.Injective (fun pq : (Fin (D / 2) → Fin ((B + 1) / 2)) ×
        (Fin (D / 2) → Fin ((B + 1) / 2)) => embed45 B D pq.1 pq.2) := by
  intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  have hp : p₁ = p₂ := by
    funext r
    have he : embed45 B D p₁ q₁ ⟨2 * r.val, by omega⟩ =
        embed45 B D p₂ q₂ ⟨2 * r.val, by omega⟩ := congr_fun h ⟨2 * r.val, by omega⟩
    have ho : embed45 B D p₁ q₁ ⟨2 * r.val + 1, by omega⟩ =
        embed45 B D p₂ q₂ ⟨2 * r.val + 1, by omega⟩ := congr_fun h ⟨2 * r.val + 1, by omega⟩
    rw [embed45_even, embed45_even] at he
    rw [embed45_odd, embed45_odd] at ho
    ext
    omega
  have hq : q₁ = q₂ := by
    funext r
    have he : embed45 B D p₁ q₁ ⟨2 * r.val, by omega⟩ =
        embed45 B D p₂ q₂ ⟨2 * r.val, by omega⟩ := congr_fun h ⟨2 * r.val, by omega⟩
    have ho : embed45 B D p₁ q₁ ⟨2 * r.val + 1, by omega⟩ =
        embed45 B D p₂ q₂ ⟨2 * r.val + 1, by omega⟩ := congr_fun h ⟨2 * r.val + 1, by omega⟩
    rw [embed45_even, embed45_even] at he
    rw [embed45_odd, embed45_odd] at ho
    ext
    omega
  exact Prod.ext hp hq

/-- Lower-triangular matrix of ones `C_k(p, q) = 1_{∀ r, q_r ≤ p_r}` (Kronecker power `C_m^{⊗ k}`). -/
def triMat (k m : ℕ) : Matrix (Fin k → Fin m) (Fin k → Fin m) ℂ :=
  fun p q => if ∀ r : Fin k, q r ≤ p r then 1 else 0

/-- Exact inverse `C_k⁻¹`: Kronecker power of the 1D bidiagonal difference matrix. -/
def triMatInv (k m : ℕ) : Matrix (Fin k → Fin m) (Fin k → Fin m) ℂ :=
  fun p q =>
    if ∀ r : Fin k, (p r).val = (q r).val ∨ (p r).val = (q r).val + 1 then
      ∏ r : Fin k, if (p r).val = (q r).val then (1 : ℂ) else -1
    else
      0

/-- Exact restriction: `I_{B, D}(embed45(p, q)) = C_k(p, q)` for all `B ≥ 1`, `D ≥ 1`. -/
theorem hypercubeIndicator_embed45 {B D : ℕ} (hB : 1 ≤ B)
    (p q : Fin (D / 2) → Fin ((B + 1) / 2)) :
    hypercubeIndicator B D (embed45 B D p q) = triMat (D / 2) ((B + 1) / 2) p q := by
  unfold hypercubeIndicator triMat
  have hm : 2 * ((B + 1) / 2) ≤ B + 1 := by omega
  have hiff :
      (∀ j : Fin D, 0 ≤ embed45 B D p q j ∧ embed45 B D p q j < (B : ℤ)) ↔
        ∀ r : Fin (D / 2), q r ≤ p r := by
    constructor
    · intro h r
      have ho := (h ⟨2 * r.val + 1, by omega⟩).1
      rw [embed45_odd] at ho
      show (q r).val ≤ (p r).val
      omega
    · intro h j
      unfold embed45
      split_ifs with hj hmod
      · dsimp only
        have hpr := (p ⟨j.val / 2, hj⟩).isLt
        have hqr := (q ⟨j.val / 2, hj⟩).isLt
        constructor <;> omega
      · dsimp only
        have hpr := (p ⟨j.val / 2, hj⟩).isLt
        have hqr := (q ⟨j.val / 2, hj⟩).isLt
        have hle : (q ⟨j.val / 2, hj⟩).val ≤ (p ⟨j.val / 2, hj⟩).val := h ⟨j.val / 2, hj⟩
        constructor <;> omega
      · constructor <;> omega
  by_cases hpq : ∀ r : Fin (D / 2), q r ≤ p r
  · simp [hiff.mpr hpq, hpq]
  · simp [mt hiff.mp hpq, hpq]

/-- 1D bidiagonal difference matrix times 1D lower-triangular ones matrix equals identity. -/
private lemma diff1_mul_tri1 (m : ℕ) (a b : Fin m) :
    (∑ s : Fin m,
      (if a.val = s.val then (1 : ℂ) else if a.val = s.val + 1 then -1 else 0) *
      (if b.val ≤ s.val then (1 : ℂ) else 0)) =
      if a = b then 1 else 0 := by
  by_cases ha0 : a.val = 0
  · have hsum :
        (∑ s : Fin m,
          (if a.val = s.val then (1 : ℂ) else if a.val = s.val + 1 then -1 else 0) *
          (if b.val ≤ s.val then (1 : ℂ) else 0)) =
          if b.val ≤ a.val then (1 : ℂ) else 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro s _ hsa
        have hne1 : a.val ≠ s.val := fun he => hsa (Fin.ext he.symm)
        have hne2 : a.val ≠ s.val + 1 := by omega
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum]
    by_cases hab : a = b
    · simp [hab]
    · have hne : ¬ b.val ≤ a.val := by
        intro hle
        exact hab (Fin.ext (by omega))
      simp [hab, hne]
  · let a' : Fin m := ⟨a.val - 1, by omega⟩
    have ha'_ne : a' ≠ a := by
      intro h
      have := congr_arg Fin.val h
      simp [a'] at this
      omega
    have hsum :
        (∑ s : Fin m,
          (if a.val = s.val then (1 : ℂ) else if a.val = s.val + 1 then -1 else 0) *
          (if b.val ≤ s.val then (1 : ℂ) else 0)) =
          (if b.val ≤ a.val then (1 : ℂ) else 0) - (if b.val ≤ a'.val then (1 : ℂ) else 0) := by
      rw [Finset.sum_eq_add a a' ha'_ne.symm]
      · have h2 : a.val = a'.val + 1 := by simp [a']; omega
        simp only [h2, Nat.succ_ne_self, ↓reduceIte]
        by_cases hba : b.val ≤ a'.val
        · simp [hba, Nat.le_succ_of_le hba]
        · simp [hba]
      · intro s _ hsa
        have hne1 : a.val ≠ s.val := fun he => hsa.1 (Fin.ext he.symm)
        have hne2 : a.val ≠ s.val + 1 := fun he => hsa.2 (Fin.ext (by simp [a']; omega))
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ a) h
      · intro h; exact absurd (Finset.mem_univ a') h
    rw [hsum]
    by_cases hab : a = b
    · subst hab
      have hnot : ¬ a.val ≤ a'.val := by simp [a']; omega
      simp [hnot]
    · have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
      have hiff : b.val ≤ a.val ↔ b.val ≤ a'.val := by simp [a']; omega
      by_cases hb : b.val ≤ a.val
      · simp [hab, hb, hiff.mp hb]
      · simp [hab, hb, mt hiff.mpr hb]

/-- Product-sum factorization showing `triMatInv k m * triMat k m = 1`. -/
theorem triMatInv_mul_triMat (k m : ℕ) : triMatInv k m * triMat k m = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm :
      ∀ s : Fin k → Fin m,
        triMatInv k m p s * triMat k m s q =
          ∏ r : Fin k,
            (if (p r).val = (s r).val then (1 : ℂ)
             else if (p r).val = (s r).val + 1 then -1 else 0) *
            (if (q r).val ≤ (s r).val then (1 : ℂ) else 0) := by
    intro s
    unfold triMatInv triMat
    rw [Finset.prod_mul_distrib]
    have hL :
        (if ∀ r : Fin k, (p r).val = (s r).val ∨ (p r).val = (s r).val + 1 then
          ∏ r : Fin k, if (p r).val = (s r).val then (1 : ℂ) else -1
        else 0) =
        ∏ r : Fin k,
          (if (p r).val = (s r).val then (1 : ℂ)
           else if (p r).val = (s r).val + 1 then -1 else 0) := by
      by_cases hall : ∀ r : Fin k, (p r).val = (s r).val ∨ (p r).val = (s r).val + 1
      · rw [if_pos hall]
        refine Finset.prod_congr rfl fun r _ => ?_
        rcases hall r with h1 | h2
        · simp [h1]
        · simp [h2]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨r₀, h1, h2⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [h1, h2])).symm
    have hR :
        (if ∀ r : Fin k, q r ≤ s r then (1 : ℂ) else 0) =
        ∏ r : Fin k, (if (q r).val ≤ (s r).val then (1 : ℂ) else 0) := by
      by_cases hall : ∀ r : Fin k, q r ≤ s r
      · rw [if_pos hall]
        exact (Finset.prod_eq_one fun r _ => by rw [if_pos (Fin.le_def.mp (hall r))]).symm
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨r₀, hr₀⟩
        have hnot : ¬ (q r₀).val ≤ (s r₀).val := not_le.mpr (Fin.lt_def.mp hr₀)
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hnot)).symm
    rw [hL, hR]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (f := fun (r : Fin k) (s : Fin m) =>
    (if (p r).val = s.val then (1 : ℂ)
     else if (p r).val = s.val + 1 then -1 else 0) *
    (if (q r).val ≤ s.val then (1 : ℂ) else 0))]
  simp_rw [diff1_mul_tri1]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [if_neg hpq]
    have hex : ∃ r : Fin k, p r ≠ q r := by
      by_contra h
      push Not at h
      exact hpq (funext h)
    rcases hex with ⟨r₀, hr₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hr₀)

/-- Exact norm bound on `(triMatInv k m * E) p q`: each row sums over disjoint shifted rows
`p - δ` (`δ ∈ {0,1}^k`) with unit-modulus signs `±1`, losing zero `2^k` factor. -/
lemma row_sum_norm_triMatInv_mul_le (k m : ℕ)
    (E : Matrix (Fin k → Fin m) (Fin k → Fin m) ℂ) (p : Fin k → Fin m) :
    ∑ q : Fin k → Fin m, ‖(triMatInv k m * E) p q‖ ≤
      ∑ p' : Fin k → Fin m, ∑ q : Fin k → Fin m, ‖E p' q‖ := by
  have hpoint :
      ∀ q : Fin k → Fin m,
        ‖(triMatInv k m * E) p q‖ ≤
          ∑ s : Fin k → Fin m,
            if (∀ r : Fin k, (p r).val = (s r).val ∨ (p r).val = (s r).val + 1)
            then ‖E s q‖ else 0 := by
    intro q
    rw [Matrix.mul_apply]
    calc ‖∑ s : Fin k → Fin m, triMatInv k m p s * E s q‖
        ≤ ∑ s : Fin k → Fin m, ‖triMatInv k m p s * E s q‖ := norm_sum_le _ _
      _ = ∑ s : Fin k → Fin m,
            if (∀ r : Fin k, (p r).val = (s r).val ∨ (p r).val = (s r).val + 1)
            then ‖E s q‖ else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          unfold triMatInv
          split_ifs with hall
          · rw [norm_mul, norm_prod]
            have h1 : ∏ r : Fin k, ‖if (p r).val = (s r).val then (1 : ℂ) else -1‖ = 1 :=
              Finset.prod_eq_one fun r _ => by split_ifs <;> simp
            rw [h1, one_mul]
          · simp
  calc ∑ q : Fin k → Fin m, ‖(triMatInv k m * E) p q‖
      ≤ ∑ q : Fin k → Fin m,
          ∑ s : Fin k → Fin m,
            if (∀ r : Fin k, (p r).val = (s r).val ∨ (p r).val = (s r).val + 1)
            then ‖E s q‖ else 0 :=
        Finset.sum_le_sum fun q _ => hpoint q
    _ ≤ ∑ q : Fin k → Fin m, ∑ s : Fin k → Fin m, ‖E s q‖ :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun s _ => by
          split_ifs
          · exact le_rfl
          · exact norm_nonneg _
    _ = ∑ s : Fin k → Fin m, ∑ q : Fin k → Fin m, ‖E s q‖ :=
        Finset.sum_comm

/-- Finite-dimensional Neumann-type injectivity: if `∑_q ‖(C⁻¹ E) p q‖ ≤ ε < 1` for every `p`,
then `1 + C⁻¹ E` has trivial kernel. -/
lemma one_add_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) {ε : ℝ} (hε : ε < 1)
    (hrow : ∀ p : ι, ∑ q : ι, ‖T p q‖ ≤ ε) :
    Function.Injective ((1 + T).mulVec) := by
  intro v₁ v₂ hv
  set v : ι → ℂ := v₁ - v₂
  have hzero : (1 + T).mulVec v = 0 := by
    simp only [v, Matrix.mulVec_sub, hv, sub_self]
  by_cases hι : IsEmpty ι
  · funext i
    exact hι.elim i
  · rw [not_isEmpty_iff] at hι
    have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    obtain ⟨p, _, hpmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) hne
    have hvp : v p = -(T.mulVec v p) := by
      have hp0 := congr_fun hzero p
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at hp0
      exact eq_neg_of_add_eq_zero_left hp0
    have hbound : ‖v p‖ ≤ ε * ‖v p‖ := by
      calc ‖v p‖ = ‖T.mulVec v p‖ := by rw [hvp, norm_neg]
        _ = ‖∑ q : ι, T p q * v q‖ := by rfl
        _ ≤ ∑ q : ι, ‖T p q * v q‖ := norm_sum_le _ _
        _ = ∑ q : ι, ‖T p q‖ * ‖v q‖ := by
            refine Finset.sum_congr rfl fun q _ => norm_mul _ _
        _ ≤ ∑ q : ι, ‖T p q‖ * ‖v p‖ :=
            Finset.sum_le_sum fun q _ =>
              mul_le_mul_of_nonneg_left (hpmax q (Finset.mem_univ q)) (norm_nonneg _)
        _ = (∑ q : ι, ‖T p q‖) * ‖v p‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ ε * ‖v p‖ := mul_le_mul_of_nonneg_right (hrow p) (norm_nonneg _)
    have hnorm0 : ‖v p‖ = 0 := by nlinarith [norm_nonneg (v p)]
    funext i
    have hi0 : ‖v i‖ = 0 :=
      le_antisymm (le_trans (hpmax i (Finset.mem_univ i)) hnorm0.le) (norm_nonneg _)
    have hv0 : v i = 0 := norm_eq_zero.mp hi0
    exact sub_eq_zero.mp hv0

/-- Parallelogram identity for a single 45-degree coordinate pair:
the cross term `p * q` cancels identically in both the quadratic decay and the linear phase. -/
lemma parallelogram_pair (p q c₁ c₂ : ℝ) :
    (p + q - c₁) ^ 2 + (p - q - c₂) ^ 2 =
      (2 * p ^ 2 - 2 * p * (c₁ + c₂) + c₁ ^ 2 + c₂ ^ 2) +
      (2 * q ^ 2 - 2 * q * (c₁ - c₂)) := by
  ring

/-- Left factor `u_t(p)` in the exact rank-1 decomposition of `evalTerm g (embed45 p q)`. -/
private noncomputable def factorU (B D : ℕ) (g : IsotropicGaussianTerm D)
    (p : Fin (D / 2) → Fin ((B + 1) / 2)) : ℂ :=
  let tailExp : ℝ :=
    if hodd : 2 * (D / 2) < D then
      -Real.pi * g.y * (0 - g.c ⟨2 * (D / 2), hodd⟩) ^ 2
    else
      0
  let tailPhase : ℝ :=
    if hodd : 2 * (D / 2) < D then
      2 * Real.pi * (0 - g.c ⟨2 * (D / 2), hodd⟩) * g.ξ ⟨2 * (D / 2), hodd⟩
    else
      0
  let sumReal : ℝ :=
    tailExp - Real.pi * g.y * ∑ r : Fin (D / 2),
      let c₁ := g.c ⟨2 * r.val, by omega⟩
      let c₂ := g.c ⟨2 * r.val + 1, by omega⟩
      let pr : ℝ := (p r).val
      2 * pr ^ 2 - 2 * pr * (c₁ + c₂) + c₁ ^ 2 + c₂ ^ 2
  let sumImag : ℝ :=
    tailPhase + 2 * Real.pi * ∑ r : Fin (D / 2),
      let c₁ := g.c ⟨2 * r.val, by omega⟩
      let c₂ := g.c ⟨2 * r.val + 1, by omega⟩
      let ξ₁ := g.ξ ⟨2 * r.val, by omega⟩
      let ξ₂ := g.ξ ⟨2 * r.val + 1, by omega⟩
      let pr : ℝ := (p r).val
      pr * (ξ₁ + ξ₂) - c₁ * ξ₁ - c₂ * ξ₂
  g.w * Complex.exp ((sumReal : ℂ) + (sumImag : ℂ) * Complex.I)

/-- Right factor `v_t(q)` in the exact rank-1 decomposition of `evalTerm g (embed45 p q)`. -/
private noncomputable def factorV (B D : ℕ) (g : IsotropicGaussianTerm D)
    (q : Fin (D / 2) → Fin ((B + 1) / 2)) : ℂ :=
  let sumReal : ℝ :=
    -Real.pi * g.y * ∑ r : Fin (D / 2),
      let c₁ := g.c ⟨2 * r.val, by omega⟩
      let c₂ := g.c ⟨2 * r.val + 1, by omega⟩
      let qr : ℝ := (q r).val
      2 * qr ^ 2 - 2 * qr * (c₁ - c₂)
  let sumImag : ℝ :=
    2 * Real.pi * ∑ r : Fin (D / 2),
      let ξ₁ := g.ξ ⟨2 * r.val, by omega⟩
      let ξ₂ := g.ξ ⟨2 * r.val + 1, by omega⟩
      let qr : ℝ := (q r).val
      qr * (ξ₁ - ξ₂)
  Complex.exp ((sumReal : ℂ) + (sumImag : ℂ) * Complex.I)

/-- Sum over `Fin D` splits into `Fin (D / 2)` even/odd pairs plus an optional last coordinate. -/
private lemma sum_fin_pairs (D : ℕ) (f : Fin D → ℝ) :
    ∑ j : Fin D, f j =
      (∑ r : Fin (D / 2), (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩)) +
        if hodd : 2 * (D / 2) < D then f ⟨2 * (D / 2), hodd⟩ else 0 := by
  have h1 : ∀ n : ℕ, (g : Fin (2 * n) → ℝ) →
      ∑ j : Fin (2 * n), g j =
        ∑ r : Fin n, (g ⟨2 * r.val, by omega⟩ + g ⟨2 * r.val + 1, by omega⟩) := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      let e : Fin ((2 * n + 1) + 1) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      change (∑ i : Fin (2 * n), g ⟨i.val, by omega⟩) + g ⟨2 * n, by omega⟩ +
          g ⟨2 * n + 1, by omega⟩ = _
      rw [ih (fun j => g ⟨j.val, by omega⟩), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  by_cases hodd : 2 * (D / 2) < D
  · have hD : D = 2 * (D / 2) + 1 := by omega
    have hsplit : ∑ j : Fin D, f j =
        (∑ j : Fin (2 * (D / 2)), f ⟨j.val, by omega⟩) + f ⟨2 * (D / 2), hodd⟩ := by
      let e : Fin (2 * (D / 2) + 1) ≃ Fin D := finCongr hD.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit, dif_pos hodd, h1 (D / 2) (fun j => f ⟨j.val, by omega⟩)]
  · have hD : D = 2 * (D / 2) := by omega
    let e : Fin (2 * (D / 2)) ≃ Fin D := finCongr hD.symm
    rw [← Equiv.sum_comp e, dif_neg hodd, add_zero, h1 (D / 2) (fun j => f (e j))]
    rfl

/-- Exact rank-1 factorization of every isotropic Gaussian term on the 45-degree embedding. -/
lemma evalTerm_embed45_eq_mul (B D : ℕ) (g : IsotropicGaussianTerm D)
    (p q : Fin (D / 2) → Fin ((B + 1) / 2)) :
    evalTerm g (embed45 B D p q) = factorU B D g p * factorV B D g q := by
  unfold evalTerm factorU factorV
  rw [show ∀ (w a b : ℂ), w * a * b = w * (a * b) from fun _ _ _ => mul_assoc _ _ _]
  rw [← Complex.exp_add]
  congr 2
  have hreal :
      -Real.pi * g.y * ∑ j : Fin D, ((embed45 B D p q j : ℝ) - g.c j) ^ 2 =
        ((if hodd : 2 * (D / 2) < D then
            -Real.pi * g.y * (0 - g.c ⟨2 * (D / 2), hodd⟩) ^ 2
          else 0) -
          Real.pi * g.y * ∑ r : Fin (D / 2),
            (2 * ((p r).val : ℝ) ^ 2 -
              2 * ((p r).val : ℝ) * (g.c ⟨2 * r.val, by omega⟩ + g.c ⟨2 * r.val + 1, by omega⟩) +
              g.c ⟨2 * r.val, by omega⟩ ^ 2 + g.c ⟨2 * r.val + 1, by omega⟩ ^ 2)) +
        (-Real.pi * g.y * ∑ r : Fin (D / 2),
          (2 * ((q r).val : ℝ) ^ 2 -
            2 * ((q r).val : ℝ) * (g.c ⟨2 * r.val, by omega⟩ - g.c ⟨2 * r.val + 1, by omega⟩))) := by
    rw [sum_fin_pairs D (fun j => ((embed45 B D p q j : ℝ) - g.c j) ^ 2)]
    have htail :
        (if hodd : 2 * (D / 2) < D then
          ((embed45 B D p q ⟨2 * (D / 2), hodd⟩ : ℝ) - g.c ⟨2 * (D / 2), hodd⟩) ^ 2
         else 0) =
        if hodd : 2 * (D / 2) < D then
          (0 - g.c ⟨2 * (D / 2), hodd⟩) ^ 2
        else 0 := by
      split_ifs with hodd
      · have h0 : embed45 B D p q ⟨2 * (D / 2), hodd⟩ = 0 := by
          unfold embed45
          have hnot : ¬ (2 * (D / 2)) / 2 < D / 2 := by omega
          simp [hnot]
        simp [h0]
      · rfl
    rw [htail]
    have hpairs :
        ∑ r : Fin (D / 2),
          (((embed45 B D p q ⟨2 * r.val, by omega⟩ : ℝ) - g.c ⟨2 * r.val, by omega⟩) ^ 2 +
            ((embed45 B D p q ⟨2 * r.val + 1, by omega⟩ : ℝ) - g.c ⟨2 * r.val + 1, by omega⟩) ^ 2) =
        (∑ r : Fin (D / 2),
          (2 * ((p r).val : ℝ) ^ 2 -
            2 * ((p r).val : ℝ) * (g.c ⟨2 * r.val, by omega⟩ + g.c ⟨2 * r.val + 1, by omega⟩) +
            g.c ⟨2 * r.val, by omega⟩ ^ 2 + g.c ⟨2 * r.val + 1, by omega⟩ ^ 2)) +
        (∑ r : Fin (D / 2),
          (2 * ((q r).val : ℝ) ^ 2 -
            2 * ((q r).val : ℝ) * (g.c ⟨2 * r.val, by omega⟩ - g.c ⟨2 * r.val + 1, by omega⟩))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [embed45_even, embed45_odd]
      push_cast
      exact parallelogram_pair _ _ _ _
    rw [hpairs]
    split_ifs <;> ring
  have himag :
      2 * Real.pi * ∑ j : Fin D, ((embed45 B D p q j : ℝ) - g.c j) * g.ξ j =
        ((if hodd : 2 * (D / 2) < D then
            2 * Real.pi * (0 - g.c ⟨2 * (D / 2), hodd⟩) * g.ξ ⟨2 * (D / 2), hodd⟩
          else 0) +
          2 * Real.pi * ∑ r : Fin (D / 2),
            (((p r).val : ℝ) * (g.ξ ⟨2 * r.val, by omega⟩ + g.ξ ⟨2 * r.val + 1, by omega⟩) -
              g.c ⟨2 * r.val, by omega⟩ * g.ξ ⟨2 * r.val, by omega⟩ -
              g.c ⟨2 * r.val + 1, by omega⟩ * g.ξ ⟨2 * r.val + 1, by omega⟩)) +
        (2 * Real.pi * ∑ r : Fin (D / 2),
          ((q r).val : ℝ) * (g.ξ ⟨2 * r.val, by omega⟩ - g.ξ ⟨2 * r.val + 1, by omega⟩)) := by
    rw [sum_fin_pairs D (fun j => ((embed45 B D p q j : ℝ) - g.c j) * g.ξ j)]
    have htail :
        (if hodd : 2 * (D / 2) < D then
          ((embed45 B D p q ⟨2 * (D / 2), hodd⟩ : ℝ) - g.c ⟨2 * (D / 2), hodd⟩) *
            g.ξ ⟨2 * (D / 2), hodd⟩
         else 0) =
        if hodd : 2 * (D / 2) < D then
          (0 - g.c ⟨2 * (D / 2), hodd⟩) * g.ξ ⟨2 * (D / 2), hodd⟩
        else 0 := by
      split_ifs with hodd
      · have h0 : embed45 B D p q ⟨2 * (D / 2), hodd⟩ = 0 := by
          unfold embed45
          have hnot : ¬ (2 * (D / 2)) / 2 < D / 2 := by omega
          simp [hnot]
        simp [h0]
      · rfl
    rw [htail]
    have hpairs :
        ∑ r : Fin (D / 2),
          (((embed45 B D p q ⟨2 * r.val, by omega⟩ : ℝ) - g.c ⟨2 * r.val, by omega⟩) *
              g.ξ ⟨2 * r.val, by omega⟩ +
            ((embed45 B D p q ⟨2 * r.val + 1, by omega⟩ : ℝ) - g.c ⟨2 * r.val + 1, by omega⟩) *
              g.ξ ⟨2 * r.val + 1, by omega⟩) =
        (∑ r : Fin (D / 2),
          (((p r).val : ℝ) * (g.ξ ⟨2 * r.val, by omega⟩ + g.ξ ⟨2 * r.val + 1, by omega⟩) -
            g.c ⟨2 * r.val, by omega⟩ * g.ξ ⟨2 * r.val, by omega⟩ -
            g.c ⟨2 * r.val + 1, by omega⟩ * g.ξ ⟨2 * r.val + 1, by omega⟩)) +
        (∑ r : Fin (D / 2),
          ((q r).val : ℝ) * (g.ξ ⟨2 * r.val, by omega⟩ - g.ξ ⟨2 * r.val + 1, by omega⟩)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [embed45_even, embed45_odd]
      push_cast
      ring
    rw [hpairs]
    split_ifs <;> ring
  rw [hreal, himag]
  push_cast
  ring

/-- **Unconditional Isotropic Lower Bound (unweighted `ℓ¹` form).**
For every `D ≥ 2`, `B ≥ 1`, `ε < 1`, and every `N`-term complex-modulated isotropic Gaussian
superposition with arbitrary `w_t ∈ ℂ`, `y_t ∈ ℝ`, `c_t, ξ_t ∈ ℝ^D`, if the unweighted `ℓ¹(ℤ^D)`
approximation error is at most `ε`, then `((B + 1) / 2) ^ (D / 2) ≤ N`. -/
theorem isotropic_lower_bound_l1 {B D N : ℕ} (hB : 1 ≤ B) (hD : 2 ≤ D)
    (terms : Fin N → IsotropicGaussianTerm D) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin D → ℤ => ‖evalSum terms z - hypercubeIndicator B D z‖))
    (herr : ∑' z : Fin D → ℤ, ‖evalSum terms z - hypercubeIndicator B D z‖ ≤ ε) :
    ((B + 1) / 2) ^ (D / 2) ≤ N := by
  set k := D / 2
  set m := (B + 1) / 2
  set ι := Fin k → Fin m
  let M : Matrix ι ι ℂ := fun p q => evalSum terms (embed45 B D p q)
  let C : Matrix ι ι ℂ := triMat k m
  let Cinv : Matrix ι ι ℂ := triMatInv k m
  let E : Matrix ι ι ℂ := M - C
  -- Step 1: M factors as U * V with inner dimension Fin N, so rank M ≤ N.
  let U : Matrix ι (Fin N) ℂ := fun p t => factorU B D (terms t) p
  let V : Matrix (Fin N) ι ℂ := fun t q => factorV B D (terms t) q
  have hM_fac : M = U * V := by
    ext p q
    change ∑ t : Fin N, evalTerm (terms t) (embed45 B D p q) =
      ∑ t : Fin N, factorU B D (terms t) p * factorV B D (terms t) q
    refine Finset.sum_congr rfl fun t _ => evalTerm_embed45_eq_mul B D (terms t) p q
  -- Step 2: ∑_{p', q} ‖E p' q‖ ≤ ∑' z, ‖evalSum terms z - hypercubeIndicator B D z‖ ≤ ε.
  have hE_sum_le : ∑ p' : ι, ∑ q : ι, ‖E p' q‖ ≤ ε := by
    have hprod :
        ∑ p' : ι, ∑ q : ι, ‖E p' q‖ =
          ∑ pq : ι × ι, ‖evalSum terms (embed45 B D pq.1 pq.2) -
            hypercubeIndicator B D (embed45 B D pq.1 pq.2)‖ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hypercubeIndicator_embed45 hB p' q]
      rfl
    rw [hprod]
    let emb : (ι × ι) ↪ (Fin D → ℤ) :=
      ⟨fun pq => embed45 B D pq.1 pq.2, embed45_injective B D⟩
    calc ∑ pq : ι × ι, ‖evalSum terms (emb pq) - hypercubeIndicator B D (emb pq)‖
        = ∑ z ∈ Finset.univ.map emb, ‖evalSum terms z - hypercubeIndicator B D z‖ :=
          (Finset.sum_map Finset.univ emb
            (fun z => ‖evalSum terms z - hypercubeIndicator B D z‖)).symm
      _ ≤ ∑' z : Fin D → ℤ, ‖evalSum terms z - hypercubeIndicator B D z‖ :=
          hsum.sum_le_tsum (Finset.univ.map emb) (fun z _ => norm_nonneg _)
      _ ≤ ε := herr
  -- Step 3: Cinv * M = 1 + Cinv * E has trivial kernel.
  have hCM : Cinv * M = 1 + Cinv * E := by
    have hME : M = C + E := by simp [E]
    rw [hME, Matrix.mul_add, triMatInv_mul_triMat]
  have hrow : ∀ p : ι, ∑ q : ι, ‖(Cinv * E) p q‖ ≤ ε := fun p =>
    le_trans (row_sum_norm_triMatInv_mul_le k m E p) hE_sum_le
  have hCM_inj : Function.Injective ((Cinv * M).mulVec) := by
    rw [hCM]
    exact one_add_mulVec_injective (Cinv * E) hε hrow
  -- Step 4: M.mulVec is injective, hence V.mulVec is injective, hence card ι ≤ N.
  have hM_inj : Function.Injective M.mulVec := by
    intro v₁ v₂ hv
    apply hCM_inj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
  have hV_inj : Function.Injective V.mulVec := by
    intro v₁ v₂ hv
    apply hM_inj
    rw [hM_fac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
  have hcard : Fintype.card ι ≤ Fintype.card (Fin N) :=
    LinearMap.finrank_le_finrank_of_injective (f := V.mulVecLin) hV_inj |>.trans_eq
      (by simp) |>.trans_eq' (by simp)
  simpa [ι, k, m] using hcard

/-- **Unconditional Isotropic Lower Bound (weighted `ℓ¹_{w_D}` form).**
Follows immediately from `isotropic_lower_bound_l1` since `(1 + ‖z‖_∞ / B)^4 ≥ 1` everywhere. -/
theorem isotropic_lower_bound_weighted {B D N : ℕ} (hB : 1 ≤ B) (hD : 2 ≤ D)
    (terms : Fin N → IsotropicGaussianTerm D) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin D → ℤ =>
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B D z‖))
    (herr : ∑' z : Fin D → ℤ,
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B D z‖ ≤ ε) :
    ((B + 1) / 2) ^ (D / 2) ≤ N := by
  have hle : ∀ z : Fin D → ℤ,
      ‖evalSum terms z - hypercubeIndicator B D z‖ ≤
        polyWeight B z * ‖evalSum terms z - hypercubeIndicator B D z‖ := fun z =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_polyWeight B z)
  have hsum_l1 : Summable (fun z : Fin D → ℤ => ‖evalSum terms z - hypercubeIndicator B D z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  have herr_l1 : ∑' z : Fin D → ℤ, ‖evalSum terms z - hypercubeIndicator B D z‖ ≤ ε :=
    le_trans (hsum_l1.tsum_le_tsum hle hsum) herr
  exact isotropic_lower_bound_l1 hB hD terms hε hsum_l1 herr_l1

/-- Elementary inequality `B / 2 ≤ ⌊(B + 1) / 2⌋` for all natural numbers `B`. -/
lemma half_le_nat_succ_div_two (B : ℕ) : (B : ℝ) / 2 ≤ ((B + 1) / 2 : ℕ) := by
  have h : B ≤ 2 * ((B + 1) / 2) := by omega
  have hR : (B : ℝ) ≤ 2 * (((B + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- Real-valued `log₂` corollary: for `B ≥ 1`, `D ≥ 2`, `ε < 1`,
`(D / 2 : ℕ) * (Real.logb 2 B - 1) ≤ Real.logb 2 N`. -/
theorem isotropic_lower_bound_logb2 {B D N : ℕ} (hB : 1 ≤ B) (hD : 2 ≤ D)
    (terms : Fin N → IsotropicGaussianTerm D) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin D → ℤ =>
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B D z‖))
    (herr : ∑' z : Fin D → ℤ,
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B D z‖ ≤ ε) :
    ((D / 2 : ℕ) : ℝ) * (Real.logb 2 (B : ℝ) - 1) ≤ Real.logb 2 (N : ℝ) := by
  have hnat : ((B + 1) / 2) ^ (D / 2) ≤ N :=
    isotropic_lower_bound_weighted hB hD terms hε hsum herr
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpow : ((B : ℝ) / 2) ^ (D / 2) ≤ (N : ℝ) := by
    calc ((B : ℝ) / 2) ^ (D / 2)
        ≤ (((B + 1) / 2 : ℕ) : ℝ) ^ (D / 2) :=
          pow_le_pow_left₀ (by positivity) (half_le_nat_succ_div_two B) _
      _ = ((((B + 1) / 2) ^ (D / 2) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (N : ℝ) := by exact_mod_cast hnat
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_div (ne_of_gt hBpos) (by norm_num : (2 : ℝ) ≠ 0),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  exact hlog

/-! ### Concrete Benchmark Points A–D and Strict Necessity of Anisotropy -/

theorem point_A_isotropic_lb_bits {B N : ℕ} (hB : 1 ≤ B)
    (hlogB : (2327 : ℝ) / 100 ≤ Real.logb 2 (B : ℝ))
    (terms : Fin N → IsotropicGaussianTerm 11) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin 11 → ℤ =>
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 11 z‖))
    (herr : ∑' z : Fin 11 → ℤ,
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 11 z‖ ≤ ε) :
    (11135 : ℝ) / 100 ≤ Real.logb 2 (N : ℝ) := by
  have h := isotropic_lower_bound_logb2 hB (by omega : 2 ≤ 11) terms hε hsum herr
  norm_num at h
  linarith

theorem point_B_isotropic_lb_bits {B N : ℕ} (hB : 1 ≤ B)
    (hlogB : (3473 : ℝ) / 100 ≤ Real.logb 2 (B : ℝ))
    (terms : Fin N → IsotropicGaussianTerm 15) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin 15 → ℤ =>
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 15 z‖))
    (herr : ∑' z : Fin 15 → ℤ,
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 15 z‖ ≤ ε) :
    (23611 : ℝ) / 100 ≤ Real.logb 2 (N : ℝ) := by
  have h := isotropic_lower_bound_logb2 hB (by omega : 2 ≤ 15) terms hε hsum herr
  norm_num at h
  linarith

theorem point_C_isotropic_lb_bits {B N : ℕ} (hB : 1 ≤ B)
    (hlogB : (43 : ℝ) ≤ Real.logb 2 (B : ℝ))
    (terms : Fin N → IsotropicGaussianTerm 16) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin 16 → ℤ =>
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 16 z‖))
    (herr : ∑' z : Fin 16 → ℤ,
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 16 z‖ ≤ ε) :
    (336 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
  have h := isotropic_lower_bound_logb2 hB (by omega : 2 ≤ 16) terms hε hsum herr
  norm_num at h
  linarith

theorem point_D_isotropic_lb_bits {B N : ℕ} (hB : 1 ≤ B)
    (hlogB : (4736 : ℝ) / 100 ≤ Real.logb 2 (B : ℝ))
    (terms : Fin N → IsotropicGaussianTerm 22) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin 22 → ℤ =>
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 22 z‖))
    (herr : ∑' z : Fin 22 → ℤ,
      polyWeight B z * ‖evalSum terms z - hypercubeIndicator B 22 z‖ ≤ ε) :
    (50996 : ℝ) / 100 ≤ Real.logb 2 (N : ℝ) := by
  have h := isotropic_lower_bound_logb2 hB (by omega : 2 ≤ 22) terms hε hsum herr
  norm_num at h
  linarith

/-- Strict separation at Points B, C, and D: any isotropic Gaussian superposition meeting
`ε < 1` strictly exceeds the anisotropic sparse-grid term counts (both `λ = 1.00` and `λ = 0.35`
from the patched conformal table). -/
theorem strict_anisotropy_necessity_BCD :
    (199712 : ℝ) / 1000 < (23611 : ℝ) / 100 ∧
    (197783 : ℝ) / 1000 < (23611 : ℝ) / 100 ∧
    (226545 : ℝ) / 1000 < (336 : ℝ) ∧
    (224787 : ℝ) / 1000 < (336 : ℝ) ∧
    (306008 : ℝ) / 1000 < (50996 : ℝ) / 100 ∧
    (303229 : ℝ) / 1000 < (50996 : ℝ) / 100 := by
  norm_num

/-- Also records the exact `B = 2^{43}` integer instance at Point C: `2^{336} ≤ N`. -/
theorem point_C_exact_nat {N : ℕ}
    (terms : Fin N → IsotropicGaussianTerm 16) {ε : ℝ} (hε : ε < 1)
    (hsum : Summable (fun z : Fin 16 → ℤ =>
      polyWeight (2 ^ 43) z * ‖evalSum terms z - hypercubeIndicator (2 ^ 43) 16 z‖))
    (herr : ∑' z : Fin 16 → ℤ,
      polyWeight (2 ^ 43) z * ‖evalSum terms z - hypercubeIndicator (2 ^ 43) 16 z‖ ≤ ε) :
    2 ^ 336 ≤ N := by
  have h := isotropic_lower_bound_weighted (by norm_num : 1 ≤ 2 ^ 43) (by omega : 2 ≤ 16)
    terms hε hsum herr
  have hval : (2 ^ 43 + 1) / 2 = 2 ^ 42 := by norm_num
  have hpow : (2 ^ 42) ^ 8 = 2 ^ 336 := by rw [← pow_mul]
  rw [hval, show (16 / 2 : ℕ) = 8 by norm_num, hpow] at h
  exact h

end WinBreakthroughLean.IsotropicLowerBound45
