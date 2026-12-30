import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import HKZSp2s.ThetaMajorant

/-!
# `s`-Dimensional Infinite Theta Sum & `thm22_tail` Assembly

Pure-mathematics formalization of:
1. Infinite `s`-dimensional shifted Gaussian sum bound (no radius restriction):
   `∑' m : Fin s → ℤ, exp(-π τ ∑_i y_i (upperTriShear L c m i)²) ≤ ∏_i θ₃(e^{-π τ y_under i})`.
2. Elementary polynomial-exponential peak bound:
   `q ^ α * exp(-β * q) ≤ (α / (β * e)) ^ α` for all `α > 0`, `β > 0`, `q ≥ 0`.
3. Full `s`-dimensional `thm22_tail` assembly splitting `e^{-π q} = e^{-τ₁ π q} e^{-τ₂ π q} e^{-τ₃ π q}`
   (`τ₁ + τ₂ + τ₃ = 1`, `τ₁, τ₂, τ₃ > 0`), with HKZ-block, Slide-block, and canonical
   `(0.9, 0.05, 0.05)` specializations (including the exact bound `(4/(0.1 π e))² ≤ 22 ≤ 32 = 2^5`).
-/

namespace HKZSp2s

open scoped BigOperators

/-- Finite-set version of `s`-dimensional shifted Gaussian sum bound (no radius `R`). -/
private theorem finset_shifted_gaussian_le_prod_theta3Exp :
    ∀ {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
      (y : Fin s → ℝ) (_hy : ∀ i, 0 < y i) {τ : ℝ} (_hτ : 0 < τ)
      (E : Finset (Fin s → ℤ)),
      ∑ m ∈ E, Real.exp (-Real.pi * τ * ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2) ≤
        ∏ i : Fin s, theta3Exp (τ * y i)
  | 0, _, _, _, _, _, _, E => by
    have hcard : E.card ≤ 1 := le_trans (Finset.card_le_card (Finset.subset_univ E)) (by simp)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_empty]
    exact_mod_cast hcard
  | s + 1, L, c, y, hy, τ, hτ, E => by
    let L' : Matrix (Fin s) (Fin s) ℝ := fun i j => L i.succ j.succ
    let c' : Fin s → ℝ := fun i => c i.succ
    let y' : Fin s → ℝ := fun i => y i.succ
    let shift0 : (Fin s → ℤ) → ℝ :=
      fun m' => (∑ j : Fin s, L 0 j.succ * (m' j : ℝ)) + c 0
    have htail_shear : ∀ (m : Fin (s + 1) → ℤ) (i : Fin s),
        upperTriShear L c m i.succ = upperTriShear L' c' (fun j => m j.succ) i := by
      intro m i
      simp only [upperTriShear, L', c']
      congr 1; congr 1; symm
      refine Finset.sum_nbij (fun j : Fin s => j.succ) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ heq
      · intro j hj
        have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
        have hne0 : j ≠ 0 := by intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt
        refine ⟨j.pred hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred j hne0⟩
        exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred])
      · intro j _; rfl
    have hhead_shear : ∀ (m : Fin (s + 1) → ℤ),
        upperTriShear L c m 0 = (m 0 : ℝ) + shift0 (fun j => m j.succ) := by
      intro m
      simp only [upperTriShear, shift0]
      have hfilt :
          ∑ j ∈ Finset.univ.filter ((0 : Fin (s + 1)) < ·), L 0 j * (m j : ℝ) =
          ∑ j : Fin s, L 0 j.succ * (m j.succ : ℝ) := by
        symm
        refine Finset.sum_nbij (fun j : Fin s => j.succ) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩
        · intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ heq
        · intro j hj
          have hne0 : j ≠ 0 := (Finset.mem_filter.mp hj).2.ne'
          exact ⟨j.pred hne0, Finset.mem_univ _, Fin.succ_pred j hne0⟩
        · intro j _; rfl
      rw [hfilt]; ring
    have hsplit_sum : ∀ m : Fin (s + 1) → ℤ,
        ∑ i : Fin (s + 1), y i * (upperTriShear L c m i) ^ 2 =
          y 0 * ((m 0 : ℝ) + shift0 (fun j => m j.succ)) ^ 2 +
          ∑ i : Fin s, y' i * (upperTriShear L' c' (fun j => m j.succ) i) ^ 2 := by
      intro m; rw [Fin.sum_univ_succ, hhead_shear]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [htail_shear]
    let tail : (Fin (s + 1) → ℤ) → (Fin s → ℤ) := fun m j => m j.succ
    let E' : Finset (Fin s → ℤ) := E.image tail
    let slice : (Fin s → ℤ) → Finset ℤ :=
      fun m' => (E.filter (fun m => tail m = m')).image (fun m => m 0)
    have hregroup :
        ∑ m ∈ E, Real.exp (-Real.pi * τ * ∑ i : Fin (s + 1), y i * (upperTriShear L c m i) ^ 2) =
          ∑ m' ∈ E',
            Real.exp (-Real.pi * τ * ∑ i : Fin s, y' i * (upperTriShear L' c' m' i) ^ 2) *
            ∑ k ∈ slice m', Real.exp (-Real.pi * τ * y 0 * ((k : ℝ) + shift0 m') ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := tail)
        (fun m hm => Finset.mem_image_of_mem tail hm)]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun m => m 0) ?_ ?_ ?_ ?_
      · intro m hm; exact Finset.mem_image_of_mem _ hm
      · intro m₁ hm₁ m₂ hm₂ h0
        have ht₁ := (Finset.mem_filter.mp hm₁).2
        have ht₂ := (Finset.mem_filter.mp hm₂).2
        ext i; refine Fin.cases h0 (fun j => congrFun (ht₁.trans ht₂.symm) j) i
      · intro k hk; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk; exact ⟨m, hm, rfl⟩
      · intro m hm
        have htm : tail m = m' := (Finset.mem_filter.mp hm).2
        rw [hsplit_sum, ← Real.exp_add]; congr 1
        have : (fun j => m j.succ) = m' := htm
        rw [this]; ring
    rw [hregroup, Fin.prod_univ_succ]
    have hslice_le : ∀ m' : Fin s → ℤ,
        ∑ k ∈ slice m', Real.exp (-Real.pi * τ * y 0 * ((k : ℝ) + shift0 m') ^ 2) ≤
          theta3Exp (τ * y 0) := fun m' => by
      have hs := summable_exp_neg_pi_mul_shifted_sq (mul_pos hτ (hy 0)) (shift0 m')
      have h1 : ∑ k ∈ slice m', Real.exp (-Real.pi * τ * y 0 * ((k : ℝ) + shift0 m') ^ 2) ≤
          ∑' k : ℤ, Real.exp (-Real.pi * (τ * y 0) * ((k : ℝ) + shift0 m') ^ 2) := by
        have hrew : ∀ k : ℤ, -Real.pi * τ * y 0 * ((k : ℝ) + shift0 m') ^ 2 =
            -Real.pi * (τ * y 0) * ((k : ℝ) + shift0 m') ^ 2 := fun k => by ring
        simp_rw [hrew]
        exact hs.sum_le_tsum (slice m') fun k _ => (Real.exp_pos _).le
      exact le_trans h1 (shifted_gaussian_le_theta3Exp (mul_pos hτ (hy 0)) (shift0 m'))
    have hstep :
        ∑ m' ∈ E',
          Real.exp (-Real.pi * τ * ∑ i : Fin s, y' i * (upperTriShear L' c' m' i) ^ 2) *
          ∑ k ∈ slice m', Real.exp (-Real.pi * τ * y 0 * ((k : ℝ) + shift0 m') ^ 2) ≤
        theta3Exp (τ * y 0) * ∑ m' ∈ E',
          Real.exp (-Real.pi * τ * ∑ i : Fin s, y' i * (upperTriShear L' c' m' i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m' _ => ?_
      rw [mul_comm (theta3Exp (τ * y 0))]
      exact mul_le_mul_of_nonneg_left (hslice_le m') (Real.exp_pos _).le
    have hih := finset_shifted_gaussian_le_prod_theta3Exp L' c' y' (fun i => hy i.succ) hτ E'
    exact le_trans hstep (mul_le_mul_of_nonneg_left hih (theta3Exp_pos (mul_pos hτ (hy 0))).le)

/-- Summability and infinite `s`-dimensional shifted Gaussian theta-series bound
for arbitrary real shift `c : Fin s → ℝ` and lower bounds `0 < y_under i ≤ y i`. -/
theorem tsum_shifted_gaussian_le_prod_theta3Exp {s : ℕ}
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y y_under : Fin s → ℝ) (hy_u : ∀ i, 0 < y_under i) (hle : ∀ i, y_under i ≤ y i)
    {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun m : Fin s → ℤ =>
      Real.exp (-Real.pi * τ * ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2)) ∧
    ∑' m : Fin s → ℤ,
      Real.exp (-Real.pi * τ * ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2) ≤
        ∏ i : Fin s, theta3Exp (τ * y_under i) := by
  let f : (Fin s → ℤ) → ℝ := fun m =>
    Real.exp (-Real.pi * τ * ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2)
  have hfin : ∀ E : Finset (Fin s → ℤ), ∑ m ∈ E, f m ≤ ∏ i : Fin s, theta3Exp (τ * y_under i) :=
    fun E => by
      have hmono : ∑ m ∈ E, f m ≤
          ∑ m ∈ E, Real.exp (-Real.pi * τ * ∑ i : Fin s, y_under i * (upperTriShear L c m i) ^ 2) :=
        Finset.sum_le_sum fun m _ => Real.exp_le_exp.mpr <| by
          have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
            mul_le_mul_of_nonneg_right (hle i) (sq_nonneg (upperTriShear L c m i))
          have hpt : 0 ≤ Real.pi * τ := (mul_pos Real.pi_pos hτ).le
          nlinarith
      exact le_trans hmono (finset_shifted_gaussian_le_prod_theta3Exp L c y_under hy_u hτ E)
  have hsumm : Summable f := summable_of_sum_le (fun _ => (Real.exp_pos _).le) hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩

/-- Elementary polynomial-exponential peak bound:
for all `α > 0`, `β > 0`, and `q ≥ 0`,
`q ^ α * exp(-β * q) ≤ (α / (β * exp 1)) ^ α`. -/
theorem rpow_mul_exp_neg_le {α β q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : 0 ≤ q) :
    q ^ α * Real.exp (-β * q) ≤ (α / (β * Real.exp 1)) ^ α := by
  have hu : β * q / α ≤ Real.exp (β * q / α - 1) := by
    have := Real.add_one_le_exp (β * q / α - 1); linarith
  have hpow : (β * q / α) ^ α ≤ Real.exp (β * q - α) := by
    have h1 := Real.rpow_le_rpow (by positivity) hu hα.le
    rw [← Real.exp_mul] at h1
    have heq : (β * q / α - 1) * α = β * q - α := by field_simp [hα.ne']
    rwa [heq] at h1
  have hsplit : Real.exp (β * q - α) = Real.exp (β * q) * (Real.exp 1) ^ (-α) := by
    rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_mul, one_mul]
  rw [hsplit] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hα.le hβ.le) α) (Real.exp_pos (-β * q)).le)
  have hlhs : (β * q / α) ^ α * ((α / β) ^ α * Real.exp (-β * q)) = q ^ α * Real.exp (-β * q) := by
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have hc : β * q / α * (α / β) = q := by field_simp [hα.ne', hβ.ne']
    rw [hc]
  have hrhs : Real.exp (β * q) * (Real.exp 1) ^ (-α) * ((α / β) ^ α * Real.exp (-β * q)) =
      (α / (β * Real.exp 1)) ^ α := by
    have hcan : Real.exp (β * q) * Real.exp (-β * q) = 1 := by
      rw [← Real.exp_add]; simp
    have hrew : (α / (β * Real.exp 1)) ^ α = (α / β) ^ α * (Real.exp 1) ^ (-α) := by
      rw [show α / (β * Real.exp 1) = (α / β) * (Real.exp 1)⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (Real.exp_pos 1).le, Real.rpow_neg (Real.exp_pos 1).le]
    rw [hrew]
    calc
      Real.exp (β * q) * (Real.exp 1) ^ (-α) * ((α / β) ^ α * Real.exp (-β * q))
          = (Real.exp (β * q) * Real.exp (-β * q)) * ((α / β) ^ α * (Real.exp 1) ^ (-α)) := by ring
      _ = (α / β) ^ α * (Real.exp 1) ^ (-α) := by rw [hcan, one_mul]
  linarith

/-- Full `s`-dimensional **`thm22_tail` assembly**: splitting
`exp(-π q) = exp(-τ₁ π q) * exp(-τ₂ π q) * exp(-τ₃ π q)` (`τ₁ + τ₂ + τ₃ = 1`, `τ₁, τ₂, τ₃ > 0`),
for any nonnegative weight `w : (Fin s → ℤ) → ℝ` with `λ_min * w m ≤ q m` (`λ_min > 0`)
and any `d_m ≥ 1`, `R ≥ 0`, arbitrary real shift `c : Fin s → ℝ`:

  `∑'_{q(m) > R²} w(m)^{d_m / 2} * exp(-π q(m))`
  `≤ (λ_min⁻¹)^{d_m / 2} * (d_m / (2 τ₂ π e))^{d_m / 2} * exp(-τ₁ π R²) * ∏_i θ₃(e^{-π τ₃ y_under i})`. -/
theorem thm22_tail_bound {s : ℕ}
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y y_under : Fin s → ℝ) (hy_u : ∀ i, 0 < y_under i) (hle : ∀ i, y_under i ≤ y i)
    (w : (Fin s → ℤ) → ℝ) (hw_nn : ∀ m, 0 ≤ w m)
    {lam_min : ℝ} (hlam : 0 < lam_min)
    (hw_le : ∀ m, lam_min * w m ≤ ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2)
    {d_m : ℕ} (hdm : 1 ≤ d_m)
    {τ₁ τ₂ τ₃ R : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    (hτsum : τ₁ + τ₂ + τ₃ = 1) (hR : 0 ≤ R) :
    let q : (Fin s → ℤ) → ℝ := fun m => ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2
    let tailTerm : (Fin s → ℤ) → ℝ :=
      fun m => if R ^ 2 < q m then (w m) ^ ((d_m : ℝ) / 2) * Real.exp (-Real.pi * q m) else 0
    let C_peak : ℝ :=
      lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
      ((d_m : ℝ) / (2 * τ₂ * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) *
      Real.exp (-τ₁ * Real.pi * R ^ 2)
    Summable tailTerm ∧
    ∑' m : Fin s → ℤ, tailTerm m ≤ C_peak * ∏ i : Fin s, theta3Exp (τ₃ * y_under i) := by
  intro q tailTerm C_peak
  have hα_pos : 0 < (d_m : ℝ) / 2 := by have : (0 : ℝ) < d_m := Nat.cast_pos.mpr hdm; positivity
  have hβ_pos : 0 < τ₂ * Real.pi := mul_pos hτ₂ Real.pi_pos
  have hC_nn : 0 ≤ C_peak := by positivity
  have hpw : ∀ m : Fin s → ℤ,
      tailTerm m ≤ C_peak * Real.exp (-Real.pi * τ₃ * q m) := fun m => by
    dsimp only [tailTerm]
    by_cases hgt : R ^ 2 < q m
    · simp only [hgt, ↓reduceIte]
      have hqm_nn : 0 ≤ q m := le_trans (sq_nonneg R) hgt.le
      have hw_q : w m ≤ lam_min⁻¹ * q m := by
        have := hw_le m; rw [inv_mul_eq_div, le_div_iff₀ hlam]; linarith
      have hw_pow : (w m) ^ ((d_m : ℝ) / 2) ≤
          lam_min⁻¹ ^ ((d_m : ℝ) / 2) * (q m) ^ ((d_m : ℝ) / 2) := by
        rw [← Real.mul_rpow (inv_nonneg.mpr hlam.le) hqm_nn]
        exact Real.rpow_le_rpow (hw_nn m) hw_q hα_pos.le
      have hexp_split : Real.exp (-Real.pi * q m) =
          Real.exp (-τ₁ * Real.pi * q m) * Real.exp (-(τ₂ * Real.pi) * q m) *
          Real.exp (-Real.pi * τ₃ * q m) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        calc
          -Real.pi * q m = -(τ₁ + τ₂ + τ₃) * Real.pi * q m := by rw [hτsum]; ring
          _ = -τ₁ * Real.pi * q m + -(τ₂ * Real.pi) * q m + -Real.pi * τ₃ * q m := by ring
      have htail1 : Real.exp (-τ₁ * Real.pi * q m) ≤ Real.exp (-τ₁ * Real.pi * R ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_pos hτ₁ Real.pi_pos])
      have hpeak := rpow_mul_exp_neg_le hα_pos hβ_pos hqm_nn
      have hpeak_eq : (d_m : ℝ) / 2 / (τ₂ * Real.pi * Real.exp 1) =
          (d_m : ℝ) / (2 * τ₂ * Real.pi * Real.exp 1) := by ring
      rw [hpeak_eq] at hpeak
      rw [hexp_split]
      calc
        (w m) ^ ((d_m : ℝ) / 2) *
            (Real.exp (-τ₁ * Real.pi * q m) * Real.exp (-(τ₂ * Real.pi) * q m) *
              Real.exp (-Real.pi * τ₃ * q m))
            ≤ (lam_min⁻¹ ^ ((d_m : ℝ) / 2) * (q m) ^ ((d_m : ℝ) / 2)) *
              (Real.exp (-τ₁ * Real.pi * R ^ 2) * Real.exp (-(τ₂ * Real.pi) * q m) *
                Real.exp (-Real.pi * τ₃ * q m)) :=
              mul_le_mul hw_pow
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right htail1 (Real.exp_pos _).le)
                  (Real.exp_pos _).le)
                (by positivity) (by positivity)
        _ = lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
              ((q m) ^ ((d_m : ℝ) / 2) * Real.exp (-(τ₂ * Real.pi) * q m)) *
              Real.exp (-τ₁ * Real.pi * R ^ 2) * Real.exp (-Real.pi * τ₃ * q m) := by ring
        _ ≤ lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
              ((d_m : ℝ) / (2 * τ₂ * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) *
              Real.exp (-τ₁ * Real.pi * R ^ 2) * Real.exp (-Real.pi * τ₃ * q m) := by
              have hmid' : lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
                  ((q m) ^ ((d_m : ℝ) / 2) * Real.exp (-(τ₂ * Real.pi) * q m)) ≤
                  lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
                  ((d_m : ℝ) / (2 * τ₂ * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hpeak
                  (Real.rpow_nonneg (inv_nonneg.mpr hlam.le) ((d_m : ℝ) / 2))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hmid' (Real.exp_pos _).le) (Real.exp_pos _).le
    · simp only [hgt, ↓reduceIte]; positivity
  have htail_nn : ∀ m, 0 ≤ tailTerm m := fun m => by
    dsimp only [tailTerm]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hw_nn m) _) (Real.exp_pos _).le
    · exact le_rfl
  obtain ⟨hsumm_g, htsum_g⟩ := tsum_shifted_gaussian_le_prod_theta3Exp L c y y_under hy_u hle hτ₃
  have hsumm_t : Summable tailTerm :=
    Summable.of_nonneg_of_le htail_nn hpw (hsumm_g.mul_left C_peak)
  refine ⟨hsumm_t, ?_⟩
  calc
    ∑' m : Fin s → ℤ, tailTerm m
        ≤ ∑' m : Fin s → ℤ, C_peak * Real.exp (-Real.pi * τ₃ * q m) :=
          hsumm_t.tsum_le_tsum hpw (hsumm_g.mul_left C_peak)
    _ = C_peak * ∑' m : Fin s → ℤ, Real.exp (-Real.pi * τ₃ * q m) := tsum_mul_left
    _ ≤ C_peak * ∏ i : Fin s, theta3Exp (τ₃ * y_under i) :=
        mul_le_mul_of_nonneg_left htsum_g hC_nn

/-- HKZ-block specialization of `thm22_tail_bound` composing with double Jacobi
duality (`theta3Exp_hkz_factor`) and Theorem 1.3 (`prod_sqrt_ratio_le_hkz`). -/
theorem thm22_tail_hkz_block {s : ℕ} (hs : 1 ≤ s) {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hs⟩)
    (hH : IsPrefixDomHermite γ 1 y)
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
      (γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ₃ * Y_under)) ^ s := by
  intro q tailTerm
  obtain ⟨hsumm, hmain⟩ := thm22_tail_bound L c y y hy (fun _ => le_rfl) w hw_nn hlam hw_le
    hdm hτ₁ hτ₂ hτ₃ hτsum hR
  refine ⟨hsumm, ?_⟩
  have hprod_le : ∏ i : Fin s, theta3Exp (τ₃ * y i) ≤
      (γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ₃ * Y_under)) ^ s := by
    calc
      ∏ i : Fin s, theta3Exp (τ₃ * y i)
          ≤ ∏ i : Fin s, (Real.sqrt (Y_under / min (y i) Y_under) * theta3Exp (τ₃ * Y_under)) :=
            real_prod_le_prod (fun i _ => (theta3Exp_pos (mul_pos hτ₃ (hy i))).le)
              (fun i _ => theta3Exp_hkz_factor hτ₃ (hy i) hY)
      _ = (∏ i : Fin s, Real.sqrt (Y_under / min (y i) Y_under)) * (theta3Exp (τ₃ * Y_under)) ^ s := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ ≤ (γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ₃ * Y_under)) ^ s :=
            mul_le_mul_of_nonneg_right (prod_sqrt_ratio_le_hkz hγ hs y hy Y_under hY hY0 hH)
              (pow_nonneg (theta3Exp_pos (mul_pos hτ₃ hY)).le _)
  calc
    ∑' m : Fin s → ℤ, tailTerm m
        ≤ (lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
            ((d_m : ℝ) / (2 * τ₂ * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) *
            Real.exp (-τ₁ * Real.pi * R ^ 2)) * ∏ i : Fin s, theta3Exp (τ₃ * y i) := hmain
    _ ≤ (lam_min⁻¹ ^ ((d_m : ℝ) / 2) *
            ((d_m : ℝ) / (2 * τ₂ * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) *
            Real.exp (-τ₁ * Real.pi * R ^ 2)) *
          ((γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ₃ * Y_under)) ^ s) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = _ := by ring

/-- Canonical `(τ₁, τ₂, τ₃) = (0.9, 0.05, 0.05)` specialization of `thm22_tail_hkz_block`
with `d_m ≤ 4` (using the exact proved constant `32 = 2^5`, since `(4 / (0.1 π e))² ≈ 21.94 > 16`). -/
theorem thm22_tail_hkz_canonical {s : ℕ} (hs : 1 ≤ s) {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hs⟩)
    (hH : IsPrefixDomHermite γ 1 y)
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
      (γ s) ^ ((s : ℝ) / 2) * (theta3Exp ((1 / 20 : ℝ) * Y_under)) ^ s := by
  intro q tailTerm
  obtain ⟨hsumm, hmain⟩ := thm22_tail_hkz_block hs hγ L c y hy Y_under hY hY0 hH w hw_nn hlam
    hw_le hdm1 (τ₁ := 9 / 10) (τ₂ := 1 / 20) (τ₃ := 1 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hR
  refine ⟨hsumm, ?_⟩
  -- Prove `((d_m : ℝ) / (2 * (1/20) * π * e)) ^ (d_m / 2) ≤ 32` for `1 ≤ d_m ≤ 4`.
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hbase_le : (d_m : ℝ) / (2 * (1 / 20 : ℝ) * Real.pi * Real.exp 1) ≤ 5 := by
    have hden : (0.85 : ℝ) ≤ 2 * (1 / 20 : ℝ) * Real.pi * Real.exp 1 := by nlinarith
    have hdm_le : (d_m : ℝ) ≤ 4 := by exact_mod_cast hdm4
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpeak_le : ((d_m : ℝ) / (2 * (1 / 20 : ℝ) * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) ≤ 32 := by
    calc
      ((d_m : ℝ) / (2 * (1 / 20 : ℝ) * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2)
          ≤ (5 : ℝ) ^ ((d_m : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      _ ≤ (5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (d_m : ℝ) ≤ 4 := by exact_mod_cast hdm4
            linarith)
      _ = 25 := by norm_num
      _ ≤ 32 := by norm_num
  have hrest_nn : 0 ≤ lam_min⁻¹ ^ ((d_m : ℝ) / 2) * Real.exp (-(9 / 10 : ℝ) * Real.pi * R ^ 2) *
      (γ s) ^ ((s : ℝ) / 2) * (theta3Exp ((1 / 20 : ℝ) * Y_under)) ^ s := by
    have := hγ.pos s hs
    have := theta3Exp_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 20) hY)
    positivity
  calc
    ∑' m : Fin s → ℤ, tailTerm m
        ≤ ((d_m : ℝ) / (2 * (1 / 20 : ℝ) * Real.pi * Real.exp 1)) ^ ((d_m : ℝ) / 2) *
            (lam_min⁻¹ ^ ((d_m : ℝ) / 2) * Real.exp (-(9 / 10 : ℝ) * Real.pi * R ^ 2) *
              (γ s) ^ ((s : ℝ) / 2) * (theta3Exp ((1 / 20 : ℝ) * Y_under)) ^ s) := by
          linarith
    _ ≤ 32 * (lam_min⁻¹ ^ ((d_m : ℝ) / 2) * Real.exp (-(9 / 10 : ℝ) * Real.pi * R ^ 2) *
              (γ s) ^ ((s : ℝ) / 2) * (theta3Exp ((1 / 20 : ℝ) * Y_under)) ^ s) :=
        mul_le_mul_of_nonneg_right hpeak_le hrest_nn
    _ = _ := by ring

end HKZSp2s
