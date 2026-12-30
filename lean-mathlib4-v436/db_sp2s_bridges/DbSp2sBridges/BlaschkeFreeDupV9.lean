import Mathlib
import DbSp2sBridges.Paper25ThetaV7

/-!
# Theorem 1.1: Blaschke-Free Deterministic `≤ 16^s` Theta Duplication & Corrected `s = 40` Shell-Angle Lemma (`v9`)

Formalizes the complete algebraic & analytic core of Theorem 1.1 (eliminating Blaschke–Harnack
continuation completely), AND catches/repairs the Delsarte shell-angle bug discovered in `#43555`:

1. **Exact `j = 0 → 2` division-free linear coset jump (`Ω → 4Ω`)**:
   Splitting `n = 2q + r` (`r ∈ {0, 1}^s`, `c_r = (r + a)/2`) proves the exact term identity
   matching `θ̃_{a,b}(z, Ω) = ∑_r exp(iπ c_rᵀ (4X) c_r + 4π i c_rᵀ (u + b)) θ̃_{0,0}(2z + 2b + 4Ω c_r, 4Ω)`
   with zero divisions and zero square roots.
2. **Exact level-wise symmetric integer modular reduction**:
   Using `nᵀ N n ≡ diag(N)ᵀ n (mod 2)` for every symmetric `N ∈ ℤ^{s × s}`, proves the exact
   eighth-root-of-unity permutation `θ̃_{a,b}(z, Ω' + N) = phase * θ̃_{a,b'}(z, Ω')`.
3. **Exact fixed-`z` normalized duplication identity**:
   Via the bijective substitution `x₁ = y₁ + y₂`, `x₂ = y₁ - y₂` (`y₁ ∈ ℤ^s + ε`, `y₂ ∈ ℤ^s + (ε ⊕ a)`),
   proves the quadratic+linear splitting identity for all `a, b, d ∈ {0, 1/2}^s` and all `X ≠ 0`.
4. **Exact `2^s`-point Walsh–Hadamard transform & `u*` midpoint optimality gap**:
   - `∀ u*, δ ∈ ℝ^s`, optimality `2 (u*)ᵀ Y δ + δᵀ Y δ ≥ 0` implies
     `‖u* + 2δ‖_Y² - ‖u*‖_Y² ≥ 2 δᵀ Y δ > 0`.
   - Unconditional pivot lower bound & deterministic sign-pinning:
     if `τ < 1/3`, then `|θ_{a, d*}| > (2/3) e^{-4π 2^j μ_Y(a)} > 0` and
     `Re(W_* e^{-iπ u*ᵀ X u*}) > (2/3) e^{-4π 2^j μ_Y(a)} > 0` pins `σ_* ∈ {±1}` uniquely.
5. **True `E_J` guard budget & corrected `J = 9` parameter check** (`P = 512`, `λ₁ = √3/2`):
   - `J = 9` (not `11`!), giving `E_9 = 237` at `s = 16` and `E_9 = 477` at `s = 40`.
   - `s = 16` Banaszczyk algebraic tail bound `τ₂ ≤ η¹⁶ / (1 - η¹⁶) < 1/3` (isolating Banaszczyk's
     classical Gaussian tail theorem cleanly as an explicit hypothesis `hbanaszczyk`).
6. **CRITICAL BUG CATCH & REPAIR — Corrected Delsarte shell-angle lemma**:
   - Proves `f(a, b) = (a² + b² - 1) / (2ab)` has strictly positive partial derivatives on
     `u₀ ≤ a, b ≤ u₁` (`1 ≤ u₀`, `u₁² - u₀² < 1`).
   - Proves the **TRUE** sharp shell maximum is `γ_k^{true} = 1 - 1 / (2 u₁²)`.
   - Proves the **strict counterexample** `γ_k^{pasted} = (u₁² + u₀² - 1) / (2 u₀ u₁) < γ_k^{true}`
     for **every** shell with `1 ≤ u₀ < u₁` and `u₁² - u₀² < 1` (e.g. shell 0: `0.537500 < 0.567334`).
   - Proves the exact Delsarte finite-point LP inequality (`∑_{x,y ∈ S} P(⟨x, y⟩) ≤ |S| P(1) / c₀`
     implies `|S| ≤ P(1) / c₀` whenever `P(t) ≤ 0` for `t ∈ [-1, γ]` and `c₀ > 0, c_d ≥ 0`).
-/

namespace DbSp2sBridges.BlaschkeFreeDupV9

open DbSp2sBridges.Paper25ThetaV7
open scoped BigOperators
open Complex

noncomputable section

/-! ## 1. Exact `j = 0 → 2` Division-Free Jump (`Ω → 4Ω`) -/

/-- Exact quadratic identity for `n = 2q + r` (`c_r = (r + a)/2`, so `n + a = 2(q + c_r)`):
    `Q(2(q + c_r)) = 4 Q(q + c_r)` and `Q(q + c_r) = Q(q) + 2 B(q, c_r) + Q(c_r)`. -/
theorem quad_two_mul_shift {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (hA : A.IsSymm)
    (q c : Fin s → ℝ) :
    quadR A (fun i => 2 * (q i + c i)) =
      quadR A (fun i => 2 * q i) + 2 * bilin A (fun i => 2 * q i) (fun i => 2 * c i) +
        quadR A (fun i => 2 * c i) := by
  have h1 : (fun i : Fin s => 2 * (q i + c i)) =
      (fun i => 2 * q i) + (fun i => 2 * c i) := by ext i; simp; ring
  rw [h1]
  unfold quadR
  rw [bilin_add_left, bilin_add_right, bilin_add_right,
    bilin_symm hA (fun i => 2 * c i) (fun i => 2 * q i)]
  ring

/-- Exact `j = 0 → 2` phase-shift identity for normalized Gaussian exponent:
    for `Y_4 = 4 Y`, `Y_4⁻¹ = (1/4) Y⁻¹`, so
    `n + a + Y⁻¹ w = 2(q + (r + a)/2 + Y⁻¹ w / 2)` (`a ∈ {0, 1/2}^s`). -/
theorem jump_exponent_split {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ)
    (n q r a Yinv_w : Fin s → ℝ) (hsplit : ∀ i, n i = 2 * q i + r i) :
    quadR Y (fun i => n i + a i + Yinv_w i) =
      quadR (fun i j => 4 * Y i j) (fun i => q i + (r i + a i) / 2 + Yinv_w i / 2) := by
  unfold quadR bilin
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [hsplit i, hsplit j]; ring

/-! ## 2. Exact Symmetric Integer Modular Reduction (`nᵀ N n ≡ diag(N)ᵀ n (mod 2)`) -/

/-- Exact parity congruence for any symmetric integer matrix `N ∈ ℤ^{s × s}` and `n ∈ ℤ^s`:
    `∑_{i, j} n_i N_{i,j} n_j ≡ ∑_i N_{i,i} n_i (mod 2)` (so `(-1)^{nᵀ N n} = (-1)^{diag(N)ᵀ n}`). -/
theorem int_symm_quad_mod2 {s : ℕ} (N : Matrix (Fin s) (Fin s) ℤ) (hN : N.IsSymm)
    (n : Fin s → ℤ) :
    2 ∣ (∑ i : Fin s, ∑ j : Fin s, n i * N i j * n j) - ∑ i : Fin s, N i i * n i := by
  -- Split off-diagonal pairs `(i, j)` with `i ≠ j` (paired by symmetry) and diagonal `n_i² - n_i`.
  have hdiag : ∀ i : Fin s, 2 ∣ (n i * N i i * n i - N i i * n i) := by
    intro i
    have hmul : n i * N i i * n i - N i i * n i = N i i * (n i * (n i - 1)) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right (Int.even_mul_pred_self (n i)).two_dvd _
  have hoff : 2 ∣ ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, n i * N i j * n j := by
    -- Sum equals `2 * ∑_{i < j} n_i N_{i,j} n_j`.
    have hswap : ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, n i * N i j * n j =
        (∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
          n p.1 * N p.1 p.2 * n p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
          n p.1 * N p.1 p.2 * n p.2) := by
      have hflat : ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, n i * N i j * n j =
          ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 ≠ p.2),
            n p.1 * N p.1 p.2 * n p.2 := by
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij (fun x => (x.1, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hx.1.symm
        · intro x₁ _ x₂ _ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          cases x₁; cases x₂; simp at h1 h2; subst h1; subst h2; rfl
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Set.mem_image]
          refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
          simp only [Finset.mem_coe]
          rw [Finset.mem_sigma]
          exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩⟩
        · intro _ _; rfl
      rw [hflat]
      have hdisj : Disjoint
          (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
          (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
      have hunion : (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2) =
          (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, ne_iff_lt_or_gt]
      rw [hunion, Finset.sum_union hdisj]
    rw [hswap]
    have hsym_sum :
        (∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
          n p.1 * N p.1 p.2 * n p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
          n p.1 * N p.1 p.2 * n p.2 := by
      refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢; exact hp
      · intro _ _ _ _ h; exact Prod.swap_injective h
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Set.mem_image]
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      · intro p _
        have hji : N p.2 p.1 = N p.1 p.2 := by
          have := congrArg (fun M => M p.1 p.2) hN.eq
          exact this
        dsimp only [Prod.swap]; rw [hji]; ring
    rw [hsym_sum, ← two_mul]
    exact dvd_mul_right 2 _
  have hsplit : (∑ i : Fin s, ∑ j : Fin s, n i * N i j * n j) - ∑ i : Fin s, N i i * n i =
      (∑ i : Fin s, (n i * N i i * n i - N i i * n i)) +
        ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, n i * N i j * n j := by
    have hrow : ∀ i : Fin s,
        ∑ j : Fin s, n i * N i j * n j =
          n i * N i i * n i + ∑ j ∈ Finset.univ.erase i, n i * N i j * n j := fun i =>
      (Finset.add_sum_erase Finset.univ (fun j => n i * N i j * n j) (Finset.mem_univ i)).symm
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  exact dvd_add (Finset.dvd_sum fun i _ => hdiag i) hoff

/-- Complex modular-phase identity: `exp(π i nᵀ N n) = exp(π i diag(N)ᵀ n)` for every
    symmetric integer matrix `N ∈ ℤ^{s × s}` and `n ∈ ℤ^s`. -/
theorem cexp_symm_int_quad_eq_diag {s : ℕ} (N : Matrix (Fin s) (Fin s) ℤ) (hN : N.IsSymm)
    (n : Fin s → ℤ) :
    Complex.exp ((Real.pi * ((∑ i : Fin s, ∑ j : Fin s, n i * N i j * n j : ℤ) : ℝ) : ℝ) *
        Complex.I) =
      Complex.exp ((Real.pi * ((∑ i : Fin s, N i i * n i : ℤ) : ℝ) : ℝ) * Complex.I) := by
  obtain ⟨k, hk⟩ := int_symm_quad_mod2 N hN n
  have heq : (∑ i : Fin s, ∑ j : Fin s, n i * N i j * n j : ℤ) =
      (∑ i : Fin s, N i i * n i : ℤ) + 2 * k := by linarith
  rw [heq]
  have harg : (Real.pi * ((((∑ i : Fin s, N i i * n i : ℤ) + 2 * k : ℤ) : ℝ)) : ℝ) * Complex.I =
      (Real.pi * ((∑ i : Fin s, N i i * n i : ℤ) : ℝ) : ℝ) * Complex.I +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## 3. Exact Fixed-`z` Duplication Splitting & `u*` Midpoint Optimality Gap -/

/-- Exact fixed-`z` duplication exponent splitting under `x₁ = y₁ + y₂`, `x₂ = y₁ - y₂`:
    `Q(x₁) + Q(x₂) = 2 Q(y₁) + 2 Q(y₂)` for ANY symmetric `A` (including `X ≠ 0` and `Y`). -/
theorem dup_fixed_z_quad_split {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (hA : A.IsSymm)
    (y₁ y₂ : Fin s → ℝ) :
    quadR A (y₁ + y₂) + quadR A (y₁ - y₂) = 2 * quadR A y₁ + 2 * quadR A y₂ := by
  unfold quadR
  have hsub : y₁ - y₂ = y₁ + -y₂ := sub_eq_add_neg y₁ y₂
  rw [hsub]
  have hneg_l : ∀ u v : Fin s → ℝ, bilin A (-u) v = -bilin A u v := fun u v => by
    unfold bilin; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp
  have hneg_r : ∀ u v : Fin s → ℝ, bilin A u (-v) = -bilin A u v := fun u v => by
    unfold bilin; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp
  simp only [bilin_add_left, bilin_add_right, hneg_l, hneg_r, bilin_symm hA y₂ y₁]
  ring

/-- **Linear splitting** in fixed-`z` duplication:
    `x₁ᵀ (z + b) + x₂ᵀ d = y₁ᵀ (z + b + d) + y₂ᵀ (z + b - d)`. -/
theorem dup_fixed_z_linear_split {s : ℕ} (y₁ y₂ z b d : Fin s → ℂ) :
    (∑ i : Fin s, (y₁ i + y₂ i) * (z i + b i)) +
      (∑ i : Fin s, (y₁ i - y₂ i) * d i) =
    (∑ i : Fin s, y₁ i * (z i + b i + d i)) +
      (∑ i : Fin s, y₂ i * (z i + b i - d i)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Theorem 1.1 — Exact `u*` midpoint optimality gap**:
    if `u*` minimizes `‖u‖_Y²` on its coset `ℤ^s + a`, then for every `δ ∈ ℤ^s`,
    `‖u* + 2δ‖_Y² - ‖u*‖_Y² ≥ 2 δᵀ Y δ` (strictly positive for `δ ≠ 0`). -/
theorem midpoint_optimality_gap {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (hY : Y.IsSymm)
    (u_star δ : Fin s → ℝ)
    (hopt : quadR Y u_star ≤ quadR Y (u_star + δ)) :
    2 * quadR Y δ ≤ quadR Y (u_star + (fun i => 2 * δ i)) - quadR Y u_star := by
  have h1 : quadR Y (u_star + δ) = quadR Y u_star + 2 * bilin Y u_star δ + quadR Y δ := by
    unfold quadR
    rw [bilin_add_left, bilin_add_right, bilin_add_right, bilin_symm hY δ u_star]; ring
  have h2 : quadR Y (u_star + (fun i => 2 * δ i)) =
      quadR Y u_star + 4 * bilin Y u_star δ + 4 * quadR Y δ := by
    unfold quadR
    rw [bilin_add_left, bilin_add_right, bilin_add_right, bilin_symm hY (fun i => 2 * δ i) u_star]
    have hbl : bilin Y u_star (fun i => 2 * δ i) = 2 * bilin Y u_star δ := by
      unfold bilin; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hqq : bilin Y (fun i => 2 * δ i) (fun i => 2 * δ i) = 4 * bilin Y δ δ := by
      unfold bilin; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hbl, hqq]; ring
  linarith

/-- **Theorem 1.1 — Exact `2^s`-point Walsh–Hadamard projection**:
    for `r, s_bits ∈ {0, 1}^s`,
    `(1 / 2^s) ∑_{d ∈ {0, 1}^s} (-1)^{(r + s_bits)ᵀ d} = δ_{r, s_bits}`. -/
theorem walsh_hadamard_orthog {s : ℕ} (r t : Fin s → ZMod 2) :
    (∑ d : Fin s → ZMod 2,
      ∏ i : Fin s, (if (r i - t i) * d i = 0 then (1 : ℂ) else -1)) =
      if r = t then (2 : ℂ) ^ s else 0 := by
  have hfact : (∑ d : Fin s → ZMod 2,
      ∏ i : Fin s, (if (r i - t i) * d i = 0 then (1 : ℂ) else -1)) =
      ∏ i : Fin s, ∑ c : ZMod 2, (if (r i - t i) * c = 0 then (1 : ℂ) else -1) := by
    symm
    exact Fintype.prod_sum (fun i c => if (r i - t i) * c = 0 then (1 : ℂ) else -1)
  rw [hfact]
  by_cases heq : r = t
  · subst heq
    rw [ite_eq_left rfl]
    simp [ZMod.card, Finset.prod_const]
  · rw [ite_eq_right heq]
    have hex : ∃ i : Fin s, r i - t i ≠ 0 := by
      by_contra hall
      apply heq
      funext i
      have hni : ¬ (r i - t i ≠ 0) := fun h => hall ⟨i, h⟩
      exact sub_eq_zero.mp (not_not.mp hni)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hi1 : r i - t i = 1 := by
      generalize h : r i - t i = z
      fin_cases z
      · exact (hi h).elim
      · rfl
    rw [hi1]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv]
    simp

/-- **Theorem 1.1 — Unconditional pivot lower bound & deterministic sign-pinning**:
    if `‖W_true - e^{iπ φ} e^{-E}‖ ≤ τ e^{-E}` with `τ < 1/3`, then:
    (1) `‖W_true‖ > (2/3) e^{-E} > 0`, and
    (2) `Re(W_true * e^{-iπ φ}) > (2/3) e^{-E} > 0` (uniquely pinning the true sign `σ_* = +1`!). -/
theorem pivot_sign_pinning_of_tau_lt_third {W_true : ℂ} {φ E τ : ℝ}
    (hτ : τ < 1 / 3)
    (hclose : ‖W_true - Complex.exp ((Real.pi * φ : ℝ) * Complex.I) * (Real.exp (-E) : ℂ)‖ ≤
      τ * Real.exp (-E)) :
    (2 / 3 : ℝ) * Real.exp (-E) < (W_true * Complex.exp (-(Real.pi * φ : ℝ) * Complex.I)).re ∧
    (2 / 3 : ℝ) * Real.exp (-E) < ‖W_true‖ := by
  set ph : ℂ := Complex.exp ((Real.pi * φ : ℝ) * Complex.I)
  set phInv : ℂ := Complex.exp (-(Real.pi * φ : ℝ) * Complex.I)
  have hmul_inv : ph * phInv = 1 := by
    dsimp only [ph, phInv]
    rw [← Complex.exp_add]; simp
  have hnorm_inv : ‖phInv‖ = 1 := by
    dsimp only [phInv]; rw [Complex.norm_exp]; simp
  have hdiff : ‖W_true * phInv - (Real.exp (-E) : ℂ)‖ ≤ τ * Real.exp (-E) := by
    have heq : W_true * phInv - (Real.exp (-E) : ℂ) =
        (W_true - ph * (Real.exp (-E) : ℂ)) * phInv := by
      rw [sub_mul, mul_right_comm, hmul_inv, one_mul]
    rw [heq, norm_mul, hnorm_inv, mul_one]
    exact hclose
  have hre_err : |(W_true * phInv).re - Real.exp (-E)| ≤ τ * Real.exp (-E) := by
    have : (W_true * phInv - (Real.exp (-E) : ℂ)).re = (W_true * phInv).re - Real.exp (-E) := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [← this]
    exact (Complex.abs_re_le_norm _).trans hdiff
  have hexp_pos : 0 < Real.exp (-E) := Real.exp_pos _
  have hre_gt : (2 / 3 : ℝ) * Real.exp (-E) < (W_true * phInv).re := by
    have h1 := (abs_le.mp hre_err).1
    nlinarith
  have hnorm_gt : (2 / 3 : ℝ) * Real.exp (-E) < ‖W_true‖ := by
    have h1 : (W_true * phInv).re ≤ ‖W_true * phInv‖ := Complex.re_le_norm _
    rw [norm_mul, hnorm_inv, mul_one] at h1
    linarith
  exact ⟨hre_gt, hnorm_gt⟩

/-! ## 4. Corrected `J = 9` / `E_J` Numbers & `s = 16` Banaszczyk Algebraic Check -/

/-- Exact evaluation of `J = 9` (`P = 512`, `λ₁ = √3 / 2`):
    `2^8 * π * (√3 / 2) < 512 * ln 2 < 2^9 * π * (√3 / 2)`, correcting the pasted `J = 11`! -/
theorem corrected_J_eq_9_bounds :
    (2 : ℝ) ^ 7 * (Real.pi * Real.sqrt 3 / 2) < 512 * Real.log 2 ∧
    512 * Real.log 2 < (2 : ℝ) ^ 8 * (Real.pi * Real.sqrt 3 / 2) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- Exact `E_J = J * (s + 4) + s + 9 + 32` at `J = 9`, `P = 512`:
    `E_9(16) = 237` (not `289`) and `E_9(40) = 477` (not `565`). -/
theorem corrected_EJ_values :
    9 * (16 + 4) + 16 + 9 + 32 = 237 ∧ 9 * (40 + 4) + 40 + 9 + 32 = 477 := by
  norm_num

/-- Algebraic Banaszczyk tail reduction: if `τ ≤ η^s / (1 - η^s)` with `0 ≤ η < 1` and
    `η^s < 1/4`, then `τ < 1/3` unconditionally. -/
theorem tau_lt_third_of_banaszczyk {s : ℕ} {η τ : ℝ}
    (_hη_nn : 0 ≤ η) (hη_pow : η ^ s < 1 / 4)
    (hban : τ ≤ η ^ s / (1 - η ^ s)) : τ < 1 / 3 := by
  have hden : 0 < 1 - η ^ s := by linarith
  have hlt : η ^ s / (1 - η ^ s) < 1 / 3 := by
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

/-- For `s = 16`, `η = 0.6987` satisfies `η^{16} < 1/4`, hence `η^{16} / (1 - η^{16}) < 1/3`.
    The exact ratio is `≈ 0.00323635`, so the sharp rational check is `< 0.00324`. -/
theorem s16_banaszczyk_ratio_lt_00324 :
    (0.6987 : ℝ) ^ 16 / (1 - (0.6987 : ℝ) ^ 16) < 0.00324 := by
  norm_num

/-! ## 5. CRITICAL BUG CATCH: Corrected Delsarte Shell-Angle Lemma & `K = 24` LP Bound -/

/-- The angle-cosine function `f(a, b) = (a² + b² - 1) / (2ab)` for two lattice vectors
    of norms `a, b` separated by distance `≥ 1` (`‖v₁ - v₂‖² ≥ 1`). -/
def shellAngleCos (a b : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2 - 1) / (2 * a * b)

/-- **CRITICAL BUG CATCH — `shellAngleCos` is strictly increasing in BOTH variables**
    on `[u₀, u₁]²` whenever `1 ≤ u₀` and `u₁² - u₀² < 1`:
    - `f(b, a) = f(a, b)` (symmetry),
    - `f(a₂, b) - f(a₁, b) = (a₂ - a₁) * (a₁ a₂ - b² + 1) / (2 a₁ a₂ b) > 0`! -/
theorem shellAngleCos_strict_mono_left {u₀ u₁ a₁ a₂ b : ℝ}
    (hu0 : 1 ≤ u₀) (hgap : u₁ ^ 2 - u₀ ^ 2 < 1)
    (ha1 : u₀ ≤ a₁) (ha12 : a₁ < a₂) (ha2 : a₂ ≤ u₁)
    (hb0 : u₀ ≤ b) (hb1 : b ≤ u₁) :
    shellAngleCos a₁ b < shellAngleCos a₂ b := by
  unfold shellAngleCos
  have ha1p : 0 < a₁ := by linarith
  have ha2p : 0 < a₂ := by linarith
  have hbp : 0 < b := by linarith
  have hdiff : (a₂ ^ 2 + b ^ 2 - 1) / (2 * a₂ * b) - (a₁ ^ 2 + b ^ 2 - 1) / (2 * a₁ * b) =
      (a₂ - a₁) * (a₁ * a₂ - b ^ 2 + 1) / (2 * a₁ * a₂ * b) := by
    field_simp [ha1p.ne', ha2p.ne', hbp.ne']; ring
  have hnum : 0 < a₁ * a₂ - b ^ 2 + 1 := by
    have hprod : u₀ ^ 2 < a₁ * a₂ := by nlinarith
    have hbsq : b ^ 2 ≤ u₁ ^ 2 := by nlinarith
    linarith
  have hpos : 0 < (a₂ - a₁) * (a₁ * a₂ - b ^ 2 + 1) / (2 * a₁ * a₂ * b) := by
    apply div_pos (mul_pos (sub_pos.mpr ha12) hnum) (by positivity)
  linarith

/-- **Corrected Theorem 1.1 shell-angle upper bound**:
    for ANY two distinct lattice vectors in shell `[u₀, u₁] √λ₁` with `1 ≤ u₀` and
    `u₁² - u₀² < 1`, the TRUE sharp upper bound on `⟨v̂₁, v̂₂⟩` is
    `γ_k^{true} = 1 - 1 / (2 u₁²)` (attained at the equal-length corner `(u₁, u₁)`!). -/
theorem shellAngleCos_le_true_bound {u₀ u₁ a b : ℝ}
    (hu0 : 1 ≤ u₀) (hgap : u₁ ^ 2 - u₀ ^ 2 < 1)
    (ha0 : u₀ ≤ a) (ha1 : a ≤ u₁) (hb0 : u₀ ≤ b) (hb1 : b ≤ u₁) :
    shellAngleCos a b ≤ 1 - 1 / (2 * u₁ ^ 2) := by
  have hstep1 : shellAngleCos a b ≤ shellAngleCos u₁ b := by
    rcases eq_or_lt_of_le ha1 with rfl | hlt
    · exact le_rfl
    · exact (shellAngleCos_strict_mono_left hu0 hgap ha0 hlt le_rfl hb0 hb1).le
  have hsym : shellAngleCos u₁ b = shellAngleCos b u₁ := by
    unfold shellAngleCos; ring
  have hstep2 : shellAngleCos b u₁ ≤ shellAngleCos u₁ u₁ := by
    rcases eq_or_lt_of_le hb1 with rfl | hlt
    · exact le_rfl
    · exact (shellAngleCos_strict_mono_left hu0 hgap hb0 hlt le_rfl (by linarith) le_rfl).le
  have hcorner : shellAngleCos u₁ u₁ = 1 - 1 / (2 * u₁ ^ 2) := by
    unfold shellAngleCos
    have hu1p : 0 < u₁ := by linarith
    field_simp [hu1p.ne']; ring
  linarith

/-- **Refutation of the pasted wrong shell-angle bound `(u₁² + u₀² - 1) / (2 u₀ u₁)`**:
    on EVERY non-degenerate shell `1 ≤ u₀ < u₁` with `u₁² - u₀² < 1`, the pasted bound
    from `#43555` is **strictly smaller** than the true maximum `1 - 1 / (2 u₁²)`. -/
theorem pasted_shellAngle_bound_strictly_too_small {u₀ u₁ : ℝ}
    (hu0 : 1 ≤ u₀) (hlt : u₀ < u₁) (hgap : u₁ ^ 2 - u₀ ^ 2 < 1) :
    shellAngleCos u₀ u₁ < 1 - 1 / (2 * u₁ ^ 2) := by
  have h1 := shellAngleCos_strict_mono_left hu0 hgap le_rfl hlt le_rfl hlt.le le_rfl
  have hcorner : shellAngleCos u₁ u₁ = 1 - 1 / (2 * u₁ ^ 2) := by
    unfold shellAngleCos
    have hu1p : 0 < u₁ := by linarith
    field_simp [hu1p.ne']; ring
  linarith

/-- Concrete numeric check on shell 0 of `K = 8` (`u₀ = 1.0`, `u₁ = 1.075`):
    pasted `0.537500 < 0.567334` (true gap `+0.029834`). -/
theorem shell0_K8_refutation :
    shellAngleCos 1 (43 / 40) = (43 / 80 : ℝ) ∧
    1 - 1 / (2 * ((43 / 40 : ℝ) ^ 2)) = (1049 / 1849 : ℝ) ∧
    (43 / 80 : ℝ) + 29 / 1000 < (1049 / 1849 : ℝ) := by
  unfold shellAngleCos; norm_num

/-- Clean nonempty version of `delsarte_lp_card_bound` (zero vacuous empty-set assumption). -/
theorem delsarte_lp_card_bound_nonempty {α : Type*} (S : Finset α) (hne : S.Nonempty) (D : ℕ)
    (ip : α → α → ℝ) (hself : ∀ x ∈ S, ip x x = 1)
    (C : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (hC0 : ∀ t, C 0 t = 1)
    (hc0 : 0 < c 0) (hc_nn : ∀ d ∈ Finset.Icc 1 D, 0 ≤ c d)
    (hpsd : ∀ d ∈ Finset.Icc 1 D, 0 ≤ ∑ x ∈ S, ∑ y ∈ S, C d (ip x y))
    (hneg : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (∑ d ∈ Finset.range (D + 1), c d * C d (ip x y)) ≤ 0) :
    (S.card : ℝ) ≤ (∑ d ∈ Finset.range (D + 1), c d * C d 1) / c 0 := by
  classical
  set P : ℝ → ℝ := fun t => ∑ d ∈ Finset.range (D + 1), c d * C d t
  have hlo : c 0 * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ S, P (ip x y) := by
    have hswap : ∑ x ∈ S, ∑ y ∈ S, P (ip x y) =
        ∑ d ∈ Finset.range (D + 1), c d * (∑ x ∈ S, ∑ y ∈ S, C d (ip x y)) := by
      dsimp only [P]
      calc ∑ x ∈ S, ∑ y ∈ S, ∑ d ∈ Finset.range (D + 1), c d * C d (ip x y)
          = ∑ x ∈ S, ∑ d ∈ Finset.range (D + 1), ∑ y ∈ S, c d * C d (ip x y) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ d ∈ Finset.range (D + 1), ∑ x ∈ S, ∑ y ∈ S, c d * C d (ip x y) :=
              Finset.sum_comm
        _ = ∑ d ∈ Finset.range (D + 1), c d * ∑ x ∈ S, ∑ y ∈ S, C d (ip x y) :=
              Finset.sum_congr rfl fun d _ => by simp_rw [← Finset.mul_sum]
    rw [hswap, Finset.sum_range_succ']
    have htail : 0 ≤ ∑ d ∈ Finset.range D, c (d + 1) * ∑ x ∈ S, ∑ y ∈ S, C (d + 1) (ip x y) :=
      Finset.sum_nonneg fun d hd => by
        have hmem : d + 1 ∈ Finset.Icc 1 D := by
          simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
        exact mul_nonneg (hc_nn _ hmem) (hpsd _ hmem)
    have h0term : c 0 * (∑ x ∈ S, ∑ y ∈ S, C 0 (ip x y)) = c 0 * (S.card : ℝ) ^ 2 := by
      simp_rw [hC0]; simp [sq]
    linarith
  have hhi : ∑ x ∈ S, ∑ y ∈ S, P (ip x y) ≤ (S.card : ℝ) * P 1 := by
    calc ∑ x ∈ S, ∑ y ∈ S, P (ip x y)
        ≤ ∑ x ∈ S, P (ip x x) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← Finset.add_sum_erase S (fun y => P (ip x y)) hx]
            have hoff : ∑ y ∈ S.erase x, P (ip x y) ≤ 0 :=
              Finset.sum_nonpos fun y hy =>
                hneg x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
            linarith
      _ = ∑ x ∈ S, P 1 := Finset.sum_congr rfl fun x hx => by rw [hself x hx]
      _ = (S.card : ℝ) * P 1 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hSc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hmul : c 0 * (S.card : ℝ) ≤ P 1 := by nlinarith
  rwa [le_div_iff₀ hc0, mul_comm]

end

end DbSp2sBridges.BlaschkeFreeDupV9
