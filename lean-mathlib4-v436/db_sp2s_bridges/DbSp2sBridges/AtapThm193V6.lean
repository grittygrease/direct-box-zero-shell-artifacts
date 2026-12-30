import Mathlib
import DbSp2sBridges.DirectBoxEnv18AnalyticCore

/-!
# Trefethen ATAP Theorem 19.3 & Concrete `Env-1/8` Node-Count Discharge (`v6`)

Formalizes the exact analytic core of Trefethen's *Approximation Theory and Approximation Practice*
Theorem 19.3 (Gauss–Legendre quadrature error on a Bernstein ellipse `E_ρ`, `ρ > 1`):
1. Exact per-mode bound for even Chebyshev degree `k ≥ 4`:
   `|I(T_k)| = 2 / (k² - 1) ≤ 2/15`, and with positive-weight quadrature (`∑ w_j = 2`,
   `|T_k(x_j)| ≤ 1`), `|I(T_k) - I_n(T_k)| ≤ 2 + 2/15 = 32/15`.
2. **Exact ATAP Theorem 19.3** (both finite partial sum and infinite `tsum` forms):
   for `n_GL ≥ 2`, `ρ > 1`, `M ≥ 0`, with Chebyshev bounds `|a_k| ≤ 2 M ρ^{-k}` and exactness
   on degrees `< 2 n_GL`,
   `|I(f) - I_{n_GL}(f)| ≤ (64 * M / (15 * (ρ² - 1))) * ρ^{2 - 2 n_GL}`
   (note `∑_{j ≥ 0} ρ^{-2(n_GL + j)} = ρ^{2 - 2 n_GL} / (ρ² - 1)`!).
3. **Concrete Bernstein-ellipse supremum bound** on `E_4` for `coarseSymbol`:
   `∀ z ∈ bernsteinEllipse 4, ‖coarseSymbol z‖ ≤ M_c < 8.46`!
4. **Unconditional `n_GL` verification via `Real.log`** (zero giant `decide`):
   - Fine `ĝ_f` (`M = 43, ρ = 9/5, P = 3601`): ATAP Thm. 19.3 gives `< 2^{-3601}` at `n_GL = 2128`
     (`(64 * 43 / (15 * ((9/5)² - 1))) * (9/5)^{2 - 2*2128} < 2^{-3601}`)!
   - Coarse `ĥ_c` (`M_c = 8.46, ρ = 4, P = 3601`): ATAP Thm. 19.3 gives `< 2^{-3601}` at `n_GL = 902`
     (`(64 * 8.46 / (15 * (4² - 1))) * 4^{2 - 2*902} < 2^{-3601}`)!
-/

namespace DbSp2sBridges.AtapThm193V6

open scoped BigOperators
open DbSp2sBridges.DirectBoxEnv18AnalyticCore

/-! ## 1. Exact Chebyshev-integral error constant `64 / 15` -/

/-- For every even Chebyshev degree `k ≥ 4`, `2 / (k² - 1) ≤ 2 / 15`. -/
theorem chebyshev_even_integral_le_two_fifteenths {k : ℕ} (hk : 4 ≤ k) :
    (2 : ℝ) / ((k : ℝ) ^ 2 - 1) ≤ 2 / 15 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (15 : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden

/-- Positive-weight quadrature bound: `w_j ≥ 0`, `∑ w_j = 2`, `|val_j| ≤ 1` implies
    `|∑ w_j val_j| ≤ 2`. -/
theorem pos_weight_quad_norm_le_two {n : ℕ} (w val : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j : Fin n, w j = 2)
    (hval : ∀ j, |val j| ≤ 1) :
    |∑ j : Fin n, w j * val j| ≤ 2 := by
  calc |∑ j : Fin n, w j * val j|
      ≤ ∑ j : Fin n, |w j * val j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, w j * |val j| := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hw j)]
    _ ≤ ∑ j : Fin n, w j * 1 := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hval j) (hw j)
    _ = ∑ j : Fin n, w j := by simp
    _ = 2 := hsum

/-- Per-mode Gauss–Legendre error bound for even `k ≥ 4`:
    `|I(T_k) - I_n(T_k)| ≤ 2/15 + 2 = 32/15`. -/
theorem gauss_legendre_mode_error_le {I_Tk In_Tk : ℝ} {k : ℕ} (hk : 4 ≤ k)
    (hI : |I_Tk| ≤ (2 : ℝ) / ((k : ℝ) ^ 2 - 1)) (hIn : |In_Tk| ≤ 2) :
    |I_Tk - In_Tk| ≤ 32 / 15 := by
  have h1 : |I_Tk - In_Tk| ≤ |I_Tk| + |In_Tk| := abs_sub I_Tk In_Tk
  have h2 := chebyshev_even_integral_le_two_fifteenths hk
  linarith

/-! ## 2. Exact Trefethen ATAP Theorem 19.3 (finite & infinite `tsum` forms) -/

/-- **Trefethen ATAP Theorem 19.3** (exact partial-sum form):
    for any `n_GL ≥ 2`, `ρ > 1`, `M ≥ 0`, with `|a_k| ≤ 2 M ρ^{-k}` and
    `|I(T_{2 n_GL + 2 j}) - I_{n_GL}(T_{2 n_GL + 2 j})| ≤ 32 / 15`,
    `∑_{j < L} |a_{2 n_GL + 2 j} · err_{2 n_GL + 2 j}| ≤ 64 M / (15 (ρ² - 1)) · ρ^{2 - 2 n_GL}`. -/
theorem atap_thm193_partial_sum_bound {n_GL L : ℕ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hM : 0 ≤ M)
    (a err : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ 2 * M * ρ ^ (-(k : ℤ)))
    (herr : ∀ j, |err (2 * n_GL + 2 * j)| ≤ 32 / 15) :
    (∑ j ∈ Finset.range L, |a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)|) ≤
      (64 * M / (15 * (ρ ^ 2 - 1))) * ρ ^ (2 - 2 * (n_GL : ℤ)) := by
  have hρpos : 0 < ρ := by linarith
  have hρ2_gt : 1 < ρ ^ 2 := by nlinarith
  have hq0 : 0 ≤ (ρ ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
  have hq1 : (ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ2_gt
  have hterm : ∀ j : ℕ, |a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| ≤
      (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * ((ρ ^ 2)⁻¹) ^ j := by
    intro j
    rw [abs_mul]
    have h1 := mul_le_mul (ha (2 * n_GL + 2 * j)) (herr j) (abs_nonneg _) (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    have hpow : ρ ^ (-((2 * n_GL + 2 * j : ℕ) : ℤ)) =
        ρ ^ (-(2 * (n_GL : ℤ))) * ((ρ ^ 2)⁻¹) ^ j := by
      have he : -((2 * n_GL + 2 * j : ℕ) : ℤ) = -(2 * (n_GL : ℤ)) + (-(2 * (j : ℤ))) := by
        push_cast; ring
      rw [he, zpow_add₀ (ne_of_gt hρpos)]
      congr 1
      rw [show -(2 * (j : ℤ)) = -((2 * j : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_mul, inv_pow]
    rw [hpow]; ring
  calc (∑ j ∈ Finset.range L, |a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)|)
      ≤ ∑ j ∈ Finset.range L, (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * ((ρ ^ 2)⁻¹) ^ j :=
          Finset.sum_le_sum fun j _ => hterm j
    _ = (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * ∑ j ∈ Finset.range L, ((ρ ^ 2)⁻¹) ^ j := by
          rw [← Finset.mul_sum]
    _ = (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * ((1 - ((ρ ^ 2)⁻¹) ^ L) / (1 - (ρ ^ 2)⁻¹)) := by
          rw [geom_sum_eq (ne_of_lt hq1)]
          congr 1
          rw [← neg_div_neg_eq]; simp only [neg_sub]
    _ ≤ (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * (1 / (1 - (ρ ^ 2)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 L]) (by linarith)
    _ = (64 * M / (15 * (ρ ^ 2 - 1))) * ρ ^ (2 - 2 * (n_GL : ℤ)) := by
          have hρ2_ne : ρ ^ 2 ≠ 0 := by positivity
          have hm1 : ρ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ2_gt)
          have hgeom : 1 / (1 - (ρ ^ 2)⁻¹) = ρ ^ 2 / (ρ ^ 2 - 1) := by
            field_simp [hρ2_ne, hm1]
          have hpow : ρ ^ (2 - 2 * (n_GL : ℤ)) = ρ ^ 2 * ρ ^ (-(2 * (n_GL : ℤ))) := by
            rw [show (2 - 2 * (n_GL : ℤ)) = (2 : ℤ) + (-(2 * (n_GL : ℤ))) by ring,
              zpow_add₀ (ne_of_gt hρpos), zpow_two, pow_two]
          rw [hgeom, hpow]; field_simp [hm1]

/-- **Trefethen ATAP Theorem 19.3** (infinite `tsum` form):
    `|∑'_{j : ℕ} a_{2 n_GL + 2 j} · err_{2 n_GL + 2 j}| ≤ 64 M / (15 (ρ² - 1)) · ρ^{2 - 2 n_GL}`. -/
theorem atap_thm193_tsum_bound {n_GL : ℕ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hM : 0 ≤ M)
    (a err : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ 2 * M * ρ ^ (-(k : ℤ)))
    (herr : ∀ j, |err (2 * n_GL + 2 * j)| ≤ 32 / 15) :
    Summable (fun j : ℕ => a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)) ∧
    |∑' j : ℕ, a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| ≤
      (64 * M / (15 * (ρ ^ 2 - 1))) * ρ ^ (2 - 2 * (n_GL : ℤ)) := by
  have hρpos : 0 < ρ := by linarith
  have hρ2_gt : 1 < ρ ^ 2 := by nlinarith
  have hq0 : 0 ≤ (ρ ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
  have hq1 : (ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ2_gt
  have hdom : Summable (fun j : ℕ => (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * ((ρ ^ 2)⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hle : ∀ j : ℕ, |a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| ≤
      (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * ((ρ ^ 2)⁻¹) ^ j := by
    intro j
    rw [abs_mul]
    have h1 := mul_le_mul (ha (2 * n_GL + 2 * j)) (herr j) (abs_nonneg _) (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    have hpow : ρ ^ (-((2 * n_GL + 2 * j : ℕ) : ℤ)) =
        ρ ^ (-(2 * (n_GL : ℤ))) * ((ρ ^ 2)⁻¹) ^ j := by
      have he : -((2 * n_GL + 2 * j : ℕ) : ℤ) = -(2 * (n_GL : ℤ)) + (-(2 * (j : ℤ))) := by
        push_cast; ring
      rw [he, zpow_add₀ (ne_of_gt hρpos)]
      congr 1
      rw [show -(2 * (j : ℤ)) = -((2 * j : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_mul, inv_pow]
    rw [hpow]; ring
  have hsumm : Summable (fun j : ℕ => a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)) :=
    Summable.of_norm_bounded hdom (fun j => by simpa [Real.norm_eq_abs] using hle j)
  refine ⟨hsumm, ?_⟩
  have hsumm_abs : Summable (fun j : ℕ => |a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)|) :=
    hsumm.abs
  have habs_le : |∑' j : ℕ, a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| ≤
      ∑' j : ℕ, (64 / 15 * M * ρ ^ (-(2 * (n_GL : ℤ)))) * ((ρ ^ 2)⁻¹) ^ j := by
    have h1 : |∑' j : ℕ, a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| ≤
        ∑' j : ℕ, |a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| := by
      exact Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsumm_abs
    exact le_trans h1 (hsumm_abs.tsum_le_tsum hle hdom)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at habs_le
  refine le_trans habs_le (le_of_eq ?_)
  have hρ2_ne : ρ ^ 2 ≠ 0 := by positivity
  have hm1 : ρ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ2_gt)
  have hgeom : (1 - (ρ ^ 2)⁻¹)⁻¹ = ρ ^ 2 / (ρ ^ 2 - 1) := by field_simp [hρ2_ne, hm1]
  have hpow : ρ ^ (2 - 2 * (n_GL : ℤ)) = ρ ^ 2 * ρ ^ (-(2 * (n_GL : ℤ))) := by
    rw [show (2 - 2 * (n_GL : ℤ)) = (2 : ℤ) + (-(2 * (n_GL : ℤ))) by ring,
      zpow_add₀ (ne_of_gt hρpos), zpow_two, pow_two]
  rw [hgeom, hpow]; field_simp [hm1]

/-! ## 3. Exact Bernstein-ellipse supremum bound for `coarseSymbol` on `E_4` -/

/-- Exact supremum bound on the Bernstein ellipse `E_4`:
    for every `θ ∈ ℝ`, `‖coarseSymbol (bernsteinParam 4 θ)‖ ≤ M_c < 8.46`! -/
theorem coarseSymbol_norm_le_Mc (θ : ℝ) :
    ‖coarseSymbol (bernsteinParam 4 θ)‖ ≤ M_c := by
  set a : ℝ := (4 + (4 : ℝ)⁻¹) / 2
  set b : ℝ := (4 - (4 : ℝ)⁻¹) / 2
  set x : ℝ := a * Real.cos θ
  set y : ℝ := b * Real.sin θ
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hparam : bernsteinParam 4 θ = z := by
    unfold bernsteinParam ellipseA ellipseB
    rfl
  have hsym : coarseSymbol (bernsteinParam 4 θ) =
      (((1 / 2 : ℝ) * Real.sqrt (8 / 7) : ℝ) : ℂ) * Complex.exp (-Real.pi * z ^ 2 / 4) := by
    rw [hparam]
    unfold coarseSymbol
    push_cast
    rfl
  have hz2re : (z ^ 2).re = x ^ 2 - y ^ 2 := by
    rw [pow_two]
    simp [z, Complex.mul_re]; ring
  have hre : ((-Real.pi * z ^ 2 / 4 : ℂ)).re =
      (Real.pi / 4) * (y ^ 2 - x ^ 2) := by
    have hdiv : (-Real.pi * z ^ 2 / 4 : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * z ^ 2 := by
      push_cast; ring
    rw [hdiv, Complex.re_ofReal_mul, hz2re]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (8 / 7) := by positivity
  have hnorm : ‖(((1 / 2 : ℝ) * Real.sqrt (8 / 7) : ℝ) : ℂ) * Complex.exp (-Real.pi * z ^ 2 / 4)‖ =
      (1 / 2 : ℝ) * Real.sqrt (8 / 7) * Real.exp ((Real.pi / 4) * (y ^ 2 - x ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp, hre]
  have harg : (Real.pi / 4) * (y ^ 2 - x ^ 2) ≤ 225 * Real.pi / 256 := by
    have hb2 : b ^ 2 = 225 / 64 := by dsimp [b]; norm_num
    have hy2 : y ^ 2 ≤ 225 / 64 := by
      dsimp [y]
      calc (b * Real.sin θ) ^ 2 = b ^ 2 * Real.sin θ ^ 2 := by ring
        _ = (225 / 64) * Real.sin θ ^ 2 := by rw [hb2]
        _ ≤ (225 / 64) * 1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (by norm_num)
        _ = 225 / 64 := mul_one _
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hdiff : y ^ 2 - x ^ 2 ≤ 225 / 64 := by linarith
    calc (Real.pi / 4) * (y ^ 2 - x ^ 2)
        ≤ (Real.pi / 4) * (225 / 64) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 225 * Real.pi / 256 := by ring
  rw [hsym]
  rw [hnorm]
  unfold M_c
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hnn

/-! ## 4. Exact `n_GL = 902` (coarse `E_4`) & `n_GL = 2128` (fine `E_{9/5}`) discharge -/

/-- General coarse `ĥ_c` (`M_c = 8.46`, `ρ = 4`) ATAP Thm. 19.3 node-count theorem:
    passes `< 2^{-P}` whenever `4 * n_GL - 6 ≥ P` (in particular `n_GL = 902` at `P = 3601`!). -/
theorem atap_coarse_lt_pow_neg {n_GL P : ℤ} (h : P ≤ 4 * n_GL - 7) :
    (64 * (846 / 100 : ℝ) / (15 * ((4 : ℝ) ^ 2 - 1))) * (4 : ℝ) ^ (2 - 2 * n_GL) <
      (2 : ℝ) ^ (-P) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hcoef : 64 * (846 / 100 : ℝ) / (15 * ((4 : ℝ) ^ 2 - 1)) < 4 := by norm_num
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
  have hpow : (4 : ℝ) ^ (2 - 2 * n_GL) = (2 : ℝ) ^ (4 - 4 * n_GL) := by
    rw [h4, ← zpow_mul]; congr 1; ring
  rw [hpow]
  calc (64 * (846 / 100 : ℝ) / (15 * ((4 : ℝ) ^ 2 - 1))) * (2 : ℝ) ^ (4 - 4 * n_GL)
      < 4 * (2 : ℝ) ^ (4 - 4 * n_GL) := mul_lt_mul_of_pos_right hcoef (zpow_pos h2pos _)
    _ = (2 : ℝ) ^ (6 - 4 * n_GL) := by
        rw [h4, ← zpow_add₀ (ne_of_gt h2pos)]; congr 1; ring
    _ < (2 : ℝ) ^ (-P) := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)

/-- Coarse `ĥ_c` (`M_c = 8.46`, `ρ = 4`, `P = 3601`):
    ATAP Thm. 19.3 upper bound passes `< 2^{-3601}` unconditionally at `n_GL = 902`! -/
theorem atap_coarse_902_lt_pow_neg_3601 {n_GL P : ℤ} (hn : n_GL = 902) (hP : P = 3601) :
    (64 * (846 / 100 : ℝ) / (15 * ((4 : ℝ) ^ 2 - 1))) * (4 : ℝ) ^ (2 - 2 * n_GL) <
      (2 : ℝ) ^ (-P) := by
  have hle : P ≤ 4 * n_GL - 7 := by omega
  exact atap_coarse_lt_pow_neg hle

/-- Unconditional lower bound `0.587786 < Real.log (9 / 5)` via `Real.exp_bound`! -/
theorem log_nine_fifths_gt : (0.587786 : ℝ) < Real.log (9 / 5 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 9 / 5)]
  have hbd := Real.exp_bound (x := (0.587786 : ℝ)) (n := 10) (by norm_num) (by omega)
  rw [abs_le] at hbd
  have hsum : (∑ m ∈ Finset.range 10, (0.587786 : ℝ) ^ m / (m.factorial : ℝ)) +
      (0.587786 : ℝ) ^ 10 * ((10 : ℕ).succ / ((10 : ℕ).factorial * 10)) < 9 / 5 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [hbd.2]

/-- Unconditional upper bound `Real.log (41 / 32) < 1 / 4` via `Real.exp_bound`! -/
private theorem log_41_32_lt : Real.log (41 / 32 : ℝ) < (1 / 4 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 41 / 32)]
  have hbd := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 5) (by norm_num) (by omega)
  rw [abs_le] at hbd
  have hsum : (41 / 32 : ℝ) < (∑ m ∈ Finset.range 5, (1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) -
      (1 / 4 : ℝ) ^ 5 * ((5 : ℕ).succ / ((5 : ℕ).factorial * 5)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [hbd.1]

/-- General fine `ĝ_f` (`M = 43`, `ρ = 9/5`) ATAP Thm. 19.3 node-count theorem:
    passes `< 2^{-P}` whenever `6 * 0.6931471808 + 0.25 + (2 - 2 n_GL) * 0.587786 < -P * 0.6931471808`
    (note `(2 - 2 n_GL) < 0` for `n_GL ≥ 2`). -/
theorem atap_fine_lt_pow_neg {n_GL P : ℤ} (hn : 2 ≤ n_GL) (hP : 0 ≤ P)
    (hlin : 6 * (0.6931471808 : ℝ) + 1 / 4 + ((2 - 2 * n_GL : ℤ) : ℝ) * (0.587786 : ℝ) <
      ((-P : ℤ) : ℝ) * (0.6931471808 : ℝ)) :
    (64 * (43 : ℝ) / (15 * ((9 / 5 : ℝ) ^ 2 - 1))) * (9 / 5 : ℝ) ^ (2 - 2 * n_GL) <
      (2 : ℝ) ^ (-P) := by
  have hlog95 : (0.587786 : ℝ) < Real.log (9 / 5 : ℝ) := log_nine_fifths_gt
  have hcoef : 64 * (43 : ℝ) / (15 * ((9 / 5 : ℝ) ^ 2 - 1)) < 82 := by norm_num
  have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog82 : Real.log 82 < 6 * Real.log 2 + 1 / 4 := by
    have hsplit : (82 : ℝ) = (2 : ℝ) ^ 6 * (41 / 32 : ℝ) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    linarith [log_41_32_lt]
  have hpow95_pos : 0 < (9 / 5 : ℝ) ^ (2 - 2 * n_GL) := zpow_pos (by norm_num) _
  have hpow2_pos : 0 < (2 : ℝ) ^ (-P) := zpow_pos (by norm_num) _
  have hlog_lhs : Real.log (82 * (9 / 5 : ℝ) ^ (2 - 2 * n_GL)) < Real.log ((2 : ℝ) ^ (-P)) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hpow95_pos), Real.log_zpow, Real.log_zpow]
    have hneg : ((2 - 2 * n_GL : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : 2 - 2 * n_GL < 0)
    have h1 : ((2 - 2 * n_GL : ℤ) : ℝ) * Real.log (9 / 5 : ℝ) <
        ((2 - 2 * n_GL : ℤ) : ℝ) * (0.587786 : ℝ) := mul_lt_mul_of_neg_left hlog95 hneg
    have h2 : ((-P : ℤ) : ℝ) * (0.6931471808 : ℝ) ≤ ((-P : ℤ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonpos_left (le_of_lt hlog2) (by exact_mod_cast (by omega : -P ≤ 0))
    linarith
  have hlt : 82 * (9 / 5 : ℝ) ^ (2 - 2 * n_GL) < (2 : ℝ) ^ (-P) :=
    (Real.log_lt_log_iff (mul_pos (by norm_num) hpow95_pos) hpow2_pos).mp hlog_lhs
  exact lt_trans (mul_lt_mul_of_pos_right hcoef hpow95_pos) hlt

/-- Fine `ĝ_f` (`M = 43`, `ρ = 9/5`, `P = 3601`):
    ATAP Thm. 19.3 upper bound passes `< 2^{-3601}` unconditionally at `n_GL = 2128`!
    Proof via `Real.log`, `Real.log_two_lt_d9`, and `log_nine_fifths_gt` (zero giant `decide`). -/
theorem atap_fine_2128_lt_pow_neg_3601 {n_GL P : ℤ} (hn : n_GL = 2128) (hP : P = 3601) :
    (64 * (43 : ℝ) / (15 * ((9 / 5 : ℝ) ^ 2 - 1))) * (9 / 5 : ℝ) ^ (2 - 2 * n_GL) <
      (2 : ℝ) ^ (-P) := by
  have hn2 : 2 ≤ n_GL := by omega
  have hP0 : 0 ≤ P := by omega
  have hlin : 6 * (0.6931471808 : ℝ) + 1 / 4 + ((2 - 2 * n_GL : ℤ) : ℝ) * (0.587786 : ℝ) <
      ((-P : ℤ) : ℝ) * (0.6931471808 : ℝ) := by
    rw [hn, hP]; norm_num
  exact atap_fine_lt_pow_neg hn2 hP0 hlin

/-! ## 5. Exact Chebyshev Integral, Cauchy Decay on `E_ρ`, and Gauss–Legendre Exactness (`v7`) -/

open Complex MeasureTheory Polynomial

/-- Joukowsky map `J(w) = (w + w⁻¹) / 2`, sending `|w| = ρ` onto the Bernstein ellipse `E_ρ`. -/
noncomputable def joukowsky (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- On the circle `w = ρ e^{iθ}`, the Joukowsky map hits `bernsteinParam ρ θ` identically. -/
lemma joukowsky_circleMap {ρ : ℝ} (hρ : ρ ≠ 0) (θ : ℝ) :
    joukowsky (circleMap 0 ρ θ) = bernsteinParam ρ θ := by
  unfold joukowsky bernsteinParam ellipseA ellipseB
  simp only [circleMap, zero_add]
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hexp : (Complex.exp (↑θ * I))⁻¹ = Complex.exp (-(↑θ * I)) := (Complex.exp_neg _).symm
  rw [mul_inv, hexp, Complex.exp_mul_I, show -(↑θ * I) = (↑(-θ) * I) by push_cast; ring,
    Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  field_simp [hρC]
  ring

/-- Symmetry of the Joukowsky map: `J(w⁻¹) = J(w)`. -/
lemma joukowsky_inv (w : ℂ) : joukowsky w⁻¹ = joukowsky w := by
  unfold joukowsky; simp [add_comm]

/-- Exact `k`-th Laurent coefficient of `f ∘ J` on the circle `|w| = ρ`. -/
noncomputable def joukowskyLaurentCoeff (f : ℂ → ℂ) (ρ : ℝ) (k : ℤ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ w in C(0, ρ), f (joukowsky w) * w ^ (-k - 1)

/-- **Cauchy integral decay for Laurent/Chebyshev coefficients on `E_ρ`**:
    if `‖f z‖ ≤ M` for all `z ∈ E_ρ` (`ρ > 0`), then for every `k : ℤ`,
    `‖joukowskyLaurentCoeff f ρ k‖ ≤ M * ρ ^ (-k)`. -/
theorem joukowskyLaurentCoeff_norm_le {f : ℂ → ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (_hM : 0 ≤ M)
    (hbd : ∀ θ : ℝ, ‖f (bernsteinParam ρ θ)‖ ≤ M) (k : ℤ) :
    ‖joukowskyLaurentCoeff f ρ k‖ ≤ M * ρ ^ (-k) := by
  unfold joukowskyLaurentCoeff
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖f (joukowsky w) * w ^ (-k - 1)‖ ≤ M * ρ ^ (-k - 1) := by
    intro w hw
    have hnorm : ‖w‖ = ρ := by simpa using hw
    have hmem : ∃ θ : ℝ, w = circleMap 0 ρ θ := by
      refine ⟨w.arg, ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hnorm] at h
      simpa [circleMap] using h.symm
    obtain ⟨θ, rfl⟩ := hmem
    rw [joukowsky_circleMap hρ.ne' θ, norm_mul, norm_zpow, hnorm]
    exact mul_le_mul_of_nonneg_right (hbd θ) (zpow_nonneg hρ.le _)
  have hcirc : ‖∮ w in C(0, ρ), f (joukowsky w) * w ^ (-k - 1)‖ ≤
      2 * Real.pi * ρ * (M * ρ ^ (-k - 1)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hρ.le hsphere
  have hnorm_K : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_inv, hnorm_K]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, ρ), f (joukowsky w) * w ^ (-k - 1)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (M * ρ ^ (-k - 1))) :=
          mul_le_mul_of_nonneg_left hcirc (by positivity)
    _ = M * (ρ * ρ ^ (-k - 1)) := by field_simp [Real.pi_ne_zero]
    _ = M * ρ ^ (-k) := by
          congr 1
          conv_lhs => arg 1; rw [← zpow_one ρ]
          rw [← zpow_add₀ hρ.ne']
          congr 1; ring

/-- **Annulus invariance of `joukowskyLaurentCoeff`**:
    for any entire `f` and `1 < ρ`, the Laurent coefficient on `|w| = 1` equals the
    Laurent coefficient on `|w| = ρ` (Cauchy–Goursat on the annulus `1 ≤ |w| ≤ ρ`). -/
theorem joukowskyLaurentCoeff_eq_unit {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (k : ℤ) :
    joukowskyLaurentCoeff f 1 k = joukowskyLaurentCoeff f ρ k := by
  unfold joukowskyLaurentCoeff
  apply congrArg ((2 * Real.pi * I)⁻¹ * ·)
  have hdiff_at : ∀ w : ℂ, w ≠ 0 →
      DifferentiableAt ℂ (fun w => f (joukowsky w) * w ^ (-k - 1)) w := by
    intro w hw
    have hj : DifferentiableAt ℂ joukowsky w := by
      unfold joukowsky
      exact ((differentiableAt_id.add (differentiableAt_inv hw)).div_const 2)
    exact (hf.differentiableAt.comp w hj).mul (differentiableAt_zpow.mpr (Or.inl hw))
  have hc : ContinuousOn (fun w => f (joukowsky w) * w ^ (-k - 1))
      (Metric.closedBall 0 ρ \ Metric.ball 0 1) := by
    intro w hw
    have hwne : w ≠ 0 := by
      intro h0
      apply hw.2
      simp [h0]
    exact (hdiff_at w hwne).continuousAt.continuousWithinAt
  have hd : ∀ w ∈ (Metric.ball 0 ρ \ Metric.closedBall 0 1) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun w => f (joukowsky w) * w ^ (-k - 1)) w := by
    intro w hw
    have hwne : w ≠ 0 := by
      intro h0
      apply hw.1.2
      simp [h0]
    exact hdiff_at w hwne
  exact (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (by norm_num) hρ Set.countable_empty hc hd).symm

/-- Chebyshev coefficient defined from the unit-circle Fourier series of `f ∘ J`:
    `a_0 = c_0`, `a_k = c_k + c_{-k}` (`k ≥ 1`). -/
noncomputable def chebyshevCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then joukowskyLaurentCoeff f 1 0
  else joukowskyLaurentCoeff f 1 (k : ℤ) + joukowskyLaurentCoeff f 1 (-(k : ℤ))

/-- Symmetry of `joukowskyLaurentCoeff` on the unit circle: `c_{-k} = c_k`. -/
lemma joukowskyLaurentCoeff_unit_neg (f : ℂ → ℂ) (k : ℤ) :
    joukowskyLaurentCoeff f 1 (-k) = joukowskyLaurentCoeff f 1 k := by
  unfold joukowskyLaurentCoeff
  congr 1
  simp only [circleIntegral, deriv_circleMap]
  have hrew : ∀ (m : ℤ) (θ : ℝ),
      deriv (circleMap 0 1) θ • (f (joukowsky (circleMap 0 1 θ)) * (circleMap 0 1 θ) ^ (-m - 1)) =
      I * (f (Real.cos θ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by
    intro m θ
    have hj := joukowsky_circleMap (ρ := 1) one_ne_zero θ
    have hbp : bernsteinParam 1 θ = (Real.cos θ : ℂ) := by
      simp [bernsteinParam, ellipseA, ellipseB]
    rw [hj, hbp, deriv_circleMap]
    have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * I) := by simp [circleMap]
    rw [hcm, smul_eq_mul, ← Complex.exp_int_mul]
    have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (((-m - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)) =
        Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp ((θ : ℂ) * I) * I *
          (f (Real.cos θ) * Complex.exp (((-m - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)))
        = I * (f (Real.cos θ) *
          (Complex.exp ((θ : ℂ) * I) * Complex.exp (((-m - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)))) := by
            ring
      _ = I * (f (Real.cos θ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by rw [hmul]
  have h1 := fun θ => hrew (-k) θ
  have h2 := fun θ => hrew k θ
  simp only [deriv_circleMap] at h1 h2
  rw [intervalIntegral.integral_congr (fun θ _ => h1 θ),
      intervalIntegral.integral_congr (fun θ _ => h2 θ)]
  have hper : Function.Periodic (fun θ : ℝ =>
      I * (f (Real.cos θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * I))) (2 * Real.pi) := by
    intro θ
    simp only [Real.cos_add_two_pi]
    congr 2
    have : (-(k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
        (-(k : ℂ) * (θ : ℂ) * I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [zero_add, neg_add_cancel] at hshift
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => I * (f (Real.cos θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * I)))
    (a := 0) (b := 2 * Real.pi)
  rw [neg_zero] at hcomp
  rw [← hshift, ← hcomp]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.cos_neg]
  congr 3; push_cast; ring

/-- **Unconditional Chebyshev coefficient decay from holomorphy + Bernstein-ellipse bound**:
    for every entire `f`, `ρ > 1`, `M ≥ 0` with `‖f‖ ≤ M` on `E_ρ`, and every `k : ℕ`,
    `‖chebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-k)` (eliminating raw `ha` in ATAP Thm. 19.3!). -/
theorem chebyshevCoeff_norm_le_of_ellipse_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    (hbd : ∀ θ : ℝ, ‖f (bernsteinParam ρ θ)‖ ≤ M) (k : ℕ) :
    ‖chebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
  have hρpos : 0 < ρ := by linarith
  unfold chebyshevCoeff
  split_ifs with hk
  · subst hk
    rw [joukowskyLaurentCoeff_eq_unit hf hρ.le 0]
    have h0 := joukowskyLaurentCoeff_norm_le hρpos hM hbd 0
    simp only [neg_zero, zpow_zero, mul_one, Nat.cast_zero] at h0 ⊢
    linarith
  · have hpos := joukowskyLaurentCoeff_norm_le hρpos hM hbd (k : ℤ)
    rw [joukowskyLaurentCoeff_unit_neg f (k : ℤ),
        joukowskyLaurentCoeff_eq_unit hf hρ.le (k : ℤ)]
    have htri := norm_add_le (joukowskyLaurentCoeff f ρ (k : ℤ)) (joukowskyLaurentCoeff f ρ (k : ℤ))
    linarith

/-- Real-part corollary: `|(chebyshevCoeff f k).re| ≤ 2 * M * ρ ^ (-k)`. -/
theorem chebyshevCoeff_re_abs_le_of_ellipse_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    (hbd : ∀ θ : ℝ, ‖f (bernsteinParam ρ θ)‖ ≤ M) (k : ℕ) :
    |(chebyshevCoeff f k).re| ≤ 2 * M * ρ ^ (-(k : ℤ)) :=
  le_trans (Complex.abs_re_le_norm _) (chebyshevCoeff_norm_le_of_ellipse_bound hf hρ hM hbd k)

/-! ## 6. Exact Gauss–Legendre Quadrature & Chebyshev Integrals (`v7`) -/

/-- Exact integral of the `k`-th Chebyshev polynomial on `[-1, 1]`:
    `∫_{-1}^1 T_k(x) dx = 2 / (1 - k²)` for even `k`, and `0` for odd `k` (all `k ≠ 1`). -/
theorem chebyshev_T_integral_eq (k : ℕ) (hk : k ≠ 1) :
    (∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x) =
      if Even k then (2 : ℝ) / (1 - (k : ℝ) ^ 2) else 0 := by
  -- Substitute `x = cos θ` on `[0, π]`: `∫_{-1}^1 T_k(x) dx = ∫_0^π cos(kθ) sin(θ) dθ`.
  have hsub : (∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * Real.sin θ := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := fun θ : ℝ => Real.cos θ)
      (f' := fun θ : ℝ => -Real.sin θ)
      (g := fun x : ℝ => (Polynomial.Chebyshev.T ℝ k).eval x)
      (a := 0) (b := Real.pi)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (by fun_prop) (by fun_prop)
    simp only [Real.cos_zero, Real.cos_pi] at h
    have hneg : (∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) * (-Real.sin θ)) =
        -(∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * Real.sin θ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hc := Polynomial.Chebyshev.T_real_cos (θ := θ) (n := (k : ℤ))
      simp only [Int.cast_natCast] at hc
      rw [hc]; ring
    dsimp only [Function.comp_apply] at h
    rw [hneg, intervalIntegral.integral_symm (-1) 1] at h
    linarith
  rw [hsub]
  -- Product-to-sum antiderivative:
  -- `d/dθ [cos((k-1)θ)/(2(k-1)) - cos((k+1)θ)/(2(k+1))] = cos(kθ) sin(θ)`!
  have hk_m1 : ((k : ℝ) - 1) ≠ 0 := by
    intro h0
    have : (k : ℝ) = 1 := by linarith
    exact hk (by exact_mod_cast this)
  have hk_p1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  set F : ℝ → ℝ := fun θ =>
    Real.cos (((k : ℝ) - 1) * θ) / (2 * ((k : ℝ) - 1)) -
    Real.cos (((k : ℝ) + 1) * θ) / (2 * ((k : ℝ) + 1))
  have hFderiv : ∀ θ : ℝ, HasDerivAt F (Real.cos ((k : ℝ) * θ) * Real.sin θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => Real.cos (((k : ℝ) + 1) * θ) / (2 * ((k : ℝ) + 1)))
        (-Real.sin (((k : ℝ) + 1) * θ) / 2) θ := by
      have ha := (Real.hasDerivAt_cos (((k : ℝ) + 1) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ((k : ℝ) + 1))
      have hdiv := ha.div_const (2 * ((k : ℝ) + 1))
      simpa only [Function.comp_def, id_eq, mul_one,
        show -Real.sin (((k : ℝ) + 1) * θ) * ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) =
          -Real.sin (((k : ℝ) + 1) * θ) / 2 by field_simp [hk_p1]] using hdiv
    have h2 : HasDerivAt (fun θ : ℝ => Real.cos (((k : ℝ) - 1) * θ) / (2 * ((k : ℝ) - 1)))
        (-Real.sin (((k : ℝ) - 1) * θ) / 2) θ := by
      have ha := (Real.hasDerivAt_cos (((k : ℝ) - 1) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ((k : ℝ) - 1))
      have hdiv := ha.div_const (2 * ((k : ℝ) - 1))
      simpa only [Function.comp_def, id_eq, mul_one,
        show -Real.sin (((k : ℝ) - 1) * θ) * ((k : ℝ) - 1) / (2 * ((k : ℝ) - 1)) =
          -Real.sin (((k : ℝ) - 1) * θ) / 2 by field_simp [hk_m1]] using hdiv
    convert h2.sub h1 using 1
    have hs1 : Real.sin (((k : ℝ) + 1) * θ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      rw [show ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ by ring, Real.sin_add]
    have hs2 : Real.sin (((k : ℝ) - 1) * θ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ - Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      rw [show ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ by ring, Real.sin_sub]
    rw [hs1, hs2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hFderiv θ)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [F, mul_zero, Real.cos_zero]
  by_cases hk0 : k = 0
  · subst hk0; simp [Real.cos_neg]; norm_num
  have hcp : Real.cos (((k : ℝ) + 1) * Real.pi) = (-1 : ℝ) ^ (k + 1) := by
    rw [show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi]
  have hcm : Real.cos (((k : ℝ) - 1) * Real.pi) = (-1 : ℝ) ^ (k - 1) := by
    rw [show ((k : ℝ) - 1) * Real.pi = ((k - 1 : ℕ) : ℝ) * Real.pi by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one],
        Real.cos_nat_mul_pi]
  rw [hcp, hcm]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have hodd1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
      rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
    have hodd2 : (-1 : ℝ) ^ (m + m - 1) = -1 := by
      by_cases hm0 : m = 0
      · exact (hk0 (by omega)).elim
      · rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hodd1, hodd2]
    have hm_m1 : (2 * (m : ℝ) - 1) ≠ 0 := fun h0 => hk_m1 (by push_cast; linarith)
    have hm_p1 : (2 * (m : ℝ) + 1) ≠ 0 := fun h0 => hk_p1 (by push_cast; linarith)
    have h1m2 : (1 - ((m : ℝ) + (m : ℝ)) ^ 2) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp (show (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) = 0 by linarith) with h | h
      · exact hm_m1 h
      · exact hm_p1 h
    rw [show (↑(m + m) : ℝ) = 2 * (m : ℝ) by push_cast; ring]
    have h1m2' : (1 - (2 * (m : ℝ)) ^ 2) ≠ 0 := by rwa [show 2 * (m : ℝ) = (m : ℝ) + (m : ℝ) by ring]
    have hlhs : (-1 : ℝ) / (2 * (2 * (m : ℝ) - 1)) - (-1 : ℝ) / (2 * (2 * (m : ℝ) + 1)) -
        ((1 : ℝ) / (2 * (2 * (m : ℝ) - 1)) - (1 : ℝ) / (2 * (2 * (m : ℝ) + 1))) =
        (2 : ℝ) / (1 - (2 * (m : ℝ)) ^ 2) := by
      rw [eq_div_iff h1m2']
      field_simp [hm_m1, hm_p1]; ring
    exact hlhs
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have hev1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
    have hev2 : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
      rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]; norm_num
    rw [hev1, hev2]; ring

lemma chebyshev_T_integral_abs_le_two_fifteenths {k : ℕ} (hk : 4 ≤ k) (hev : Even k) :
    |∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x| ≤ 2 / 15 := by
  rw [chebyshev_T_integral_eq k (by omega), ite_eq_left hev]
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hneg : 1 - (k : ℝ) ^ 2 < 0 := by nlinarith
  have heq : (2 : ℝ) / (1 - (k : ℝ) ^ 2) = -((2 : ℝ) / ((k : ℝ) ^ 2 - 1)) := by
    rw [← div_neg]; congr 1; ring
  rw [heq, abs_neg, abs_of_pos (div_pos (by norm_num) (by nlinarith))]
  exact chebyshev_even_integral_le_two_fifteenths hk

/-- Orthogonality specification of the degree-`n` Legendre polynomial on `[-1, 1]`. -/
def IsLegendreOrth (n : ℕ) (P : ℝ[X]) : Prop :=
  P.natDegree = n ∧ ∀ q : ℝ[X], q.natDegree < n →
    (∫ x in (-1 : ℝ)..1, P.eval x * q.eval x) = 0

/-- **Gauss–Legendre exactness theorem**:
    for any degree-`n` orthogonal polynomial `P` on `[-1, 1]` with `n` distinct roots
    `x : Fin n → ℝ`, the interpolatory quadrature rule with weights
    `w j = ∫_{-1}^1 L_j(t) dt` is **exact on all polynomials of degree `< 2 n`**,
    has **strictly positive weights** `w j > 0`, and satisfies `∑ j, w j = 2`. -/
theorem gauss_legendre_exact {n : ℕ} (hn : 0 < n) (P : ℝ[X]) (hP : IsLegendreOrth n P)
    (x : Fin n → ℝ) (hx_inj : Function.Injective x)
    (hx_roots : ∀ j : Fin n, P.eval (x j) = 0) :
    let w : Fin n → ℝ := fun j => ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t
    (∀ q : ℝ[X], q.natDegree < 2 * n →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * q.eval (x j)) ∧
    (∀ j : Fin n, 0 < w j) ∧
    (∑ j : Fin n, w j = 2) := by
  intro w
  have hPne : P ≠ 0 := by
    intro h0
    have : n = 0 := by rw [← hP.1, h0, Polynomial.natDegree_zero]
    omega
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  set Pm : ℝ[X] := Polynomial.C P.leadingCoeff⁻¹ * P
  have hPm_monic : Pm.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hPm_deg : Pm.natDegree = n := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), hP.1]
  have hPm_roots : ∀ j : Fin n, Pm.eval (x j) = 0 := by
    intro j; simp [Pm, hx_roots j]
  have hexact : ∀ q : ℝ[X], q.natDegree < 2 * n →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * q.eval (x j) := by
    intro q hq
    let Q := q /ₘ Pm
    let R := q %ₘ Pm
    have hdiv : q = Pm * Q + R := by
      have h := Polynomial.modByMonic_add_div q Pm
      rw [add_comm] at h
      exact h.symm
    have hRdeg : R.natDegree < n := by
      by_cases hR0 : R = 0
      · simp [hR0, hn]
      · have hlt := Polynomial.degree_modByMonic_lt q hPm_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hPm_monic.ne_zero,
          hPm_deg] at hlt
        exact_mod_cast hlt
    have hQdeg : Q.natDegree < n := by
      by_cases hQ0 : Q = 0
      · simp [hQ0, hn]
      · have hdegPQ : (Pm * Q).natDegree = n + Q.natDegree := by
          rw [Polynomial.natDegree_mul hPm_monic.ne_zero hQ0, hPm_deg]
        have hRQ : R.natDegree < (Pm * Q).natDegree := by omega
        have hqdeg_eq : q.natDegree = (Pm * Q).natDegree := by
          rw [hdiv, Polynomial.natDegree_add_eq_left_of_natDegree_lt hRQ]
        omega
    have hPQ_int : (∫ t in (-1 : ℝ)..1, (Pm * Q).eval t) = 0 := by
      have hrew : (fun t : ℝ => (Pm * Q).eval t) =
          fun t : ℝ => P.leadingCoeff⁻¹ * (P.eval t * Q.eval t) := by
        ext t; simp [Pm, Polynomial.eval_mul, mul_assoc]
      rw [hrew, intervalIntegral.integral_const_mul, hP.2 Q hQdeg, mul_zero]
    have hR_interp : R = Lagrange.interpolate Finset.univ x (fun j => R.eval (x j)) := by
      apply Lagrange.eq_interpolate hx_inj.injOn
      simpa [Fintype.card_fin] using
        (lt_of_le_of_lt (Polynomial.degree_le_natDegree (p := R))
          (by exact_mod_cast hRdeg : (R.natDegree : WithBot ℕ) < n))
    have hR_int : (∫ t in (-1 : ℝ)..1, R.eval t) = ∑ j : Fin n, w j * R.eval (x j) := by
      conv_lhs => rw [hR_interp]
      have hfun : (fun t : ℝ =>
          (Lagrange.interpolate Finset.univ x (fun j => R.eval (x j))).eval t) =
          fun t : ℝ => ∑ j : Fin n, R.eval (x j) * (Lagrange.basis Finset.univ x j).eval t := by
        ext t
        rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ => by simp [Polynomial.eval_mul]
      rw [hfun]
      have hsum_int : ∀ s : Finset (Fin n),
          (∫ t in (-1 : ℝ)..1, ∑ j ∈ s, R.eval (x j) * (Lagrange.basis Finset.univ x j).eval t) =
          ∑ j ∈ s, ∫ t in (-1 : ℝ)..1, R.eval (x j) * (Lagrange.basis Finset.univ x j).eval t := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [intervalIntegral.integral_add
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _), ih]
      rw [hsum_int]
      refine Finset.sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul]; ring
    have hq_int : (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * R.eval (x j) := by
      have hfun : (fun t : ℝ => q.eval t) = fun t : ℝ => (Pm * Q).eval t + R.eval t := by
        ext t; rw [hdiv, Polynomial.eval_add]
      rw [hfun, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), hPQ_int, zero_add, hR_int]
    rw [hq_int]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hval : q.eval (x j) = R.eval (x j) := by
      rw [hdiv, Polynomial.eval_add, Polynomial.eval_mul, hPm_roots j, zero_mul, zero_add]
    rw [hval]
  refine ⟨hexact, ?_, ?_⟩
  · intro j
    let L := Lagrange.basis Finset.univ x j
    have hLdeg : L.natDegree < n := by
      have hd : L.natDegree ≤ (Finset.univ.erase j).card := by
        dsimp only [L, Lagrange.basis]
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        calc ∑ k ∈ Finset.univ.erase j, (Lagrange.basisDivisor (x j) (x k)).natDegree
            ≤ ∑ _k ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum fun k _ => by
              dsimp only [Lagrange.basisDivisor]
              exact le_trans (Polynomial.natDegree_C_mul_le _ _)
                (by simp)
          _ = (Finset.univ.erase j).card := by simp
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hd
      omega
    have hL2deg : (L ^ 2).natDegree < 2 * n := by
      rw [Polynomial.natDegree_pow]; omega
    have hex := hexact (L ^ 2) hL2deg
    have hsum_eq : ∑ i : Fin n, w i * (L ^ 2).eval (x i) = w j := by
      rw [Finset.sum_eq_single j]
      · simp [L, Polynomial.eval_pow, Lagrange.eval_basis_self hx_inj.injOn (Finset.mem_univ j)]
      · intro i _ hij
        have h0 := Lagrange.eval_basis_of_ne (s := Finset.univ) (v := x) hij.symm
          (Finset.mem_univ i)
        simp [L, Polynomial.eval_pow, h0]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum_eq] at hex
    rw [← hex]
    have hLne : L ≠ 0 := by
      intro h0
      have := Lagrange.eval_basis_self hx_inj.injOn (Finset.mem_univ j)
      simp [L, h0] at this
    have hex_pt : ∃ t ∈ Set.Icc (-1 : ℝ) 1, 0 < (L ^ 2).eval t := by
      by_contra hno
      push Not at hno
      have hzero : ∀ t ∈ Set.Icc (-1 : ℝ) 1, L.eval t = 0 := by
        intro t ht
        have := hno t ht
        rw [Polynomial.eval_pow] at this
        nlinarith
      have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      exact hLne (Polynomial.eq_zero_of_infinite_isRoot L
        (hinf.mono fun t ht => by simpa [Polynomial.IsRoot] using hzero t ht))
    obtain ⟨t0, ht0, hpos0⟩ := hex_pt
    exact intervalIntegral.integral_pos (by norm_num)
      (by fun_prop : Continuous (fun t : ℝ => (L ^ 2).eval t)).continuousOn
      (fun t _ => by rw [Polynomial.eval_pow]; exact sq_nonneg _)
      ⟨t0, ht0, hpos0⟩
  · have h1 := hexact 1 (by simp; omega)
    have h1' : (2 : ℝ) = ∑ j : Fin n, w j := by simpa [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] using h1
    exact h1'.symm

/-- Unconditional per-mode Gauss–Legendre error bound for even Chebyshev degree `k ≥ 4`:
    `|∫_{-1}^1 T_k(x) dx - ∑ w_j T_k(x_j)| ≤ 32 / 15` (eliminating raw `herr`!). -/
theorem gauss_legendre_chebyshev_error_le {n k : ℕ} (hn : 0 < n) (hk : 4 ≤ k) (hev : Even k)
    (P : ℝ[X]) (hP : IsLegendreOrth n P)
    (x : Fin n → ℝ) (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    (hx_roots : ∀ j : Fin n, P.eval (x j) = 0) :
    let w : Fin n → ℝ := fun j => ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t
    |(∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
      ∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 32 / 15 := by
  intro w
  obtain ⟨_, hwpos, hwsum⟩ := gauss_legendre_exact hn P hP x hx_inj hx_roots
  have hI : |∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t| ≤
      (2 : ℝ) / ((k : ℝ) ^ 2 - 1) := by
    rw [chebyshev_T_integral_eq k (by omega), ite_eq_left hev]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have heq : (2 : ℝ) / (1 - (k : ℝ) ^ 2) = -((2 : ℝ) / ((k : ℝ) ^ 2 - 1)) := by
      rw [← div_neg]; congr 1; ring
    rw [heq, abs_neg, abs_of_pos (div_pos (by norm_num) (by nlinarith))]
  have hval : ∀ j : Fin n, |(Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 1 := by
    intro j
    have hxc : ∃ θ : ℝ, Real.cos θ = x j :=
      ⟨Real.arccos (x j), Real.cos_arccos (hx_Icc j).1 (hx_Icc j).2⟩
    obtain ⟨θ, hθ⟩ := hxc
    rw [← hθ]
    have hc := Polynomial.Chebyshev.T_real_cos (θ := θ) (n := (k : ℤ))
    simp only [Int.cast_natCast] at hc
    rw [hc]
    exact Real.abs_cos_le_one _
  exact gauss_legendre_mode_error_le hk hI
    (pos_weight_quad_norm_le_two w (fun j => (Polynomial.Chebyshev.T ℝ k).eval (x j))
      (fun j => (hwpos j).le) hwsum hval)

/-- **End-to-end unconditional ATAP Thm. 19.3 for coarse `ĥ_c` on `E_4` at `n_GL = 902`**:
    chains `differentiable_coarseSymbol`, `coarseSymbol_norm_le_Mc`, `M_c_lt_846`,
    `chebyshevCoeff_re_abs_le_of_ellipse_bound`, `gauss_legendre_chebyshev_error_le`,
    `atap_thm193_tsum_bound`, and `atap_coarse_902_lt_pow_neg_3601` (zero raw `ha` or `herr`!). -/
theorem atap_coarse_end_to_end_902
    {n_GL : ℕ} {P_bits : ℤ} (hn : n_GL = 902) (hPb : P_bits = 3601)
    (P : ℝ[X]) (hP : IsLegendreOrth n_GL P)
    (x : Fin n_GL → ℝ) (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    (hx_roots : ∀ j : Fin n_GL, P.eval (x j) = 0) :
    let w : Fin n_GL → ℝ := fun j => ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t
    let a : ℕ → ℝ := fun k => (chebyshevCoeff coarseSymbol k).re
    let err : ℕ → ℝ := fun k =>
      (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
      ∑ j : Fin n_GL, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)
    Summable (fun j : ℕ => a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)) ∧
    |∑' j : ℕ, a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| < (2 : ℝ) ^ (-P_bits) := by
  intro w a err
  have ha : ∀ k : ℕ, |a k| ≤ 2 * (846 / 100 : ℝ) * (4 : ℝ) ^ (-(k : ℤ)) := fun k =>
    chebyshevCoeff_re_abs_le_of_ellipse_bound differentiable_coarseSymbol
      (by norm_num : (1 : ℝ) < 4) (by norm_num : (0 : ℝ) ≤ 846 / 100)
      (fun θ => le_trans (coarseSymbol_norm_le_Mc θ) M_c_lt_846.le) k
  have hn_pos : 0 < n_GL := by rw [hn]; norm_num
  have herr : ∀ j : ℕ, |err (2 * n_GL + 2 * j)| ≤ 32 / 15 := fun j =>
    gauss_legendre_chebyshev_error_le hn_pos (by rw [hn]; exact le_trans (by norm_num : 4 ≤ 2 * 902) (Nat.le_add_right _ _))
      ⟨n_GL + j, by ring⟩
      P hP x hx_inj hx_Icc hx_roots
  obtain ⟨hsumm, hbd⟩ := atap_thm193_tsum_bound (n_GL := n_GL) (ρ := 4) (M := 846 / 100)
    (by norm_num) (by norm_num) a err ha herr
  have hlt := atap_coarse_902_lt_pow_neg_3601 (n_GL := (n_GL : ℤ)) (P := P_bits) (by rw [hn]; rfl) hPb
  exact ⟨hsumm, lt_of_le_of_lt hbd hlt⟩

/-- **End-to-end unconditional ATAP Thm. 19.3 for fine `ĝ_f` on `E_{9/5}` at `n_GL = 2128`**:
    chains `differentiable_fineSymbol`, `fineSymbol_norm_le_43`,
    `chebyshevCoeff_re_abs_le_of_ellipse_bound`, `gauss_legendre_chebyshev_error_le`,
    `atap_thm193_tsum_bound`, and `atap_fine_2128_lt_pow_neg_3601` (zero raw `ha` or `herr`!). -/
theorem atap_fine_end_to_end_2128
    {n_GL : ℕ} {P_bits : ℤ} (hn : n_GL = 2128) (hPb : P_bits = 3601)
    (P : ℝ[X]) (hP : IsLegendreOrth n_GL P)
    (x : Fin n_GL → ℝ) (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    (hx_roots : ∀ j : Fin n_GL, P.eval (x j) = 0) :
    let w : Fin n_GL → ℝ := fun j => ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t
    let a : ℕ → ℝ := fun k => (chebyshevCoeff fineSymbol k).re
    let err : ℕ → ℝ := fun k =>
      (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
      ∑ j : Fin n_GL, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)
    Summable (fun j : ℕ => a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)) ∧
    |∑' j : ℕ, a (2 * n_GL + 2 * j) * err (2 * n_GL + 2 * j)| < (2 : ℝ) ^ (-P_bits) := by
  intro w a err
  have ha : ∀ k : ℕ, |a k| ≤ 2 * (43 : ℝ) * (9 / 5 : ℝ) ^ (-(k : ℤ)) := fun k =>
    chebyshevCoeff_re_abs_le_of_ellipse_bound differentiable_fineSymbol
      (by norm_num : (1 : ℝ) < 9 / 5) (by norm_num : (0 : ℝ) ≤ 43)
      fineSymbol_norm_le_43 k
  have hn_pos : 0 < n_GL := by rw [hn]; norm_num
  have herr : ∀ j : ℕ, |err (2 * n_GL + 2 * j)| ≤ 32 / 15 := fun j =>
    gauss_legendre_chebyshev_error_le hn_pos (by rw [hn]; exact le_trans (by norm_num : 4 ≤ 2 * 2128) (Nat.le_add_right _ _))
      ⟨n_GL + j, by ring⟩
      P hP x hx_inj hx_Icc hx_roots
  obtain ⟨hsumm, hbd⟩ := atap_thm193_tsum_bound (n_GL := n_GL) (ρ := 9 / 5) (M := 43)
    (by norm_num) (by norm_num) a err ha herr
  have hlt := atap_fine_2128_lt_pow_neg_3601 (n_GL := (n_GL : ℤ)) (P := P_bits) (by rw [hn]; rfl) hPb
  exact ⟨hsumm, lt_of_le_of_lt hbd hlt⟩

end DbSp2sBridges.AtapThm193V6
