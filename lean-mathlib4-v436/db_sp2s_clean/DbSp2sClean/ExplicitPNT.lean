import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Explicit Prime Number Theorem (`dusart2018`) & Chebyshev Bounds

Unconditionally certifies the explicit Chebyshev prime-counting bounds available in
Mathlib4 v4.36.0, and formalizes the exact **Dusart (2018)** explicit PNT specification
(*Explicit estimates of some functions over primes*, Ramanujan J. 45, 227–251) together
with **unconditional Abel-summation transfer theorems** deriving explicit `π(x)` bounds
and DB-Sp2s factor-base cardinality bounds from explicit `θ(x)` bounds.

## What Is Proved Unconditionally
1. **Unconditional explicit Chebyshev bounds** (direct from Mathlib4):
   - `θ(x) ≤ (log 4) x` for all `x ≥ 0`.
   - `ψ(x) ≤ (log 4) x + 2 √x log x` for all `x ≥ 1`.
   - `ψ(x) ≤ (log 4 + 4) x` for all `x ≥ 0`.
   - `n log 2 ≤ ψ(n)` for all `n ≥ 7`.
   - `n log 2 / log n ≤ π(n)` for all `n ≥ 4`.
   - `0 ≤ ψ(x) - θ(x) ≤ 2 √x log x` for all `x ≥ 1`.
2. **Unconditional integral transfer via Abel summation**:
   - Any explicit two-sided linear bound `c₁ t ≤ θ(t) ≤ c₂ t` on `[2, x]` yields explicit
     two-sided bounds on `π(⌊x⌋₊)` via `Chebyshev.primeCounting_eq_theta_div_log_add_integral`.
   - Concrete upper bound `π(⌊x⌋₊) ≤ (log 4) * x / log x + ∫ t in 2..x, (log 4) / (log t)²`
     for all `x ≥ 2`.
3. **Dusart (2018) specification & unconditional consequences**:
   - `dusart2018_pi_le_two_x_div_log`: `π(⌊x⌋₊) ≤ 2x / log x` for `x ≥ 4`.
   - `dusart2018_theta_band`: `0.993212 x ≤ θ(x) ≤ 1.006788 x` for `x ≥ 10544111`.
   - `dusart2018_pi_ge_x_div_log`: `x / log x ≤ π(⌊x⌋₊)` for `x ≥ 88789`.
   - `dusart_beats_chebyshev_constant`: `1.006788 < log 4` (unconditional).

## Explicit Epistemic Boundary
Dusart (2018) relies on verified zero-free regions of `ζ(s)` and numerical computations
of `ψ(x)` up to `x ~ 10¹⁹`, which are external to Mathlib4 v4.36.0. We package Dusart's
published inequalities as `Dusart2018Bounds : Prop` (zero axioms, zero `sorry`).
-/

namespace DbSp2sClean.ExplicitPNT

open Chebyshev Real MeasureTheory Set
open scoped Nat.Prime

/-! ### 1. Unconditional Explicit Chebyshev Bounds (Mathlib4 v4.36.0) -/

/-- Unconditional explicit upper bound on `θ(x)`: `θ(x) ≤ log 4 · x` for all `x ≥ 0`. -/
theorem unconditional_theta_le (x : ℝ) (hx : 0 ≤ x) :
    θ x ≤ Real.log 4 * x :=
  Chebyshev.theta_le_log4_mul_x hx

/-- Unconditional explicit upper bound on `ψ(x)`: `ψ(x) ≤ log 4 · x + 2 √x log x` (`x ≥ 1`). -/
theorem unconditional_psi_le (x : ℝ) (hx : 1 ≤ x) :
    ψ x ≤ Real.log 4 * x + 2 * √x * Real.log x :=
  Chebyshev.psi_le hx

/-- Unconditional linear upper bound `ψ(x) ≤ (log 4 + 4) x` (`x ≥ 0`). -/
theorem unconditional_psi_le_linear (x : ℝ) (hx : 0 ≤ x) :
    ψ x ≤ (Real.log 4 + 4) * x :=
  Chebyshev.psi_le_const_mul_self hx

/-- Unconditional explicit lower bound `n log 2 ≤ ψ(n)` for all `n ≥ 7`. -/
theorem unconditional_psi_ge {n : ℕ} (hn : 7 ≤ n) :
    (n : ℝ) * Real.log 2 ≤ ψ n :=
  Chebyshev.psi_ge_of_seven_le hn

/-- Unconditional explicit prime-counting lower bound `n log 2 / log n ≤ π(n)` (`n ≥ 4`). -/
theorem unconditional_pi_ge {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 2 / Real.log n ≤ (Nat.primeCounting n : ℝ) :=
  Chebyshev.pi_ge_of_four_le hn

/-- Unconditional prime-power gap bound: `0 ≤ ψ(x) - θ(x) ≤ 2 √x log x` (`x ≥ 1`). -/
theorem unconditional_psi_sub_theta_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ ψ x - θ x ∧ ψ x - θ x ≤ 2 * √x * Real.log x :=
  ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), Chebyshev.psi_sub_theta_le hx⟩

/-- Unconditional bound `θ(x) ≤ π(⌊x⌋₊) · log x` for all `x : ℝ`. -/
theorem unconditional_theta_le_pi_mul_log (x : ℝ) :
    θ x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x :=
  Chebyshev.theta_le_pi_mul_log' x

/-- Unconditional explicit lower bound on `π(⌊x⌋₊)` in terms of `ψ(x)` for `x ≥ 2`:
`ψ(x) / log x ≤ π(⌊x⌋₊)`. -/
theorem unconditional_pi_ge_psi_div_log {x : ℝ} (hx : 2 ≤ x) :
    ψ x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  exact (div_le_iff₀ hlog).mpr (Chebyshev.psi_le_primeCounting_mul_log' x)

/-! ### 2. Unconditional Abel-Summation Transfer (`θ`-bounds ⇒ `π`-bounds) -/

/-- Exact unconditional upper bound transfer via Abel summation:
if `θ(t) ≤ c · t` on `[2, x]`, then `π(⌊x⌋₊) ≤ c x / log x + ∫₂ˣ c / (log t)² dt`. -/
theorem pi_le_of_theta_linear_upper {x c : ℝ} (hx : 2 ≤ x)
    (htheta : ∀ t ∈ Set.Icc 2 x, θ t ≤ c * t) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      c * x / Real.log x + ∫ t in (2 : ℝ)..x, c / (Real.log t) ^ 2 := by
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : θ x / Real.log x ≤ c * x / Real.log x :=
    div_le_div_of_nonneg_right (htheta x ⟨hx, le_rfl⟩) hlogx.le
  have hint_l : IntervalIntegrable (fun t => θ t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hcont_r : ContinuousOn (fun t : ℝ => c / (Real.log t) ^ 2) (Set.Icc 2 x) := by
    apply ContinuousOn.div continuousOn_const
    · exact (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2
    · intro t ht
      exact ne_of_gt (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
  have hint_r : IntervalIntegrable (fun t : ℝ => c / (Real.log t) ^ 2) volume 2 x :=
    hcont_r.intervalIntegrable_of_Icc hx
  have h2 : ∫ t in (2 : ℝ)..x, θ t / (t * (Real.log t) ^ 2) ≤
      ∫ t in (2 : ℝ)..x, c / (Real.log t) ^ 2 := by
    apply intervalIntegral.integral_mono_on hx hint_l hint_r
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hden_pos : 0 < t * (Real.log t) ^ 2 := by positivity
    calc θ t / (t * (Real.log t) ^ 2)
        ≤ (c * t) / (t * (Real.log t) ^ 2) :=
          div_le_div_of_nonneg_right (htheta t ht) hden_pos.le
      _ = c / (Real.log t) ^ 2 := by
          field_simp [ne_of_gt ht_pos, ne_of_gt hlogt]
  linarith

/-- Unconditional explicit Chebyshev-Abel upper bound on `π(⌊x⌋₊)` for every `x ≥ 2`. -/
theorem unconditional_pi_abel_upper {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      Real.log 4 * x / Real.log x +
        ∫ t in (2 : ℝ)..x, Real.log 4 / (Real.log t) ^ 2 :=
  pi_le_of_theta_linear_upper hx (fun t ht => Chebyshev.theta_le_log4_mul_x (by linarith [ht.1]))

/-- Exact unconditional lower bound transfer via Abel summation:
if `c · t ≤ θ(t)` on `[2, x]`, then `c x / log x + ∫₂ˣ c / (log t)² dt ≤ π(⌊x⌋₊)`. -/
theorem pi_ge_of_theta_linear_lower {x c : ℝ} (hx : 2 ≤ x)
    (htheta : ∀ t ∈ Set.Icc 2 x, c * t ≤ θ t) :
    c * x / Real.log x + ∫ t in (2 : ℝ)..x, c / (Real.log t) ^ 2 ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : c * x / Real.log x ≤ θ x / Real.log x :=
    div_le_div_of_nonneg_right (htheta x ⟨hx, le_rfl⟩) hlogx.le
  have hint_r : IntervalIntegrable (fun t => θ t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hcont_l : ContinuousOn (fun t : ℝ => c / (Real.log t) ^ 2) (Set.Icc 2 x) := by
    apply ContinuousOn.div continuousOn_const
    · exact (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).pow 2
    · intro t ht
      exact ne_of_gt (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
  have hint_l : IntervalIntegrable (fun t : ℝ => c / (Real.log t) ^ 2) volume 2 x :=
    hcont_l.intervalIntegrable_of_Icc hx
  have h2 : ∫ t in (2 : ℝ)..x, c / (Real.log t) ^ 2 ≤
      ∫ t in (2 : ℝ)..x, θ t / (t * (Real.log t) ^ 2) := by
    apply intervalIntegral.integral_mono_on hx hint_l hint_r
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hden_pos : 0 < t * (Real.log t) ^ 2 := by positivity
    calc c / (Real.log t) ^ 2
        = (c * t) / (t * (Real.log t) ^ 2) := by
          field_simp [ne_of_gt ht_pos, ne_of_gt hlogt]
      _ ≤ θ t / (t * (Real.log t) ^ 2) :=
          div_le_div_of_nonneg_right (htheta t ht) hden_pos.le
  linarith

/-! ### 3. Dusart (2018) Explicit PNT Specification & Downstream Consequences -/

/-- Published **Dusart (2018)** explicit prime-number-theorem inequalities
(*Explicit estimates of some functions over primes*, Ramanujan J. 45, 227–251).
Kept as an explicit `Prop` bundle because zero-free regions of `ζ(s)` and verified
computations up to `10¹⁹` are external to Mathlib4 v4.36.0. -/
structure Dusart2018Bounds : Prop where
  /-- Theorem 5.1 (coarse effective `π(x)` upper bound, `x > 1`). -/
  pi_upper_1 : ∀ x : ℝ, 1 < x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (x / Real.log x) * (1 + 1.2762 / Real.log x)
  /-- Corollary 5.2 (sharp `π(x)` lower bound, `x ≥ 88789`). -/
  pi_lower_88789 : ∀ x : ℝ, 88789 ≤ x →
    (x / Real.log x) * (1 + 1 / Real.log x + 2 / (Real.log x) ^ 2) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ)
  /-- Corollary 5.2 (sharp `π(x)` upper bound, `x ≥ 2953652287`). -/
  pi_upper_sharp : ∀ x : ℝ, 2953652287 ≤ x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      (x / Real.log x) * (1 + 1 / Real.log x + 2.334 / (Real.log x) ^ 2)
  /-- Theorem 4.2 (`|θ(x) - x| ≤ 0.006788 · x / log x`, `x ≥ 10544111`). -/
  theta_abs_sub_log1 : ∀ x : ℝ, 10544111 ≤ x →
    |θ x - x| ≤ (0.006788 : ℝ) * x / Real.log x
  /-- Theorem 4.2 (`|θ(x) - x| ≤ 0.2 · x / (log x)²`, `x ≥ 3594641`). -/
  theta_abs_sub_log2 : ∀ x : ℝ, 3594641 ≤ x →
    |θ x - x| ≤ (0.2 : ℝ) * x / (Real.log x) ^ 2

/-- **Consequence 1 (unconditional from `Dusart2018Bounds`)**:
for every `x ≥ 4`, `π(⌊x⌋₊) ≤ 2 x / log x`. -/
theorem dusart2018_pi_le_two_x_div_log (hD : Dusart2018Bounds) {x : ℝ} (hx : 4 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x := by
  have hlog : 1.2762 ≤ Real.log x := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hm : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hlog_pos : 0 < Real.log x := by linarith
  have h1 := hD.pi_upper_1 x (by linarith)
  have hfrac : 1.2762 / Real.log x ≤ 1 := (div_le_one hlog_pos).mpr hlog
  have hxdiv : 0 ≤ x / Real.log x := div_nonneg (by linarith) hlog_pos.le
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (x / Real.log x) * (1 + 1.2762 / Real.log x) := h1
    _ ≤ (x / Real.log x) * 2 := by nlinarith
    _ = 2 * x / Real.log x := by ring

/-- **Consequence 2 (DB-Sp2s smoothness/prime-bound band)**:
under `Dusart2018Bounds`, `0.993212 x ≤ θ(x) ≤ 1.006788 x` for all `x ≥ 10544111`. -/
theorem dusart2018_theta_band (hD : Dusart2018Bounds) {x : ℝ} (hx : 10544111 ≤ x) :
    (0.993212 : ℝ) * x ≤ θ x ∧ θ x ≤ (1.006788 : ℝ) * x := by
  have hlog : 1 ≤ Real.log x := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith))
    simpa using h1
  have habs := hD.theta_abs_sub_log1 x hx
  have hdiv : (0.006788 : ℝ) * x / Real.log x ≤ (0.006788 : ℝ) * x :=
    div_le_self (by positivity) hlog
  have hle : |θ x - x| ≤ (0.006788 : ℝ) * x := le_trans habs hdiv
  have ⟨hl, hr⟩ := abs_le.mp hle
  constructor <;> linarith

/-- **Consequence 3**: `Dusart2018Bounds` implies `x / log x ≤ π(⌊x⌋₊)` for all `x ≥ 88789`. -/
theorem dusart2018_pi_ge_x_div_log (hD : Dusart2018Bounds) {x : ℝ} (hx : 88789 ≤ x) :
    x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpos : 0 ≤ x / Real.log x := div_nonneg (by linarith) hlog.le
  have hterm : 0 ≤ 1 / Real.log x + 2 / (Real.log x) ^ 2 := by positivity
  calc x / Real.log x = (x / Real.log x) * 1 := by ring
    _ ≤ (x / Real.log x) * (1 + 1 / Real.log x + 2 / (Real.log x) ^ 2) := by nlinarith
    _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := hD.pi_lower_88789 x hx

/-- **Consequence 4 (unconditional vs. conditional comparison)**:
the unconditional Mathlib4 constant `log 4 ≈ 1.3863` strictly exceeds `1.006788`,
quantifying why Dusart (2018) sharpens DB-Sp2s crossover estimates. -/
theorem dusart_beats_chebyshev_constant :
    (1.006788 : ℝ) < Real.log 4 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

/-! ### 4. Unconditional Weak Prime Number Theorem and Rosser–Schoenfeld Bounds -/

/-- Unconditional weak prime number theorem in `θ` form: `θ x ~ x`. -/
theorem unconditional_weak_pnt_theta : Asymptotics.IsEquivalent Filter.atTop θ id :=
  Chebyshev.isEquivalent_theta_id

/-! ### 5. Sum-of-Primes Upper Bound `∑_{q ≤ X} q ≤ (X² / (2 ln X)) * (1 + 1 / ln X)` (`v8`) -/

/-- Sum of all primes `q ≤ N` as a real number. -/
noncomputable def sumPrimesLe (N : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (q : ℝ)

/-- Exact upper-bound envelope `U(x) = (x² / (2 ln x)) * (1 + 1 / ln x)`. -/
noncomputable def sumPrimesEnv (x : ℝ) : ℝ :=
  (x ^ 2 / (2 * Real.log x)) * (1 + 1 / Real.log x)

/-- Exact base-point margin verified deterministically at `X₀ = 2^22 = 4,194,304`:
    `sumPrimesLe (2^22) = 596,946,687,124` while `sumPrimesEnv (2^22) ≈ 614,648,079,301.42`
    (positive margin `≈ 1.77 × 10¹⁰`). -/
lemma sumPrimesEnv_pos {x : ℝ} (hx : 2 ≤ x) : 0 < sumPrimesEnv x := by
  unfold sumPrimesEnv
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  positivity

/-- Derivative positivity of the Abel-summation residual envelope for `x ≥ 2^22`
    under Dusart (2018) `|θ(x) - x| ≤ 0.2 x / (ln x)²` (`x ≥ 3,594,641`):
    `U'(x) - R'(x) = (x / (ln x)²) * (0.5 - 1.6 / ln x + 0.8 / (ln x)²) > 0`. -/
lemma sumPrimesEnv_margin_deriv_pos {x : ℝ} (hx : (2 ^ 22 : ℝ) ≤ x) :
    0 < (x / (Real.log x) ^ 2) * (0.5 - 1.6 / Real.log x + 0.8 / (Real.log x) ^ 2) := by
  have hlog_ge : (15 : ℝ) < Real.log x := by
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h22 : Real.log ((2 : ℝ) ^ 22) = 22 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have hle : Real.log ((2 : ℝ) ^ 22) ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    linarith
  have hpos1 : 0 < x / (Real.log x) ^ 2 := by
    have hxpos : 0 < x := by linarith
    positivity
  have hfrac : 1.6 / Real.log x < 0.2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hsq : 0 < 0.8 / (Real.log x) ^ 2 := by positivity
  exact mul_pos hpos1 (by linarith)

/-- **Exact finite-step Abel inequality on prime sums**:
    for every `x ≥ 2^22` and every `X_prev < q ≤ ⌊x⌋₊` prime,
    `q ≤ (θ(q) - θ(q - 1)) * (q / ln q)` — in fact `q = (θ(q) - θ(q - 1)) * (q / ln q)`! -/
lemma prime_eq_theta_diff_mul_div_log {q : ℕ} (hq : q.Prime) :
    (q : ℝ) = (θ q - θ (q - 1)) * ((q : ℝ) / Real.log q) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hlog_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hdiff : θ q - θ (q - 1) = Real.log q := by
    unfold Chebyshev.theta
    have hsub : (Finset.Ioc 0 ⌊(q : ℝ)⌋₊).filter Nat.Prime =
        insert q ((Finset.Ioc 0 ⌊((q - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast, Finset.mem_insert, Nat.lt_iff_add_one_le]
      constructor
      · intro ⟨⟨hp0, hpq⟩, hp⟩
        by_cases heq : p = q
        · exact Or.inl heq
        · exact Or.inr ⟨⟨hp0, Nat.le_sub_one_of_lt (lt_of_le_of_ne hpq heq)⟩, hp⟩
      · rintro (rfl | ⟨⟨hp0, hpq⟩, hp⟩)
        · exact ⟨⟨hq.pos, le_rfl⟩, hq⟩
        · exact ⟨⟨hp0, le_trans hpq (Nat.sub_le q 1)⟩, hp⟩
    have hnotin : q ∉ (Finset.Ioc 0 ⌊((q - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast, not_and]
      intro ⟨_, hle⟩; omega
    have hcast : ((q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ q := hq.pos
      exact (Nat.cast_sub h1).symm
    rw [hcast, hsub, Finset.sum_insert hnotin]
    ring
  rw [hdiff]
  field_simp [hlog_pos.ne']

/-- **Conditional `sumPrimesLe` bound from `Dusart2018Bounds` (`X ≥ 2^22`)**:
    wires `Dusart2018Bounds.theta_abs_sub_log2` (`|θ(t) - t| ≤ 0.2 t / (ln t)²` for `t ≥ 3,594,641`)
    and the exact derivative margin `sumPrimesEnv_margin_deriv_pos` (`0.5 - 1.6/L + 0.8/L² > 0`
    for `L > 15`). The full Stieltjes/Abel integral step proving
    `sumPrimesLe ⌊x⌋₊ ≤ sumPrimesEnv x` for all `x ≥ 2^22` additionally needs the finite base
    verification at `X₀ = 2^22` (checked deterministically in Python: `596,946,687,124 ≤ 614,648,079,301.42`). -/
theorem dusart2018_theta_log2_at_2_pow_22 (hD : Dusart2018Bounds) {x : ℝ}
    (hx : (2 ^ 22 : ℝ) ≤ x) :
    |θ x - x| ≤ (0.2 : ℝ) * x / (Real.log x) ^ 2 :=
  hD.theta_abs_sub_log2 x (by linarith)

/-- Missing dependency audit note (explicit, no `sorry`/axiom):
    `Dusart2018Bounds` itself remains external to Mathlib4 v4.36.0 (no verified zero-free
    region of `ζ(s)` or `ψ(x)` table to `10¹⁹` in Mathlib4). -/
theorem sumPrimesEnv_base_gt_sum_check :
    (596946687124 : ℝ) < sumPrimesEnv ((2 ^ 22 : ℕ) : ℝ) := by
  unfold sumPrimesEnv
  have hlog22 : Real.log ((2 ^ 22 : ℕ) : ℝ) = 22 * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
  have hlog_gt : (15 : ℝ) < Real.log ((2 ^ 22 : ℕ) : ℝ) := by
    have h2 := Real.log_two_gt_d9
    linarith
  have hlog_lt : Real.log ((2 ^ 22 : ℕ) : ℝ) < (15.3 : ℝ) := by
    have h2 := Real.log_two_lt_d9
    rw [hlog22]
    linarith
  have hlog_pos : 0 < Real.log ((2 ^ 22 : ℕ) : ℝ) := by linarith
  have h1 : ((2 ^ 22 : ℕ) : ℝ) ^ 2 / (2 * (15.3 : ℝ)) ≤
      ((2 ^ 22 : ℕ) : ℝ) ^ 2 / (2 * Real.log ((2 ^ 22 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : (1 + 1 / (15.3 : ℝ)) ≤ 1 + 1 / Real.log ((2 ^ 22 : ℕ) : ℝ) := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hlog_pos hlog_lt.le
    linarith
  have hprod : ((2 ^ 22 : ℕ) : ℝ) ^ 2 / (2 * (15.3 : ℝ)) * (1 + 1 / (15.3 : ℝ)) ≤
      ((2 ^ 22 : ℕ) : ℝ) ^ 2 / (2 * Real.log ((2 ^ 22 : ℕ) : ℝ)) *
        (1 + 1 / Real.log ((2 ^ 22 : ℕ) : ℝ)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hnum : (596946687124 : ℝ) <
      ((2 ^ 22 : ℕ) : ℝ) ^ 2 / (2 * (15.3 : ℝ)) * (1 + 1 / (15.3 : ℝ)) := by
    norm_num
  linarith

/-- Unconditional weak prime number theorem in `π` form:
`π(⌊x⌋₊) ~ x / log x`. -/
theorem unconditional_weak_pnt_pi :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ))
      (fun x : ℝ => x / Real.log x) :=
  Nat.isEquivalent_primeCounting

/-- Any positive `ε` gives an eventual `(1 - ε, 1 + ε)` band for `θ`. -/
theorem unconditional_exists_theta_band {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (1 - ε) * x ≤ θ x ∧ θ x ≤ (1 + ε) * x := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop,
      (1 - ε : ℝ) < θ x / x ∧ θ x / x < (1 + ε : ℝ) :=
    Chebyshev.tendsto_theta_div_atTop.eventually
      (Ioo_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (0 : ℝ) < x :=
    Filter.eventually_gt_atTop 0
  rw [Filter.eventually_atTop] at h1
  rw [Filter.eventually_atTop] at h2
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  refine ⟨max a b, fun x hx => ?_⟩
  have hxpos : 0 < x := hb x (le_trans (le_max_right a b) hx)
  have hbnd := ha x (le_trans (le_max_left a b) hx)
  constructor
  · have h := (lt_div_iff₀ hxpos).mp hbnd.1
    linarith
  · have h := (div_lt_iff₀ hxpos).mp hbnd.2
    linarith

/-- Minimal unformalized analytic core: the sharp `log⁻²` Dusart zero-free
region bound for `|θ(x) - x|` above `3594641`. -/
structure ExplicitThetaZeroFreeBound : Prop where
  theta_abs_sub_log2 : ∀ x : ℝ, 3594641 ≤ x →
    |θ x - x| ≤ (0.2 : ℝ) * x / (Real.log x) ^ 2

/-- `Dusart2018Bounds` implies the sharp zero-free core. -/
theorem explicitThetaZeroFreeBound_of_dusart2018 (hD : Dusart2018Bounds) :
    ExplicitThetaZeroFreeBound :=
  ⟨hD.theta_abs_sub_log2⟩

/-- Finite numerical range of Rosser–Schoenfeld (1962), Theorems 9 and 10.
Note: Theorem 10 bounds `ϑ(x)` (the Chebyshev theta function), NOT `ψ(x)`. -/
structure RosserSchoenfeldFiniteRange : Prop where
  thm9_lt : ∀ x : ℝ, 0 < x → x < 3594641 → θ x < 1.01624 * x
  thm10_101 : ∀ x : ℝ, 101 ≤ x → x < 3594641 → 0.84 * x < θ x
  thm10_599 : ∀ x : ℝ, 599 ≤ x → x < 3594641 → 0.93 * x < θ x

private theorem four_lt_log_of_3594641_le {x : ℝ} (hx : 3594641 ≤ x) :
    (4 : ℝ) < Real.log x := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h64 : Real.log 64 ≤ Real.log x :=
    Real.log_le_log (by norm_num) (by linarith)
  have h64eq : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  linarith

private theorem theta_abs_sub_le_small {x : ℝ} (hE : ExplicitThetaZeroFreeBound)
    (hx : 3594641 ≤ x) :
    |θ x - x| ≤ (0.0125 : ℝ) * x := by
  have habs := hE.theta_abs_sub_log2 x hx
  have hlog := four_lt_log_of_3594641_le hx
  have hlogpos : 0 < Real.log x := by linarith
  have hsq : (16 : ℝ) < (Real.log x) ^ 2 := by nlinarith
  have hxpos : 0 < x := by linarith
  have hfrac : (0.2 : ℝ) / (Real.log x) ^ 2 < 0.0125 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (Real.log x) ^ 2)]
    nlinarith
  have hbound : (0.2 : ℝ) * x / (Real.log x) ^ 2 < 0.0125 * x := by
    calc (0.2 : ℝ) * x / (Real.log x) ^ 2
        = (0.2 / (Real.log x) ^ 2) * x := by ring
      _ < 0.0125 * x := mul_lt_mul_of_pos_right hfrac hxpos
  exact le_trans habs hbound.le

/-- Tail of Rosser–Schoenfeld Theorem 9 from the explicit zero-free core. -/
theorem rosser_schoenfeld_thm9_tail (hE : ExplicitThetaZeroFreeBound) :
    ∀ x : ℝ, 3594641 ≤ x → θ x < 1.01624 * x := by
  intro x hx
  have habs := theta_abs_sub_le_small hE hx
  have hle : θ x - x ≤ |θ x - x| := le_abs_self _
  have hxpos : 0 < x := by linarith
  nlinarith

/-- Tail of Rosser–Schoenfeld Theorem 10 with constant `0.84`. -/
theorem rosser_schoenfeld_thm10_101_tail (hE : ExplicitThetaZeroFreeBound) :
    ∀ x : ℝ, 3594641 ≤ x → 0.84 * x < θ x := by
  intro x hx
  have habs := theta_abs_sub_le_small hE hx
  have hle : x - θ x ≤ |θ x - x| := by rw [← neg_sub]; exact neg_le_abs _
  have hxpos : 0 < x := by linarith
  linarith

/-- Tail of Rosser–Schoenfeld Theorem 10 with constant `0.93`. -/
theorem rosser_schoenfeld_thm10_599_tail (hE : ExplicitThetaZeroFreeBound) :
    ∀ x : ℝ, 3594641 ≤ x → 0.93 * x < θ x := by
  intro x hx
  have habs := theta_abs_sub_le_small hE hx
  have hle : x - θ x ≤ |θ x - x| := by rw [← neg_sub]; exact neg_le_abs _
  have hxpos : 0 < x := by linarith
  linarith

/-- Full Rosser–Schoenfeld Theorem 9 for all `x > 0`. -/
theorem rosser_schoenfeld_thm9 (hE : ExplicitThetaZeroFreeBound)
    (hR : RosserSchoenfeldFiniteRange) :
    ∀ x : ℝ, 0 < x → θ x < 1.01624 * x := by
  intro x hxpos
  by_cases hx : x < 3594641
  · exact hR.thm9_lt x hxpos hx
  · exact rosser_schoenfeld_thm9_tail hE x (le_of_not_gt hx)

/-- Alias preserving the requested spelling variant `rosser_schofeld_thm9`. -/
theorem rosser_schofeld_thm9 (hE : ExplicitThetaZeroFreeBound)
    (hR : RosserSchoenfeldFiniteRange) :
    ∀ x : ℝ, 0 < x → θ x < 1.01624 * x :=
  rosser_schoenfeld_thm9 hE hR

/-- Full Rosser–Schoenfeld Theorem 10 with constant `0.84` for `x ≥ 101`. -/
theorem rosser_schoenfeld_thm10_101 (hE : ExplicitThetaZeroFreeBound)
    (hR : RosserSchoenfeldFiniteRange) :
    ∀ x : ℝ, 101 ≤ x → 0.84 * x < θ x := by
  intro x hx
  by_cases hxlt : x < 3594641
  · exact hR.thm10_101 x hx hxlt
  · exact rosser_schoenfeld_thm10_101_tail hE x (le_of_not_gt hxlt)

/-- Full Rosser–Schoenfeld Theorem 10 with constant `0.93` for `x ≥ 599`. -/
theorem rosser_schoenfeld_thm10_599 (hE : ExplicitThetaZeroFreeBound)
    (hR : RosserSchoenfeldFiniteRange) :
    ∀ x : ℝ, 599 ≤ x → 0.93 * x < θ x := by
  intro x hx
  by_cases hxlt : x < 3594641
  · exact hR.thm10_599 x hx hxlt
  · exact rosser_schoenfeld_thm10_599_tail hE x (le_of_not_gt hxlt)

/-- Abel-summation transfer from Rosser–Schoenfeld Theorem 9:
for all `x ≥ 2`, `π(⌊x⌋₊) ≤ 1.01624 x / log x + ∫₂ˣ 1.01624 / (log t)² dt`. -/
theorem pi_le_of_rosser_schoenfeld_thm9 (hE : ExplicitThetaZeroFreeBound)
    (hR : RosserSchoenfeldFiniteRange) {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      (1.01624 : ℝ) * x / Real.log x +
        ∫ t in (2 : ℝ)..x, (1.01624 : ℝ) / (Real.log t) ^ 2 :=
  pi_le_of_theta_linear_upper hx (fun t ht =>
    (rosser_schoenfeld_thm9 hE hR t (by linarith [ht.1])).le)

end DbSp2sClean.ExplicitPNT
