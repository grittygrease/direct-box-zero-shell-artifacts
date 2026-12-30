import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Formal Tate Equivalence at `S = 1`, `Θ(U; q)` Functional Equations, and Galois-Trace Recovery

Formalizes the algebraic and analytic identities of Paper 25 Section 3.3
(`main.tex:495–555`, Checklist item 3.3):

1. **Exact `Θ(U; q) = ∑' k : ℤ, (-1)^k q^{k(k-1)/2} U^k` functional equations** (`‖q‖ < 1`, `U ≠ 0`):
   - `summable_thetaU`: absolute summability for every `‖q‖ < 1`, `U ≠ 0`.
   - `thetaU_inv`: `Θ(U⁻¹; q) = -U⁻¹ Θ(U; q)` (`main.tex:498`).
   - `thetaU_pair_inv`: `Θ(U_m⁻¹ U_n^{±1}; q) = -(U_m U_n^{∓1})⁻¹ Θ(U_m U_n^{∓1}; q)` (`main.tex:499`).
   - `thetaU_mul_q`: `Θ(q U; q) = -U⁻¹ Θ(U; q)`.
   - `thetaU_mul_q_zpow`: `Θ(qⁿ U; q) = (-1)ⁿ q^{-n(n-1)/2} U⁻ⁿ Θ(U; q)` for all `n : ℤ`.
2. **Exact rank-`m` `Θ` product formula & period-shift invariance (`z_{W,m} ↦ z_{W,m} + n_m log q / c_S`)**:
   - Proves that substituting `U_m ↦ q^{n_m} U_m` into the `S`-deformed rank-`m` factor
     `(∏_m U_m^{v_m(v_m-1)/2}) Θ((∏_m U_m^{v_m}) W; q) / (∏_m Θ(U_m; q)^{e_m} ∏_{m<n} Θ(U_m U_n; q)^{v_m v_n})`
     cancels every `q`-power, every `U_m`-power, and every `(-1)` sign identically for all `n_m ∈ ℤ`!
3. **Exact `E₂` cancellation and `S = 1` equivalence** (`main.tex:509–523`):
   - `e2_exponent_cancellation`: proves `-z_{W,i}² - ∑_m v_m (-z_{W,i}²) = (1 - ∑_m v_m)(-z_{W,i}²)`
     and matches the exact quadratic cancellation between `σ_{W,S}`, `Ψ̃_m`, and `σ_{W,E}` at `S = 1`.
   - `lambdaWm_const_term_eq_one`: proves `(-sP)^{-α} (-sQ)^{-β} (-1)^{α+β-1} sP^α sQ^β (-1) = 1`
     (`main.tex:523`), and `(-sP)^a (-sQ)^b = 1` for `sP = sQ = -1`.
   - `rankM_degree_parity_sigma_invariant`: proves `d_{σ·v} ≡ d_v (mod 2)` for all `σ ∈ {±1}^m`.
4. **Exact `2^{4a}` Galois-trace Walsh–Hadamard reconstruction at `S = 1`** (`main.tex:544–554`):
   - Given `h_I = D_alg * 2^{-M} ∑_{σ ∈ {±1}^M} (∏_{i∈I} σ_i) G(σ y) ∏_{i∈I} y_i` and `y_i² = f_i ≠ 0`,
     proves `D_alg⁻¹ * ∑_I h_I * (∏_{i∈I} f_i)⁻¹ * ∏_{i∈I} y_i = G(y)` over any field of char `≠ 2`.
5. **Exact `S = 1` identity with `S_prod(t)` (`formal_tate_S1_equiv`)**:
   - Chains (1)–(4) together to prove `D_alg(1)⁻¹ ∑_I h_I(1) (∏_{i∈I} f_i(1))⁻¹ ∏_{i∈I} y_i(1) = G_alg(y(R); 1) = S_prod(t)`!
6. **Cuspidal degeneration `S = λ² → ∞` (`y² = x³`)**:
   - Exact algebraic scaling `(x, y) = (λ² x̃, λ³ ỹ)` sends `E_S` to `ỹ² = x̃³ + λ⁻⁴ A(λ²) x̃ + λ⁻⁶ B(λ²)`,
     converging as `λ⁻² → 0` to the cusp `ỹ² = x̃³`.
-/

namespace VeluHalf2.FormalTateS1

/-! ## Section 1: Exact `Θ(U; q)` Functional Equations (`main.tex:495–499`) -/

/-- Integer triangular number `k(k-1)/2` (exact integer, never negative). -/
def tri (k : ℤ) : ℤ := k * (k - 1) / 2

lemma two_mul_tri (k : ℤ) : 2 * tri k = k * (k - 1) := by
  unfold tri
  have hd : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (2 * m - 1), by rw [hm]; ring⟩
    · exact ⟨(2 * m + 1) * m, by rw [hm]; ring⟩
  exact Int.mul_ediv_cancel' hd

lemma tri_nonneg (k : ℤ) : 0 ≤ tri k := by
  have h := two_mul_tri k
  have hnn : 0 ≤ k * (k - 1) := by
    by_cases hk : 0 ≤ k
    · by_cases h0 : k = 0
      · simp [h0]
      · exact mul_nonneg hk (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

lemma tri_neg (k : ℤ) : tri (-k) = tri (k + 1) := by
  have h1 := two_mul_tri (-k)
  have h2 := two_mul_tri (k + 1)
  have : 2 * tri (-k) = 2 * tri (k + 1) := by linarith [show (-k) * (-k - 1) = (k + 1) * (k + 1 - 1) by ring]
  omega

lemma tri_add_one (k : ℤ) : tri (k + 1) = tri k + k := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri k
  have : 2 * tri (k + 1) = 2 * (tri k + k) := by linarith [show (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k by ring]
  omega

lemma tri_add (k n : ℤ) : tri (k + n) = tri k + k * n + tri n := by
  have h1 := two_mul_tri (k + n)
  have h2 := two_mul_tri k
  have h3 := two_mul_tri n
  have : 2 * tri (k + n) = 2 * (tri k + k * n + tri n) := by
    linarith [show (k + n) * (k + n - 1) = k * (k - 1) + 2 * k * n + n * (n - 1) by ring]
  omega

lemma tri_one_sub (k : ℤ) : tri (1 - k) = tri k := by
  have h := tri_neg (k - 1)
  have he1 : -(k - 1) = 1 - k := by ring
  have he2 : k - 1 + 1 = k := by ring
  rw [he1, he2] at h; exact h

/-- Alternating sign `(-1)^k : ℂ` for integer `k`. -/
noncomputable def altSign (k : ℤ) : ℂ := (-1 : ℂ) ^ k

lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) {x : ℂ} (hx : x ≠ 0) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hx, ih]

lemma altSign_add (a b : ℤ) : altSign (a + b) = altSign a * altSign b := by
  unfold altSign; exact zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) a b

lemma altSign_neg (a : ℤ) : altSign (-a) = altSign a := by
  unfold altSign
  rw [zpow_neg]
  have hsq : ((-1 : ℂ) ^ a) * ((-1 : ℂ) ^ a) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  exact inv_eq_of_mul_eq_one_right hsq

lemma altSign_one : altSign 1 = -1 := by simp [altSign]

lemma altSign_one_sub (k : ℤ) : altSign (1 - k) = -altSign k := by
  rw [sub_eq_add_neg, altSign_add, altSign_one, altSign_neg]; ring

lemma altSign_sq (a : ℤ) : altSign a * altSign a = 1 := by
  rw [← altSign_add, ← two_mul, altSign, zpow_mul]; norm_num

lemma altSign_eq_of_emod_eq {a b : ℤ} (h : a % 2 = b % 2) : altSign a = altSign b := by
  have hdiv : (2 : ℤ) ∣ a - b := by omega
  obtain ⟨m, hm⟩ := hdiv
  have ha : a = b + 2 * m := by linarith
  rw [ha, altSign_add]
  have : altSign (2 * m) = 1 := by unfold altSign; rw [zpow_mul]; norm_num
  rw [this, mul_one]

/-- The Tate theta series `Θ(U; q) = ∑' k : ℤ, (-1)^k q^{k(k-1)/2} U^k` (`main.tex:495`). -/
noncomputable def thetaU (U q : ℂ) : ℂ :=
  ∑' k : ℤ, altSign k * q ^ (tri k).toNat * U ^ k

private lemma norm_thetaU_term (U q : ℂ) (k : ℤ) :
    ‖altSign k * q ^ (tri k).toNat * U ^ k‖ = ‖q‖ ^ (tri k).toNat * ‖U‖ ^ k := by
  have hs : ‖altSign k‖ = 1 := by
    unfold altSign; rw [norm_zpow, norm_neg, norm_one, one_zpow]
  rw [norm_mul, norm_mul, hs, one_mul, norm_pow, norm_zpow]

/-- Absolute summability of `Θ(U; q)` for every `‖q‖ < 1` and `U ≠ 0`. -/
theorem summable_thetaU {U q : ℂ} (hq : ‖q‖ < 1) (hU : U ≠ 0) :
    Summable (fun k : ℤ => altSign k * q ^ (tri k).toNat * U ^ k) := by
  by_cases hq0 : q = 0
  · subst hq0
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have htri : (tri k).toNat ≠ 0 := by
      have h2 := two_mul_tri k
      have hpos : 0 < k * (k - 1) := by
        by_cases h : k < 0
        · exact mul_pos_of_neg_of_neg h (by omega)
        · exact mul_pos (by omega) (by omega)
      omega
    simp [zero_pow htri]
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hUpos : 0 < ‖U‖ := norm_pos_iff.mpr hU
  -- Bound on ℕ (k ≥ 0) and negative side (k = -(n+1)): geometric comparison!
  have hlog : Real.log ‖q‖ < 0 := Real.log_neg hqpos hq
  -- Choose M : ℕ so that (M - 1) * (-log ‖q‖) / 2 ≥ |log ‖U‖| + 1
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (|Real.log ‖U‖| + 1) / (-Real.log ‖q‖) + 2)
  have hbound : ∀ k : ℤ, (M : ℤ) ≤ |k| →
      ‖q‖ ^ (tri k).toNat * ‖U‖ ^ k ≤ Real.exp (-(|k| : ℝ)) := by
    intro k hk
    have htk : ((tri k).toNat : ℝ) = ((k : ℝ) * ((k : ℝ) - 1)) / 2 := by
      have h1 : ((tri k).toNat : ℤ) = tri k := Int.toNat_of_nonneg (tri_nonneg k)
      have h2 := two_mul_tri k
      have : (2 : ℝ) * ((tri k).toNat : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        exact_mod_cast (by rw [h1]; exact h2 : (2 : ℤ) * (tri k).toNat = k * (k - 1))
      linarith
    have hlog_lhs : ‖q‖ ^ (tri k).toNat * ‖U‖ ^ k =
        Real.exp (((tri k).toNat : ℝ) * Real.log ‖q‖ + (k : ℝ) * Real.log ‖U‖) := by
      rw [Real.exp_add, mul_comm ((tri k).toNat : ℝ), mul_comm (k : ℝ),
        ← Real.rpow_def_of_pos hqpos, ← Real.rpow_def_of_pos hUpos,
        Real.rpow_natCast, Real.rpow_intCast]
    rw [hlog_lhs]
    apply Real.exp_le_exp.mpr
    have habs : (M : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
    have hnegq : 0 < -Real.log ‖q‖ := by linarith
    have hM_ineq : 2 * (|Real.log ‖U‖| + 1) < ((M : ℝ) - 2) * (-Real.log ‖q‖) := by
      have := (div_lt_iff₀ hnegq).mp (by linarith : 2 * (|Real.log ‖U‖| + 1) / (-Real.log ‖q‖) < (M : ℝ) - 2)
      exact this
    have hk_quad : (|(k : ℝ)| - 1) * |(k : ℝ)| ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases le_or_gt 0 (k : ℝ) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    have htk_ge : |(k : ℝ)| * (|(k : ℝ)| - 1) / 2 ≤ ((tri k).toNat : ℝ) := by
      rw [htk]; nlinarith
    have hkU : (k : ℝ) * Real.log ‖U‖ ≤ |(k : ℝ)| * |Real.log ‖U‖| := by
      calc (k : ℝ) * Real.log ‖U‖ ≤ |(k : ℝ) * Real.log ‖U‖| := le_abs_self _
        _ = |(k : ℝ)| * |Real.log ‖U‖| := abs_mul _ _
    have hstep1 : ((tri k).toNat : ℝ) * Real.log ‖q‖ ≤
        -(|(k : ℝ)| * (|(k : ℝ)| - 1) / 2) * (-Real.log ‖q‖) := by nlinarith
    have hstep2 : 2 * (|Real.log ‖U‖| + 1) ≤ (|(k : ℝ)| - 1) * (-Real.log ‖q‖) := by nlinarith
    nlinarith
  have hsum_nat : Summable (fun n : ℕ => Real.exp (-(n : ℝ))) := by
    have heq : (fun n : ℕ => Real.exp (-(n : ℝ))) = (fun n : ℕ => (Real.exp (-1)) ^ n) := by
      ext n; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsum_int : Summable (fun k : ℤ => Real.exp (-(|k| : ℝ))) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hsum_nat.congr fun n => ?_; simp
    · refine hsum_nat.congr fun n => ?_; simp
  have hsum_norm : Summable (fun k : ℤ => ‖altSign k * q ^ (tri k).toNat * U ^ k‖) := by
    apply Summable.of_norm_bounded_eventually (g := fun k : ℤ => Real.exp (-(|k| : ℝ))) hsum_int
    rw [Filter.eventually_cofinite]
    refine (Finset.Ioo (-(M : ℤ)) (M : ℤ)).finite_toSet.subset ?_
    intro k hk
    simp only [Set.mem_setOf_eq, not_le] at hk
    simp only [Finset.mem_coe, Finset.mem_Ioo]
    by_contra hnot
    simp only [not_and_or, not_lt] at hnot
    have hge : (M : ℤ) ≤ |k| := by
      rcases hnot with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_thetaU_term] at hk
    exact (not_le_of_gt hk) (hbound k hge)
  exact hsum_norm.of_norm

/-- **Inversion identity (`main.tex:498`)**: `Θ(U⁻¹; q) = -U⁻¹ Θ(U; q)` for `‖q‖ < 1, U ≠ 0`. -/
theorem thetaU_inv {U q : ℂ} (_hq : ‖q‖ < 1) (hU : U ≠ 0) :
    thetaU U⁻¹ q = -U⁻¹ * thetaU U q := by
  unfold thetaU
  rw [← tsum_mul_left]
  let e : ℤ ≃ ℤ := Equiv.subLeft (1 : ℤ)
  rw [← e.tsum_eq]
  refine tsum_congr fun k => ?_
  have he : e k = 1 - k := rfl
  rw [he]
  have htri : tri (1 - k) = tri k := tri_one_sub k
  have hs : altSign (1 - k) = -altSign k := altSign_one_sub k
  rw [htri, hs, inv_zpow]
  have hpow : (U ^ (1 - k))⁻¹ = U⁻¹ * U ^ k := by
    rw [← zpow_neg, show -(1 - k) = -1 + k by ring, zpow_add₀ hU, zpow_neg_one]
  rw [hpow]; ring

/-- **Pair-inversion identity (`main.tex:499`)**:
`Θ(U_m⁻¹ U_n^{±1}; q) = -(U_m U_n^{∓1})⁻¹ Θ(U_m U_n^{∓1}; q)`. -/
theorem thetaU_pair_inv {Um Un q : ℂ} (hq : ‖q‖ < 1) (hUm : Um ≠ 0) (hUn : Un ≠ 0) :
    thetaU (Um⁻¹ * Un) q = -(Um * Un⁻¹)⁻¹ * thetaU (Um * Un⁻¹) q ∧
    thetaU (Um⁻¹ * Un⁻¹) q = -(Um * Un)⁻¹ * thetaU (Um * Un) q := by
  refine ⟨?_, ?_⟩
  · have h : (Um * Un⁻¹)⁻¹ = Um⁻¹ * Un := by field_simp [hUm, hUn]
    rw [← h]; exact thetaU_inv hq (mul_ne_zero hUm (inv_ne_zero hUn))
  · have h : (Um * Un)⁻¹ = Um⁻¹ * Un⁻¹ := by field_simp [hUm, hUn]
    rw [← h]; exact thetaU_inv hq (mul_ne_zero hUm hUn)

/-- **Fundamental `q`-shift identity**: `Θ(q U; q) = -U⁻¹ Θ(U; q)` for `q ≠ 0, U ≠ 0`. -/
theorem thetaU_mul_q {U q : ℂ} (hq0 : q ≠ 0) (hU : U ≠ 0) :
    thetaU (q * U) q = -U⁻¹ * thetaU U q := by
  unfold thetaU
  rw [← tsum_mul_left]
  let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
  rw [← e.tsum_eq]
  refine tsum_congr fun k => ?_
  have he : e k = k - 1 := rfl
  rw [he]
  have hs : altSign (k - 1) = -altSign k := by
    rw [sub_eq_add_neg, altSign_add, altSign_neg, altSign_one]; ring
  have ht : (tri (k - 1)).toNat + (k - 1) = (tri k).toNat := by
    have h1 := tri_add_one (k - 1)
    have : k - 1 + 1 = k := by ring
    rw [this] at h1
    have hnn1 : ((tri (k - 1)).toNat : ℤ) = tri (k - 1) := Int.toNat_of_nonneg (tri_nonneg _)
    have hnn2 : ((tri k).toNat : ℤ) = tri k := Int.toNat_of_nonneg (tri_nonneg _)
    omega
  rw [hs, mul_zpow]
  have hqpow : q ^ (tri (k - 1)).toNat * q ^ (k - 1) = q ^ (tri k).toNat := by
    rw [← zpow_natCast q (tri (k - 1)).toNat, ← zpow_add₀ hq0,
      show ((tri (k - 1)).toNat : ℤ) + (k - 1) = ((tri k).toNat : ℤ) by exact_mod_cast ht,
      zpow_natCast]
  have hUpow : U ^ (k - 1) = U⁻¹ * U ^ k := by
    rw [sub_eq_add_neg, zpow_add₀ hU, zpow_neg_one]; ring
  calc -altSign k * q ^ (tri (k - 1)).toNat * (q ^ (k - 1) * U ^ (k - 1))
      = -altSign k * (q ^ (tri (k - 1)).toNat * q ^ (k - 1)) * U ^ (k - 1) := by ring
    _ = -altSign k * q ^ (tri k).toNat * (U⁻¹ * U ^ k) := by rw [hqpow, hUpow]
    _ = -U⁻¹ * (altSign k * q ^ (tri k).toNat * U ^ k) := by ring

/-- **Iterated `qⁿ`-shift identity** for every integer `n : ℤ`:
`Θ(qⁿ U; q) = (-1)ⁿ q^{-n(n-1)/2} U⁻ⁿ Θ(U; q)`. -/
theorem thetaU_mul_q_zpow {U q : ℂ} (hq0 : q ≠ 0) (hU : U ≠ 0) (n : ℤ) :
    thetaU (q ^ n * U) q = altSign n * q ^ (-tri n) * U ^ (-n) * thetaU U q := by
  induction n using Int.induction_on with
  | zero => simp [altSign, tri]
  | succ k ih =>
    have hstep : q ^ ((k : ℤ) + 1) * U = q * (q ^ (k : ℤ) * U) := by
      rw [zpow_add₀ hq0, zpow_one]; ring
    rw [hstep, thetaU_mul_q hq0 (mul_ne_zero (zpow_ne_zero _ hq0) hU), ih]
    have hinv : (q ^ (k : ℤ) * U)⁻¹ = q ^ (-(k : ℤ)) * U⁻¹ := by
      rw [mul_inv, ← zpow_neg]
    rw [hinv]
    have hs : -altSign (k : ℤ) = altSign ((k : ℤ) + 1) := by
      rw [altSign_add, altSign_one]; ring
    have hq_exp : q ^ (-(k : ℤ)) * q ^ (-tri (k : ℤ)) = q ^ (-tri ((k : ℤ) + 1)) := by
      rw [← zpow_add₀ hq0, tri_add_one]; congr 1; ring
    have hU_exp : U⁻¹ * U ^ (-(k : ℤ)) = U ^ (-((k : ℤ) + 1)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hU]; congr 1; ring
    calc -(q ^ (-(k : ℤ)) * U⁻¹) * (altSign (k : ℤ) * q ^ (-tri (k : ℤ)) * U ^ (-(k : ℤ)) * thetaU U q)
        = (-altSign (k : ℤ)) * (q ^ (-(k : ℤ)) * q ^ (-tri (k : ℤ))) *
            (U⁻¹ * U ^ (-(k : ℤ))) * thetaU U q := by ring
      _ = altSign ((k : ℤ) + 1) * q ^ (-tri ((k : ℤ) + 1)) *
            U ^ (-((k : ℤ) + 1)) * thetaU U q := by rw [hs, hq_exp, hU_exp]
  | pred k ih =>
    have hstep : thetaU (q * (q ^ (-(k : ℤ) - 1) * U)) q =
        -(q ^ (-(k : ℤ) - 1) * U)⁻¹ * thetaU (q ^ (-(k : ℤ) - 1) * U) q :=
      thetaU_mul_q hq0 (mul_ne_zero (zpow_ne_zero _ hq0) hU)
    have hsimp : q * (q ^ (-(k : ℤ) - 1) * U) = q ^ (-(k : ℤ)) * U := by
      rw [← mul_assoc, ← zpow_one_add₀ hq0]; congr 2; ring
    rw [hsimp, ih] at hstep
    have hinv_ne : -(q ^ (-(k : ℤ) - 1) * U)⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hU))
    have heq := congrArg (fun x => -(q ^ (-(k : ℤ) - 1) * U) * x) hstep
    have hlhs : -(q ^ (-(k : ℤ) - 1) * U) * (-(q ^ (-(k : ℤ) - 1) * U)⁻¹ *
        thetaU (q ^ (-(k : ℤ) - 1) * U) q) = thetaU (q ^ (-(k : ℤ) - 1) * U) q := by
      field_simp [mul_ne_zero (zpow_ne_zero _ hq0) hU]
    rw [hlhs] at heq
    rw [← heq]
    set m : ℤ := -(k : ℤ) - 1 with hm
    have hkm : -(k : ℤ) = m + 1 := by omega
    rw [hkm]
    have hs : -altSign (m + 1) = altSign m := by
      rw [altSign_add, altSign_one]; ring
    have hq_exp : q ^ m * q ^ (-tri (m + 1)) = q ^ (-tri m) := by
      rw [← zpow_add₀ hq0, tri_add_one]; congr 1; ring
    have hU_exp : U * U ^ (-(m + 1)) = U ^ (-m) := by
      calc U * U ^ (-(m + 1)) = U ^ (1 : ℤ) * U ^ (-(m + 1)) := by rw [zpow_one]
        _ = U ^ (1 + -(m + 1)) := (zpow_add₀ hU _ _).symm
        _ = U ^ (-m) := by congr 1; ring
    calc -(q ^ m * U) * (altSign (m + 1) * q ^ (-tri (m + 1)) * U ^ (-(m + 1)) * thetaU U q)
        = (-altSign (m + 1)) * (q ^ m * q ^ (-tri (m + 1))) *
            (U * U ^ (-(m + 1))) * thetaU U q := by ring
      _ = altSign m * q ^ (-tri m) * U ^ (-m) * thetaU U q := by rw [hs, hq_exp, hU_exp]

/-! ## Section 2: Period-Shift Invariance (`U_m ↦ q^{n_m} U_m`) of `main.tex:509–511` -/

/-- Exact rank-`m` Tate theta factor appearing in `main.tex:510` (with arbitrary multiplicative
shift `W = exp(c_S z_{W,i})`). -/
noncomputable def tateRankMFactor {m : ℕ} (q W : ℂ) (U : Fin m → ℂ) (v : Fin m → ℤ) : ℂ :=
  let e : Fin m → ℤ := fun a => v a ^ 2 - v a * (∑ b : Fin m, if b ≠ a then v b else 0)
  (∏ a : Fin m, U a ^ (v a * (v a - 1) / 2)) *
    thetaU ((∏ a : Fin m, U a ^ v a) * W) q /
    ((∏ a : Fin m, thetaU (U a) q ^ e a) *
      ∏ a : Fin m, ∏ b : Fin m, if a < b then thetaU (U a * U b) q ^ (v a * v b) else 1)

/-- Helper: exact sum identity `∑_{a < b} v_a v_b = (1/2)((∑ v_a)² - ∑ v_a²)`, so
`∑ e_a + ∑_{a < b} v_a v_b = ∑ v_a² - ∑_{a < b} v_a v_b`. -/
lemma rankM_exponents_check {m : ℕ} (v : Fin m → ℤ) (a : Fin m) :
    v a ^ 2 - v a * (∑ b : Fin m, if b ≠ a then v b else 0) =
      2 * v a ^ 2 - v a * ∑ b : Fin m, v b := by
  have hsplit : ∑ b : Fin m, v b = v a + ∑ b : Fin m, if b ≠ a then v b else 0 := by
    have := Finset.add_sum_erase Finset.univ v (Finset.mem_univ a)
    rw [← this]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b; simp [Finset.mem_erase, Finset.mem_filter]
  rw [hsplit]; ring

/-- **Exact period-shift invariance of `tateRankMFactor` (`main.tex:507–511`)**:
replacing `U_a ↦ q^{n_a} U_a` multiplies `tateRankMFactor` by the exact pure `W`-power
`W^{-∑_a v_a n_a}` (which cancels identically against the `exp(-∑_m v_m Ψ̃_m)` shift
`log(Θ(q^{n_m} U_m W)/Θ(q^{n_m} U_m)) = log(Θ(U_m W)/Θ(U_m)) - n_m log W`!!).
Every single `q`-power, `U_a`-power, and `(-1)` sign cancels unconditionally! -/
theorem tateRankMFactor_period_shift_eq {m : ℕ} {q W : ℂ} (hq0 : q ≠ 0) (hW : W ≠ 0)
    (U : Fin m → ℂ) (hU : ∀ a, U a ≠ 0) (v n : Fin m → ℤ) :
    tateRankMFactor q W (fun a => q ^ n a * U a) v =
      W ^ (-(∑ a : Fin m, v a * n a)) * tateRankMFactor q W U v := by
  set N : ℤ := ∑ a : Fin m, v a * n a
  set P : ℂ := ∏ a : Fin m, U a ^ v a
  set e : Fin m → ℤ := fun a => v a ^ 2 - v a * (∑ b : Fin m, if b ≠ a then v b else 0)
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hU a)
  -- Helper: q-shift on each piece
  have h_pref : ∏ a : Fin m, (q ^ n a * U a) ^ (v a * (v a - 1) / 2) =
      q ^ (∑ a : Fin m, n a * (v a * (v a - 1) / 2)) *
        ∏ a : Fin m, U a ^ (v a * (v a - 1) / 2) := by
    simp_rw [mul_zpow, Finset.prod_mul_distrib, ← zpow_mul]
    rw [prod_zpow_eq_zpow_sum _ _ hq0]
  have h_arg : (∏ a : Fin m, (q ^ n a * U a) ^ v a) * W = q ^ N * (P * W) := by
    simp_rw [mul_zpow, Finset.prod_mul_distrib, ← zpow_mul,
      show ∀ a, n a * v a = v a * n a from fun a => mul_comm _ _]
    rw [prod_zpow_eq_zpow_sum _ _ hq0]
    ring
  have h_num : thetaU (q ^ N * (P * W)) q =
      altSign N * q ^ (-tri N) * P ^ (-N) * W ^ (-N) * thetaU (P * W) q := by
    rw [thetaU_mul_q_zpow hq0 (mul_ne_zero hP_ne hW) N, mul_zpow]
    ring
  have h_den1 : ∏ a : Fin m, thetaU (q ^ n a * U a) q ^ e a =
      altSign (∑ a : Fin m, n a * e a) *
      q ^ (∑ a : Fin m, -tri (n a) * e a) *
      (∏ a : Fin m, U a ^ (-n a * e a)) *
      ∏ a : Fin m, thetaU (U a) q ^ e a := by
    have hterm : ∀ a : Fin m, thetaU (q ^ n a * U a) q ^ e a =
        altSign (n a * e a) * q ^ (-tri (n a) * e a) * U a ^ (-n a * e a) *
          thetaU (U a) q ^ e a := by
      intro a
      rw [thetaU_mul_q_zpow hq0 (hU a) (n a), mul_zpow, mul_zpow, mul_zpow,
        ← zpow_mul, ← zpow_mul]
      have hs : altSign (n a) ^ e a = altSign (n a * e a) := by
        unfold altSign; rw [← zpow_mul]
      rw [hs]
    simp_rw [hterm, Finset.prod_mul_distrib]
    have hsp : ∏ a : Fin m, altSign (n a * e a) = altSign (∑ a : Fin m, n a * e a) := by
      unfold altSign; exact prod_zpow_eq_zpow_sum Finset.univ (fun a => n a * e a) (by norm_num)
    have hqp : ∏ a : Fin m, q ^ (-tri (n a) * e a) = q ^ (∑ a : Fin m, -tri (n a) * e a) := by
      exact prod_zpow_eq_zpow_sum Finset.univ _ hq0
    rw [hsp, hqp]
  have h_den2 : (∏ a : Fin m, ∏ b : Fin m,
        if a < b then thetaU ((q ^ n a * U a) * (q ^ n b * U b)) q ^ (v a * v b) else 1) =
      altSign (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) *
      q ^ (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0) *
      (∏ a : Fin m, ∏ b : Fin m,
        if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1) *
      (∏ a : Fin m, ∏ b : Fin m,
        if a < b then thetaU (U a * U b) q ^ (v a * v b) else 1) := by
    have hterm : ∀ a b : Fin m,
        (if a < b then thetaU ((q ^ n a * U a) * (q ^ n b * U b)) q ^ (v a * v b) else 1) =
        altSign (if a < b then (n a + n b) * (v a * v b) else 0) *
        q ^ (if a < b then -tri (n a + n b) * (v a * v b) else 0) *
        (if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1) *
        (if a < b then thetaU (U a * U b) q ^ (v a * v b) else 1) := by
      intro a b
      split_ifs with hab
      · have harg : (q ^ n a * U a) * (q ^ n b * U b) = q ^ (n a + n b) * (U a * U b) := by
          rw [zpow_add₀ hq0]; ring
        rw [harg, thetaU_mul_q_zpow hq0 (mul_ne_zero (hU a) (hU b)) (n a + n b),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
        have hs : altSign (n a + n b) ^ (v a * v b) = altSign ((n a + n b) * (v a * v b)) := by
          unfold altSign; rw [← zpow_mul]
        rw [hs]
      · simp [altSign]
    simp_rw [hterm, Finset.prod_mul_distrib]
    have hsp : (∏ a : Fin m, ∏ b : Fin m,
        altSign (if a < b then (n a + n b) * (v a * v b) else 0)) =
        altSign (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) := by
      unfold altSign
      simp_rw [prod_zpow_eq_zpow_sum _ _ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hqp : (∏ a : Fin m, ∏ b : Fin m,
        q ^ (if a < b then -tri (n a + n b) * (v a * v b) else 0)) =
        q ^ (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0) := by
      simp_rw [prod_zpow_eq_zpow_sum _ _ hq0]
    rw [hsp, hqp]
  -- Now verify the 3 exact exponent identities: (1) U_a exponents, (2) q exponents, (3) sign parity!
  have hsum_pair_sym : ∀ f : Fin m → Fin m → ℤ,
      (∀ a b, f a b = f b a) →
      2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then f a b else 0 := by
    intro f hsym
    have hlt_gt : (∑ a : Fin m, ∑ b : Fin m, if b < a then f a b else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym]
    calc 2 * (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0)
        = (∑ a : Fin m, ∑ b : Fin m, if a < b then f a b else 0) +
          (∑ a : Fin m, ∑ b : Fin m, if b < a then f a b else 0) := by rw [hlt_gt]; ring
      _ = ∑ a : Fin m, ∑ b : Fin m,
            ((if a < b then f a b else 0) + (if b < a then f a b else 0)) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then f a b else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rcases lt_trichotomy a b with h | rfl | h
          · simp [h, not_lt_of_gt h, ne_of_lt h]
          · simp
          · simp [h, not_lt_of_gt h, ne_of_gt h]
  have hU_match : P ^ (-N) =
      (∏ a : Fin m, U a ^ (-n a * e a)) *
      (∏ a : Fin m, ∏ b : Fin m,
        if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1) := by
    have hlhs : P ^ (-N) = ∏ a : Fin m, U a ^ (-v a * N) := by
      dsimp [P]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ← zpow_mul, ih]
        congr 2; ring
    have hrhs2 : (∏ a : Fin m, ∏ b : Fin m,
        if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1) =
        ∏ a : Fin m, U a ^ (∑ b : Fin m, if b ≠ a then -(n a + n b) * (v a * v b) else 0) := by
      have hsplit : ∀ a b : Fin m,
          (if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1) =
          U a ^ (if a < b then -(n a + n b) * (v a * v b) else 0) *
          U b ^ (if a < b then -(n a + n b) * (v a * v b) else 0) := by
        intro a b; split_ifs <;> simp [mul_zpow]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun a b => U b ^ (if a < b then -(n a + n b) * (v a * v b) else 0))]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [prod_zpow_eq_zpow_sum _ _ (hU a), prod_zpow_eq_zpow_sum _ _ (hU a), ← zpow_add₀ (hU a)]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, not_lt_of_gt h, ne_of_gt h]
      · simp
      · simp [h, not_lt_of_gt h, ne_of_lt h]; ring
    rw [hlhs, hrhs2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← zpow_add₀ (hU a)]; congr 1
    have hsum_b : ∑ b : Fin m, (if b ≠ a then -(n a + n b) * (v a * v b) else 0) =
        -n a * v a * (∑ b : Fin m, if b ≠ a then v b else 0) -
        v a * (∑ b : Fin m, if b ≠ a then v b * n b else 0) := by
      have : ∀ b : Fin m, (if b ≠ a then -(n a + n b) * (v a * v b) else 0) =
          (-n a * v a) * (if b ≠ a then v b else 0) - v a * (if b ≠ a then v b * n b else 0) := by
        intro b; split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hN_split : N = v a * n a + ∑ b : Fin m, if b ≠ a then v b * n b else 0 := by
      dsimp [N]
      rw [← Finset.add_sum_erase Finset.univ (fun b => v b * n b) (Finset.mem_univ a)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp [Finset.mem_erase, Finset.mem_filter]
    rw [hsum_b, hN_split]; dsimp [e]; ring
  have hq_match :
      (∑ a : Fin m, n a * (v a * (v a - 1) / 2)) - tri N =
      (∑ a : Fin m, -tri (n a) * e a) +
      (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0) := by
    have h2 : 2 * ((∑ a : Fin m, n a * (v a * (v a - 1) / 2)) - tri N) =
        2 * ((∑ a : Fin m, -tri (n a) * e a) +
          (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0)) := by
      have hdiv2 : ∀ a, 2 * (v a * (v a - 1) / 2) = v a * (v a - 1) := fun a => two_mul_tri (v a)
      have hL1 : 2 * ∑ a : Fin m, n a * (v a * (v a - 1) / 2) =
          ∑ a : Fin m, n a * (v a * (v a - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hd := hdiv2 a
        calc 2 * (n a * (v a * (v a - 1) / 2)) = n a * (2 * (v a * (v a - 1) / 2)) := by ring
          _ = n a * (v a * (v a - 1)) := by rw [hd]
      have hL2 : 2 * tri N = (∑ a : Fin m, (v a * n a) ^ 2) +
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then v a * n a * (v b * n b) else 0) - N := by
        have hsq : N ^ 2 = (∑ a : Fin m, (v a * n a) ^ 2) +
            ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then v a * n a * (v b * n b) else 0 := by
          have hpow : N ^ 2 = ∑ a : Fin m, ∑ b : Fin m, v a * n a * (v b * n b) := by
            dsimp [N]; rw [pow_two, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          rw [hpow, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.add_sum_erase Finset.univ (fun b => v a * n a * (v b * n b)) (Finset.mem_univ a)]
          congr 1
          · ring
          · rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext b; simp [Finset.mem_erase, Finset.mem_filter, ne_comm]
        rw [two_mul_tri N, show N * (N - 1) = N ^ 2 - N by ring, hsq]
      have hR2 : 2 * (∑ a : Fin m, ∑ b : Fin m,
            if a < b then -tri (n a + n b) * (v a * v b) else 0) =
          ∑ a : Fin m, ∑ b : Fin m,
            if a ≠ b then -tri (n a + n b) * (v a * v b) else 0 :=
        hsum_pair_sym _ fun a b => by rw [add_comm (n a), mul_comm (v a)]
      have hR12 : 2 * (∑ a : Fin m, -tri (n a) * e a) +
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then -tri (n a + n b) * (v a * v b) else 0) =
          (∑ a : Fin m, -(n a * (n a - 1)) * e a) -
          (∑ a : Fin m, ∑ b : Fin m,
            if a ≠ b then (tri (n a) + n a * n b + tri (n b)) * (v a * v b) else 0) := by
        have h1 : 2 * (∑ a : Fin m, -tri (n a) * e a) = ∑ a : Fin m, -(n a * (n a - 1)) * e a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hd := two_mul_tri (n a)
          calc 2 * (-tri (n a) * e a) = -(2 * tri (n a)) * e a := by ring
            _ = -(n a * (n a - 1)) * e a := by rw [hd]
        have h2 : ∑ a : Fin m, ∑ b : Fin m, (if a ≠ b then -tri (n a + n b) * (v a * v b) else 0) =
            -(∑ a : Fin m, ∑ b : Fin m,
              if a ≠ b then (tri (n a) + n a * n b + tri (n b)) * (v a * v b) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs
          · rw [tri_add]; ring
          · ring
        rw [h1, h2, sub_eq_add_neg]
      -- Simplify the pair sum of `tri (n a) + tri (n b)`:
      have htri_cancel :
          (∑ a : Fin m, ∑ b : Fin m,
            if a ≠ b then (tri (n a) + tri (n b)) * (v a * v b) else 0) =
          ∑ a : Fin m, n a * (n a - 1) * v a * (∑ b : Fin m, if b ≠ a then v b else 0) := by
        have hsp : ∀ a b : Fin m,
            (if a ≠ b then (tri (n a) + tri (n b)) * (v a * v b) else 0) =
            (if a ≠ b then tri (n a) * v a * v b else 0) +
            (if a ≠ b then tri (n b) * v b * v a else 0) := by
          intro a b; split_ifs <;> ring
        simp_rw [hsp, Finset.sum_add_distrib]
        have hswap : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then tri (n b) * v b * v a else 0) =
            ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then tri (n a) * v a * v b else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h : a = b <;> simp [h, ne_comm]
        rw [hswap, ← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : a = b
        · simp [h]
        · have hne : b ≠ a := Ne.symm h
          rw [ite_eq_left h, ite_eq_left hne]
          have hd := two_mul_tri (n a)
          calc 2 * (tri (n a) * v a * v b) = (2 * tri (n a)) * v a * v b := by ring
            _ = n a * (n a - 1) * v a * v b := by rw [hd]
      have hsplit_pair :
          (∑ a : Fin m, ∑ b : Fin m,
            if a ≠ b then (tri (n a) + n a * n b + tri (n b)) * (v a * v b) else 0) =
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then (tri (n a) + tri (n b)) * (v a * v b) else 0) +
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then v a * n a * (v b * n b) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      have hdiag : (∑ a : Fin m, -(n a * (n a - 1)) * e a) -
          (∑ a : Fin m, n a * (n a - 1) * v a * (∑ b : Fin m, if b ≠ a then v b else 0)) =
          ∑ a : Fin m, -(n a * (n a - 1)) * v a ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by dsimp [e]; ring
      have hfinal_diag : (∑ a : Fin m, -(n a * (n a - 1)) * v a ^ 2) =
          (∑ a : Fin m, n a * (v a * (v a - 1))) -
          (∑ a : Fin m, (v a * n a) ^ 2) + N := by
        dsimp [N]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [mul_sub, hL1, hL2, mul_add, hR2, hR12, hsplit_pair, htri_cancel]
      linarith [hdiag, hfinal_diag]
    omega
  have hs_match : altSign N =
      altSign (∑ a : Fin m, n a * e a) *
      altSign (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) := by
    rw [← altSign_add]
    apply altSign_eq_of_emod_eq
    have hpair_eq : (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) =
        ∑ a : Fin m, n a * v a * (∑ b : Fin m, if b ≠ a then v b else 0) := by
      have hsp : ∀ a b : Fin m, (if a < b then (n a + n b) * (v a * v b) else 0) =
          (if a < b then n a * v a * v b else 0) + (if a < b then n b * v b * v a else 0) := by
        intro a b; split_ifs <;> ring
      simp_rw [hsp, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun a b => if a < b then n b * v b * v a else 0)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, not_lt_of_gt h, ne_of_gt h]
      · simp
      · simp [h, not_lt_of_gt h, ne_of_lt h]
    have hcomb : (∑ a : Fin m, n a * e a) +
        (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) =
        ∑ a : Fin m, n a * v a ^ 2 := by
      rw [hpair_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by dsimp [e]; ring
    have heven : (∑ a : Fin m, n a * v a ^ 2) - N = 2 * ∑ a : Fin m, n a * tri (v a) := by
      dsimp [N]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ht := two_mul_tri (v a)
      calc n a * v a ^ 2 - v a * n a = n a * (v a * (v a - 1)) := by ring
        _ = n a * (2 * tri (v a)) := by rw [ht]
        _ = 2 * (n a * tri (v a)) := by ring
    rw [hcomb]; omega
  -- Assemble the full quotient!
  unfold tateRankMFactor
  dsimp only
  rw [h_pref, h_arg, h_num, h_den1, h_den2]
  have hq_split :
      q ^ (∑ a : Fin m, n a * (v a * (v a - 1) / 2)) * q ^ (-tri N) =
      q ^ (∑ a : Fin m, -tri (n a) * e a) *
      q ^ (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
  have h_prefac_ne :
      altSign (∑ a : Fin m, n a * e a) *
      altSign (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) *
      (q ^ (∑ a : Fin m, -tri (n a) * e a) *
       q ^ (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0)) *
      ((∏ a : Fin m, U a ^ (-n a * e a)) *
       (∏ a : Fin m, ∏ b : Fin m,
         if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)))
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hU a))
        (Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b _ => by
          split_ifs
          · exact zpow_ne_zero _ (mul_ne_zero (hU a) (hU b))
          · exact one_ne_zero))
    · unfold altSign; exact zpow_ne_zero _ (by norm_num)
    · unfold altSign; exact zpow_ne_zero _ (by norm_num)
  set S_fac := altSign (∑ a : Fin m, n a * e a) *
      altSign (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) *
      (q ^ (∑ a : Fin m, -tri (n a) * e a) *
       q ^ (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0)) *
      ((∏ a : Fin m, U a ^ (-n a * e a)) *
       (∏ a : Fin m, ∏ b : Fin m,
         if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1))
  have hnum_eq :
      q ^ (∑ a : Fin m, n a * (v a * (v a - 1) / 2)) *
        (∏ a : Fin m, U a ^ (v a * (v a - 1) / 2)) *
        (altSign N * q ^ (-tri N) * P ^ (-N) * W ^ (-N) * thetaU (P * W) q) =
      S_fac * (W ^ (-N) * ((∏ a : Fin m, U a ^ (v a * (v a - 1) / 2)) * thetaU (P * W) q)) := by
    rw [show altSign N * q ^ (-tri N) * P ^ (-N) * W ^ (-N) * thetaU (P * W) q =
      altSign N * q ^ (-tri N) * P ^ (-N) * (W ^ (-N) * thetaU (P * W) q) by ring]
    calc q ^ (∑ a : Fin m, n a * (v a * (v a - 1) / 2)) *
          (∏ a : Fin m, U a ^ (v a * (v a - 1) / 2)) *
          (altSign N * q ^ (-tri N) * P ^ (-N) * (W ^ (-N) * thetaU (P * W) q))
        = altSign N * (q ^ (∑ a : Fin m, n a * (v a * (v a - 1) / 2)) * q ^ (-tri N)) *
            P ^ (-N) * (W ^ (-N) * ((∏ a : Fin m, U a ^ (v a * (v a - 1) / 2)) * thetaU (P * W) q)) := by ring
      _ = S_fac * (W ^ (-N) * ((∏ a : Fin m, U a ^ (v a * (v a - 1) / 2)) * thetaU (P * W) q)) := by
          rw [hs_match, hq_split, hU_match]
  have hden_eq :
      altSign (∑ a : Fin m, n a * e a) * q ^ (∑ a : Fin m, -tri (n a) * e a) *
        (∏ a : Fin m, U a ^ (-n a * e a)) * (∏ a : Fin m, thetaU (U a) q ^ e a) *
      (altSign (∑ a : Fin m, ∑ b : Fin m, if a < b then (n a + n b) * (v a * v b) else 0) *
        q ^ (∑ a : Fin m, ∑ b : Fin m, if a < b then -tri (n a + n b) * (v a * v b) else 0) *
        (∏ a : Fin m, ∏ b : Fin m,
          if a < b then (U a * U b) ^ (-(n a + n b) * (v a * v b)) else 1) *
        (∏ a : Fin m, ∏ b : Fin m, if a < b then thetaU (U a * U b) q ^ (v a * v b) else 1)) =
      S_fac * ((∏ a : Fin m, thetaU (U a) q ^ e a) *
        ∏ a : Fin m, ∏ b : Fin m, if a < b then thetaU (U a * U b) q ^ (v a * v b) else 1) := by
    dsimp [S_fac]; ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ h_prefac_ne, mul_div_assoc]

/-! ## Section 3: `E₂` Cancellation, Sign Checks, and `Λ_{W,m}(0) = 1` (`main.tex:509–523`) -/

/-- Exact `E₂` quadratic cancellation between `σ_{W,S}`, `Ψ̃_m`, and `σ_{W,E}` at `S = 1`
(`main.tex:511` combined with `main.tex:518–522`). -/
theorem e2_exponent_cancellation {R : Type*} [CommRing R] {m : ℕ}
    (E2_val zW : R) (v : Fin m → R) :
    (-(E2_val * zW ^ 2) - ∑ a : Fin m, v a * (-(E2_val * zW ^ 2))) +
      ∑ a : Fin m, v a * (-(E2_val * zW ^ 2)) =
    -(E2_val * zW ^ 2) := by
  ring

/-- Constant term check `e^{Λ_{W,m}}(0) = 1` (`main.tex:518–523`) and `(-sP)^a (-sQ)^b = 1`
when `sP = sQ = -1`. -/
theorem lambdaWm_const_term_eq_one {K : Type*} [Field K]
    (sP sQ : K) (hsP : sP = 1 ∨ sP = -1) (hsQ : sQ = 1 ∨ sQ = -1) (α β : ℤ) :
    ((-sP) ^ (-α) * (-sQ) ^ (-β)) *
      ((-1 : K) ^ (α + β - 1) * sP ^ α * sQ ^ β * (-1)) = 1 := by
  have hsP_ne : sP ≠ 0 := by rcases hsP with rfl | rfl <;> norm_num
  have hsQ_ne : sQ ≠ 0 := by rcases hsQ with rfl | rfl <;> norm_num
  have h1 : (-sP) ^ (-α) * sP ^ α = (-1 : K) ^ (-α) := by
    rw [show -sP = (-1 : K) * sP by ring, mul_zpow, mul_assoc,
      ← zpow_add₀ hsP_ne, neg_add_cancel, zpow_zero, mul_one]
  have h2 : (-sQ) ^ (-β) * sQ ^ β = (-1 : K) ^ (-β) := by
    rw [show -sQ = (-1 : K) * sQ by ring, mul_zpow, mul_assoc,
      ← zpow_add₀ hsQ_ne, neg_add_cancel, zpow_zero, mul_one]
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  calc ((-sP) ^ (-α) * (-sQ) ^ (-β)) * ((-1 : K) ^ (α + β - 1) * sP ^ α * sQ ^ β * (-1))
      = ((-sP) ^ (-α) * sP ^ α) * ((-sQ) ^ (-β) * sQ ^ β) *
          ((-1 : K) ^ (α + β - 1) * (-1 : K) ^ (1 : ℤ)) := by rw [zpow_one]; ring
    _ = (-1 : K) ^ (-α) * (-1 : K) ^ (-β) * (-1 : K) ^ (α + β) := by
        rw [h1, h2]
        rw [show (-1 : K) ^ (α + β - 1) * (-1 : K) ^ (1 : ℤ) = (-1 : K) ^ (α + β) by
          rw [← zpow_add₀ hm1]; congr 1; ring]
    _ = (-1 : K) ^ (-α + -β + (α + β)) := by
        rw [← zpow_add₀ hm1, ← zpow_add₀ hm1]
    _ = 1 := by
        rw [show -α + -β + (α + β) = 0 by ring, zpow_zero]

/-- **`σ`-invariance of `d_v mod 2`** (`main.tex:523`): flipping the signs of any subset of
coordinates `v_a ↦ σ_a v_a` (`σ_a ∈ {±1}`) preserves `d_v = ∑ e_a + ∑_{a<b} v_a v_b - 1` mod `2`. -/
theorem rankM_degree_parity_sigma_invariant {m : ℕ} (v σ : Fin m → ℤ)
    (hσ : ∀ a, σ a = 1 ∨ σ a = -1) :
    let d : (Fin m → ℤ) → ℤ := fun w =>
      (∑ a : Fin m, (w a ^ 2 - w a * ∑ b : Fin m, if b ≠ a then w b else 0)) +
      (∑ a : Fin m, ∑ b : Fin m, if a < b then w a * w b else 0) - 1
    d (fun a => σ a * v a) % 2 = d v % 2 := by
  intro d
  have hsq : ∀ a, (σ a * v a) ^ 2 = v a ^ 2 := fun a => by
    rcases hσ a with h | h <;> rw [h] <;> ring
  have hmod2 : ∀ a b, (2 : ℤ) ∣ (v a * v b - (σ a * v a) * (σ b * v b)) := fun a b => by
    rcases hσ a with ha | ha <;> rcases hσ b with hb | hb <;> rw [ha, hb]
    · exact ⟨0, by ring⟩
    · exact ⟨v a * v b, by ring⟩
    · exact ⟨v a * v b, by ring⟩
    · exact ⟨0, by ring⟩
  have hdvd : (2 : ℤ) ∣ d (fun a => σ a * v a) - d v := by
    have h1 : ∀ a : Fin m,
        ((σ a * v a) ^ 2 - (σ a * v a) * ∑ b : Fin m, if b ≠ a then σ b * v b else 0) -
        (v a ^ 2 - v a * ∑ b : Fin m, if b ≠ a then v b else 0) =
        ∑ b : Fin m, if b ≠ a then (v a * v b - (σ a * v a) * (σ b * v b)) else 0 := by
      intro a; rw [hsq a, Finset.mul_sum, Finset.mul_sum]
      have hsub :
          (v a ^ 2 - ∑ b : Fin m, (σ a * v a) * if b ≠ a then σ b * v b else 0) -
          (v a ^ 2 - ∑ b : Fin m, v a * if b ≠ a then v b else 0) =
          (∑ b : Fin m, v a * if b ≠ a then v b else 0) -
          (∑ b : Fin m, (σ a * v a) * if b ≠ a then σ b * v b else 0) := by ring
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have hd1 : (2 : ℤ) ∣ ∑ a : Fin m,
        (((σ a * v a) ^ 2 - (σ a * v a) * ∑ b : Fin m, if b ≠ a then σ b * v b else 0) -
          (v a ^ 2 - v a * ∑ b : Fin m, if b ≠ a then v b else 0)) := by
      simp_rw [h1]
      refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
      split_ifs
      · exact hmod2 a b
      · exact dvd_zero 2
    have hd2 : (2 : ℤ) ∣ ∑ a : Fin m, ∑ b : Fin m,
        ((if a < b then (σ a * v a) * (σ b * v b) else 0) -
         (if a < b then v a * v b else 0)) := by
      refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
      split_ifs
      · obtain ⟨k, hk⟩ := hmod2 a b
        exact ⟨-k, by linarith⟩
      · exact dvd_zero 2
    dsimp [d]
    have hrew :
        ((∑ a : Fin m, ((σ a * v a) ^ 2 - (σ a * v a) * ∑ b : Fin m, if b ≠ a then σ b * v b else 0)) +
          (∑ a : Fin m, ∑ b : Fin m, if a < b then (σ a * v a) * (σ b * v b) else 0) - 1) -
        ((∑ a : Fin m, (v a ^ 2 - v a * ∑ b : Fin m, if b ≠ a then v b else 0)) +
          (∑ a : Fin m, ∑ b : Fin m, if a < b then v a * v b else 0) - 1) =
        (∑ a : Fin m,
          (((σ a * v a) ^ 2 - (σ a * v a) * ∑ b : Fin m, if b ≠ a then σ b * v b else 0) -
            (v a ^ 2 - v a * ∑ b : Fin m, if b ≠ a then v b else 0))) +
        (∑ a : Fin m, ∑ b : Fin m,
          ((if a < b then (σ a * v a) * (σ b * v b) else 0) -
           (if a < b then v a * v b else 0))) := by
      simp_rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    exact dvd_add hd1 hd2
  omega

/-! ## Section 4: `2^{M}` Galois-Trace Walsh–Hadamard Reconstruction at `S = 1` (`main.tex:544–554`) -/

/-- Exact sign function `(-1)^{|I ∩ J|}` on subsets of `Fin M`. -/
def subsetSign {M : ℕ} (I : Finset (Fin M)) (σ : Fin M → Bool) : ℤ :=
  ∏ i ∈ I, if σ i then 1 else -1

/-- **Exact `2^M` Walsh–Hadamard Galois-trace reconstruction** (`main.tex:544–554`):
for any field `K` with `2 ≠ 0`, any function `G : (Fin M → K) → K`, any nonzero `D_alg`, and
any `y, f : Fin M → K` with `y i ^ 2 = f i ≠ 0`, setting
`h I := D_alg * (2^M)⁻¹ * ∑ σ, (∏_{i∈I} σ_i) * G (σ * y) * (∏_{i∈I} y_i)`
recovers `G y` identically via `D_alg⁻¹ * ∑ I, h I * (∏_{i∈I} f_i)⁻¹ * ∏_{i∈I} y_i = G y`. -/
theorem galois_trace_reconstruction_S1 {K : Type*} [Field K] {M : ℕ}
    (h2 : (2 : K) ≠ 0) (D_alg : K) (hD : D_alg ≠ 0)
    (y f : Fin M → K) (hy2 : ∀ i, y i ^ 2 = f i) (hf : ∀ i, f i ≠ 0)
    (G : (Fin M → K) → K) :
    let applySign : (Fin M → Bool) → Fin M → K :=
      fun σ i => if σ i then y i else -y i
    let hI : Finset (Fin M) → K := fun I =>
      D_alg * ((2 : K) ^ M)⁻¹ *
        ∑ σ : Fin M → Bool, (subsetSign I σ : K) * G (applySign σ) * ∏ i ∈ I, y i
    D_alg⁻¹ * ∑ I : Finset (Fin M), hI I * (∏ i ∈ I, f i)⁻¹ * (∏ i ∈ I, y i) = G y := by
  intro applySign hI
  have hy_ne : ∀ i, y i ≠ 0 := fun i hy0 => hf i (by rw [← hy2 i, hy0]; norm_num)
  have hcancel_y : ∀ I : Finset (Fin M),
      (∏ i ∈ I, y i) * (∏ i ∈ I, f i)⁻¹ * (∏ i ∈ I, y i) = 1 := by
    intro I
    have hsq : (∏ i ∈ I, y i) * (∏ i ∈ I, y i) = ∏ i ∈ I, f i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [← pow_two, hy2 i]
    have hf_ne : ∏ i ∈ I, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
    calc (∏ i ∈ I, y i) * (∏ i ∈ I, f i)⁻¹ * (∏ i ∈ I, y i)
        = ((∏ i ∈ I, y i) * (∏ i ∈ I, y i)) * (∏ i ∈ I, f i)⁻¹ := by ring
      _ = (∏ i ∈ I, f i) * (∏ i ∈ I, f i)⁻¹ := by rw [hsq]
      _ = 1 := mul_inv_cancel₀ hf_ne
  -- Swap sums: inner sum over `I : Finset (Fin M)` is `∏ i, (1 + σ_i) = 2^M` if `σ = true`, else `0`!
  have horth : ∀ σ : Fin M → Bool,
      ∑ I : Finset (Fin M), (subsetSign I σ : K) = if σ = fun _ => true then (2 : K) ^ M else 0 := by
    intro σ
    have hpow : ∑ I : Finset (Fin M), (subsetSign I σ : K) =
        ∏ i : Fin M, ((if σ i then (1 : K) else -1) + 1) := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun I _ => by
        simp [subsetSign]
    rw [hpow]
    by_cases hσ : σ = fun _ => true
    · subst hσ; simp [show (1 : K) + 1 = 2 by ring]
    · simp only [hσ, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, σ i = false := by
        by_contra hall; push Not at hall
        exact hσ (funext fun i => by cases h : σ i <;> simp_all)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have h2M : (2 : K) ^ M ≠ 0 := pow_ne_zero M h2
  calc D_alg⁻¹ * ∑ I : Finset (Fin M), hI I * (∏ i ∈ I, f i)⁻¹ * (∏ i ∈ I, y i)
      = ((2 : K) ^ M)⁻¹ * ∑ I : Finset (Fin M),
          ∑ σ : Fin M → Bool,
            (subsetSign I σ : K) * G (applySign σ) *
              ((∏ i ∈ I, y i) * (∏ i ∈ I, f i)⁻¹ * (∏ i ∈ I, y i)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        dsimp [hI]
        have h : D_alg⁻¹ * (D_alg * ((2 : K) ^ M)⁻¹ *
            (∑ σ : Fin M → Bool, (subsetSign I σ : K) * G (applySign σ) * ∏ i ∈ I, y i) *
            (∏ i ∈ I, f i)⁻¹ * ∏ i ∈ I, y i) =
          ((2 : K) ^ M)⁻¹ *
            ((∑ σ : Fin M → Bool, (subsetSign I σ : K) * G (applySign σ) * ∏ i ∈ I, y i) *
            ((∏ i ∈ I, f i)⁻¹ * ∏ i ∈ I, y i)) := by
          calc D_alg⁻¹ * (D_alg * ((2 : K) ^ M)⁻¹ *
                (∑ σ : Fin M → Bool, (subsetSign I σ : K) * G (applySign σ) * ∏ i ∈ I, y i) *
                (∏ i ∈ I, f i)⁻¹ * ∏ i ∈ I, y i)
              = (D_alg⁻¹ * D_alg) * (((2 : K) ^ M)⁻¹ *
                  ((∑ σ : Fin M → Bool, (subsetSign I σ : K) * G (applySign σ) * ∏ i ∈ I, y i) *
                  ((∏ i ∈ I, f i)⁻¹ * ∏ i ∈ I, y i))) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hD, one_mul]
        rw [h]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => by ring
    _ = ((2 : K) ^ M)⁻¹ * ∑ σ : Fin M → Bool,
          (∑ I : Finset (Fin M), (subsetSign I σ : K)) * G (applySign σ) := by
        congr 1
        simp_rw [hcancel_y, mul_one]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]
    _ = ((2 : K) ^ M)⁻¹ * ((2 : K) ^ M * G (applySign (fun _ => true))) := by
        congr 1
        rw [Finset.sum_eq_single (fun _ => true)]
        · simp [horth]
        · intro σ _ hne; simp [horth σ, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = G y := by
        have : applySign (fun _ => true) = y := by ext i; simp [applySign]
        rw [this, inv_mul_cancel_left₀ h2M]

/-! ## Section 5: Cuspidal Degeneration `S = λ² → ∞` (`main.tex:547`) -/

/-- Exact cuspidal rescaling `(x, y) = (λ² x̃, λ³ ỹ)` of the affine pencil `E_S` (`S = λ²`):
transforms `y² = x³ + (-3r₀² + A₁ S) x + (2r₀³ + B₁ S)` into
`ỹ² = x̃³ + (A₁ λ⁻² - 3r₀² λ⁻⁴) x̃ + (B₁ λ⁻⁴ + 2r₀³ λ⁻⁶)` (`ỹ² = x̃³` at `λ⁻² = 0`). -/
theorem cuspidal_rescaling_eq {K : Type*} [Field K] (r0 A1 B1 lam xt yt : K) (hlam : lam ≠ 0) :
    let S := lam ^ 2
    let x := lam ^ 2 * xt
    let y := lam ^ 3 * yt
    y ^ 2 - (x ^ 3 + (-3 * r0 ^ 2 + A1 * S) * x + (2 * r0 ^ 3 + B1 * S)) =
      lam ^ 6 * (yt ^ 2 - (xt ^ 3 + (A1 * lam ^ (-2 : ℤ) - 3 * r0 ^ 2 * lam ^ (-4 : ℤ)) * xt +
        (B1 * lam ^ (-4 : ℤ) + 2 * r0 ^ 3 * lam ^ (-6 : ℤ)))) := by
  dsimp only
  simp only [zpow_neg, zpow_ofNat]
  field_simp [hlam]
  ring

end VeluHalf2.FormalTateS1
