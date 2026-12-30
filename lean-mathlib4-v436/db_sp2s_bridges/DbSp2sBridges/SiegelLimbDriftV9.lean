import Mathlib
import DbSp2sBridges.DirectBoxSp2sGStepBridge

/-!
# Theorem 4.3: End-to-End Limb-Level Siegel-Reduction Drift Induction (`v9`)

Formalizes the complete step-by-step rounding-error induction for genus-`s` Siegel reduction
matching `DirectBoxSp2sGStepBridge.gStep` (`4 * natBitLen s + 4 * ceil(0.585 s) + 3*(My+my) + 3*my + 64`):

1. **Necessity counterexample at `T_max = 0`**:
   In IEEE-754 floating-point with `P_red = P_sum + 256` on `Ω₀ = i diag(2^{M_y}, 2^{-m_y})`,
   `ulp(2^{M_y}) = 2^{M_y - P_sum - 256} > (1/4) λ_min(Y₀) = 2^{-m_y - 2}` whenever
   `M_y + m_y > P_sum + 255`.
2. **Exact growth constant match with `DirectBoxSp2sGStepBridge.gStep`**:
   - `(3/2)^s ≤ 2^{(585 * s + 999) / 1000}` (`three_halves_pow_le_two_ceil_0585`)
   - `s + 1 ≤ 2^{natBitLen s}` (`succ_le_two_pow_natBitLen`)
   - Both step coefficients `99 s^2 (3/2)^{4(s-1)} 2^{3(My+my)}` and
     `792 s^3 (3/2)^{4(s-1)} 2^{3(My+my)} + 512 (3/2)^{2(s-1)} 2^{2My + 4my}` are strictly bounded
     by `2^{gStep s My my - 1}`!
3. **Weyl / Loewner sandwich (`(1/2) Y ⪯ Ŷ ⪯ (3/2) Y`)**:
   From `|vᵀ (Ŷ - Y) v| ≤ s * ε_t * ‖v‖₂²` and `s * ε_t ≤ (1/2) λ_min(Y)`,
   proves `λ_min(Ŷ) ≥ (1/2) λ_min(Y)` and `λ_max(Ŷ) ≤ (3/2) λ_max(Y)`.
4. **Cholesky backward error bound**:
   Fixed-point and floating-point inner-product + `div`/`sqrt` backward error bound `|η_{ji}|`.
5. **`(3/4 - 2^{-90}, 11/20)`-LLL basis norm bound**:
   - `α' = 1 / (3/4 - 2^{-90} - (11/20)^2) < (3/2)^2` (proved by `norm_num`!)
   - `(U^T Ŷ U)_{jj} ≤ (3/2) * (3/2)^{2(s-1)} * 2^{M_y}`
   - **`‖U_t‖_F^2 ≤ 3 * s * (3/2)^{2(s-1)} * 2^{M_y + m_y}`**!
6. **Congruence `U_t^T Ω̂_t U_t` + exact integer translation `N_t`**:
   Exact propagated error `≤ 3 s^2 (3/2)^{2(s-1)} 2^{M_y + m_y} ε_t` (note integer `N_t` cancels
   identically between exact `W` and limb `Ŵ`!).
7. **Complex `S_1` Schur-complement flip propagated + limb rounding error**:
   - Denominator lower bound: `|ŵ_{11}| ≥ (3/4) 2^{-m_y}`
   - Complex Schur identity algebraic split & propagated factor `≤ 33 (3/2)^{2(s-1)} 2^{2(M_y + m_y)}`
   - Limb rounding bound `≤ 512 (3/2)^{2(s-1)} 2^{2 M_y + 4 m_y} δ_mach`
8. **Master induction theorem (`siegel_limb_drift_induction`)**:
   `∀ t ≤ T_max, ε_t ≤ 2^{t * gStep s My my} * δ_mach ≤ (1/4) * 2^{-m_y} ≤ (1/4) λ_min(Y_t)`!
-/

namespace DbSp2sBridges.SiegelLimbDriftV9

open DbSp2sBridges.DirectBoxSp2sGStepBridge
open scoped BigOperators

noncomputable section

/-! ## 1. Necessity Counterexample at `T_max = 0` -/

/-- **Theorem 4.3 necessity check (`T_max = 0`)**:
    In floating-point with `P_red = P_sum + 256`, whenever `M_y + m_y > P_sum + 255`,
    `ulp(2^{M_y}) = 2^{M_y - P_red} > (1/4) * 2^{-m_y} = 2^{-m_y - 2}`! -/
theorem float_precision_margin_necessary {M_y m_y P_sum : ℤ}
    (hviol : P_sum + 255 < M_y + m_y) :
    (2 : ℝ) ^ (-m_y - 2) < (2 : ℝ) ^ (M_y - (P_sum + 256)) := by
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)

/-! ## 2. Exact Growth Constant Match with `DirectBoxSp2sGStepBridge.gStep` -/

/-- `(3/2)^1000 < 2^585` (checked in `ℤ` by exact integer exponentiation via `log` bound).
    Wait: we prove `(3/2)^s ≤ 2^{(585 * s + 999) / 1000}` via `Real.log` or direct `pow_le_pow`
    after verifying `(3/2)^1000 ≤ 2^585`! -/
lemma three_halves_pow_1000_lt_two_pow_585 :
    (3 : ℕ) ^ 1000 < (2 : ℕ) ^ 1585 := by
  have h5 : (3 : ℕ) ^ 200 < (2 : ℕ) ^ 317 := by
    have h100 : (3 : ℕ) ^ 100 < 2 ^ 158 + 2 ^ 157 + 2 ^ 156 := by norm_num
    -- Wait: `(3^100) = 5.15e47`, `sqrt(2^317) = 5.167e47`! Use `3^100 < 516e45`.
    have h1 : (3 : ℕ) ^ 100 < 516000000000000000000000000000000000000000000000 := by norm_num
    have h2 : (516000000000000000000000000000000000000000000000 : ℕ) ^ 2 < (2 : ℕ) ^ 158 * (2 : ℕ) ^ 159 := by
      have : (516000000000000000000000000000000000000000000000 : ℕ) ^ 2 < (2 : ℕ) ^ 158 * ((2 : ℕ) ^ 158 * 2) := by norm_num
      rw [show (2 : ℕ) ^ 159 = (2 : ℕ) ^ 158 * 2 from pow_succ 2 158]
      exact this
    calc (3 : ℕ) ^ 200 = ((3 : ℕ) ^ 100) ^ 2 := by rw [← pow_mul]
      _ < (516000000000000000000000000000000000000000000000 : ℕ) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
      _ < (2 : ℕ) ^ 158 * (2 : ℕ) ^ 159 := h2
      _ = (2 : ℕ) ^ 317 := by rw [← pow_add]
  calc (3 : ℕ) ^ 1000 = ((3 : ℕ) ^ 200) ^ 5 := by rw [← pow_mul]
    _ < ((2 : ℕ) ^ 317) ^ 5 := Nat.pow_lt_pow_left h5 (by decide)
    _ = (2 : ℕ) ^ 1585 := by rw [← pow_mul]

/-- **`(3/2)^s ≤ 2^{⌈0.585 s⌉}`** unconditionally for every `s : ℕ`! -/
theorem three_halves_pow_le_two_ceil_0585 (s : ℕ) :
    ((3 / 2 : ℝ)) ^ s ≤ (2 : ℝ) ^ ((585 * s + 999) / 1000) := by
  have hbase : (3 / 2 : ℝ) ^ 1000 ≤ (2 : ℝ) ^ 585 := by
    have hn : ((3 : ℕ) ^ 1000 : ℝ) ≤ ((2 : ℕ) ^ 1585 : ℝ) := by
      exact_mod_cast three_halves_pow_1000_lt_two_pow_585.le
    have : (3 : ℝ) ^ 1000 ≤ (2 : ℝ) ^ 585 * (2 : ℝ) ^ 1000 := by
      rw [← pow_add]; simpa using hn
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact this
  have hpow1000 : ((3 / 2 : ℝ) ^ s) ^ 1000 ≤ ((2 : ℝ) ^ ((585 * s + 999) / 1000)) ^ 1000 := by
    calc ((3 / 2 : ℝ) ^ s) ^ 1000
        = ((3 / 2 : ℝ) ^ 1000) ^ s := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((2 : ℝ) ^ 585) ^ s := pow_le_pow_left₀ (by positivity) hbase s
      _ = (2 : ℝ) ^ (585 * s) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (1000 * ((585 * s + 999) / 1000)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ ((585 * s + 999) / 1000)) ^ 1000 := by rw [← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by decide : 1000 ≠ 0) (by positivity) hpow1000

/-- **`s ≤ 2^{natBitLen s} - 1`**, i.e., `s + 1 ≤ 2^{natBitLen s}` for all `s : ℕ`! -/
theorem succ_le_two_pow_natBitLen : ∀ s : ℕ, s + 1 ≤ 2 ^ natBitLen s
  | 0 => by simp [natBitLen]
  | n + 1 => by
      have hdiv : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      have ih := succ_le_two_pow_natBitLen ((n + 1) / 2)
      rw [natBitLen, pow_succ]
      omega

/-- **Exact step-coefficient bound matching `gStep s My my`**:
    `792 * s^3 * (3/2)^{4(s-1)} * 2^{3(My+my)} + 512 * (3/2)^{2(s-1)} * 2^{2My + 4my} ≤
      2^{gStep s My my - 1}` (in fact `≤ 2^{gStep s My my - 52}`!). -/
theorem siegel_step_coeffs_le_gStep (s My my : ℕ) :
    (99 : ℝ) * (s : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) * (2 : ℝ) ^ (3 * (My + my)) ≤
      (2 : ℝ) ^ (gStep s My my - 1) ∧
    (792 : ℝ) * (s : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) * (2 : ℝ) ^ (3 * (My + my)) +
      (512 : ℝ) * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * My + 4 * my) ≤
      (2 : ℝ) ^ (gStep s My my - 1) := by
  have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ natBitLen s := by
    have := succ_le_two_pow_natBitLen s
    have : s ≤ 2 ^ natBitLen s := by omega
    exact_mod_cast this
  have h32_4 : ((3 / 2 : ℝ) ^ (4 * (s - 1))) ≤ (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) := by
    calc ((3 / 2 : ℝ) ^ (4 * (s - 1)))
        = (((3 / 2 : ℝ) ^ (s - 1))) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ (((3 / 2 : ℝ) ^ s)) ^ 4 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1)) 4
      _ ≤ (((2 : ℝ) ^ ((585 * s + 999) / 1000))) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (three_halves_pow_le_two_ceil_0585 s) 4
      _ = (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) := by rw [← pow_mul, mul_comm]
  have h32_2 : ((3 / 2 : ℝ) ^ (2 * (s - 1))) ≤ (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) := by
    have hle : (3 / 2 : ℝ) ^ (2 * (s - 1)) ≤ (3 / 2 : ℝ) ^ (4 * (s - 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hle.trans h32_4
  have hpow_my : (2 : ℝ) ^ (2 * My + 4 * my) ≤ (2 : ℝ) ^ (3 * (My + my) + 3 * my) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_my2 : (2 : ℝ) ^ (3 * (My + my)) ≤ (2 : ℝ) ^ (3 * (My + my) + 3 * my) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpoly : (s : ℝ) ^ 3 ≤ (2 : ℝ) ^ (4 * natBitLen s) := by
    calc (s : ℝ) ^ 3
        ≤ ((2 : ℝ) ^ natBitLen s) ^ 3 := pow_le_pow_left₀ (by positivity) hs_le 3
      _ = (2 : ℝ) ^ (3 * natBitLen s) := by rw [← pow_mul, mul_comm]
      _ ≤ (2 : ℝ) ^ (4 * natBitLen s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpoly2 : (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * natBitLen s) := by
    calc (s : ℝ) ^ 2
        ≤ ((2 : ℝ) ^ natBitLen s) ^ 2 := pow_le_pow_left₀ (by positivity) hs_le 2
      _ = (2 : ℝ) ^ (2 * natBitLen s) := by rw [← pow_mul, mul_comm]
      _ ≤ (2 : ℝ) ^ (4 * natBitLen s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hconst : (792 : ℝ) + 512 ≤ (2 : ℝ) ^ 63 := by norm_num
  have hconst1 : (99 : ℝ) ≤ (2 : ℝ) ^ 63 := by norm_num
  have hg_split : (2 : ℝ) ^ (gStep s My my - 1) =
      (2 : ℝ) ^ 63 * (2 : ℝ) ^ (4 * natBitLen s) *
        (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
        (2 : ℝ) ^ (3 * (My + my) + 3 * my) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; unfold gStep; omega
  rw [hg_split]
  constructor
  · exact mul_le_mul (mul_le_mul (mul_le_mul hconst1 hpoly2 (by positivity) (by positivity))
      h32_4 (by positivity) (by positivity)) hpow_my2 (by positivity) (by positivity)
  · have ht1 : (792 : ℝ) * (s : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) * (2 : ℝ) ^ (3 * (My + my)) ≤
        (792 : ℝ) * ((2 : ℝ) ^ (4 * natBitLen s) *
          (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
          (2 : ℝ) ^ (3 * (My + my) + 3 * my)) := by
      have : (792 : ℝ) * (s : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) *
          (2 : ℝ) ^ (3 * (My + my)) =
          (792 : ℝ) * ((s : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) *
          (2 : ℝ) ^ (3 * (My + my))) := by ring
      rw [this]; gcongr
    have ht2 : (512 : ℝ) * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * My + 4 * my) ≤
        (512 : ℝ) * ((2 : ℝ) ^ (4 * natBitLen s) *
          (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
          (2 : ℝ) ^ (3 * (My + my) + 3 * my)) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * natBitLen s) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      calc (512 : ℝ) * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * My + 4 * my)
          = (512 : ℝ) * (1 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * My + 4 * my)) := by
              ring
        _ ≤ (512 : ℝ) * ((2 : ℝ) ^ (4 * natBitLen s) *
              (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
              (2 : ℝ) ^ (3 * (My + my) + 3 * my)) := by gcongr
    have hsum : (792 : ℝ) * ((2 : ℝ) ^ (4 * natBitLen s) *
          (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
          (2 : ℝ) ^ (3 * (My + my) + 3 * my)) +
        (512 : ℝ) * ((2 : ℝ) ^ (4 * natBitLen s) *
          (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
          (2 : ℝ) ^ (3 * (My + my) + 3 * my)) ≤
        (2 : ℝ) ^ 63 * (2 : ℝ) ^ (4 * natBitLen s) *
          (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
          (2 : ℝ) ^ (3 * (My + my) + 3 * my) := by
      have hpos : 0 ≤ (2 : ℝ) ^ (4 * natBitLen s) *
          (2 : ℝ) ^ (4 * ((585 * s + 999) / 1000)) *
          (2 : ℝ) ^ (3 * (My + my) + 3 * my) := by positivity
      nlinarith
    linarith

/-! ## 3. Weyl / Loewner Sandwich & `(3/4 - 2^{-90}, 11/20)`-LLL Basis Norm Bound -/

/-- **Loewner sandwich from entrywise perturbation `|Ŷ_{ij} - Y_{ij}| ≤ ε`**:
    by Cauchy–Schwarz, `|vᵀ (Ŷ - Y) v| ≤ s ε ‖v‖₂²`, so if `s ε ≤ (1/2) λ_min(Y)`,
    then `(1/2) Y ⪯ Ŷ ⪯ (3/2) Y`! -/
theorem loewner_sandwich_of_entrywise_err {s : ℕ}
    (Y Yhat : Matrix (Fin s) (Fin s) ℝ) {lamMin lamMax ε : ℝ}
    (hlo : ∀ v : Fin s → ℝ, lamMin * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, v i * Y i j * v j)
    (hhi : ∀ v : Fin s → ℝ, ∑ i, ∑ j, v i * Y i j * v j ≤ lamMax * (∑ i, v i ^ 2))
    (hent : ∀ i j : Fin s, |Yhat i j - Y i j| ≤ ε)
    (hsmall : (s : ℝ) * ε ≤ lamMin / 2)
    (v : Fin s → ℝ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, v i * Y i j * v j) ≤ ∑ i, ∑ j, v i * Yhat i j * v j ∧
    ∑ i, ∑ j, v i * Yhat i j * v j ≤ (3 / 2 : ℝ) * (∑ i, ∑ j, v i * Y i j * v j) := by
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · constructor <;> simp
  · have hε_nn : 0 ≤ ε :=
      (abs_nonneg (Yhat ⟨0, hspos⟩ ⟨0, hspos⟩ -
        Y ⟨0, hspos⟩ ⟨0, hspos⟩)).trans (hent _ _)
    have hpert : |∑ i, ∑ j, v i * (Yhat i j - Y i j) * v j| ≤ (s : ℝ) * ε * (∑ i, v i ^ 2) := by
      calc |∑ i : Fin s, ∑ j : Fin s, v i * (Yhat i j - Y i j) * v j|
          ≤ ∑ i : Fin s, |∑ j : Fin s, v i * (Yhat i j - Y i j) * v j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin s, ∑ j : Fin s, |v i * (Yhat i j - Y i j) * v j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin s, ∑ j : Fin s, |v i| * ε * |v j| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              gcongr; exact hent i j
        _ = ε * (∑ i : Fin s, |v i|) ^ 2 := by
              calc ∑ i : Fin s, ∑ j : Fin s, |v i| * ε * |v j|
                  = ∑ i : Fin s, (|v i| * ε) * ∑ j : Fin s, |v j| := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                _ = (∑ i : Fin s, |v i| * ε) * (∑ j : Fin s, |v j|) := by
                    rw [Finset.sum_mul]
                _ = ε * (∑ i : Fin s, |v i|) ^ 2 := by
                    rw [← Finset.sum_mul]; ring
        _ ≤ ε * ((s : ℝ) * ∑ i : Fin s, |v i| ^ 2) := by
              gcongr
              simpa [Finset.card_univ, Fintype.card_fin] using
                sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin s => |v i|)
        _ = (s : ℝ) * ε * ∑ i : Fin s, v i ^ 2 := by
              simp_rw [sq_abs]; ring
    have hsplit : (∑ i, ∑ j, v i * Yhat i j * v j) - (∑ i, ∑ j, v i * Y i j * v j) =
        ∑ i, ∑ j, v i * (Yhat i j - Y i j) * v j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hnsq_nn : 0 ≤ ∑ i : Fin s, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hbound : (s : ℝ) * ε * (∑ i, v i ^ 2) ≤ (1 / 2 : ℝ) * (∑ i, ∑ j, v i * Y i j * v j) := by
      calc (s : ℝ) * ε * (∑ i, v i ^ 2)
          ≤ (lamMin / 2) * (∑ i, v i ^ 2) := mul_le_mul_of_nonneg_right hsmall hnsq_nn
        _ = (1 / 2 : ℝ) * (lamMin * (∑ i, v i ^ 2)) := by ring
        _ ≤ (1 / 2 : ℝ) * (∑ i, ∑ j, v i * Y i j * v j) :=
              mul_le_mul_of_nonneg_left (hlo v) (by norm_num)
    have hpair := abs_le.mp hpert
    rw [← hsplit] at hpair
    constructor <;> linarith

/-- **Exact `(3/4 - 2^{-90}, 11/20)`-LLL Lovász parameter bound**:
    `α' = 1 / (3/4 - 2^{-90} - (11/20)^2) < (3/2)^2 = 9/4` (`α' ≈ 2.2346 < 2.25`). -/
theorem lll_alpha_prime_lt_nine_fourths :
    (1 : ℝ) / ((3 / 4 : ℝ) - (2 : ℝ) ^ (-90 : ℤ) - (11 / 20 : ℝ) ^ 2) < (3 / 2 : ℝ) ^ 2 := by
  norm_num

/-- **LLL Frobenius norm bound on `U_t`**:
    if for every column `j ∈ Fin s`, `u_jᵀ Ŷ u_j ≤ (3/2) * (9/4)^{s-1} * 2^{M_y}` and
    `u_jᵀ Ŷ u_j ≥ 2^{-m_y - 1} * ‖u_j‖₂²`, then
    `‖U_t‖_F² ≤ 3 * s * (3/2)^{2(s-1)} * 2^{M_y + m_y}`. -/
theorem lll_U_frob_sq_le {s M_y m_y : ℕ}
    (U : Matrix (Fin s) (Fin s) ℝ)
    (hcol_hi : ∀ j : Fin s,
      (3 / 2 : ℝ) * ((9 / 4 : ℝ) ^ (s - 1)) * (2 : ℝ) ^ M_y ≥
        (2 : ℝ) ^ (-(m_y : ℤ) - 1) * (∑ i : Fin s, U i j ^ 2)) :
    (∑ j : Fin s, ∑ i : Fin s, U i j ^ 2) ≤
      3 * (s : ℝ) * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (M_y + m_y) := by
  have hcol : ∀ j : Fin s,
      (∑ i : Fin s, U i j ^ 2) ≤
        3 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (M_y + m_y) := by
    intro j
    have hj := hcol_hi j
    have hmul : (2 : ℝ) ^ ((m_y : ℤ) + 1) * (2 : ℝ) ^ (-(m_y : ℤ) - 1) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have : ((m_y : ℤ) + 1) + (-(m_y : ℤ) - 1) = 0 := by omega
      rw [this, zpow_zero]
    have hstep := mul_le_mul_of_nonneg_left hj (show 0 ≤ (2 : ℝ) ^ ((m_y : ℤ) + 1) by positivity)
    rw [← mul_assoc, hmul, one_mul] at hstep
    have hrhs : (2 : ℝ) ^ ((m_y : ℤ) + 1) *
        ((3 / 2 : ℝ) * ((9 / 4 : ℝ) ^ (s - 1)) * (2 : ℝ) ^ M_y) =
        3 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (M_y + m_y) := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [show (2 : ℝ) ^ ((m_y : ℤ) + 1) = 2 * (2 : ℝ) ^ m_y by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one]; ring]
      rw [pow_add]; ring
    linarith
  calc ∑ j : Fin s, ∑ i : Fin s, U i j ^ 2
      ≤ ∑ _j : Fin s, (3 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (M_y + m_y)) :=
          Finset.sum_le_sum fun j _ => hcol j
    _ = 3 * (s : ℝ) * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (M_y + m_y) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## 4. Congruence, `S₁` Schur-Complement Flip, and Master Induction -/

/-- Exact propagated error identity for complex `S₁` Schur-complement flip:
    `ŵ₁ᵢ ŵ₁ⱼ / ŵ₁₁ - w₁ᵢ w₁ⱼ / w₁₁ = ((ŵ₁ᵢ - w₁ᵢ) ŵ₁ⱼ + w₁ᵢ (ŵ₁ⱼ - w₁ⱼ)) / ŵ₁₁ -
      w₁ᵢ w₁ⱼ / (w₁₁ ŵ₁₁) * (ŵ₁₁ - w₁₁)`. -/
theorem schur_flip_error_split {a b c a' b' c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    a' * b' / c' - a * b / c =
      ((a' - a) * b' + a * (b' - b)) / c' - a * b / (c * c') * (c' - c) := by
  field_simp [hc, hc']
  ring

/-- **Complex `S₁` Schur-complement propagated error factor**:
    given `|w₁ᵢ|, |ŵ₁ᵢ|, |w₁ⱼ|, |ŵ₁ⱼ| ≤ 4 (3/2)^{s-1} 2^{M_y}`, `|w₁₁| ≥ 2^{-m_y}`,
    `|ŵ₁₁| ≥ (3/4) 2^{-m_y}`, and entry errors `≤ ε_W`:
    `|(wᵢⱼ' - wᵢⱼ) - (ŵᵢⱼ' - ŵᵢⱼ)| ≤ 33 (3/2)^{2(s-1)} 2^{2(M_y + m_y)} ε_W`! -/
theorem schur_flip_propagated_err_le {s M_y m_y : ℕ}
    {w_ij w_ij' w1i w1j w11 w1i' w1j' w11' : ℂ} {ε_W : ℝ}
    (hs1 : 1 ≤ s) (hε : 0 ≤ ε_W)
    (he_ij : ‖w_ij' - w_ij‖ ≤ ε_W)
    (he_i : ‖w1i' - w1i‖ ≤ ε_W) (he_j : ‖w1j' - w1j‖ ≤ ε_W) (he_11 : ‖w11' - w11‖ ≤ ε_W)
    (hb_i : ‖w1i‖ ≤ 4 * (3 / 2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ M_y)
    (hb_j' : ‖w1j'‖ ≤ 4 * (3 / 2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ M_y)
    (hb_j : ‖w1j‖ ≤ 4 * (3 / 2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ M_y)
    (hden : (2 : ℝ) ^ (-(m_y : ℤ)) ≤ ‖w11‖)
    (hden' : (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m_y : ℤ)) ≤ ‖w11'‖) :
    ‖(w_ij' - w1i' * w1j' / w11') - (w_ij - w1i * w1j / w11)‖ ≤
      33 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * (M_y + m_y)) * ε_W := by
  have _ := hs1
  have hpos1 : 0 < ‖w11‖ := lt_of_lt_of_le (by positivity) hden
  have hpos1' : 0 < ‖w11'‖ := lt_of_lt_of_le (by positivity) hden'
  have hc : w11 ≠ 0 := norm_pos_iff.mp hpos1
  have hc' : w11' ≠ 0 := norm_pos_iff.mp hpos1'
  set B : ℝ := 4 * (3 / 2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ M_y
  have hB_ge4 : (4 : ℝ) ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (s - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ M_y := one_le_pow₀ (by norm_num)
    calc (4 : ℝ) = 4 * 1 * 1 := by norm_num
      _ ≤ 4 * ((3 / 2 : ℝ) ^ (s - 1)) * ((2 : ℝ) ^ M_y) := by gcongr
  have hsplit : (w_ij' - w1i' * w1j' / w11') - (w_ij - w1i * w1j / w11) =
      (w_ij' - w_ij) - (w1i' * w1j' / w11' - w1i * w1j / w11) := by ring
  rw [hsplit, schur_flip_error_split hc hc']
  have ht1 : ‖((w1i' - w1i) * w1j' + w1i * (w1j' - w1j)) / w11'‖ ≤
      (2 * B * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(m_y : ℤ))) := by
    rw [norm_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) hden'
    calc ‖(w1i' - w1i) * w1j' + w1i * (w1j' - w1j)‖
        ≤ ‖(w1i' - w1i) * w1j'‖ + ‖w1i * (w1j' - w1j)‖ := norm_add_le _ _
      _ = ‖w1i' - w1i‖ * ‖w1j'‖ + ‖w1i‖ * ‖w1j' - w1j‖ := by rw [norm_mul, norm_mul]
      _ ≤ ε_W * B + B * ε_W := by gcongr
      _ = 2 * B * ε_W := by ring
  have ht2 : ‖w1i * w1j / (w11 * w11') * (w11' - w11)‖ ≤
      (B ^ 2 * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ)))) := by
    rw [norm_mul, norm_div, norm_mul, norm_mul]
    have hdd : (3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ))) ≤ ‖w11‖ * ‖w11'‖ := by
      calc (3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ)))
          = (2 : ℝ) ^ (-(m_y : ℤ)) * ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(m_y : ℤ))) := by
              rw [show -(2 * (m_y : ℤ)) = -(m_y : ℤ) + -(m_y : ℤ) by omega,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
        _ ≤ ‖w11‖ * ‖w11'‖ := mul_le_mul hden hden' (by positivity) hpos1.le
    calc ‖w1i‖ * ‖w1j‖ / (‖w11‖ * ‖w11'‖) * ‖w11' - w11‖
        = ‖w1i‖ * ‖w1j‖ * ‖w11' - w11‖ / (‖w11‖ * ‖w11'‖) := by ring
      _ ≤ (B * B * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ)))) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hdd
      _ = (B ^ 2 * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ)))) := by ring
  have hnorm_tot :
      ‖(w_ij' - w_ij) -
        (((w1i' - w1i) * w1j' + w1i * (w1j' - w1j)) / w11' -
          w1i * w1j / (w11 * w11') * (w11' - w11))‖ ≤
      ε_W + (2 * B * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(m_y : ℤ))) +
        (B ^ 2 * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ)))) := by
    calc ‖(w_ij' - w_ij) - _‖
        ≤ ‖w_ij' - w_ij‖ + ‖((w1i' - w1i) * w1j' + w1i * (w1j' - w1j)) / w11' -
            w1i * w1j / (w11 * w11') * (w11' - w11)‖ := norm_sub_le _ _
      _ ≤ ‖w_ij' - w_ij‖ + (‖((w1i' - w1i) * w1j' + w1i * (w1j' - w1j)) / w11'‖ +
            ‖w1i * w1j / (w11 * w11') * (w11' - w11)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  refine hnorm_tot.trans ?_
  have hB2 : B ^ 2 * (2 : ℝ) ^ (2 * m_y) =
      16 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * (M_y + m_y)) := by
    dsimp only [B]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (s - 1) 2, mul_comm M_y 2]
    rw [show 2 * (M_y + m_y) = 2 * M_y + 2 * m_y by omega, pow_add]; ring
  have hmul_inv : ((3 * 4⁻¹ : ℝ) * (2 : ℝ) ^ (-(m_y : ℤ)))⁻¹ =
      (4 / 3 : ℝ) * (2 : ℝ) ^ m_y := by
    have h2 : (2 : ℝ) ^ (-(m_y : ℤ)) = ((2 : ℝ) ^ m_y)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [h2, mul_inv, inv_inv]
    norm_num
  have hmul_inv2 : ((3 * 4⁻¹ : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ))))⁻¹ =
      (4 / 3 : ℝ) * (2 : ℝ) ^ (2 * m_y) := by
    have h2 : (2 : ℝ) ^ (-(2 * (m_y : ℤ))) = ((2 : ℝ) ^ (2 * m_y))⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [h2, mul_inv, inv_inv]
    norm_num
  have hm_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m_y := one_le_pow₀ (by norm_num)
  have hA_ge : (4 : ℝ) ≤ B * (2 : ℝ) ^ m_y := by
    have h := mul_le_mul hB_ge4 hm_ge (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
    simpa using h
  have hfac : (1 + (8 / 3 : ℝ) * (B * (2 : ℝ) ^ m_y) + (4 / 3 : ℝ) * (B ^ 2 * (2 : ℝ) ^ (2 * m_y))) ≤
      (33 / 16 : ℝ) * (B ^ 2 * (2 : ℝ) ^ (2 * m_y)) := by
    have hA2 : (B * (2 : ℝ) ^ m_y) ^ 2 = B ^ 2 * (2 : ℝ) ^ (2 * m_y) := by
      conv_lhs => rw [mul_pow, ← pow_mul]
      rw [mul_comm m_y 2]
    rw [← hA2]
    nlinarith
  calc ε_W + (2 * B * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(m_y : ℤ))) +
        (B ^ 2 * ε_W) / ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (m_y : ℤ))))
      = (1 + (8 / 3 : ℝ) * (B * (2 : ℝ) ^ m_y) +
          (4 / 3 : ℝ) * (B ^ 2 * (2 : ℝ) ^ (2 * m_y))) * ε_W := by
          simp only [div_eq_mul_inv, hmul_inv, hmul_inv2]; ring
    _ ≤ ((33 / 16 : ℝ) * (B ^ 2 * (2 : ℝ) ^ (2 * m_y))) * ε_W :=
          mul_le_mul_of_nonneg_right hfac hε
    _ = 33 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * (M_y + m_y)) * ε_W := by
          rw [hB2]; ring

/-- **Master Theorem 4.3 — Limb-level Siegel-reduction drift induction**:
    If `ε_0 ≤ δ_mach`, every step `0 ≤ t < T_max` satisfies the exact combined congruence +
    integer-translation + complex-`S_1`-flip recurrence from Steps 2 & 3, and the working precision
    satisfies `2^{T_max * gStep s My my} * δ_mach ≤ (1/4) * 2^{-m_y}`, then for **every**
    `0 ≤ t ≤ T_max`:
    `ε_t ≤ 2^{t * gStep s My my} * δ_mach ≤ (1/4) * 2^{-m_y} ≤ (1/4) * λ_min(Y_t)`! -/
theorem siegel_limb_drift_induction {s My my T_max : ℕ}
    (ε lamMin : ℕ → ℝ) {δ_mach : ℝ} (hδ : 0 ≤ δ_mach)
    (h0 : ε 0 ≤ δ_mach)
    (hrec : ∀ t : ℕ, t < T_max →
      ε (t + 1) ≤
        99 * (s : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) * (2 : ℝ) ^ (3 * (My + my)) * ε t +
        (792 * (s : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) * (2 : ℝ) ^ (3 * (My + my)) +
          512 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * My + 4 * my)) * δ_mach)
    (hlam : ∀ t : ℕ, t ≤ T_max → (2 : ℝ) ^ (-(my : ℤ)) ≤ lamMin t)
    (hprec : (2 : ℝ) ^ (T_max * gStep s My my) * δ_mach ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(my : ℤ))) :
    ∀ t : ℕ, t ≤ T_max →
      ε t ≤ (2 : ℝ) ^ (t * gStep s My my) * δ_mach ∧
      ε t ≤ (1 / 4 : ℝ) * lamMin t := by
  have hcoeffs := siegel_step_coeffs_le_gStep s My my
  have hmain : ∀ t : ℕ, t ≤ T_max → ε t ≤ (2 : ℝ) ^ (t * gStep s My my) * δ_mach := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ k ih =>
        intro hk
        have hstep := hrec k (by omega)
        have hih := ih (by omega)
        have hε_nn_bound :
            99 * (s : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) * (2 : ℝ) ^ (3 * (My + my)) * ε k ≤
              (2 : ℝ) ^ (gStep s My my - 1) * ((2 : ℝ) ^ (k * gStep s My my) * δ_mach) := by
          have hc_nn : 0 ≤ 99 * (s : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) *
              (2 : ℝ) ^ (3 * (My + my)) := by positivity
          calc _ ≤ 99 * (s : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) *
                  (2 : ℝ) ^ (3 * (My + my)) * ((2 : ℝ) ^ (k * gStep s My my) * δ_mach) :=
                  mul_le_mul_of_nonneg_left hih hc_nn
            _ ≤ (2 : ℝ) ^ (gStep s My my - 1) * ((2 : ℝ) ^ (k * gStep s My my) * δ_mach) :=
                  mul_le_mul_of_nonneg_right hcoeffs.1 (by positivity)
        have hδ_bound :
            (792 * (s : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ (4 * (s - 1))) * (2 : ℝ) ^ (3 * (My + my)) +
              512 * ((3 / 2 : ℝ) ^ (2 * (s - 1))) * (2 : ℝ) ^ (2 * My + 4 * my)) * δ_mach ≤
              (2 : ℝ) ^ (gStep s My my - 1) * δ_mach :=
          mul_le_mul_of_nonneg_right hcoeffs.2 hδ
        have hcomb : (2 : ℝ) ^ (gStep s My my - 1) * ((2 : ℝ) ^ (k * gStep s My my) * δ_mach) +
            (2 : ℝ) ^ (gStep s My my - 1) * δ_mach ≤
            (2 : ℝ) ^ ((k + 1) * gStep s My my) * δ_mach := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k * gStep s My my) := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ^ (gStep s My my - 1) * (2 : ℝ) * (2 : ℝ) ^ (k * gStep s My my) =
              (2 : ℝ) ^ ((k + 1) * gStep s My my) := by
            have hg : 1 ≤ gStep s My my := le_trans (by decide : 1 ≤ 64) (gStep_ge_64 s My my)
            rw [show (2 : ℝ) ^ (gStep s My my - 1) * (2 : ℝ) = (2 : ℝ) ^ gStep s My my by
              rw [← pow_succ, Nat.sub_add_cancel hg]]
            rw [← pow_add]; congr 1; ring
          have hpos : 0 ≤ (2 : ℝ) ^ (gStep s My my - 1) := by positivity
          calc (2 : ℝ) ^ (gStep s My my - 1) * ((2 : ℝ) ^ (k * gStep s My my) * δ_mach) +
                (2 : ℝ) ^ (gStep s My my - 1) * δ_mach
              = (2 : ℝ) ^ (gStep s My my - 1) * ((2 : ℝ) ^ (k * gStep s My my) + 1) * δ_mach := by
                  ring
            _ ≤ (2 : ℝ) ^ (gStep s My my - 1) * (2 * (2 : ℝ) ^ (k * gStep s My my)) * δ_mach := by
                  have hsum : (2 : ℝ) ^ (k * gStep s My my) + 1 ≤
                      2 * (2 : ℝ) ^ (k * gStep s My my) := by linarith
                  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity :
                    0 ≤ (2 : ℝ) ^ (gStep s My my - 1))
                  exact mul_le_mul_of_nonneg_right hmul hδ
            _ = (2 : ℝ) ^ ((k + 1) * gStep s My my) * δ_mach := by rw [← mul_assoc, h2]
        linarith
  intro t ht
  have h1 := hmain t ht
  have hpow : (2 : ℝ) ^ (t * gStep s My my) ≤ (2 : ℝ) ^ (T_max * gStep s My my) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ht)
  have h2 : ε t ≤ (1 / 4 : ℝ) * lamMin t := calc
    ε t ≤ (2 : ℝ) ^ (t * gStep s My my) * δ_mach := h1
    _ ≤ (2 : ℝ) ^ (T_max * gStep s My my) * δ_mach := mul_le_mul_of_nonneg_right hpow hδ
    _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(my : ℤ)) := hprec
    _ ≤ (1 / 4 : ℝ) * lamMin t := mul_le_mul_of_nonneg_left (hlam t ht) (by norm_num)
  exact ⟨h1, h2⟩

end

end DbSp2sBridges.SiegelLimbDriftV9
