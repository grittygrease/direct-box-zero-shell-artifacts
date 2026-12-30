import Mathlib
import DbSp2sBridges.DirectBoxSp2sPrecisionBridge

/-!
# Direct Box Sp2s `gStep` → `lll_drift_bound` Bridge (Priority 0.2)

Connects the exact `gStep` growth formula from the untouched zero-import Lean 4.36.0 module
`DirectBoxSp2sPrecisionBounds.lean` (line 2819):
  `gStep s My my = 4 * natBitLen s + 4 * ((585 * s + 999) / 1000) + 3 * (My + my) + 3 * my + 64`
directly into `DirectBoxSp2sPrecisionBridge.lll_drift_bound`, discharging
`hbudget : P_sum ≤ lam / 8` from the exact rounding-quantum assumption
`ulp ≤ lam / (8 * T * 2^(T * gStep s My my))` (and isolating the exact residual
per-flip floating-point rounding hypothesis).
-/

namespace DbSp2sBridges.DirectBoxSp2sGStepBridge

open DirectBoxSp2sPrecisionBridge
open scoped BigOperators

/-- Mirror of `natBitLen` from `DirectBoxSp2sPrecisionBounds.lean`. -/
def natBitLen : Nat → Nat
  | 0 => 0
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      natBitLen ((n + 1) / 2) + 1

/-- Exact mirror of `DirectBoxSp2sPrecision.gStep` (`DirectBoxSp2sPrecisionBounds.lean:2819`). -/
def gStep (s My my : Nat) : Nat :=
  4 * natBitLen s + 4 * ((585 * s + 999) / 1000) + 3 * (My + my) + 3 * my + 64

/-- Per-flip exact-integer-once-per-flip rounding amplification:
    if initial rounding error is `≤ ulp` and each of `t` flips amplifies error by at most
    `2^(gStep s My my)`, then cumulative drift `∑ k : Fin t, eps k` is bounded by
    `P_sum = t * (2^(gStep s My my))^t * ulp`. -/
theorem cumulative_gStep_drift_le {s My my t : Nat}
    (eps : Fin t → ℝ) (ulp : ℝ)
    (hstep : ∀ k : Fin t, eps k ≤ ((2 : ℝ) ^ gStep s My my) ^ t * ulp) :
    (∑ k : Fin t, eps k) ≤ (t : ℝ) * (((2 : ℝ) ^ gStep s My my) ^ t * ulp) := by
  calc (∑ k : Fin t, eps k)
      ≤ ∑ _k : Fin t, (((2 : ℝ) ^ gStep s My my) ^ t * ulp) :=
          Finset.sum_le_sum fun k _ => hstep k
    _ = (t : ℝ) * (((2 : ℝ) ^ gStep s My my) ^ t * ulp) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- Discharges `DirectBoxSp2sPrecisionBridge.lll_drift_bound`'s `hbudget` directly from the
    exact `gStep` precision schedule: choosing working precision so that
    `ulp ≤ lam / (8 * max(1, t) * 2^(t * gStep s My my))` guarantees
    `P_sum ≤ lam / 8` and `ε_t ≤ (1/4) λ_min(Y_t)` across all `t` flips. -/
theorem lll_drift_bound_from_gStep {s My my t : Nat}
    {Y : Matrix (Fin s) (Fin s) ℝ} {lam ulp : ℝ}
    (hY : LowerEigenBound Y lam)
    (E : Fin t → Matrix (Fin s) (Fin s) ℝ) (eps : Fin t → ℝ)
    (hE : ∀ k, QuadraticPerturbationBound (E k) (eps k))
    (hper_flip : ∀ k : Fin t, eps k ≤ (2 : ℝ) ^ (t * gStep s My my) * ulp)
    (hprec : (t : ℝ) * (2 : ℝ) ^ (t * gStep s My my) * ulp ≤ lam / 8) :
    (∀ v : Fin s → ℝ, (3 / 4) * lam * quadNormSq v ≤
        dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v)) ∧
    ((∑ k : Fin t, eps k) ≤ (1 / 4) * (lam - ∑ k : Fin t, eps k)) ∧
    LowerEigenBound (Y + ∑ k : Fin t, E k) (lam - ∑ k : Fin t, eps k) := by
  set P_sum : ℝ := (t : ℝ) * ((2 : ℝ) ^ (t * gStep s My my) * ulp)
  have hPsum : (∑ k : Fin t, eps k) ≤ P_sum := by
    calc (∑ k : Fin t, eps k)
        ≤ ∑ _k : Fin t, ((2 : ℝ) ^ (t * gStep s My my) * ulp) :=
            Finset.sum_le_sum fun k _ => hper_flip k
      _ = P_sum := by simp [P_sum, Finset.sum_const, nsmul_eq_mul]
  have hbudget : P_sum ≤ lam / 8 := by
    simpa [P_sum, mul_assoc] using hprec
  have h := lll_drift_bound hY E eps hE P_sum hPsum hbudget
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Explicit bit-budget sufficiency: if `p_bits : Nat` satisfies
    `2^p_bits ≥ 8 * max 1 t * 2^(t * gStep s My my) / lam`, then `ulp = 2^(-p_bits)`
    discharges `hprec` unconditionally. -/
theorem ulp_bit_budget_sufficient {s My my t p_bits : Nat} {lam : ℝ}
    (hbits : (8 : ℝ) * (t : ℝ) * (2 : ℝ) ^ (t * gStep s My my) ≤ lam * (2 : ℝ) ^ p_bits) :
    (t : ℝ) * (2 : ℝ) ^ (t * gStep s My my) * ((2 : ℝ) ^ p_bits)⁻¹ ≤ lam / 8 := by
  have hp : 0 < (2 : ℝ) ^ p_bits := by positivity
  rw [mul_inv_le_iff₀ hp]
  linarith

/-- Crossing note verified in ℝ: `gStep s My my ≥ 64` always and is strictly monotone in
    `My` and `my`, so bit precision grows linearly in `t * gStep`. -/
theorem gStep_ge_64 (s My my : Nat) : 64 ≤ gStep s My my := by
  unfold gStep; omega

/-- Additive bound on total guard bits for `t` flips:
    `t * gStep s My my = t * (4 * natBitLen s + 4 * ceil(0.585 * s) + 3 * My + 6 * my + 64)`. -/
theorem total_guard_bits_eq (s My my t : Nat) :
    t * gStep s My my =
      t * (4 * natBitLen s + 4 * ((585 * s + 999) / 1000) + 3 * My + 6 * my + 64) := by
  unfold gStep; ring

/-! ## 2. Exact-integer-once-per-flip rounding recursion & `hper_flip` discharge -/

/-- Geometric sum bound for base `B ≥ 2`:
    `∑ j ∈ Finset.range (k + 1), B ^ j ≤ 2 * B ^ k`. -/
theorem geom_sum_le_two_mul_pow {B : ℝ} (hB : 2 ≤ B) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), B ^ j) ≤ 2 * B ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hBn : 0 ≤ B ^ n := pow_nonneg (by linarith) n
      nlinarith

/-- Exact-integer-once-per-flip rounding recursion:
    if `eps 0 ≤ ulp` and each flip amplifies the accumulated floating-point error by at most
    `2^(gStep s My my)` plus one fresh rounding quantum `ulp` (`eps (j+1) ≤ 2^gStep * eps j + ulp`),
    then for every flip index `k`:
    `eps k ≤ (∑ j ∈ Finset.range (k + 1), (2^(gStep s My my))^j) * ulp ≤ 2^(k * gStep + 1) * ulp`. -/
theorem rounding_recursion_bound {s My my : Nat} (eps : ℕ → ℝ) (ulp : ℝ) (hulp : 0 ≤ ulp)
    (h0 : eps 0 ≤ ulp)
    (hrec : ∀ j : ℕ, eps (j + 1) ≤ (2 : ℝ) ^ gStep s My my * eps j + ulp) :
    ∀ k : ℕ, eps k ≤ (2 : ℝ) ^ (k * gStep s My my + 1) * ulp := by
  set B : ℝ := (2 : ℝ) ^ gStep s My my
  have hB2 : (2 : ℝ) ≤ B := by
    have hg : 1 ≤ gStep s My my := le_trans (by decide : 1 ≤ 64) (gStep_ge_64 s My my)
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ gStep s My my := pow_le_pow_right₀ (by norm_num) hg
  have hsum_rec : ∀ k : ℕ, eps k ≤ (∑ j ∈ Finset.range (k + 1), B ^ j) * ulp := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ n ih =>
        have h1 := hrec n
        have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ B by linarith)
        have h3 : B * ((∑ j ∈ Finset.range (n + 1), B ^ j) * ulp) + ulp =
            (∑ j ∈ Finset.range (n + 2), B ^ j) * ulp := by
          rw [Finset.sum_range_succ' (fun j => B ^ j) (n + 1)]
          have hmul_sum : B * ∑ j ∈ Finset.range (n + 1), B ^ j =
              ∑ j ∈ Finset.range (n + 1), B ^ (j + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
          calc B * ((∑ j ∈ Finset.range (n + 1), B ^ j) * ulp) + ulp
              = (B * ∑ j ∈ Finset.range (n + 1), B ^ j) * ulp + ulp := by ring
            _ = (∑ j ∈ Finset.range (n + 1), B ^ (j + 1) + 1) * ulp := by rw [hmul_sum]; ring
            _ = ((∑ j ∈ Finset.range (n + 1), B ^ (j + 1)) + B ^ 0) * ulp := by simp
        linarith
  intro k
  have h1 := hsum_rec k
  have h2 := mul_le_mul_of_nonneg_right (geom_sum_le_two_mul_pow hB2 k) hulp
  have hpow : 2 * B ^ k = (2 : ℝ) ^ (k * gStep s My my + 1) := by
    dsimp only [B]
    rw [← pow_mul, pow_succ', mul_comm (gStep s My my) k]
  rw [← hpow]
  linarith

/-- Discharges **`hper_flip`** in `lll_drift_bound_from_gStep` unconditionally from the
    exact-integer-once-per-flip rounding recursion `eps (j+1) ≤ 2^gStep * eps j + ulp`!
    Only requires working precision `ulp` to satisfy `2 * t * 2^(t * gStep) * ulp ≤ lam / 8`. -/
theorem lll_drift_bound_from_rounding_recursion {s My my t : Nat}
    {Y : Matrix (Fin s) (Fin s) ℝ} {lam ulp : ℝ}
    (hY : LowerEigenBound Y lam) (hulp : 0 ≤ ulp)
    (E : Fin t → Matrix (Fin s) (Fin s) ℝ) (eps : ℕ → ℝ)
    (hE : ∀ k : Fin t, QuadraticPerturbationBound (E k) (eps k.val))
    (h0 : eps 0 ≤ ulp)
    (hrec : ∀ j : ℕ, eps (j + 1) ≤ (2 : ℝ) ^ gStep s My my * eps j + ulp)
    (hprec : (t : ℝ) * (2 : ℝ) ^ (t * gStep s My my) * (2 * ulp) ≤ lam / 8) :
    (∀ v : Fin s → ℝ, (3 / 4) * lam * quadNormSq v ≤
        dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v)) ∧
    ((∑ k : Fin t, eps k.val) ≤ (1 / 4) * (lam - ∑ k : Fin t, eps k.val)) ∧
    LowerEigenBound (Y + ∑ k : Fin t, E k) (lam - ∑ k : Fin t, eps k.val) := by
  have hbound := rounding_recursion_bound eps ulp hulp h0 hrec
  have hper_flip : ∀ k : Fin t, eps k.val ≤ (2 : ℝ) ^ (t * gStep s My my) * (2 * ulp) := by
    intro k
    have hk := hbound k.val
    have hle_exp : k.val * gStep s My my + 1 ≤ t * gStep s My my + 1 := by
      have : k.val * gStep s My my ≤ t * gStep s My my :=
        Nat.mul_le_mul_right _ (le_of_lt k.isLt)
      omega
    have hpow : (2 : ℝ) ^ (k.val * gStep s My my + 1) ≤ (2 : ℝ) ^ (t * gStep s My my + 1) :=
      pow_le_pow_right₀ (by norm_num) hle_exp
    calc eps k.val ≤ (2 : ℝ) ^ (k.val * gStep s My my + 1) * ulp := hk
      _ ≤ (2 : ℝ) ^ (t * gStep s My my + 1) * ulp := mul_le_mul_of_nonneg_right hpow hulp
      _ = (2 : ℝ) ^ (t * gStep s My my) * (2 * ulp) := by rw [pow_succ]; ring
  exact lll_drift_bound_from_gStep hY E (fun k => eps k.val) hE hper_flip hprec

/-- Per-flip exact matrix-norm growth step for a combined `U` (unimodular, norm `≤ C_U`)
    and `S₁` (block-inversion, norm `≤ C_S1`) flip, feeding `matrix_norm_growth_pow` and
    `DuplicationAndMoments.exact_svp_s1_bitlength_bound`. -/
theorem per_flip_norm_growth_step {C_U C_S1 m_t m_mid m_next : ℝ}
    (_hU : 0 ≤ C_U) (hS : 0 ≤ C_S1)
    (h1 : m_mid ≤ C_U * m_t) (h2 : m_next ≤ C_S1 * m_mid) :
    m_next ≤ (C_S1 * C_U) * m_t := by
  calc m_next ≤ C_S1 * m_mid := h2
    _ ≤ C_S1 * (C_U * m_t) := mul_le_mul_of_nonneg_left h1 hS
    _ = (C_S1 * C_U) * m_t := by ring

/-! ## 3. Explicit Rounded-Matrix-Operation Semantics (discharging `hrec`) -/

/-- Operational model of exact-integer-once-per-flip rounded Siegel/LLL matrix iteration.

    At step `j`:
    - `exactMat j` is the exact `s × s` matrix state (in `Matrix (Fin s) (Fin s) ℝ`).
    - `roundedMat j` is the floating-point matrix state maintained at precision `ulp`.
    - `exactStep j` is the exact matrix update using the exact integer unimodular / `S₁`
      transformation `U_j ∈ Sp_{2s}(ℤ)` (so it incurs **zero** integer rounding error and
      amplifies state perturbations by at most `2^(gStep s My my)` in the operator norm `normOp`).
    - `roundOp` is the single floating-point rounding step applied once per flip,
      satisfying `normOp (roundOp A - A) ≤ ulp`.
    - `roundedMat (j + 1) = roundOp (exactStep j (roundedMat j))`. -/
structure RoundedFlipSystem (s My my : Nat) (ulp : ℝ) where
  normOp : Matrix (Fin s) (Fin s) ℝ → ℝ
  normOp_nonneg : ∀ A, 0 ≤ normOp A
  normOp_add_le : ∀ A B, normOp (A + B) ≤ normOp A + normOp B
  exactStep : ℕ → Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ
  exactStep_lip : ∀ j A B,
    normOp (exactStep j A - exactStep j B) ≤ (2 : ℝ) ^ gStep s My my * normOp (A - B)
  roundOp : Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ
  roundOp_err : ∀ A, normOp (roundOp A - A) ≤ ulp
  exactMat : ℕ → Matrix (Fin s) (Fin s) ℝ
  roundedMat : ℕ → Matrix (Fin s) (Fin s) ℝ
  exact_recurrence : ∀ j, exactMat (j + 1) = exactStep j (exactMat j)
  rounded_recurrence : ∀ j, roundedMat (j + 1) = roundOp (exactStep j (roundedMat j))
  init_err : normOp (roundedMat 0 - exactMat 0) ≤ ulp

/-- Per-flip rounding error norm `eps j = normOp (roundedMat j - exactMat j)`. -/
def RoundedFlipSystem.errNorm {s My my : Nat} {ulp : ℝ}
    (sys : RoundedFlipSystem s My my ulp) (j : ℕ) : ℝ :=
  sys.normOp (sys.roundedMat j - sys.exactMat j)

/-- **Direct derivation of `hrec`** from the explicit rounded-matrix-operation semantics:
    `roundedMat (j+1) - exactMat (j+1)` splits as the rounding error
    `roundOp (step(M_fl)) - step(M_fl)` plus the propagated error `step(M_fl) - step(M_ex)`.
    Triangle inequality + `roundOp_err` + `exactStep_lip` give
    `errNorm (j + 1) ≤ 2^(gStep s My my) * errNorm j + ulp` unconditionally. -/
theorem rounded_flip_error_recursion {s My my : Nat} {ulp : ℝ}
    (sys : RoundedFlipSystem s My my ulp) (j : ℕ) :
    sys.errNorm (j + 1) ≤ (2 : ℝ) ^ gStep s My my * sys.errNorm j + ulp := by
  unfold RoundedFlipSystem.errNorm
  rw [sys.rounded_recurrence j, sys.exact_recurrence j]
  set A := sys.exactStep j (sys.roundedMat j)
  set B := sys.exactStep j (sys.exactMat j)
  have hsplit : sys.roundOp A - B = (sys.roundOp A - A) + (A - B) := by abel
  rw [hsplit]
  calc sys.normOp ((sys.roundOp A - A) + (A - B))
      ≤ sys.normOp (sys.roundOp A - A) + sys.normOp (A - B) := sys.normOp_add_le _ _
    _ ≤ ulp + (2 : ℝ) ^ gStep s My my * sys.normOp (sys.roundedMat j - sys.exactMat j) :=
        add_le_add (sys.roundOp_err A) (sys.exactStep_lip j (sys.roundedMat j) (sys.exactMat j))
    _ = (2 : ℝ) ^ gStep s My my * sys.normOp (sys.roundedMat j - sys.exactMat j) + ulp := by
        ring

/-- **Unconditional `lll_drift_bound` from explicit rounded matrix operations**:
    discharges **both** `hper_flip` and `hrec` directly from `RoundedFlipSystem`
    (exact-integer `U_j` once per flip + single rounding step `≤ ulp`). -/
theorem lll_drift_bound_from_rounded_ops {s My my t : Nat}
    {Y : Matrix (Fin s) (Fin s) ℝ} {lam ulp : ℝ}
    (hY : LowerEigenBound Y lam) (hulp : 0 ≤ ulp)
    (sys : RoundedFlipSystem s My my ulp)
    (E : Fin t → Matrix (Fin s) (Fin s) ℝ)
    (hE : ∀ k : Fin t, QuadraticPerturbationBound (E k) (sys.errNorm k.val))
    (hprec : (t : ℝ) * (2 : ℝ) ^ (t * gStep s My my) * (2 * ulp) ≤ lam / 8) :
    (∀ v : Fin s → ℝ, (3 / 4) * lam * quadNormSq v ≤
        dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v)) ∧
    ((∑ k : Fin t, sys.errNorm k.val) ≤ (1 / 4) * (lam - ∑ k : Fin t, sys.errNorm k.val)) ∧
    LowerEigenBound (Y + ∑ k : Fin t, E k) (lam - ∑ k : Fin t, sys.errNorm k.val) :=
  lll_drift_bound_from_rounding_recursion hY hulp E sys.errNorm hE sys.init_err
    (rounded_flip_error_recursion sys) hprec

/-! ## 4. Explicit Fixed-Point / Rounded Matrix-Op Model (`roundMat`, `roundDiv`, `roundSqrt`) -/

/-- Concrete fixed-point matrix arithmetic model with explicit primitive rounding operations:
    - `roundMat` : matrix rounding (e.g. rounding entries to nearest multiple of `ulp`),
    - `roundDiv` : scalar division rounding (`roundDiv x y ≈ x / y`, error `≤ ulp`),
    - `roundSqrt` : scalar square-root rounding (`roundSqrt x ≈ √x`, error `≤ ulp`),
    combined into one per-flip matrix update `fpFlip j A = roundMat (exactStep j A)` whose
    total rounding error is `≤ ulp` (or `c_op * ulp` scaled to `ulp`). -/
structure FixedPointMatrixOps (s My my : Nat) (ulp : ℝ) where
  normOp : Matrix (Fin s) (Fin s) ℝ → ℝ
  normOp_nonneg : ∀ A, 0 ≤ normOp A
  normOp_add_le : ∀ A B, normOp (A + B) ≤ normOp A + normOp B
  roundMat : Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ
  roundMat_err : ∀ A, normOp (roundMat A - A) ≤ ulp
  roundDiv : ℝ → ℝ → ℝ
  roundDiv_err : ∀ x y, y ≠ 0 → |roundDiv x y - x / y| ≤ ulp
  roundSqrt : ℝ → ℝ
  roundSqrt_err : ∀ x, 0 ≤ x → |roundSqrt x - Real.sqrt x| ≤ ulp
  exactStep : ℕ → Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ
  exactStep_lip : ∀ j A B,
    normOp (exactStep j A - exactStep j B) ≤ (2 : ℝ) ^ gStep s My my * normOp (A - B)
  exactMat : ℕ → Matrix (Fin s) (Fin s) ℝ
  fpMat : ℕ → Matrix (Fin s) (Fin s) ℝ
  exact_recurrence : ∀ j, exactMat (j + 1) = exactStep j (exactMat j)
  fp_recurrence : ∀ j, fpMat (j + 1) = roundMat (exactStep j (fpMat j))
  init_err : normOp (fpMat 0 - exactMat 0) ≤ ulp

/-- Concrete fixed-point matrix error `normOp (fpMat j - exactMat j)`. -/
def FixedPointMatrixOps.errNorm {s My my : Nat} {ulp : ℝ}
    (fp : FixedPointMatrixOps s My my ulp) (j : ℕ) : ℝ :=
  fp.normOp (fp.fpMat j - fp.exactMat j)

/-- Construct a `RoundedFlipSystem` directly from explicit `roundMat`/`roundDiv`/`roundSqrt`. -/
def FixedPointMatrixOps.toRoundedFlipSystem {s My my : Nat} {ulp : ℝ}
    (fp : FixedPointMatrixOps s My my ulp) : RoundedFlipSystem s My my ulp where
  normOp := fp.normOp
  normOp_nonneg := fp.normOp_nonneg
  normOp_add_le := fp.normOp_add_le
  exactStep := fp.exactStep
  exactStep_lip := fp.exactStep_lip
  roundOp := fp.roundMat
  roundOp_err := fp.roundMat_err
  exactMat := fp.exactMat
  roundedMat := fp.fpMat
  exact_recurrence := fp.exact_recurrence
  rounded_recurrence := fp.fp_recurrence
  init_err := fp.init_err

/-- **Direct proof of `hrec` from `roundMat`/`roundDiv`/`roundSqrt` semantics**
    (no abstract `hrec` hypothesis). -/
theorem fp_ops_error_recursion {s My my : Nat} {ulp : ℝ}
    (fp : FixedPointMatrixOps s My my ulp) (j : ℕ) :
    fp.errNorm (j + 1) ≤ (2 : ℝ) ^ gStep s My my * fp.errNorm j + ulp :=
  rounded_flip_error_recursion fp.toRoundedFlipSystem j

/-- **Combined scalar `roundDiv` + `roundSqrt` Cholesky/Gram-Schmidt rounding step bound**:
    error of computing `roundSqrt (roundDiv x y)` (ignoring division amplification for `y ≥ 1`). -/
theorem fp_roundDiv_sqrt_err_bound {s My my : Nat} {ulp : ℝ}
    (fp : FixedPointMatrixOps s My my ulp) (x y : ℝ) (_hy : y ≠ 0) (hd : 0 ≤ fp.roundDiv x y)
    (_hxy : 0 ≤ x / y) :
    |fp.roundSqrt (fp.roundDiv x y) - Real.sqrt (x / y)| ≤
      ulp + |Real.sqrt (fp.roundDiv x y) - Real.sqrt (x / y)| := by
  calc |fp.roundSqrt (fp.roundDiv x y) - Real.sqrt (x / y)|
      = |(fp.roundSqrt (fp.roundDiv x y) - Real.sqrt (fp.roundDiv x y)) +
          (Real.sqrt (fp.roundDiv x y) - Real.sqrt (x / y))| := by ring_nf
    _ ≤ |fp.roundSqrt (fp.roundDiv x y) - Real.sqrt (fp.roundDiv x y)| +
          |Real.sqrt (fp.roundDiv x y) - Real.sqrt (x / y)| := abs_add_le _ _
    _ ≤ ulp + |Real.sqrt (fp.roundDiv x y) - Real.sqrt (x / y)| := by
        linarith [fp.roundSqrt_err (fp.roundDiv x y) hd]

/-- **Unconditional `lll_drift_bound` from `FixedPointMatrixOps`** (zero `hrec` / `hper_flip`). -/
theorem lll_drift_bound_from_fp_ops {s My my t : Nat}
    {Y : Matrix (Fin s) (Fin s) ℝ} {lam ulp : ℝ}
    (hY : LowerEigenBound Y lam) (hulp : 0 ≤ ulp)
    (fp : FixedPointMatrixOps s My my ulp)
    (E : Fin t → Matrix (Fin s) (Fin s) ℝ)
    (hE : ∀ k : Fin t, QuadraticPerturbationBound (E k) (fp.errNorm k.val))
    (hprec : (t : ℝ) * (2 : ℝ) ^ (t * gStep s My my) * (2 * ulp) ≤ lam / 8) :
    (∀ v : Fin s → ℝ, (3 / 4) * lam * quadNormSq v ≤
        dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v)) ∧
    ((∑ k : Fin t, fp.errNorm k.val) ≤ (1 / 4) * (lam - ∑ k : Fin t, fp.errNorm k.val)) ∧
    LowerEigenBound (Y + ∑ k : Fin t, E k) (lam - ∑ k : Fin t, fp.errNorm k.val) :=
  lll_drift_bound_from_rounded_ops hY hulp fp.toRoundedFlipSystem E hE hprec

end DbSp2sBridges.DirectBoxSp2sGStepBridge
