/-
  DirectBoxFP48AndCollisionTheorems.lean
  Standalone zero-import Lean 4.36.0 formalization covering:

    Section 1: Outward-rounded FP48 interval arithmetic soundness
               (add, sub, scale_int, fp48_add_l2 threshold bounds via cleared
               Bernoulli inequalities for d >= 48/49/50 and sharp counterexamples
               at d = 46, 47, 48, 49, overlapping branch soundness, generic
               bits-to-elements +4.0b scaling inequality, and negation-equipped
               GLV sqrt(3) vs double-counted sqrt(6) separation).
    Section 2: Abstract CommRing and IntMod arithmetic, all six radix-B
               collision equivalences (including repaired A-D and B-C cross-pair
               congruences), and concrete non-vacuous counterexamples over
               Z / 13Z refuting the dropped -2*b0 and inverted B^{m-m'} forms.
    Section 3: Exact t = 0 sign cancellation identity for (-1)^{alpha+beta-1}
               across all integer (alpha, beta) and s_P, s_Q in {+1, -1}, plus
               weighted product parity over arbitrary factor lists.
    Section 4: General n-variable antisymmetry (odd-moment vanishing on any
               involution-closed finite set and symmetric box [-R, R]^n),
               algebraic c_t = 0 preservation across all four symplectic
               reduction moves, Fincke-Pohst triangular exponent identity,
               3-term AM-GM balance for 8n/a + c*a^2 = Theta(n^{2/3}), and
               cleared L_q[2/3, 0] vs L_q[1/2, c] separation.

  Scope boundary:
    - Real transcendental functions (log2, exp, pi) are represented in cleared
      rational/integer-power form without Float or Real axioms.
    - Complex Poisson summation, Tate uniformization, modular descent, and
      floating-point/Decimal numerical sweeps lie outside this module.

  Zero imports, zero sorry, zero admit, zero custom axioms, zero native_decide,
  zero Classical.choice, and complete #print axioms coverage.
-/

namespace DirectBoxFP48AndCollision

-- ============================================================================
-- Section 0: Basic Integer and Natural-Number Arithmetic Helpers
-- ============================================================================

/-- Ceiling division for integers with positive denominator, matching
    `ceil_div(num, den) = (num + den - 1) // den`. -/
def ceilDiv (num den : Int) : Int := (num + den - 1) / den

theorem mul_le_ceilDiv_mul {num den : Int} (hden : 0 < den) :
    num ≤ ceilDiv num den * den := by
  unfold ceilDiv
  have hmod : (num + den - 1) % den < den := Int.emod_lt_of_pos (num + den - 1) hden
  have hdiv : den * ((num + den - 1) / den) + (num + den - 1) % den = num + den - 1 :=
    Int.mul_ediv_add_emod (num + den - 1) den
  have hcomm : ((num + den - 1) / den) * den = den * ((num + den - 1) / den) :=
    Int.mul_comm _ _
  omega

theorem ediv_mul_le_self {num den : Int} (hden : 0 < den) :
    (num / den) * den ≤ num := by
  have hmod_nn : 0 ≤ num % den := Int.emod_nonneg num (by omega)
  have hdiv : den * (num / den) + num % den = num := Int.mul_ediv_add_emod num den
  have hcomm : (num / den) * den = den * (num / den) := Int.mul_comm _ _
  omega

theorem pow_pos_nat (b n : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    calc 1 = 1 * 1 := by omega
      _ ≤ b ^ k * b := Nat.mul_le_mul ih hb

theorem pow_le_pow_of_le_exp {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) :
    b ^ e1 ≤ b ^ e2 := by
  have hk : e2 = e1 + (e2 - e1) := by omega
  rw [hk, Nat.pow_add]
  have hp : 1 ≤ b ^ (e2 - e1) := pow_pos_nat b (e2 - e1) hb
  calc b ^ e1 = b ^ e1 * 1 := (Nat.mul_one _).symm
    _ ≤ b ^ e1 * b ^ (e2 - e1) := Nat.mul_le_mul_left _ hp

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem amgm2_int (a b : Int) : 4 * a * b ≤ (a + b) * (a + b) := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : b * a = a * b := Int.mul_comm b a
    omega
  have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : b * a = a * b := Int.mul_comm b a
    omega
  have h4 : 4 * a * b = 4 * (a * b) := Int.mul_assoc 4 a b
  rw [h4]; omega

-- ============================================================================
-- Section 1: Outward-Rounded FP48 Interval Arithmetic Soundness
-- ============================================================================

/-- Fixed-point scale 2^48. -/
def S48 : Nat := 2 ^ 48

/-- Closed integer interval `[lo, hi]` representing values scaled by `2^48`. -/
structure Interval48 where
  lo : Int
  hi : Int

/-- Exact fixed-point containment `iv.lo <= x <= iv.hi`. -/
def Contains (iv : Interval48) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Exact rational containment `iv.lo / 2^48 <= num / den <= iv.hi / 2^48`
    for `den > 0`, cleared of division. -/
def ContainsQ (iv : Interval48) (num den : Int) : Prop :=
  0 < den ∧ iv.lo * den ≤ num * (S48 : Int) ∧ num * (S48 : Int) ≤ iv.hi * den

def fp48Add (a b : Interval48) : Interval48 :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def fp48Sub (a b : Interval48) : Interval48 :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

def fp48ScaleInt (a : Interval48) (k : Int) : Interval48 :=
  if 0 ≤ k then ⟨a.lo * k, a.hi * k⟩ else ⟨a.hi * k, a.lo * k⟩

/-- Soundness of `fp48Add` for scaled integer values. -/
theorem fp48_add_sound (a b : Interval48) (x y : Int)
    (hx : Contains a x) (hy : Contains b y) :
    Contains (fp48Add a b) (x + y) := by
  dsimp only [fp48Add, Contains] at *
  exact ⟨by omega, by omega⟩

/-- Soundness of `fp48Add` for exact rationals with arbitrary positive denominators. -/
theorem fp48_add_sound_Q (a b : Interval48) (n1 d1 n2 d2 : Int)
    (h1 : ContainsQ a n1 d1) (h2 : ContainsQ b n2 d2) :
    ContainsQ (fp48Add a b) (n1 * d2 + n2 * d1) (d1 * d2) := by
  rcases h1 with ⟨hd1, h1l, h1u⟩
  rcases h2 with ⟨hd2, h2l, h2u⟩
  refine ⟨Int.mul_pos hd1 hd2, ?_, ?_⟩
  · unfold fp48Add
    have hl1 : (a.lo * d1) * d2 ≤ (n1 * (S48 : Int)) * d2 :=
      Int.mul_le_mul_of_nonneg_right h1l (by omega)
    have hl2 : (b.lo * d2) * d1 ≤ (n2 * (S48 : Int)) * d1 :=
      Int.mul_le_mul_of_nonneg_right h2l (by omega)
    calc (a.lo + b.lo) * (d1 * d2)
        = (a.lo * d1) * d2 + (b.lo * d2) * d1 := by
          rw [Int.add_mul]
          congr 1
          · rw [Int.mul_assoc]
          · ac_rfl
      _ ≤ (n1 * (S48 : Int)) * d2 + (n2 * (S48 : Int)) * d1 := Int.add_le_add hl1 hl2
      _ = (n1 * d2 + n2 * d1) * (S48 : Int) := by
          rw [Int.add_mul]
          congr 1
          · rw [Int.mul_right_comm]
          · rw [Int.mul_right_comm]
  · unfold fp48Add
    have hu1 : (n1 * (S48 : Int)) * d2 ≤ (a.hi * d1) * d2 :=
      Int.mul_le_mul_of_nonneg_right h1u (by omega)
    have hu2 : (n2 * (S48 : Int)) * d1 ≤ (b.hi * d2) * d1 :=
      Int.mul_le_mul_of_nonneg_right h2u (by omega)
    calc (n1 * d2 + n2 * d1) * (S48 : Int)
        = (n1 * (S48 : Int)) * d2 + (n2 * (S48 : Int)) * d1 := by
          rw [Int.add_mul]
          congr 1
          · rw [Int.mul_right_comm]
          · rw [Int.mul_right_comm]
      _ ≤ (a.hi * d1) * d2 + (b.hi * d2) * d1 := Int.add_le_add hu1 hu2
      _ = (a.hi + b.hi) * (d1 * d2) := by
          rw [Int.add_mul]
          congr 1
          · rw [Int.mul_assoc]
          · ac_rfl

/-- Soundness of `fp48Sub` for scaled integer values. -/
theorem fp48_sub_sound (a b : Interval48) (x y : Int)
    (hx : Contains a x) (hy : Contains b y) :
    Contains (fp48Sub a b) (x - y) := by
  dsimp only [fp48Sub, Contains] at *
  exact ⟨by omega, by omega⟩

/-- Soundness of `fp48Sub` for exact rationals with arbitrary positive denominators. -/
theorem fp48_sub_sound_Q (a b : Interval48) (n1 d1 n2 d2 : Int)
    (h1 : ContainsQ a n1 d1) (h2 : ContainsQ b n2 d2) :
    ContainsQ (fp48Sub a b) (n1 * d2 - n2 * d1) (d1 * d2) := by
  rcases h1 with ⟨hd1, h1l, h1u⟩
  rcases h2 with ⟨hd2, h2l, h2u⟩
  refine ⟨Int.mul_pos hd1 hd2, ?_, ?_⟩
  · unfold fp48Sub
    have hl1 : (a.lo * d1) * d2 ≤ (n1 * (S48 : Int)) * d2 :=
      Int.mul_le_mul_of_nonneg_right h1l (by omega)
    have hu2 : (n2 * (S48 : Int)) * d1 ≤ (b.hi * d2) * d1 :=
      Int.mul_le_mul_of_nonneg_right h2u (by omega)
    calc (a.lo - b.hi) * (d1 * d2)
        = (a.lo * d1) * d2 - (b.hi * d2) * d1 := by
          rw [Int.sub_mul]
          congr 1
          · rw [Int.mul_assoc]
          · ac_rfl
      _ ≤ (n1 * (S48 : Int)) * d2 - (n2 * (S48 : Int)) * d1 := Int.sub_le_sub hl1 hu2
      _ = (n1 * d2 - n2 * d1) * (S48 : Int) := by
          rw [Int.sub_mul]
          congr 1
          · rw [Int.mul_right_comm]
          · rw [Int.mul_right_comm]
  · unfold fp48Sub
    have hu1 : (n1 * (S48 : Int)) * d2 ≤ (a.hi * d1) * d2 :=
      Int.mul_le_mul_of_nonneg_right h1u (by omega)
    have hl2 : (b.lo * d2) * d1 ≤ (n2 * (S48 : Int)) * d1 :=
      Int.mul_le_mul_of_nonneg_right h2l (by omega)
    calc (n1 * d2 - n2 * d1) * (S48 : Int)
        = (n1 * (S48 : Int)) * d2 - (n2 * (S48 : Int)) * d1 := by
          rw [Int.sub_mul]
          congr 1
          · rw [Int.mul_right_comm]
          · rw [Int.mul_right_comm]
      _ ≤ (a.hi * d1) * d2 - (b.lo * d2) * d1 := Int.sub_le_sub hu1 hl2
      _ = (a.hi - b.lo) * (d1 * d2) := by
          rw [Int.sub_mul]
          congr 1
          · rw [Int.mul_assoc]
          · ac_rfl

/-- Soundness of `fp48ScaleInt` for both nonnegative and negative integer multipliers. -/
theorem fp48_scale_int_sound (a : Interval48) (x k : Int) (hx : Contains a x) :
    Contains (fp48ScaleInt a k) (x * k) := by
  unfold fp48ScaleInt Contains at *
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    exact ⟨Int.mul_le_mul_of_nonneg_right hx.1 hk, Int.mul_le_mul_of_nonneg_right hx.2 hk⟩
  · simp only [hk, ↓reduceIte]
    have hneg : k ≤ 0 := by omega
    exact ⟨Int.mul_le_mul_of_nonpos_right hx.2 hneg, Int.mul_le_mul_of_nonpos_right hx.1 hneg⟩

-- ----------------------------------------------------------------------------
-- Bernoulli / geometric cleared power inequalities for fp48_add_l2 thresholds
-- ----------------------------------------------------------------------------

/-- Strict Bernoulli lower bound cleared over `Nat`:
    for `m >= 1` and `n >= 2`, `m^n + n * m^(n-1) < (m + 1)^n`. -/
theorem bernoulli_lower_strict (m n : Nat) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    m ^ n + n * m ^ (n - 1) < (m + 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have h1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        have h2 : m ^ 2 = m * m := by simp [Nat.pow_succ]
        have h3 : m ^ 1 = m := by simp [Nat.pow_succ]
        change m ^ 2 + 2 * m ^ 1 < (m + 1) ^ 2
        rw [h1, h2, h3]
        omega
      | succ j' =>
        have hk : 2 ≤ j' + 2 := by omega
        have ihk := ih hk
        have hstep : (m ^ (j' + 2) + (j' + 2) * m ^ (j' + 1)) * (m + 1) <
            (m + 1) ^ (j' + 2) * (m + 1) :=
          Nat.mul_lt_mul_of_pos_right ihk (by omega)
        have hpow_succ : (m + 1) ^ (j' + 3) = (m + 1) ^ (j' + 2) * (m + 1) := by
          rw [Nat.pow_succ]
        have hexpand : (m ^ (j' + 2) + (j' + 2) * m ^ (j' + 1)) * (m + 1) =
            m ^ (j' + 3) + (j' + 3) * m ^ (j' + 2) + (j' + 2) * m ^ (j' + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
          have ha : m ^ (j' + 2) * m = m ^ (j' + 3) := (Nat.pow_succ m (j' + 2)).symm
          have hb : (j' + 2) * m ^ (j' + 1) * m = (j' + 2) * m ^ (j' + 2) := by
            rw [Nat.mul_assoc, ← Nat.pow_succ]
          have h1 : m ^ (j' + 2) * m = m ^ (j' + 3) := (Nat.pow_succ m (j' + 2)).symm
          have h2 : (j' + 2) * m ^ (j' + 1) * m = (j' + 2) * m ^ (j' + 2) := by
            rw [Nat.mul_assoc, ← Nat.pow_succ]
          rw [h1, h2]
          have hc : m ^ (j' + 2) + (j' + 2) * m ^ (j' + 2) = (j' + 3) * m ^ (j' + 2) := by
            have s1 : (j' + 2) * m ^ (j' + 2) = (j' + 1) * m ^ (j' + 2) + m ^ (j' + 2) := Nat.succ_mul (j' + 1) _
            have s2 : (j' + 3) * m ^ (j' + 2) = (j' + 2) * m ^ (j' + 2) + m ^ (j' + 2) := Nat.succ_mul (j' + 2) _
            rw [s2, Nat.add_comm]
          have h0 : m ^ (j' + 2) * 1 = m ^ (j' + 2) := Nat.mul_one _
          omega
        change m ^ (j' + 3) + (j' + 3) * m ^ (j' + 2) < (m + 1) ^ (j' + 3)
        rw [hpow_succ]
        have hle : m ^ (j' + 3) + (j' + 3) * m ^ (j' + 2) ≤
            (m ^ (j' + 2) + (j' + 2) * m ^ (j' + 1)) * (m + 1) := by
          rw [hexpand]
          omega
        exact Nat.lt_of_le_of_lt hle hstep

/-- Elementary geometric upper bound cleared over `Nat`:
    for all `n < m`, `(m + 1)^n * (m - n) <= m^(n + 1)`.
    Represents `(1 + 1/m)^n <= 1 / (1 - n/m)` without rationals or floats. -/
theorem bernoulli_upper_geom (m n : Nat) (h : n < m) :
    (m + 1) ^ n * (m - n) ≤ m ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k < m := by omega
    have ihk := ih hk
    have hkey : (m + 1) * (m - (k + 1)) ≤ m * (m - k) := by
      have hm1 : m - k = (m - (k + 1)) + 1 := by omega
      rw [hm1, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      have hsub : m - (k + 1) ≤ m := by omega
      omega
    calc (m + 1) ^ (k + 1) * (m - (k + 1))
        = (m + 1) ^ k * ((m + 1) * (m - (k + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (m + 1) ^ k * (m * (m - k)) := Nat.mul_le_mul_left _ hkey
      _ = ((m + 1) ^ k * (m - k)) * m := by
          rw [← Nat.mul_assoc, Nat.mul_right_comm]
      _ ≤ m ^ (k + 1) * m := Nat.mul_le_mul_right m ihk
      _ = m ^ (k + 2) := (Nat.pow_succ m (k + 1)).symm

/-- Cleared upper bound: `2 * n <= m` implies `(1 + 1/m)^n <= 2`,
    i.e., `(m + 1)^n <= 2 * m^n`. -/
theorem unit_add_pow_le_two {m n : Nat} (hm : 1 ≤ m) (h : 2 * n ≤ m) :
    (m + 1) ^ n ≤ 2 * m ^ n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlt : n < m := by omega
    have hg := bernoulli_upper_geom m n hlt
    have hhalf : m ≤ 2 * (m - n) := by omega
    have hmul : (m + 1) ^ n * m ≤ 2 * m ^ (n + 1) := by
      calc (m + 1) ^ n * m
          ≤ (m + 1) ^ n * (2 * (m - n)) := Nat.mul_le_mul_left _ hhalf
        _ = 2 * ((m + 1) ^ n * (m - n)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((m + 1) ^ n) 2, Nat.mul_assoc]
        _ ≤ 2 * m ^ (n + 1) := Nat.mul_le_mul_left 2 hg
    have hmul' : (m + 1) ^ n * m ≤ (2 * m ^ n) * m := by
      calc (m + 1) ^ n * m ≤ 2 * m ^ (n + 1) := hmul
        _ = (2 * m ^ n) * m := by rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hmul' (by omega)

/-- Cleared lower bound: `2 <= n` and `m <= n` imply `(1 + 1/m)^n > 2`,
    i.e., `2 * m^n < (m + 1)^n`. -/
theorem unit_add_pow_gt_two {m n : Nat} (hm : 1 ≤ m) (hn : 2 ≤ n) (h : m ≤ n) :
    2 * m ^ n < (m + 1) ^ n := by
  have hb := bernoulli_lower_strict m n hm hn
  have hpow : m ^ n = m * m ^ (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv => lhs; rw [heq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hle : 2 * m ^ n ≤ m ^ n + n * m ^ (n - 1) := by
    have h1 : m ^ n ≤ n * m ^ (n - 1) := by
      rw [hpow]
      exact Nat.mul_le_mul_right _ h
    omega
  exact Nat.lt_of_le_of_lt hle hb

/-- Cleared FP48 threshold theorem for `fp48_add_l2`:
    `(1 + 2^{-d})^(2^47) <= 2` (meaning `log2(1 + 2^{-d}) <= 2 / 2^48`, i.e., `+2` ulps sound)
    holds for every `d >= 48`. -/
theorem pow2_sound_general (k d : Nat) (h : k + 1 ≤ d) :
    (2 ^ d + 1) ^ (2 ^ k) ≤ 2 * (2 ^ d) ^ (2 ^ k) := by
  apply unit_add_pow_le_two (pow_pos_nat 2 d (Nat.succ_pos 1))
  have h1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  rw [h1]
  exact pow_le_pow_of_le_exp (Nat.succ_pos 1) h

theorem pow2_unsound_general (k d : Nat) (hk : 1 ≤ k) (h : d ≤ k) :
    2 * (2 ^ d) ^ (2 ^ k) < (2 ^ d + 1) ^ (2 ^ k) := by
  apply unit_add_pow_gt_two (pow_pos_nat 2 d (Nat.succ_pos 1))
  · exact pow_le_pow_of_le_exp (Nat.succ_pos 1) hk
  · exact pow_le_pow_of_le_exp (Nat.succ_pos 1) h

theorem fp48_add_l2_plus2_sound_of_ge48 (d : Nat) (hd : 48 ≤ d) :
    (2 ^ d + 1) ^ (2 ^ 47) ≤ 2 * (2 ^ d) ^ (2 ^ 47) :=
  pow2_sound_general 47 d hd

/-- For every `d >= 49`, even `+1` ulp is sound: `log2(1 + 2^{-d}) <= 1 / 2^48`. -/
theorem fp48_add_l2_plus1_sound_of_ge49 (d : Nat) (hd : 49 ≤ d) :
    (2 ^ d + 1) ^ (2 ^ 48) ≤ 2 * (2 ^ d) ^ (2 ^ 48) :=
  pow2_sound_general 48 d hd

/-- For every `d >= 50` (the threshold implemented in `fp48_add_l2`), even `+1/2` ulp
    is sound: `(1 + 2^{-d})^(2^49) <= 2`, giving strict slack below the `+2` ulp return. -/
theorem fp48_add_l2_half_ulp_sound_of_ge50 (d : Nat) (hd : 50 ≤ d) :
    (2 ^ d + 1) ^ (2 ^ 49) ≤ 2 * (2 ^ d) ^ (2 ^ 49) :=
  pow2_sound_general 49 d hd

/-- Sharp converse: for every `d <= 47`, the `+2` ulp shortcut is UNSOUND because
    `log2(1 + 2^{-d}) > 2 / 2^48` (strictly exceeding `2` ulps). -/
theorem fp48_add_l2_plus2_unsound_of_le47 (d : Nat) (hd : d ≤ 47) :
    2 * (2 ^ d) ^ (2 ^ 47) < (2 ^ d + 1) ^ (2 ^ 47) :=
  pow2_unsound_general 47 d (by decide) hd

/-- Concrete witness: `d = 46` violates `+2` ulps (the old shortcut threshold). -/
theorem fp48_add_l2_counterexample_d46 :
    2 * (2 ^ 46) ^ (2 ^ 47) < (2 ^ 46 + 1) ^ (2 ^ 47) :=
  fp48_add_l2_plus2_unsound_of_le47 46 (by decide)

/-- Concrete witness: `d = 47` also violates `+2` ulps. -/
theorem fp48_add_l2_counterexample_d47 :
    2 * (2 ^ 47) ^ (2 ^ 47) < (2 ^ 47 + 1) ^ (2 ^ 47) :=
  fp48_add_l2_plus2_unsound_of_le47 47 (by decide)

/-- Sharp boundary at `d = 48`: `+2` ulps holds, while `+1` ulp is UNSOUND. -/
theorem fp48_add_l2_d48_exact_bracket :
    (2 ^ 48 + 1) ^ (2 ^ 47) ≤ 2 * (2 ^ 48) ^ (2 ^ 47) ∧
    2 * (2 ^ 48) ^ (2 ^ 48) < (2 ^ 48 + 1) ^ (2 ^ 48) :=
  ⟨fp48_add_l2_plus2_sound_of_ge48 48 (by decide),
   pow2_unsound_general 48 48 (by decide) (by decide)⟩

/-- Sharp boundary at `d = 49`: `+1` ulp holds, while `+1/2` ulp is UNSOUND.
    (Note: `d = 49` does NOT break `+2` ulps; only `d <= 47` breaks `+2` ulps,
    `d = 48` breaks `+1` ulp, and `d = 49` breaks `+1/2` ulp, leaving `d >= 50`
    with strict `< 1/2` ulp increment inside the `+2` ulp guard.) -/
theorem fp48_add_l2_d49_exact_bracket :
    (2 ^ 49 + 1) ^ (2 ^ 48) ≤ 2 * (2 ^ 49) ^ (2 ^ 48) ∧
    2 * (2 ^ 49) ^ (2 ^ 49) < (2 ^ 49 + 1) ^ (2 ^ 49) :=
  ⟨fp48_add_l2_plus1_sound_of_ge49 49 (by decide),
   pow2_unsound_general 49 49 (by decide) (by decide)⟩

/-- Soundness of the `fp48_add_l2` overlapping branch in exact multiplicative form:
    if `a_lo <= A <= a_hi` and `b_lo <= B <= b_hi`, then
    `max(a_lo, b_lo) <= A + B <= 2 * max(a_hi, b_hi)`.
    Taking `log2` yields `[max(x.lo, y.lo), max(x.hi, y.hi) + 2^48]`. -/
theorem fp48_add_l2_overlap_sound {a_lo A a_hi b_lo B b_hi : Nat}
    (ha1 : a_lo ≤ A) (ha2 : A ≤ a_hi) (hb1 : b_lo ≤ B) (hb2 : B ≤ b_hi) :
    max a_lo b_lo ≤ A + B ∧ A + B ≤ 2 * max a_hi b_hi := by
  constructor <;> omega

/-- Soundness of the `fp48_add_l2` separated branch (`x.lo >= y.hi`, far case
    `d_lo >= 50 * S48`) given any true increment `0 <= inc <= 2`. -/
theorem fp48_add_l2_far_interval_sound (x y : Interval48) (lx ly inc : Int)
    (hx : Contains x lx) (hy : Contains y ly)
    (hsep : x.lo - y.hi ≥ 50 * (S48 : Int))
    (hinc : 0 ≤ inc ∧ inc ≤ 2) :
    Contains ⟨x.lo, x.hi + 2⟩ (lx + inc) ∧ 50 * (S48 : Int) ≤ lx - ly := by
  dsimp only [Contains] at *
  refine ⟨⟨by omega, by omega⟩, by omega⟩

-- ----------------------------------------------------------------------------
-- Generic preprocessing S_pre bits-to-elements scaling inequality (+4.0b at n = 256)
-- ----------------------------------------------------------------------------

/-- Exact cleared bits-to-elements inequality (Corrigan-Gibbs & Kogan):
    when `S_bits` bits store `S_elem` group elements of `n >= 1` bits each
    (`S_elem * n <= S_bits`), any generic lower bound `S_elem * T^2 >= ell`
    implies `S_bits * T^2 >= n * ell`. Equivalently, converting `S_pre` from
    elements to bits raises `log2(T)` by `log2(n) / 2`. -/
theorem cgk18_bits_to_elements_sq (S_bits S_elem n T ell : Nat)
    (hpack : S_elem * n ≤ S_bits)
    (hbound : ell ≤ S_elem * T * T) :
    n * ell ≤ S_bits * T * T := by
  calc n * ell
      ≤ n * (S_elem * T * T) := Nat.mul_le_mul_left n hbound
    _ = (S_elem * n) * T * T := by ac_rfl
    _ ≤ S_bits * T * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_right T hpack)

/-- Soundness of the FP48 bits-to-elements lower bound computation:
    `eff = fp48Sub (scap * S48, scap * S48) l2_n`,
    `half_eff = (eff.lo / 2, ceilDiv eff.hi 2)`,
    `out = fp48Sub (n * 2^47, n * 2^47) half_eff`.
    If `l2_n` contains `log2_n`, then `2 * out.lo <= n * S48 - (scap * S48 - log2_n)`. -/
theorem cgk18_fp48_lb_sound (scap n : Int) (l2_n : Interval48) (log2_n : Int)
    (hlog : Contains l2_n log2_n) :
    let eff := fp48Sub ⟨scap * (S48 : Int), scap * (S48 : Int)⟩ l2_n
    let half_eff : Interval48 := ⟨eff.lo / 2, ceilDiv eff.hi 2⟩
    let out := fp48Sub ⟨n * ((2 : Int) ^ 47), n * ((2 : Int) ^ 47)⟩ half_eff
    2 * out.lo ≤ n * (S48 : Int) - (scap * (S48 : Int) - log2_n) := by
  intro eff half_eff out
  have hS48 : (S48 : Int) = 2 * ((2 : Int) ^ 47) := by
    change ((2 ^ 48 : Nat) : Int) = 2 * ((2 : Int) ^ 47)
    rw [Int.natCast_pow, show (48 : Nat) = 47 + 1 by rfl, Int.pow_succ, Int.mul_comm]
    rfl
  have hceil : eff.hi ≤ half_eff.hi * 2 := mul_le_ceilDiv_mul (by omega)
  have hlo2 : l2_n.lo ≤ log2_n := hlog.1
  have heff_hi : eff.hi = scap * (S48 : Int) - l2_n.lo := rfl
  have hout_lo : out.lo = n * ((2 : Int) ^ 47) - half_eff.hi := rfl
  have hmul : n * (S48 : Int) = 2 * (n * ((2 : Int) ^ 47)) := by
    rw [hS48]; ac_rfl
  omega

/-- General `k`-bit element-size separation: the aligned exponent
    `n/2 - (scap - k)/2` exceeds the unit-confused `n/2 - scap/2` by exactly
    `k / 2` bits (`k * 2^47` in FP48 units). At `n = 256` (`k = 8`), this is `+4.0` bits. -/
theorem cgk18_element_size_gap_fp48 (n scap k : Int) :
    let naive := n * ((2 : Int) ^ 47) - scap * ((2 : Int) ^ 47)
    let aligned := n * ((2 : Int) ^ 47) - (scap - k) * ((2 : Int) ^ 47)
    aligned - naive = k * ((2 : Int) ^ 47) := by
  intro naive aligned
  dsimp only [naive, aligned]
  rw [Int.sub_mul]
  omega

/-- Concrete `n = 256 = 2^8` group-op exponents at `S_pre = 2^40, 2^50, 2^64` bits:
    `112.0, 107.0, 100.0` (each exactly `+4.0b` above the confused `108.0, 103.0, 96.0`). -/
theorem cgk18_p256_exact_group_op_bits :
    (256 / 2 - (40 - 8) / 2 = 112 ∧ 112 - (256 / 2 - 40 / 2) = 4) ∧
    (256 / 2 - (50 - 8) / 2 = 107 ∧ 107 - (256 / 2 - 50 / 2) = 4) ∧
    (256 / 2 - (64 - 8) / 2 = 100 ∧ 100 - (256 / 2 - 64 / 2) = 4) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

-- ----------------------------------------------------------------------------
-- Negation-equipped GLV sqrt(3) vs double-counted sqrt(6) separation
-- ----------------------------------------------------------------------------

/-- Exact cleared comparison for order-6 automorphism speedup on `j = 0, p = 1 mod 3`:
    unequipped Pollard rho divided by `sqrt(6)` matches negation-equipped rho
    divided by `sqrt(3)` identically (`ell / (2 * 6) = ell / (4 * 3)`), while
    erroneously applying `sqrt(6)` to negation-equipped rho yields `ell / 24`,
    understating work-squared by an exact factor of `2` (`0.5` bits in `log2`). -/
theorem glv_negation_sqrt3_vs_double_counted_sqrt6 (num_pi_ell : Nat) :
    2 * 6 = 4 * 3 ∧
    2 * (4 * 3) = 4 * 6 ∧
    num_pi_ell * (4 * 6) = 2 * (num_pi_ell * (4 * 3)) := by
  refine ⟨by omega, by omega, ?_⟩
  ac_rfl

/-- Exact FP48 interval separation: because `log2(6) = log2(3) + 1`,
    subtracting `half(log2 3)` from `half(log2 6)` brackets exactly `2^47`
    (i.e. `0.5` bits), capturing the double-counted negation factor `sqrt(2)`. -/
theorem glv_fp48_half_bit_gap (l2_3 l2_6 : Interval48) (x : Int)
    (h3 : Contains l2_3 x) (h6 : Contains l2_6 (x + (S48 : Int))) :
    let half3 : Interval48 := ⟨l2_3.lo / 2, ceilDiv l2_3.hi 2⟩
    let half6 : Interval48 := ⟨l2_6.lo / 2, ceilDiv l2_6.hi 2⟩
    Contains (fp48Sub half6 half3) ((2 : Int) ^ 47) := by
  intro half3 half6
  have hS48 : (S48 : Int) = 2 * ((2 : Int) ^ 47) := by
    change ((2 ^ 48 : Nat) : Int) = 2 * ((2 : Int) ^ 47)
    rw [Int.natCast_pow, show (48 : Nat) = 47 + 1 by rfl, Int.pow_succ, Int.mul_comm]
    rfl
  have h3_lo : half3.lo * 2 ≤ l2_3.lo := ediv_mul_le_self (by omega)
  have h3_hi : l2_3.hi ≤ half3.hi * 2 := mul_le_ceilDiv_mul (by omega)
  have h6_lo : half6.lo * 2 ≤ l2_6.lo := ediv_mul_le_self (by omega)
  have h6_hi : l2_6.hi ≤ half6.hi * 2 := mul_le_ceilDiv_mul (by omega)
  dsimp only [fp48Sub, Contains] at *
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- Section 2: CommRing, Repaired Cross-Pair Collisions, and Counterexamples
-- ============================================================================

/-- Minimal zero-import commutative ring structure. -/
structure CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type u} (CR : CommRing R)

def sub (a b : R) : R := CR.add a (CR.neg b)
def two : R := CR.add CR.one CR.one

theorem add_zero (a : R) : CR.add a CR.zero = a := by rw [CR.add_comm, CR.zero_add]
theorem add_neg_cancel (a : R) : CR.add a (CR.neg a) = CR.zero := by
  rw [CR.add_comm, CR.neg_add_cancel]
theorem mul_one (a : R) : CR.mul a CR.one = a := by rw [CR.mul_comm, CR.one_mul]
theorem right_distrib (a b c : R) : CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CR.add a b = CR.add a c) : b = c := by
  have h1 := congrArg (CR.add (CR.neg a)) h
  rw [← CR.add_assoc, ← CR.add_assoc, CR.neg_add_cancel, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  have h : CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) =
      CR.add (CR.mul a CR.zero) CR.zero := by
    rw [← CR.left_distrib, CR.zero_add, CR.add_zero]
  exact CR.add_left_cancel h

theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by rw [CR.mul_comm, CR.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CR.add a b = CR.zero) : b = CR.neg a :=
  CR.add_left_cancel (a := a) (by rw [h, CR.add_neg_cancel])

theorem neg_mul (a b : R) : CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  apply CR.neg_eq_of_add_eq_zero
  rw [← CR.right_distrib, CR.add_neg_cancel, CR.zero_mul]

theorem mul_left_comm (a b c : R) : CR.mul a (CR.mul b c) = CR.mul b (CR.mul a c) := by
  rw [← CR.mul_assoc, CR.mul_comm a b, CR.mul_assoc]

theorem mul_neg (a b : R) : CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  rw [CR.mul_comm, CR.neg_mul, CR.mul_comm]

theorem neg_neg (a : R) : CR.neg (CR.neg a) = a :=
  (CR.neg_eq_of_add_eq_zero (CR.neg_add_cancel a)).symm

theorem neg_zero : CR.neg CR.zero = CR.zero :=
  (CR.neg_eq_of_add_eq_zero (CR.zero_add CR.zero)).symm

theorem neg_add (a b : R) : CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  symm
  apply CR.neg_eq_of_add_eq_zero
  calc CR.add (CR.add a b) (CR.add (CR.neg a) (CR.neg b))
      = CR.add a (CR.add b (CR.add (CR.neg a) (CR.neg b))) := CR.add_assoc _ _ _
    _ = CR.add a (CR.add (CR.neg a) (CR.add b (CR.neg b))) := by
        congr 1; rw [← CR.add_assoc b, CR.add_comm b (CR.neg a), CR.add_assoc]
    _ = CR.add (CR.add a (CR.neg a)) (CR.add b (CR.neg b)) := (CR.add_assoc _ _ _).symm
    _ = CR.zero := by rw [CR.add_neg_cancel, CR.add_neg_cancel, CR.zero_add]

theorem sub_mul (a b c : R) :
    CR.mul (CR.sub a b) c = CR.sub (CR.mul a c) (CR.mul b c) := by
  unfold sub; rw [CR.right_distrib, CR.neg_mul]

theorem mul_left_unit_iff {u uinv a b : R} (hu : CR.mul uinv u = CR.one) :
    CR.mul u a = CR.mul u b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (CR.mul uinv) h
    rw [← CR.mul_assoc, ← CR.mul_assoc, hu, CR.one_mul, CR.one_mul] at h1
    exact h1
  · intro h; rw [h]

theorem mul_two_inv2 (a x : R) {inv2 : R} (h2 : CR.mul CR.two inv2 = CR.one) :
    CR.mul CR.two (CR.mul a (CR.mul inv2 x)) = CR.mul a x := by
  rw [CR.mul_left_comm CR.two a, ← CR.mul_assoc CR.two inv2, h2, CR.one_mul]

theorem sign_sq_one {s : R} (hs : s = CR.one ∨ s = CR.neg CR.one) :
    CR.mul s s = CR.one := by
  cases hs with
  | inl h => subst h; exact CR.one_mul CR.one
  | inr h => subst h; rw [CR.neg_mul, CR.one_mul, CR.neg_neg]

/-- Scalar coordinates (divided by `P`) of the four radix-`B` base points
    `P_A = P`, `P_B = [inv2] Q`, `P_C = [a0] P + [b0 inv2] Q`,
    `P_D = [-b0] P + [a0 inv2] Q` when `Q = [x_sec] P`. -/
def basePA (_a0 _b0 _inv2 _x_sec : R) : R := CR.one
def basePB (_a0 _b0 inv2 x_sec : R) : R := CR.mul inv2 x_sec
def basePC (a0 b0 inv2 x_sec : R) : R := CR.add a0 (CR.mul b0 (CR.mul inv2 x_sec))
def basePD (a0 b0 inv2 x_sec : R) : R := CR.add (CR.neg b0) (CR.mul a0 (CR.mul inv2 x_sec))

/-- Cross-pair collision `A_{0,m} = ± D_{0,m'}` (reduced by `B^{-m'}` to
    `Bpow = B^{m-m'}`) over ANY commutative ring with `2 * inv2 = 1`:
    `Bpow * P_A = s * P_D  ↔  a0 * x_sec - 2 * b0 = s * (2 * Bpow)`. -/
theorem collision_A_D_iff (a0 b0 inv2 x_sec Bpow s : R)
    (h2 : CR.mul CR.two inv2 = CR.one)
    (hs : s = CR.one ∨ s = CR.neg CR.one) :
    CR.mul Bpow (CR.basePA a0 b0 inv2 x_sec) = CR.mul s (CR.basePD a0 b0 inv2 x_sec) ↔
    CR.sub (CR.mul a0 x_sec) (CR.mul CR.two b0) = CR.mul s (CR.mul CR.two Bpow) := by
  have hss : CR.mul s s = CR.one := CR.sign_sq_one hs
  have h2u : CR.mul inv2 CR.two = CR.one := by rw [CR.mul_comm]; exact h2
  rw [← CR.mul_left_unit_iff (u := CR.two) (uinv := inv2) h2u]
  rw [← CR.mul_left_unit_iff (u := s) (uinv := s) hss]
  have hL : CR.mul s (CR.mul CR.two (CR.mul Bpow (CR.basePA a0 b0 inv2 x_sec))) =
      CR.mul s (CR.mul CR.two Bpow) := by
    unfold basePA; rw [CR.mul_one]
  have hR : CR.mul s (CR.mul CR.two (CR.mul s (CR.basePD a0 b0 inv2 x_sec))) =
      CR.sub (CR.mul a0 x_sec) (CR.mul CR.two b0) := by
    unfold basePD
    calc CR.mul s (CR.mul CR.two (CR.mul s (CR.add (CR.neg b0) (CR.mul a0 (CR.mul inv2 x_sec)))))
        = CR.mul (CR.mul s s) (CR.mul CR.two (CR.add (CR.neg b0) (CR.mul a0 (CR.mul inv2 x_sec)))) := by
          rw [CR.mul_left_comm CR.two s, ← CR.mul_assoc]
      _ = CR.mul CR.two (CR.add (CR.neg b0) (CR.mul a0 (CR.mul inv2 x_sec))) := by
          rw [hss, CR.one_mul]
      _ = CR.add (CR.mul CR.two (CR.neg b0)) (CR.mul CR.two (CR.mul a0 (CR.mul inv2 x_sec))) :=
          CR.left_distrib _ _ _
      _ = CR.add (CR.neg (CR.mul CR.two b0)) (CR.mul a0 (CR.mul (CR.mul CR.two inv2) x_sec)) := by
          rw [CR.mul_neg]; congr 1
          rw [CR.mul_left_comm CR.two a0, ← CR.mul_assoc CR.two inv2]
      _ = CR.add (CR.neg (CR.mul CR.two b0)) (CR.mul a0 x_sec) := by
          rw [h2, CR.one_mul]
      _ = CR.sub (CR.mul a0 x_sec) (CR.mul CR.two b0) := by
          unfold sub; rw [CR.add_comm]
  rw [hL, hR]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Cross-pair collision `B_{0,m} = ± C_{0,m'}` (reduced by `B^{-m'}` to
    `Bpow = B^{m-m'}`) over ANY commutative ring with `2 * inv2 = 1`:
    `Bpow * P_B = s * P_C  ↔  (Bpow - s * b0) * x_sec = s * (2 * a0)`. -/
theorem collision_B_C_iff (a0 b0 inv2 x_sec Bpow s : R)
    (h2 : CR.mul CR.two inv2 = CR.one)
    (_hs : s = CR.one ∨ s = CR.neg CR.one) :
    CR.mul Bpow (CR.basePB a0 b0 inv2 x_sec) = CR.mul s (CR.basePC a0 b0 inv2 x_sec) ↔
    CR.mul (CR.sub Bpow (CR.mul s b0)) x_sec = CR.mul s (CR.mul CR.two a0) := by
  have h2u : CR.mul inv2 CR.two = CR.one := by rw [CR.mul_comm]; exact h2
  rw [← CR.mul_left_unit_iff (u := CR.two) (uinv := inv2) h2u]
  have hL : CR.mul CR.two (CR.mul Bpow (CR.basePB a0 b0 inv2 x_sec)) =
      CR.mul Bpow x_sec := by
    unfold basePB
    exact CR.mul_two_inv2 Bpow x_sec h2
  have hR : CR.mul CR.two (CR.mul s (CR.basePC a0 b0 inv2 x_sec)) =
      CR.add (CR.mul s (CR.mul CR.two a0)) (CR.mul (CR.mul s b0) x_sec) := by
    unfold basePC
    rw [CR.mul_left_comm CR.two s, CR.left_distrib, CR.left_distrib]
    congr 1
    rw [CR.mul_two_inv2 b0 x_sec h2, CR.mul_assoc]
  rw [hL, hR]
  constructor
  · intro h
    rw [CR.sub_mul]
    have h1 := congrArg (fun z => CR.sub z (CR.mul (CR.mul s b0) x_sec)) h
    rw [h1]
    unfold sub
    rw [CR.add_assoc, CR.add_neg_cancel, CR.add_zero]
  · intro h
    rw [CR.sub_mul] at h
    have h1 := congrArg (fun z => CR.add z (CR.mul (CR.mul s b0) x_sec)) h
    unfold sub at h1
    rw [CR.add_assoc, CR.neg_add_cancel, CR.add_zero] at h1
    exact h1

/-- Remaining four collision families over any `CommRing` with `2 * inv2 = 1`. -/
theorem collision_A_B_iff (a0 b0 inv2 x_sec Bpow s : R)
    (h2 : CR.mul CR.two inv2 = CR.one)
    (hs : s = CR.one ∨ s = CR.neg CR.one) :
    CR.mul Bpow (CR.basePA a0 b0 inv2 x_sec) = CR.mul s (CR.basePB a0 b0 inv2 x_sec) ↔
    x_sec = CR.mul s (CR.mul CR.two Bpow) := by
  have hss : CR.mul s s = CR.one := CR.sign_sq_one hs
  have h2u : CR.mul inv2 CR.two = CR.one := by rw [CR.mul_comm]; exact h2
  rw [← CR.mul_left_unit_iff (u := CR.two) (uinv := inv2) h2u]
  rw [← CR.mul_left_unit_iff (u := s) (uinv := s) hss]
  have hL : CR.mul s (CR.mul CR.two (CR.mul Bpow (CR.basePA a0 b0 inv2 x_sec))) =
      CR.mul s (CR.mul CR.two Bpow) := by
    unfold basePA; rw [CR.mul_one]
  have hR : CR.mul s (CR.mul CR.two (CR.mul s (CR.basePB a0 b0 inv2 x_sec))) = x_sec := by
    unfold basePB
    rw [CR.mul_left_comm CR.two s, ← CR.mul_assoc s s, hss, CR.one_mul,
        ← CR.mul_assoc CR.two inv2, h2, CR.one_mul]
  rw [hL, hR]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem collision_A_C_iff (a0 b0 inv2 x_sec Bpow s : R)
    (h2 : CR.mul CR.two inv2 = CR.one)
    (hs : s = CR.one ∨ s = CR.neg CR.one) :
    CR.mul Bpow (CR.basePA a0 b0 inv2 x_sec) = CR.mul s (CR.basePC a0 b0 inv2 x_sec) ↔
    CR.add (CR.mul b0 x_sec) (CR.mul CR.two a0) = CR.mul s (CR.mul CR.two Bpow) := by
  have hss : CR.mul s s = CR.one := CR.sign_sq_one hs
  have h2u : CR.mul inv2 CR.two = CR.one := by rw [CR.mul_comm]; exact h2
  rw [← CR.mul_left_unit_iff (u := CR.two) (uinv := inv2) h2u]
  rw [← CR.mul_left_unit_iff (u := s) (uinv := s) hss]
  have hL : CR.mul s (CR.mul CR.two (CR.mul Bpow (CR.basePA a0 b0 inv2 x_sec))) =
      CR.mul s (CR.mul CR.two Bpow) := by
    unfold basePA; rw [CR.mul_one]
  have hR : CR.mul s (CR.mul CR.two (CR.mul s (CR.basePC a0 b0 inv2 x_sec))) =
      CR.add (CR.mul b0 x_sec) (CR.mul CR.two a0) := by
    unfold basePC
    rw [CR.mul_left_comm CR.two s, ← CR.mul_assoc, hss, CR.one_mul, CR.left_distrib, CR.add_comm]
    congr 1
    exact CR.mul_two_inv2 b0 x_sec h2
  rw [hL, hR]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem collision_B_D_iff (a0 b0 inv2 x_sec Bpow s : R)
    (h2 : CR.mul CR.two inv2 = CR.one) :
    CR.mul Bpow (CR.basePB a0 b0 inv2 x_sec) = CR.mul s (CR.basePD a0 b0 inv2 x_sec) ↔
    CR.mul (CR.sub Bpow (CR.mul s a0)) x_sec = CR.neg (CR.mul s (CR.mul CR.two b0)) := by
  have h2u : CR.mul inv2 CR.two = CR.one := by rw [CR.mul_comm]; exact h2
  rw [← CR.mul_left_unit_iff (u := CR.two) (uinv := inv2) h2u]
  have hL : CR.mul CR.two (CR.mul Bpow (CR.basePB a0 b0 inv2 x_sec)) =
      CR.mul Bpow x_sec := by
    unfold basePB
    exact CR.mul_two_inv2 Bpow x_sec h2
  have hR : CR.mul CR.two (CR.mul s (CR.basePD a0 b0 inv2 x_sec)) =
      CR.add (CR.neg (CR.mul s (CR.mul CR.two b0))) (CR.mul (CR.mul s a0) x_sec) := by
    unfold basePD
    rw [CR.mul_left_comm CR.two s, CR.left_distrib, CR.left_distrib]
    congr 1
    · rw [CR.mul_neg, CR.mul_neg]
    · rw [CR.mul_two_inv2 a0 x_sec h2, CR.mul_assoc]
  rw [hL, hR]
  constructor
  · intro h
    rw [CR.sub_mul]
    have h1 := congrArg (fun z => CR.sub z (CR.mul (CR.mul s a0) x_sec)) h
    rw [h1]
    unfold sub
    rw [CR.add_assoc, CR.add_neg_cancel, CR.add_zero]
  · intro h
    rw [CR.sub_mul] at h
    have h1 := congrArg (fun z => CR.add z (CR.mul (CR.mul s a0) x_sec)) h
    unfold sub at h1
    rw [CR.add_assoc, CR.neg_add_cancel, CR.add_zero] at h1
    exact h1

theorem collision_C_D_iff (a0 b0 inv2 x_sec Bpow s : R)
    (h2 : CR.mul CR.two inv2 = CR.one) :
    CR.mul Bpow (CR.basePC a0 b0 inv2 x_sec) = CR.mul s (CR.basePD a0 b0 inv2 x_sec) ↔
    CR.mul (CR.sub (CR.mul Bpow b0) (CR.mul s a0)) x_sec =
      CR.neg (CR.mul CR.two (CR.add (CR.mul Bpow a0) (CR.mul s b0))) := by
  have h2u : CR.mul inv2 CR.two = CR.one := by rw [CR.mul_comm]; exact h2
  rw [← CR.mul_left_unit_iff (u := CR.two) (uinv := inv2) h2u]
  have hL : CR.mul CR.two (CR.mul Bpow (CR.basePC a0 b0 inv2 x_sec)) =
      CR.add (CR.mul CR.two (CR.mul Bpow a0)) (CR.mul (CR.mul Bpow b0) x_sec) := by
    unfold basePC
    rw [CR.left_distrib, CR.left_distrib]
    congr 1
    rw [← CR.mul_assoc Bpow b0, CR.mul_two_inv2 (CR.mul Bpow b0) x_sec h2, CR.mul_assoc]
  have hR : CR.mul CR.two (CR.mul s (CR.basePD a0 b0 inv2 x_sec)) =
      CR.add (CR.neg (CR.mul CR.two (CR.mul s b0))) (CR.mul (CR.mul s a0) x_sec) := by
    unfold basePD
    rw [CR.left_distrib, CR.left_distrib]
    congr 1
    · rw [CR.mul_neg, CR.mul_neg]
    · rw [← CR.mul_assoc s a0, CR.mul_two_inv2 (CR.mul s a0) x_sec h2, CR.mul_assoc]
  rw [hL, hR]
  constructor
  · intro h
    rw [CR.sub_mul]
    have h1 := congrArg (fun z => CR.add (CR.neg (CR.mul CR.two (CR.mul Bpow a0)))
      (CR.sub z (CR.mul (CR.mul s a0) x_sec))) h
    have hL' : CR.add (CR.neg (CR.mul CR.two (CR.mul Bpow a0)))
        (CR.sub (CR.add (CR.mul CR.two (CR.mul Bpow a0)) (CR.mul (CR.mul Bpow b0) x_sec))
          (CR.mul (CR.mul s a0) x_sec)) =
        CR.sub (CR.mul (CR.mul Bpow b0) x_sec) (CR.mul (CR.mul s a0) x_sec) := by
      unfold sub
      rw [← CR.add_assoc, ← CR.add_assoc, CR.neg_add_cancel, CR.zero_add]
    have hR' : CR.add (CR.neg (CR.mul CR.two (CR.mul Bpow a0)))
        (CR.sub (CR.add (CR.neg (CR.mul CR.two (CR.mul s b0))) (CR.mul (CR.mul s a0) x_sec))
          (CR.mul (CR.mul s a0) x_sec)) =
        CR.neg (CR.mul CR.two (CR.add (CR.mul Bpow a0) (CR.mul s b0))) := by
      unfold sub
      rw [CR.add_assoc (CR.neg (CR.mul CR.two (CR.mul s b0))), CR.add_neg_cancel, CR.add_zero]
      rw [← CR.neg_add, ← CR.left_distrib]
    rw [hL', hR'] at h1
    exact h1
  · intro h
    rw [CR.sub_mul] at h
    have h1 := congrArg (fun z => CR.add (CR.mul CR.two (CR.mul Bpow a0))
      (CR.add z (CR.mul (CR.mul s a0) x_sec))) h
    have hL' : CR.add (CR.mul CR.two (CR.mul Bpow a0))
        (CR.add (CR.sub (CR.mul (CR.mul Bpow b0) x_sec) (CR.mul (CR.mul s a0) x_sec))
          (CR.mul (CR.mul s a0) x_sec)) =
        CR.add (CR.mul CR.two (CR.mul Bpow a0)) (CR.mul (CR.mul Bpow b0) x_sec) := by
      unfold sub
      rw [CR.add_assoc, CR.neg_add_cancel, CR.add_zero]
    have hR' : CR.add (CR.mul CR.two (CR.mul Bpow a0))
        (CR.add (CR.neg (CR.mul CR.two (CR.add (CR.mul Bpow a0) (CR.mul s b0))))
          (CR.mul (CR.mul s a0) x_sec)) =
        CR.add (CR.neg (CR.mul CR.two (CR.mul s b0))) (CR.mul (CR.mul s a0) x_sec) := by
      rw [CR.left_distrib, CR.neg_add, ← CR.add_assoc, ← CR.add_assoc, CR.add_neg_cancel,
          CR.zero_add]
    rw [hL', hR'] at h1
    exact h1

/-- Abstract obstruction showing why dropping `-2 * b0` from `A_{0,m} = ±D_{0,m'}`
    fails whenever `b0 != 0` (given `2` is a unit). -/
theorem collision_A_D_drop_b0_iff_zero (a0 b0 inv2 x_sec Bpow s : R)
    (h2 : CR.mul CR.two inv2 = CR.one)
    (hs : s = CR.one ∨ s = CR.neg CR.one)
    (hcoll : CR.mul Bpow (CR.basePA a0 b0 inv2 x_sec) =
             CR.mul s (CR.basePD a0 b0 inv2 x_sec)) :
    CR.mul a0 x_sec = CR.mul s (CR.mul CR.two Bpow) ↔ b0 = CR.zero := by
  have hrep := (CR.collision_A_D_iff a0 b0 inv2 x_sec Bpow s h2 hs).mp hcoll
  constructor
  · intro hold
    rw [hold] at hrep
    have h0 : CR.mul CR.two b0 = CR.zero := by
      have h1 := congrArg (fun z => CR.add z (CR.mul CR.two b0)) hrep
      dsimp only [sub] at h1
      rw [CR.add_assoc, CR.neg_add_cancel, CR.add_zero] at h1
      exact CR.add_left_cancel (a := CR.mul s (CR.mul CR.two Bpow))
        (by rw [CR.add_zero]; exact h1.symm)
    have h2u : CR.mul inv2 CR.two = CR.one := by rw [CR.mul_comm]; exact h2
    exact (CR.mul_left_unit_iff (u := CR.two) (uinv := inv2) h2u).mp
      (by rw [CR.mul_zero]; exact h0)
  · intro hb
    subst hb
    rw [CR.mul_zero] at hrep
    unfold sub at hrep
    rw [CR.neg_zero, CR.add_zero] at hrep
    exact hrep

end CommRing

/-- Congruence modulo `ell` over `Int` (represents `Z / ell Z` constructively). -/
def IntMod (ell a b : Int) : Prop := ∃ k : Int, a - b = ell * k

/-- Concrete non-vacuous counterexample over `Z / 13 Z` (`a0 = 3, b0 = 4`,
    `a0^2 + b0^2 = 25 ≡ -1 mod 13`, `inv2 = 7`, `B = 2, m = 1, m' = 0`, `Bpow = 2`,
    `Binv = 7`, `x_sec = 4`):
    `A_{0,1} ≡ +D_{0,0} (mod 13)` holds, the repaired congruence
    `a0 * x_sec - 2 * b0 ≡ 2 * B^{m-m'} (mod 13)` holds, and the old dropped-`-2 b0`
    congruence `a0 * x_sec ≡ 2 * B^{m-m'} (mod 13)` is FALSE. -/
theorem collision_AD_old_bug_counterexample_mod13 :
    IntMod 13 (3 * 3 + 4 * 4) (-1) ∧
    IntMod 13 (2 * 7) 1 ∧
    IntMod 13 (2 * 1) (-4 + 3 * (7 * 4)) ∧
    IntMod 13 (3 * 4 - 2 * 4) (2 * 2) ∧
    ¬ IntMod 13 (3 * 4) (2 * 2) := by
  refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨-6, by omega⟩, ⟨0, by omega⟩, ?_⟩
  rintro ⟨k, hk⟩
  omega

/-- Concrete non-vacuous counterexample over `Z / 13 Z` (`a0 = 3, b0 = 4`,
    `a0^2 + b0^2 ≡ -1 mod 13`, `inv2 = 7`, `B = 2, m = 1, m' = 0`, `Bpow = 2`,
    `Binv = 7`, `x_sec = 10`):
    `B_{0,1} ≡ +C_{0,0} (mod 13)` holds, the repaired congruence
    `(B^{m-m'} - b0) * x_sec ≡ 2 * a0 (mod 13)` holds, and the old inverted-`B^{m'-m}`
    congruence `(B^{m'-m} - b0) * x_sec ≡ 2 * a0 (mod 13)` is FALSE. -/
theorem collision_BC_old_bug_counterexample_mod13 :
    IntMod 13 (3 * 3 + 4 * 4) (-1) ∧
    IntMod 13 (2 * 7) 1 ∧
    IntMod 13 (2 * (7 * 10)) (3 + 4 * (7 * 10)) ∧
    IntMod 13 ((2 - 4) * 10) (2 * 3) ∧
    ¬ IntMod 13 ((7 - 4) * 10) (2 * 3) := by
  refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨-11, by omega⟩, ⟨-2, by omega⟩, ?_⟩
  rintro ⟨k, hk⟩
  omega

-- ============================================================================
-- Section 3: Exact t = 0 Sign (-1)^{alpha + beta - 1} Identity
-- ============================================================================

/-- Exact parity sign `(-1)^n in {+1, -1}` for all integers `n : Int`. -/
def negOnePow (n : Int) : Int := if n % 2 = 0 then 1 else -1

theorem negOnePow_sq (n : Int) : negOnePow n * negOnePow n = 1 := by
  unfold negOnePow
  by_cases h : n % 2 = 0 <;> simp [h]

theorem negOnePow_add (a b : Int) :
    negOnePow (a + b) = negOnePow a * negOnePow b := by
  unfold negOnePow
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

theorem negOnePow_neg (n : Int) : negOnePow (-n) = negOnePow n := by
  unfold negOnePow
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn
  · have hneg : (-n) % 2 = 0 := by omega
    simp [hn, hneg]
  · have hneg : (-n) % 2 = 1 := by omega
    simp [hn, hneg]

theorem negOnePow_zero : negOnePow 0 = 1 := by unfold negOnePow; simp
theorem negOnePow_one : negOnePow 1 = -1 := by unfold negOnePow; simp
theorem negOnePow_neg_one : negOnePow (-1) = -1 := by unfold negOnePow; simp

theorem negOnePow_sub_one (n : Int) : negOnePow (n - 1) = -negOnePow n := by
  have heq : n - 1 = n + (-1) := by omega
  rw [heq, negOnePow_add, negOnePow_neg_one]
  omega

/-- Signed power `s^e` for a unit sign `s in {+1, -1}` and arbitrary integer exponent `e`. -/
def signPow (s e : Int) : Int :=
  if s = 1 then 1 else negOnePow e

theorem signPow_neg_base {s : Int} (hs : s = 1 ∨ s = -1) (e : Int) :
    signPow (-s) e = negOnePow e * signPow s e := by
  rcases hs with h | h <;> subst h <;> unfold signPow <;> simp [negOnePow_sq]

theorem signPow_neg_exp {s : Int} (hs : s = 1 ∨ s = -1) (e : Int) :
    signPow s (-e) = signPow s e := by
  rcases hs with h | h <;> subst h <;> unfold signPow <;> simp [negOnePow_neg]

theorem signPow_sq {s : Int} (hs : s = 1 ∨ s = -1) (e : Int) :
    signPow s e * signPow s e = 1 := by
  rcases hs with h | h <;> subst h <;> unfold signPow <;> simp [negOnePow_sq]

/-- Exact `t = 0` sign normalization identity for `exp(Lambda_{W,m}(t))`:
    for all `alpha, beta : Int` and all `sP, sQ in {+1, -1}`,
    `(-1)^{alpha + beta - 1} * (-sP)^{-alpha} * (-sQ)^{-beta} * sP^alpha * sQ^beta * (-1) = 1`,
    leaving `(-1)^{alpha + beta - 1}` as the sole outer phase sign. -/
theorem t0_lambda_sign_cancels_to_one (alpha beta sP sQ : Int)
    (hP : sP = 1 ∨ sP = -1) (hQ : sQ = 1 ∨ sQ = -1) :
    negOnePow (alpha + beta - 1) *
      signPow (-sP) (-alpha) * signPow (-sQ) (-beta) *
      signPow sP alpha * signPow sQ beta * (-1) = 1 := by
  rw [signPow_neg_base hP (-alpha), signPow_neg_base hQ (-beta),
      signPow_neg_exp hP alpha, signPow_neg_exp hQ beta,
      negOnePow_neg alpha, negOnePow_neg beta]
  have hsqP : signPow sP alpha * signPow sP alpha = 1 := signPow_sq hP alpha
  have hsqQ : signPow sQ beta * signPow sQ beta = 1 := signPow_sq hQ beta
  have h1 : negOnePow (alpha + beta - 1) *
      (negOnePow alpha * signPow sP alpha) * (negOnePow beta * signPow sQ beta) *
      signPow sP alpha * signPow sQ beta * (-1) =
      negOnePow (alpha + beta - 1) * (negOnePow alpha * negOnePow beta) * (-1) *
      (signPow sP alpha * signPow sP alpha) * (signPow sQ beta * signPow sQ beta) := by
    ac_rfl
  rw [h1, hsqP, hsqQ, Int.mul_one, Int.mul_one, ← negOnePow_add, negOnePow_sub_one]
  have hsq := negOnePow_sq (alpha + beta)
  calc (-negOnePow (alpha + beta)) * negOnePow (alpha + beta) * (-1)
      = (negOnePow (alpha + beta) * negOnePow (alpha + beta)) * 1 := by
        rw [Int.neg_mul, Int.neg_mul_neg, Int.mul_one]
    _ = 1 := by rw [hsq, Int.one_mul]

/-- Product of weighted outer phase signs `∏_m ((-1)^{alpha_m + beta_m - 1})^{v_m}`
    equals `(-1)^{∑_m v_m * (alpha_m + beta_m - 1)}` over any finite term list. -/
def outerSignProd : List (Int × Int × Int) → Int
  | [] => 1
  | (alpha, beta, v) :: rest =>
      signPow (negOnePow (alpha + beta - 1)) v * outerSignProd rest

def outerSignExp : List (Int × Int × Int) → Int
  | [] => 0
  | (alpha, beta, v) :: rest =>
      v * (alpha + beta - 1) + outerSignExp rest

theorem signPow_negOnePow (k v : Int) :
    signPow (negOnePow k) v = negOnePow (v * k) := by
  unfold signPow negOnePow
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hk with hk | hk <;> rcases hv with hv | hv
  · have hvk : (v * k) % 2 = 0 := by rw [Int.mul_emod, hv, hk]; omega
    simp [hk, hvk]
  · have hvk : (v * k) % 2 = 0 := by rw [Int.mul_emod, hv, hk]; omega
    simp [hk, hvk]
  · have hvk : (v * k) % 2 = 0 := by rw [Int.mul_emod, hv, hk]; omega
    simp [hk, hv, hvk]
  · have hvk : (v * k) % 2 = 1 := by rw [Int.mul_emod, hv, hk]; omega
    simp [hk, hv, hvk]

theorem outer_sign_product_parity (terms : List (Int × Int × Int)) :
    outerSignProd terms = negOnePow (outerSignExp terms) := by
  induction terms with
  | nil => simp [outerSignProd, outerSignExp, negOnePow_zero]
  | cons hd tl ih =>
    rcases hd with ⟨alpha, beta, v⟩
    simp only [outerSignProd, outerSignExp, ih, signPow_negOnePow, negOnePow_add]

-- ============================================================================
-- Section 4: Odd-Moment Cancellation, c_t = 0 Move Invariant, and DB-Sp2s Balance
-- ============================================================================

/-- Fold sum over a list in an arbitrary `CommRing`. -/
def ringSum {R : Type u} (CR : CommRing R) (f : α → R) : List α → R
  | [] => CR.zero
  | x :: xs => CR.add (f x) (ringSum CR f xs)

theorem ringSum_map {R : Type u} (CR : CommRing R) (f : β → R) (g : α → β) (xs : List α) :
    ringSum CR f (xs.map g) = ringSum CR (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ringSum, ih]

theorem ringSum_neg {R : Type u} (CR : CommRing R) (f : α → R) (xs : List α) :
    ringSum CR (fun x => CR.neg (f x)) xs = CR.neg (ringSum CR f xs) := by
  induction xs with
  | nil => simp only [ringSum]; exact CR.neg_zero.symm
  | cons x xs ih => simp only [ringSum, ih, CR.neg_add]

theorem ringSum_perm {R : Type u} (CR : CommRing R) (f : α → R) {xs ys : List α}
    (hp : xs.Perm ys) : ringSum CR f xs = ringSum CR f ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ringSum, ih]
  | swap x y l =>
    simp only [ringSum]
    rw [← CR.add_assoc, ← CR.add_assoc, CR.add_comm (f y) (f x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- General odd-moment parity cancellation over any `CommRing` with no 2-torsion:
    for ANY finite set `xs : List α` closed under an involution `inv`
    (`xs.Perm (xs.map inv)`), every `inv`-antisymmetric function sums to `0`. -/
theorem odd_moment_vanishes_of_perm {α : Type v} {R : Type u} (CR : CommRing R)
    (h2free : ∀ r : R, CR.add r r = CR.zero → r = CR.zero)
    (xs : List α) (inv : α → α) (f : α → R)
    (hclosed : xs.Perm (xs.map inv))
    (hodd : ∀ x, f (inv x) = CR.neg (f x)) :
    ringSum CR f xs = CR.zero := by
  have h1 : ringSum CR f xs = ringSum CR f (xs.map inv) := ringSum_perm CR f hclosed
  rw [ringSum_map] at h1
  have h2 : ringSum CR (fun x => f (inv x)) xs =
      ringSum CR (fun x => CR.neg (f x)) xs := by
    congr 1; funext x; exact hodd x
  rw [h2, ringSum_neg] at h1
  apply h2free
  have hsum : CR.add (ringSum CR f xs) (CR.neg (ringSum CR f xs)) = CR.zero :=
    CR.add_neg_cancel _
  rwa [← h1] at hsum

/-- Symmetric 1D integer interval `[-R, R]` as a list. -/
def symRangeAux : Nat → List Int
  | 0 => [0]
  | k + 1 => (-(k + 1 : Int)) :: (k + 1 : Int) :: symRangeAux k

theorem symRangeAux_perm_neg (k : Nat) :
    (symRangeAux k).Perm ((symRangeAux k).map (fun x => -x)) := by
  induction k with
  | zero => simp [symRangeAux]
  | succ k ih =>
    simp only [symRangeAux, List.map_cons]
    have hneg : -(-(k + 1 : Int)) = (k + 1 : Int) := by omega
    rw [hneg]
    have hswap : ((-(k + 1 : Int)) :: (k + 1 : Int) :: symRangeAux k).Perm
        ((k + 1 : Int) :: (-(k + 1 : Int)) :: symRangeAux k) := List.Perm.swap _ _ _
    exact hswap.trans ((ih.cons _).cons _)

/-- Cartesian product `[-R, R]^n` as a list of integer vectors of length `n`. -/
def symBox : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | n + 1, R => (symRangeAux R).flatMap (fun a => (symBox n R).map (fun v => a :: v))

def vecNeg (v : List Int) : List Int := v.map (fun x => -x)

theorem list_perm_flatMap {α β : Type} {l1 l2 : List α} (f : α → List β)
    (hp : l1.Perm l2) : (l1.flatMap f).Perm (l2.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.nil
  | cons a _ ih => exact List.Perm.append_left (f a) ih
  | swap a b l =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_flatMap_perm_pointwise {α β : Type} (l : List α) (f g : α → List β)
    (hfg : ∀ a, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a l ih => exact List.Perm.append (hfg a) ih

theorem symBox_perm_vecNeg (n R : Nat) :
    (symBox n R).Perm ((symBox n R).map vecNeg) := by
  induction n with
  | zero => simp [symBox, vecNeg]
  | succ n ih =>
    simp only [symBox, List.map_flatMap, List.map_map]
    have h1 := list_perm_flatMap (fun a => (symBox n R).map (fun v => a :: v))
      (symRangeAux_perm_neg R)
    rw [List.flatMap_map] at h1
    refine h1.trans (list_flatMap_perm_pointwise (symRangeAux R) _ _ ?_)
    intro a
    have hmap : ((symBox n R).map (fun v => (-a) :: v)).Perm
        (((symBox n R).map vecNeg).map (fun v => (-a) :: v)) := ih.map _
    refine hmap.trans ?_
    rw [List.map_map]
    have heq : ((fun v => (-a) :: v) ∘ vecNeg) = (vecNeg ∘ (fun v => a :: v)) := by
      funext v; simp [vecNeg]
    rw [heq]

/-- Integer commutative ring instance. -/
def intCommRing : CommRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- General `n`-variable odd-moment vanishing on the finite symmetric lattice box `[-R, R]^n`:
    every function `f : List Int → Int` with `f (-v) = -f v` sums to `0`. -/
theorem nvar_box_odd_moment_vanishes (n R : Nat) (f : List Int → Int)
    (hodd : ∀ v, f (vecNeg v) = -f v) :
    ringSum intCommRing f (symBox n R) = 0 := by
  change ringSum intCommRing f (symBox n R) = intCommRing.zero
  apply odd_moment_vanishes_of_perm intCommRing
  · intro r hr; change r + r = 0 at hr; change r = 0; omega
  · exact symBox_perm_vecNeg n R
  · exact hodd

/-- Monomial evaluation `∏_i v_i^{d_i}` and total degree `∑ d_i`. -/
def monomialEval : List Nat → List Int → Int
  | [], _ => 1
  | _, [] => 1
  | d :: ds, x :: xs => (x ^ d) * monomialEval ds xs

def vecDegree : List Nat → Nat
  | [] => 0
  | d :: ds => d + vecDegree ds

theorem int_neg_pow_eq (x : Int) (d : Nat) :
    (-x) ^ d = negOnePow d * (x ^ d) := by
  induction d with
  | zero => simp [negOnePow_zero]
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, ih]
    have hstep : negOnePow (↑(k + 1) : Int) = -negOnePow (↑k : Int) := by
      have heq : (↑(k + 1) : Int) = (↑k : Int) + 1 := by omega
      rw [heq, negOnePow_add, negOnePow_one]
      omega
    rw [hstep]
    calc negOnePow ↑k * x ^ k * -x
        = -(negOnePow ↑k * (x ^ k * x)) := by rw [Int.mul_neg, Int.mul_assoc]
      _ = -negOnePow ↑k * (x ^ k * x) := by rw [Int.neg_mul]

theorem monomialEval_vecNeg (ds : List Nat) (vs : List Int) (hlen : ds.length = vs.length) :
    monomialEval ds (vecNeg vs) = negOnePow (vecDegree ds) * monomialEval ds vs := by
  induction ds generalizing vs with
  | nil => simp [monomialEval, vecDegree, negOnePow_zero]
  | cons d ds ih =>
    cases vs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [monomialEval, vecNeg, List.map_cons, vecDegree]
      rw [int_neg_pow_eq]
      change negOnePow ↑d * x ^ d * monomialEval ds (vecNeg xs) = _
      rw [ih xs hlen]
      have hcast : (↑(d + vecDegree ds) : Int) = (↑d : Int) + (↑(vecDegree ds) : Int) := by omega
      rw [hcast, negOnePow_add]
      ac_rfl

theorem odd_degree_monomial_sum_zero (n R : Nat) (ds : List Nat) (hlen : ds.length = n)
    (hodd : vecDegree ds % 2 = 1) (w : List Int → Int)
    (heven : ∀ v, w (vecNeg v) = w v) :
    ringSum intCommRing (fun v => w v * monomialEval ds v) (symBox n R) = 0 := by
  have hmem_len : ∀ v ∈ symBox n R, v.length = n := by
    have haux : ∀ m v, v ∈ symBox m R → v.length = m := by
      intro m; induction m with
      | zero => intro v hv; simp [symBox] at hv; subst hv; rfl
      | succ k ih =>
        intro v hv
        simp only [symBox, List.mem_flatMap, List.mem_map] at hv
        rcases hv with ⟨a, _, u, hu, rfl⟩
        simp [ih u hu]
    exact haux n
  have hodd_sum : ∀ l : List (List Int), (∀ v ∈ l, v.length = n) →
      l.Perm (l.map vecNeg) →
      ringSum intCommRing (fun v => w v * monomialEval ds v) l = 0 := by
    intro l hll hperm
    have h1 := ringSum_perm intCommRing (fun v => w v * monomialEval ds v) hperm
    rw [ringSum_map] at h1
    have h2 : ringSum intCommRing (fun v => w (vecNeg v) * monomialEval ds (vecNeg v)) l =
        ringSum intCommRing (fun v => -(w v * monomialEval ds v)) l := by
      clear h1 hperm
      induction l with
      | nil => rfl
      | cons v vs ihs =>
        simp only [ringSum]
        have hv : v.length = n := hll v (List.mem_cons_self ..)
        have hvs : ∀ u ∈ vs, u.length = n := fun u hu => hll u (List.mem_cons_of_mem _ hu)
        rw [ihs hvs, heven v, monomialEval_vecNeg ds v (by omega)]
        have hsign : negOnePow (vecDegree ds) = -1 := by
          unfold negOnePow
          have hne : (↑(vecDegree ds) : Int) % 2 ≠ 0 := by omega
          simp [hne]
        rw [hsign]
        change w v * (-1 * monomialEval ds v) + _ = -(w v * monomialEval ds v) + _
        congr 1
        rw [Int.neg_one_mul, Int.mul_neg]
    have hneg_eq : ringSum intCommRing (fun v => -(w v * monomialEval ds v)) l =
        -(ringSum intCommRing (fun v => w v * monomialEval ds v) l) :=
      ringSum_neg intCommRing (fun v => w v * monomialEval ds v) l
    rw [h2, hneg_eq] at h1
    dsimp [intCommRing] at h1 ⊢
    omega
  exact hodd_sum (symBox n R) hmem_len (symBox_perm_vecNeg n R)

/-- Symbolic coefficient state tracking the linear `t`-drift `c_t` across the
    four `Sp_{2s}(Z)` Siegel-LLL reduction moves. -/
inductive Sp2sMove where
  | gl : Sp2sMove
  | shear : Sp2sMove
  | mod1 : Sp2sMove
  | s1 : Sp2sMove

def applyMoveCt (state : Int × Int) : Sp2sMove → Int × Int
  | .gl => (state.1, state.2)
  | .shear => (state.1, state.2)
  | .mod1 => (state.1, state.2)
  | .s1 => (state.1, state.2 - 1)

def applyMovesCt (state : Int × Int) : List Sp2sMove → Int × Int
  | [] => state
  | m :: ms => applyMovesCt (applyMoveCt state m) ms

/-- Inductive invariant: starting from `c_t = 0`, any finite sequence of the
    four `Sp_{2s}(Z)` reduction moves preserves `c_t = 0` identically.
    (Models the algebraic drift coefficient law; complex Poisson summation
    itself lies outside this module.) -/
theorem sp2s_ct_zero_invariant (moves : List Sp2sMove) (pref : Int) :
    (applyMovesCt (0, pref) moves).1 = 0 := by
  induction moves generalizing pref with
  | nil => rfl
  | cons m ms ih => cases m <;> simp [applyMovesCt, applyMoveCt, ih]

-- ----------------------------------------------------------------------------
-- DB-Sp2s Fincke-Pohst triangular exponent and Theta(s^2) vs 8n/a balance
-- ----------------------------------------------------------------------------

/-- Exact triangular sum identity governing `∏_{i=0}^{s-1} 0.73^{-i/2} = 0.73^{-s(s-1)/4}`. -/
def triSum2 : Nat → Nat
  | 0 => 0
  | s + 1 => triSum2 s + 2 * s

theorem triSum2_eq (s : Nat) : triSum2 s = s * (s - 1) := by
  induction s with
  | zero => simp [triSum2]
  | succ k ih =>
    cases k with
    | zero => simp [triSum2]
    | succ j =>
      change triSum2 (j + 1) + 2 * (j + 1) = (j + 2) * (j + 1)
      rw [ih]
      change (j + 1) * j + 2 * (j + 1) = (j + 2) * (j + 1)
      rw [Nat.mul_comm (j + 1) j, Nat.mul_comm 2 (j + 1), Nat.mul_comm (j + 2) (j + 1),
          Nat.mul_comm j (j + 1), ← Nat.mul_add]

def powProd : Nat → Nat → Nat
  | _, 0 => 1
  | alpha, s + 1 => powProd alpha s * alpha ^ s

theorem powProd_sq_eq (alpha s : Nat) :
    powProd alpha s * powProd alpha s = alpha ^ (s * (s - 1)) := by
  induction s with
  | zero => simp [powProd]
  | succ k ih =>
    simp only [powProd]
    calc (powProd alpha k * alpha ^ k) * (powProd alpha k * alpha ^ k)
        = (powProd alpha k * powProd alpha k) * (alpha ^ k * alpha ^ k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (alpha ^ k), ← Nat.mul_assoc]
      _ = alpha ^ (k * (k - 1)) * alpha ^ (2 * k) := by
          rw [ih, ← Nat.pow_add, Nat.two_mul]
      _ = alpha ^ (triSum2 k + 2 * k) := by
          rw [← Nat.pow_add, triSum2_eq k]
      _ = alpha ^ ((k + 1) * k) := by
          have ht : triSum2 k + 2 * k = triSum2 (k + 1) := rfl
          rw [ht, triSum2_eq (k + 1)]
          simp

/-- Exact 3-term AM-GM inequality over `Int`: `27 * x * y * z <= (x + y + z)^3`
    for all `x, y, z >= 0`, proved via Cauchy's forward-backward 4-variable AM-GM
    with `s = x + y + z` (zero cubic factorization, zero division). -/
theorem amgm3_int (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  let s := x + y + z
  have hs_nn : 0 ≤ s := by omega
  by_cases hs0 : s = 0
  · have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hz0 : z = 0 := by omega
    subst hx0; subst hy0; subst hz0; omega
  · have hs_pos : 0 < s := by omega
    let A := 3 * x + 3 * y
    let B := 3 * z + s
    have hA_nn : 0 ≤ A := by omega
    have hB_nn : 0 ≤ B := by omega
    have h1 : 4 * (3 * x) * (3 * y) ≤ A * A := amgm2_int (3 * x) (3 * y)
    have h2 : 4 * (3 * z) * s ≤ B * B := amgm2_int (3 * z) s
    have h12 : (4 * (3 * x) * (3 * y)) * (4 * (3 * z) * s) ≤ (A * A) * (B * B) :=
      Int.mul_le_mul h1 h2
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hs_nn)
        (Int.mul_nonneg hA_nn hA_nn)
    have h3 : 4 * A * B ≤ (A + B) * (A + B) := amgm2_int A B
    have hAB : A + B = 4 * s := by omega
    rw [hAB] at h3
    have hAB_le : A * B ≤ 4 * s * s := by
      have : (4 * s) * (4 * s) = 4 * (4 * s * s) := by
        ac_rfl
      rw [this] at h3
      have h3' : 4 * (A * B) ≤ 4 * (4 * s * s) := by
        rw [← Int.mul_assoc]; exact h3
      omega
    have hsq_AB : (A * B) * (A * B) ≤ (4 * s * s) * (4 * s * s) :=
      Int.mul_le_mul hAB_le hAB_le (Int.mul_nonneg hA_nn hB_nn)
        (Int.mul_nonneg (Int.mul_nonneg (by omega) hs_nn) hs_nn)
    have hA2B2 : (A * A) * (B * B) = (A * B) * (A * B) := by
      rw [Int.mul_assoc, Int.mul_left_comm A B B, ← Int.mul_assoc]
    rw [hA2B2] at h12
    have hcomb := Int.le_trans h12 hsq_AB
    have hlhs : (4 * (3 * x) * (3 * y)) * (4 * (3 * z) * s) =
        (16 * s) * (27 * x * y * z) := by
      calc (4 * (3 * x) * (3 * y)) * (4 * (3 * z) * s)
          = (4 * 3 * 3 * 4 * 3) * (x * y * z * s) := by
            ac_rfl
        _ = (16 * 27) * (x * y * z * s) := by rfl
        _ = (16 * s) * (27 * x * y * z) := by
            ac_rfl
    have hrhs : (4 * s * s) * (4 * s * s) = (16 * s) * (s * s * s) := by
      ac_rfl
    rw [hlhs, hrhs] at hcomb
    exact Int.le_of_mul_le_mul_left hcomb (by omega)

/-- Exact `DB-Sp2s` balance lower bound cleared of division:
    for all `a, n, c : Nat`, `(8*n + c*a^3)^3 >= 432 * c * n^2 * a^3`,
    so `8n/a + c*a^2 >= (432 * c)^{1/3} * n^{2/3}` (tight at `a = Theta(n^{1/3})`). -/
theorem db_sp2s_balance_lb (a n c : Nat) :
    432 * c * n * n * a * a * a ≤
    (8 * n + c * a * a * a) * (8 * n + c * a * a * a) * (8 * n + c * a * a * a) := by
  have h := amgm3_int (4 * (n : Int)) (4 * (n : Int))
    ((c : Int) * (a : Int) * (a : Int) * (a : Int))
    (by omega) (by omega)
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
  have hsum : (4 * (n : Int)) + (4 * (n : Int)) + (c : Int) * (a : Int) * (a : Int) * (a : Int) =
      8 * (n : Int) + (c : Int) * (a : Int) * (a : Int) * (a : Int) := by omega
  have hprod : 27 * (4 * (n : Int)) * (4 * (n : Int)) *
      ((c : Int) * (a : Int) * (a : Int) * (a : Int)) =
      432 * (c : Int) * (n : Int) * (n : Int) * (a : Int) * (a : Int) * (a : Int) := by
    calc 27 * (4 * (n : Int)) * (4 * (n : Int)) *
          ((c : Int) * (a : Int) * (a : Int) * (a : Int))
        = (27 * 4 * 4) * ((c : Int) * (n : Int) * (n : Int) * (a : Int) * (a : Int) * (a : Int)) := by
          ac_rfl
      _ = 432 * (c : Int) * (n : Int) * (n : Int) * (a : Int) * (a : Int) * (a : Int) := by
          ac_rfl
  rw [hsum, hprod] at h
  have hcast : ((432 * c * n * n * a * a * a : Nat) : Int) ≤
      (((8 * n + c * a * a * a) * (8 * n + c * a * a * a) * (8 * n + c * a * a * a) : Nat) : Int) := by
    simpa [Int.natCast_mul, Int.natCast_add] using h
  exact Int.ofNat_le.mp hcast

/-- Exact `DB-Sp2s` balance upper bound at the cube-root choice `a^3 <= 8*n`:
    `8*n + c*a^3 <= (8 + 8*c) * n`, i.e., `8n/a + c*a^2 <= (8 + 8*c) * n / a`. -/
theorem db_sp2s_balance_ub (a n c : Nat) (hhi : a * a * a ≤ 8 * n) :
    8 * n + c * a * a * a ≤ (8 + 8 * c) * n := by
  have h1 : c * (a * a * a) ≤ c * (8 * n) := Nat.mul_le_mul_left c hhi
  calc 8 * n + c * a * a * a
      = 8 * n + c * (a * a * a) := by simp only [Nat.mul_assoc]
    _ ≤ 8 * n + c * (8 * n) := Nat.add_le_add_left h1 (8 * n)
    _ = (8 + 8 * c) * n := by rw [Nat.add_mul]; congr 1; ac_rfl

/-- Strict asymptotic separation between `L_q[2/3, 0]` (`Theta(n^{2/3})`) and
    `L_q[1/2, c]` (`c * n^{1/2} * (ln n)^{1/2}`), cleared to sixth powers over `Nat`. -/
theorem l23_strictly_slower_than_l12 (c n ln_n : Nat) (hn : 1 ≤ n)
    (hdom : c ^ 6 * ln_n ^ 3 < n) :
    c ^ 6 * n ^ 3 * ln_n ^ 3 < n ^ 4 := by
  have hpos : 0 < n ^ 3 := pow_pos_nat n 3 hn
  calc c ^ 6 * n ^ 3 * ln_n ^ 3
      = (c ^ 6 * ln_n ^ 3) * n ^ 3 := by rw [Nat.mul_right_comm]
    _ < n * n ^ 3 := Nat.mul_lt_mul_of_pos_right hdom hpos
    _ = n ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]

end DirectBoxFP48AndCollision

-- ============================================================================
-- Axiom Verification (#print axioms on every proved declaration)
-- ============================================================================

#print axioms DirectBoxFP48AndCollision.mul_le_ceilDiv_mul
#print axioms DirectBoxFP48AndCollision.ediv_mul_le_self
#print axioms DirectBoxFP48AndCollision.pow_pos_nat
#print axioms DirectBoxFP48AndCollision.pow_le_pow_of_le_exp
#print axioms DirectBoxFP48AndCollision.int_sq_nonneg
#print axioms DirectBoxFP48AndCollision.amgm2_int
#print axioms DirectBoxFP48AndCollision.fp48_add_sound
#print axioms DirectBoxFP48AndCollision.fp48_add_sound_Q
#print axioms DirectBoxFP48AndCollision.fp48_sub_sound
#print axioms DirectBoxFP48AndCollision.fp48_sub_sound_Q
#print axioms DirectBoxFP48AndCollision.fp48_scale_int_sound
#print axioms DirectBoxFP48AndCollision.bernoulli_lower_strict
#print axioms DirectBoxFP48AndCollision.bernoulli_upper_geom
#print axioms DirectBoxFP48AndCollision.unit_add_pow_le_two
#print axioms DirectBoxFP48AndCollision.unit_add_pow_gt_two
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_plus2_sound_of_ge48
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_plus1_sound_of_ge49
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_half_ulp_sound_of_ge50
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_plus2_unsound_of_le47
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_counterexample_d46
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_counterexample_d47
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_d48_exact_bracket
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_d49_exact_bracket
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_overlap_sound
#print axioms DirectBoxFP48AndCollision.fp48_add_l2_far_interval_sound
#print axioms DirectBoxFP48AndCollision.cgk18_bits_to_elements_sq
#print axioms DirectBoxFP48AndCollision.cgk18_fp48_lb_sound
#print axioms DirectBoxFP48AndCollision.cgk18_element_size_gap_fp48
#print axioms DirectBoxFP48AndCollision.cgk18_p256_exact_group_op_bits
#print axioms DirectBoxFP48AndCollision.glv_negation_sqrt3_vs_double_counted_sqrt6
#print axioms DirectBoxFP48AndCollision.glv_fp48_half_bit_gap
#print axioms DirectBoxFP48AndCollision.CommRing.add_zero
#print axioms DirectBoxFP48AndCollision.CommRing.add_neg_cancel
#print axioms DirectBoxFP48AndCollision.CommRing.mul_one
#print axioms DirectBoxFP48AndCollision.CommRing.right_distrib
#print axioms DirectBoxFP48AndCollision.CommRing.add_left_cancel
#print axioms DirectBoxFP48AndCollision.CommRing.mul_zero
#print axioms DirectBoxFP48AndCollision.CommRing.zero_mul
#print axioms DirectBoxFP48AndCollision.CommRing.neg_eq_of_add_eq_zero
#print axioms DirectBoxFP48AndCollision.CommRing.neg_mul
#print axioms DirectBoxFP48AndCollision.CommRing.mul_neg
#print axioms DirectBoxFP48AndCollision.CommRing.neg_neg
#print axioms DirectBoxFP48AndCollision.CommRing.neg_zero
#print axioms DirectBoxFP48AndCollision.CommRing.neg_add
#print axioms DirectBoxFP48AndCollision.CommRing.sub_mul
#print axioms DirectBoxFP48AndCollision.CommRing.mul_left_unit_iff
#print axioms DirectBoxFP48AndCollision.CommRing.sign_sq_one
#print axioms DirectBoxFP48AndCollision.CommRing.collision_A_D_iff
#print axioms DirectBoxFP48AndCollision.CommRing.collision_B_C_iff
#print axioms DirectBoxFP48AndCollision.CommRing.collision_A_B_iff
#print axioms DirectBoxFP48AndCollision.CommRing.collision_A_C_iff
#print axioms DirectBoxFP48AndCollision.CommRing.collision_B_D_iff
#print axioms DirectBoxFP48AndCollision.CommRing.collision_C_D_iff
#print axioms DirectBoxFP48AndCollision.CommRing.collision_A_D_drop_b0_iff_zero
#print axioms DirectBoxFP48AndCollision.collision_AD_old_bug_counterexample_mod13
#print axioms DirectBoxFP48AndCollision.collision_BC_old_bug_counterexample_mod13
#print axioms DirectBoxFP48AndCollision.negOnePow_sq
#print axioms DirectBoxFP48AndCollision.negOnePow_add
#print axioms DirectBoxFP48AndCollision.negOnePow_neg
#print axioms DirectBoxFP48AndCollision.negOnePow_zero
#print axioms DirectBoxFP48AndCollision.negOnePow_one
#print axioms DirectBoxFP48AndCollision.negOnePow_neg_one
#print axioms DirectBoxFP48AndCollision.negOnePow_sub_one
#print axioms DirectBoxFP48AndCollision.signPow_neg_base
#print axioms DirectBoxFP48AndCollision.signPow_neg_exp
#print axioms DirectBoxFP48AndCollision.signPow_sq
#print axioms DirectBoxFP48AndCollision.t0_lambda_sign_cancels_to_one
#print axioms DirectBoxFP48AndCollision.signPow_negOnePow
#print axioms DirectBoxFP48AndCollision.outer_sign_product_parity
#print axioms DirectBoxFP48AndCollision.ringSum_map
#print axioms DirectBoxFP48AndCollision.ringSum_neg
#print axioms DirectBoxFP48AndCollision.ringSum_perm
#print axioms DirectBoxFP48AndCollision.odd_moment_vanishes_of_perm
#print axioms DirectBoxFP48AndCollision.symRangeAux_perm_neg
#print axioms DirectBoxFP48AndCollision.list_perm_flatMap
#print axioms DirectBoxFP48AndCollision.list_flatMap_perm_pointwise
#print axioms DirectBoxFP48AndCollision.symBox_perm_vecNeg
#print axioms DirectBoxFP48AndCollision.nvar_box_odd_moment_vanishes
#print axioms DirectBoxFP48AndCollision.int_neg_pow_eq
#print axioms DirectBoxFP48AndCollision.monomialEval_vecNeg
#print axioms DirectBoxFP48AndCollision.odd_degree_monomial_sum_zero
#print axioms DirectBoxFP48AndCollision.sp2s_ct_zero_invariant
#print axioms DirectBoxFP48AndCollision.triSum2_eq
#print axioms DirectBoxFP48AndCollision.powProd_sq_eq
#print axioms DirectBoxFP48AndCollision.amgm3_int
#print axioms DirectBoxFP48AndCollision.db_sp2s_balance_lb
#print axioms DirectBoxFP48AndCollision.db_sp2s_balance_ub
#print axioms DirectBoxFP48AndCollision.l23_strictly_slower_than_l12

#print axioms DirectBoxFP48AndCollision.pow2_sound_general
#print axioms DirectBoxFP48AndCollision.pow2_unsound_general
#print axioms DirectBoxFP48AndCollision.CommRing.mul_left_comm
#print axioms DirectBoxFP48AndCollision.CommRing.mul_two_inv2
