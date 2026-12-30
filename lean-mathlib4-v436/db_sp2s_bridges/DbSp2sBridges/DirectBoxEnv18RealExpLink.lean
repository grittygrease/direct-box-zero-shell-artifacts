import Mathlib
import DbSp2sBridges.DirectBoxEnv18Bridge

/-!
# Direct Box ENV18 `RealExp` Exact Link (Priority 0.1)

Mirrors `DirectBoxEnv18.RealExp` from the untouched zero-import Lean 4.36.0 module
`DirectBoxEnv18UniformBounds.lean` field-for-field and instantiates it unconditionally
on `(ℝ, Real.exp, Real.pi, Real.log 2)` using `DirectBoxEnv18Bridge`'s 7-digit
rational enclosures.

This keeps `DirectBoxEnv18UniformBounds.lean` completely untouched (zero Mathlib imports).
-/

namespace DbSp2sBridges.DirectBoxEnv18RealExpLink

/-- Exact field-for-field mirror of `DirectBoxEnv18.RealExp` (from
    `DirectBoxEnv18UniformBounds.lean`, lines 447–500). -/
structure ZeroImportRealExp where
  R : Type
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  exp : R → R
  ofInt : Int → R
  le : R → R → Prop
  lt : R → R → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  lt_of_le_of_lt : ∀ {x y z}, le x y → lt y z → lt x z
  lt_of_lt_of_le : ∀ {x y z}, lt x y → le y z → lt x z
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  le_of_lt : ∀ {x y}, lt x y → le x y
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  add_le_add_left : ∀ {x y} z, le x y → le (add z x) (add z y)
  add_lt_add_left : ∀ {x y} z, lt x y → lt (add z x) (add z y)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one : ∀ x, mul x one = x
  mul_zero : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_le_mul_of_nonneg_left : ∀ {x y} z, le zero z → le x y → le (mul z x) (mul z y)
  mul_lt_mul_of_pos_left : ∀ {x y} z, lt zero z → lt x y → lt (mul z x) (mul z y)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ a b, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_mul : ∀ a b, ofInt (a * b) = mul (ofInt a) (ofInt b)
  ofInt_neg : ∀ a, ofInt (-a) = neg (ofInt a)
  ofInt_le_iff : ∀ a b, le (ofInt a) (ofInt b) ↔ a ≤ b
  ofInt_lt_iff : ∀ a b, lt (ofInt a) (ofInt b) ↔ a < b
  le_of_mul_pos_le : ∀ {z x y}, lt zero z → le (mul z x) (mul z y) → le x y
  lt_of_mul_pos_lt : ∀ {z x y}, lt zero z → lt (mul z x) (mul z y) → lt x y
  le_total : ∀ x y, le x y ∨ le y x
  div_nat_exists : ∀ x (n : Nat), 0 < n → ∃ y, mul (ofInt (Int.ofNat n)) y = x
  exp_zero : exp zero = one
  exp_add : ∀ x y, exp (add x y) = mul (exp x) (exp y)
  exp_pos : ∀ x, lt zero (exp x)
  one_add_le_exp : ∀ x, le (add one x) (exp x)
  pi : R
  ln2 : R
  exp_ln2 : exp ln2 = ofInt 2
  pi_lb : le (ofInt 31415926) (mul (ofInt 10000000) pi)
  pi_ub : le (mul (ofInt 10000000) pi) (ofInt 31415927)
  ln2_lb : le (ofInt 6931471) (mul (ofInt 10000000) ln2)
  ln2_ub : le (mul (ofInt 10000000) ln2) (ofInt 6931472)

/-- Unconditional Mathlib4 instantiation of `DirectBoxEnv18.RealExp` on
    `(ℝ, Real.exp, Real.pi, Real.log 2)`. -/
noncomputable def realExp_of_Real : ZeroImportRealExp where
  R := ℝ
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  exp := Real.exp
  ofInt := fun n => (n : ℝ)
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := le_refl
  le_trans := fun h1 h2 => le_trans h1 h2
  lt_of_le_of_lt := fun h1 h2 => lt_of_le_of_lt h1 h2
  lt_of_lt_of_le := fun h1 h2 => lt_of_lt_of_le h1 h2
  lt_trans := fun h1 h2 => lt_trans h1 h2
  le_of_lt := fun h => le_of_lt h
  add_comm := add_comm
  add_assoc := add_assoc
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  add_le_add_left := fun z h => by linarith
  add_lt_add_left := fun z h => by linarith
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  mul_one := mul_one
  mul_zero := mul_zero
  left_distrib := left_distrib
  mul_le_mul_of_nonneg_left := fun _ hz h => mul_le_mul_of_nonneg_left h hz
  mul_lt_mul_of_pos_left := fun _ hz h => mul_lt_mul_of_pos_left h hz
  ofInt_zero := Int.cast_zero
  ofInt_one := Int.cast_one
  ofInt_add := Int.cast_add
  ofInt_mul := Int.cast_mul
  ofInt_neg := Int.cast_neg
  ofInt_le_iff := fun a b => Int.cast_le
  ofInt_lt_iff := fun a b => Int.cast_lt
  le_of_mul_pos_le := fun hz h => le_of_mul_le_mul_left h hz
  lt_of_mul_pos_lt := fun hz h => lt_of_mul_lt_mul_left h (le_of_lt hz)
  le_total := le_total
  div_nat_exists := fun x n hn => by
    refine ⟨x / (n : ℝ), ?_⟩
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    change ((n : ℤ) : ℝ) * (x / (n : ℝ)) = x
    rw [Int.cast_natCast]
    field_simp [hne]
  exp_zero := Real.exp_zero
  exp_add := Real.exp_add
  exp_pos := Real.exp_pos
  one_add_le_exp := fun x => by linarith [Real.add_one_le_exp x]
  pi := Real.pi
  ln2 := Real.log 2
  exp_ln2 := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  pi_lb := by
    have h := DirectBoxEnv18Bridge.pi_enclosure_7digit.1
    change ((31415926 : ℤ) : ℝ) ≤ ((10000000 : ℤ) : ℝ) * Real.pi
    push_cast; linarith
  pi_ub := by
    have h := DirectBoxEnv18Bridge.pi_enclosure_7digit.2
    change ((10000000 : ℤ) : ℝ) * Real.pi ≤ ((31415927 : ℤ) : ℝ)
    push_cast; linarith
  ln2_lb := by
    have h := DirectBoxEnv18Bridge.log2_enclosure_7digit.1
    change ((6931471 : ℤ) : ℝ) ≤ ((10000000 : ℤ) : ℝ) * Real.log 2
    push_cast; linarith
  ln2_ub := by
    have h := DirectBoxEnv18Bridge.log2_enclosure_7digit.2
    change ((10000000 : ℤ) : ℝ) * Real.log 2 ≤ ((6931472 : ℤ) : ℝ)
    push_cast; linarith

/-- Connects `realExp_of_Real`'s `pi` and `ln2` enclosures directly to
    `DirectBoxEnv18Bridge.realExpInstance`. -/
theorem realExp_of_Real_matches_bridge :
    realExp_of_Real.pi = DirectBoxEnv18Bridge.realExpInstance.piVal ∧
    realExp_of_Real.ln2 = DirectBoxEnv18Bridge.realExpInstance.log2Val :=
  ⟨rfl, rfl⟩

/-- Combined continuous Gaussian Mills-ratio + `RealExp` enclosure transfer:
    for any `c > 0`, the exact Gaussian tail integral `∫_{x > c} exp(-π x²) dx`
    is bounded strictly above by the rational-`π` lower-enclosure prefactor. -/
theorem mills_tail_bounded_by_realExp_pi {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi c, Real.exp (-(Real.pi) * x ^ 2) <
      Real.exp (-(31415926 / 10000000 : ℝ) * c ^ 2) /
        (2 * (31415926 / 10000000 : ℝ) * c) :=
  lt_of_le_of_lt
    (DirectBoxEnv18Bridge.gaussian_mills_ratio_tail_bound c hc)
    (DirectBoxEnv18Bridge.realExp_pi_prefactor_enclosure hc).2

end DbSp2sBridges.DirectBoxEnv18RealExpLink
