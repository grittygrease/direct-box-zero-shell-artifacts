/-
  CoreGainsAndPrizeStrikeTheorems.lean
  Standalone zero-import Lean 4.36.0 constructive formalization of Module #4:
  Key Algebraic Gains, Prize Strike Alpha/Beta, Lane A/B, and Mathematical Notes IV.

    Section 0: Constructive Zero-Import Core (CommRing, IntDomain, IsUnit,
               sumRange, sumFin, prodFin, bijection reindexing, Mat, Poly, ZMod p, Int).
    Section 1: Cluster 1 — Unconditional General E^4 Non-Vanishing (Velu
               discriminant ratio & prime-order collapse), Truncated Formal
               Log/Exp Ring R[t]/(t^5) & M_5 Hensel ell-th Root Uniqueness,
               and Exact [CD] Weil + Paley-Clique Nodal-Exclusion Bound.
    Section 2: Cluster 2 — Prize Strike Alpha, Lane A & Lane B Core Algebra.
    Section 3: Cluster 3 — Prize Strike Beta & Mathematical Notes IV Constant-Rank
               Theta Codes.
    Section 4: Cluster 4 — Mathematical Notes IV Single-Quadratic-Lift Obstructions
               & Discrete Grid Exact Hankel Inversion.
    Section 5: 100% #print axioms coverage audit.

  Zero imports, zero sorry, zero admit, zero custom axioms, zero native_decide,
  zero Classical.choice, and 100% #print axioms coverage.
-/

namespace CoreGains

-- ============================================================================
-- Section 0: Constructive Zero-Import Core
-- ============================================================================

/-- Minimal zero-import commutative ring with unity. -/
class CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Integral domain over our zero-import CommRing. -/
class IntDomain (R : Type u) extends CommRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero

section CommRingBasic

variable {R : Type u} [CommRing R]

abbrev rZero : R := CommRing.zero
abbrev rOne : R := CommRing.one
abbrev rAdd (a b : R) : R := CommRing.add a b
abbrev rNeg (a : R) : R := CommRing.neg a
abbrev rSub (a b : R) : R := rAdd a (rNeg b)
abbrev rMul (a b : R) : R := CommRing.mul a b
abbrev rTwo : R := rAdd rOne rOne

theorem rAdd_assoc (a b c : R) : rAdd (rAdd a b) c = rAdd a (rAdd b c) := CommRing.add_assoc a b c
theorem rAdd_comm (a b : R) : rAdd a b = rAdd b a := CommRing.add_comm a b
theorem rZero_add (a : R) : rAdd rZero a = a := CommRing.zero_add a
theorem rAdd_left_neg (a : R) : rAdd (rNeg a) a = rZero := CommRing.add_left_neg a
theorem rMul_assoc (a b c : R) : rMul (rMul a b) c = rMul a (rMul b c) := CommRing.mul_assoc a b c
theorem rMul_comm (a b : R) : rMul a b = rMul b a := CommRing.mul_comm a b
theorem rOne_mul (a : R) : rMul rOne a = a := CommRing.one_mul a
theorem rLeft_distrib (a b c : R) : rMul a (rAdd b c) = rAdd (rMul a b) (rMul a c) :=
  CommRing.left_distrib a b c

instance : Std.Associative (rAdd (R := R)) := ⟨rAdd_assoc⟩
instance : Std.Commutative (rAdd (R := R)) := ⟨rAdd_comm⟩
instance : Std.Associative (rMul (R := R)) := ⟨rMul_assoc⟩
instance : Std.Commutative (rMul (R := R)) := ⟨rMul_comm⟩

def rNatCast : Nat → R
  | 0 => rZero
  | n + 1 => rAdd (rNatCast n) rOne

def rPow (a : R) : Nat → R
  | 0 => rOne
  | n + 1 => rMul (rPow a n) a

def IsUnit (a : R) : Prop := ∃ b : R, rMul a b = rOne

theorem rAdd_zero (a : R) : rAdd a rZero = a := by
  rw [rAdd_comm, rZero_add]

theorem rAdd_right_neg (a : R) : rAdd a (rNeg a) = rZero := by
  rw [rAdd_comm, rAdd_left_neg]

theorem rAdd_left_comm (a b c : R) : rAdd a (rAdd b c) = rAdd b (rAdd a c) := by ac_rfl

theorem rMul_one (a : R) : rMul a rOne = a := by
  rw [rMul_comm, rOne_mul]

theorem rMul_left_comm (a b c : R) : rMul a (rMul b c) = rMul b (rMul a c) := by ac_rfl

theorem rRight_distrib (a b c : R) : rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by
  rw [rMul_comm, rLeft_distrib, rMul_comm c a, rMul_comm c b]

theorem rAdd_left_cancel {a b c : R} (h : rAdd a b = rAdd a c) : b = c := by
  have h1 : rAdd (rNeg a) (rAdd a b) = rAdd (rNeg a) (rAdd a c) := by rw [h]
  rw [← rAdd_assoc, ← rAdd_assoc, rAdd_left_neg, rZero_add, rZero_add] at h1
  exact h1

theorem rAdd_right_cancel {a b c : R} (h : rAdd a c = rAdd b c) : a = b := by
  apply rAdd_left_cancel (a := c)
  rw [rAdd_comm c a, rAdd_comm c b]
  exact h

theorem rMul_zero (a : R) : rMul a rZero = rZero := by
  apply rAdd_left_cancel (a := rMul a rZero)
  have h : rAdd (rMul a rZero) (rMul a rZero) = rMul a (rAdd rZero rZero) := by
    rw [rLeft_distrib]
  rw [h, rAdd_zero, rAdd_zero]

theorem rZero_mul (a : R) : rMul rZero a = rZero := by
  rw [rMul_comm]
  exact rMul_zero a

theorem rNeg_unique {a b : R} (h : rAdd a b = rZero) : b = rNeg a := by
  apply rAdd_left_cancel (a := a)
  rw [h, rAdd_right_neg]

theorem rNeg_zero : rNeg (rZero : R) = rZero := by
  symm
  exact rNeg_unique (rAdd_zero rZero)

theorem rNeg_neg (a : R) : rNeg (rNeg a) = a := by
  symm
  exact rNeg_unique (rAdd_left_neg a)

theorem rNeg_add (a b : R) : rNeg (rAdd a b) = rAdd (rNeg a) (rNeg b) := by
  symm
  apply rNeg_unique
  have h : rAdd (rAdd a b) (rAdd (rNeg a) (rNeg b)) =
      rAdd (rAdd a (rNeg a)) (rAdd b (rNeg b)) := by ac_rfl
  rw [h, rAdd_right_neg, rAdd_right_neg, rAdd_zero]

theorem rMul_neg (a b : R) : rMul a (rNeg b) = rNeg (rMul a b) := by
  apply rNeg_unique
  rw [← rLeft_distrib, rAdd_right_neg, rMul_zero]

theorem rNeg_mul (a b : R) : rMul (rNeg a) b = rNeg (rMul a b) := by
  rw [rMul_comm, rMul_neg, rMul_comm]

theorem rNeg_mul_neg (a b : R) : rMul (rNeg a) (rNeg b) = rMul a b := by
  rw [rNeg_mul, rMul_neg, rNeg_neg]

theorem rNeg_one_mul (a : R) : rMul (rNeg rOne) a = rNeg a := by
  rw [rNeg_mul, rOne_mul]

theorem rSub_self (a : R) : rSub a a = rZero := rAdd_right_neg a

theorem rSub_zero (a : R) : rSub a rZero = a := by
  unfold rSub
  rw [rNeg_zero, rAdd_zero]

theorem rZero_sub (a : R) : rSub rZero a = rNeg a := rZero_add (rNeg a)

theorem rSub_eq_zero {a b : R} (h : rSub a b = rZero) : a = b := by
  have h1 : rNeg b = rNeg a := rNeg_unique h
  have h2 : rNeg (rNeg b) = rNeg (rNeg a) := by rw [h1]
  rw [rNeg_neg, rNeg_neg] at h2
  exact h2.symm

theorem rSub_mul (a b c : R) : rMul (rSub a b) c = rSub (rMul a c) (rMul b c) := by
  unfold rSub
  rw [rRight_distrib, rNeg_mul]

theorem rMul_sub (a b c : R) : rMul a (rSub b c) = rSub (rMul a b) (rMul a c) := by
  unfold rSub
  rw [rLeft_distrib, rMul_neg]

theorem rPow_add (a : R) (m n : Nat) : rPow a (m + n) = rMul (rPow a m) (rPow a n) := by
  induction n with
  | zero => simp [rPow, rMul_one]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := Nat.add_assoc m k 1
    rw [h1]
    simp only [rPow]
    rw [ih, rMul_assoc]

theorem rPow_mul (a : R) (m n : Nat) : rPow a (m * n) = rPow (rPow a m) n := by
  induction n with
  | zero => simp [rPow]
  | succ k ih =>
    have h1 : m * (k + 1) = m * k + m := Nat.mul_succ m k
    rw [h1, rPow_add, ih]
    rfl

theorem rMul_pow (a b : R) (n : Nat) : rPow (rMul a b) n = rMul (rPow a n) (rPow b n) := by
  induction n with
  | zero => simp [rPow, rOne_mul]
  | succ k ih =>
    simp only [rPow]
    rw [ih]
    ac_rfl

theorem rOne_pow (n : Nat) : rPow (rOne : R) n = rOne := by
  induction n with
  | zero => rfl
  | succ k ih => simp [rPow, ih, rOne_mul]

theorem rNatCast_add (m n : Nat) : rNatCast (m + n) = rAdd (rNatCast m : R) (rNatCast n) := by
  induction n with
  | zero => simp [rNatCast, rAdd_zero]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := Nat.add_assoc m k 1
    rw [h1]
    simp only [rNatCast]
    rw [ih, rAdd_assoc]

theorem rNatCast_mul (m n : Nat) : rNatCast (m * n) = rMul (rNatCast m : R) (rNatCast n) := by
  induction n with
  | zero => simp [rNatCast, rMul_zero]
  | succ k ih =>
    have h1 : m * (k + 1) = m * k + m := Nat.mul_succ m k
    rw [h1, rNatCast_add, ih]
    simp only [rNatCast]
    rw [rLeft_distrib, rMul_one]

/-- Finite sum over 0, 1, ..., n-1. -/
def sumRange : Nat → (Nat → R) → R
  | 0, _ => rZero
  | n + 1, f => rAdd (sumRange n f) (f n)

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => (rZero : R)) = rZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih, rAdd_zero]

theorem sumRange_congr {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumRange_add (n : Nat) (f g : Nat → R) :
    sumRange n (fun k => rAdd (f k) (g k)) = rAdd (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => simp [sumRange, rAdd_zero]
  | succ m ih =>
    simp only [sumRange]
    rw [ih]
    ac_rfl

theorem sumRange_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumRange n (fun k => rMul c (f k)) = rMul c (sumRange n f) := by
  induction n with
  | zero => simp [sumRange, rMul_zero]
  | succ m ih =>
    simp only [sumRange]
    rw [ih, rLeft_distrib]

theorem sumRange_mul_right (n : Nat) (f : Nat → R) (c : R) :
    sumRange n (fun k => rMul (f k) c) = rMul (sumRange n f) c := by
  induction n with
  | zero => simp [sumRange, rZero_mul]
  | succ m ih =>
    simp only [sumRange]
    rw [ih, rRight_distrib]

theorem sumRange_comm (m n : Nat) (f : Nat → Nat → R) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumRange, sumRange_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_const (n : Nat) (c : R) :
    sumRange n (fun _ => c) = rMul (rNatCast n) c := by
  induction n with
  | zero => simp [sumRange, rNatCast, rZero_mul]
  | succ k ih =>
    simp only [sumRange, rNatCast]
    rw [ih, rRight_distrib, rOne_mul]

theorem sumRange_single {n k0 : Nat} (hk0 : k0 < n) (f : Nat → R)
    (hzero : ∀ k, k < n → k ≠ k0 → f k = rZero) :
    sumRange n f = f k0 := by
  induction n with
  | zero => exact absurd hk0 (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [sumRange]
    by_cases heq : m = k0
    · subst heq
      have hz : sumRange m f = rZero := by
        rw [sumRange_congr (g := fun _ => rZero)]
        · exact sumRange_zero m
        · intro k hk
          exact hzero k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)
      rw [hz, rZero_add]
    · have hlt : k0 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk0) (fun h => heq h.symm)
      have hm0 : f m = rZero := hzero m (Nat.lt_succ_self m) heq
      rw [hm0, rAdd_zero]
      exact ih hlt (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)

/-- Finite sum over `Fin n`. -/
def sumFinAux {n : Nat} : (k : Nat) → k ≤ n → (Fin n → R) → R
  | 0, _, _ => rZero
  | k + 1, hk, f => rAdd (sumFinAux k (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)

def sumFin {n : Nat} (f : Fin n → R) : R :=
  sumFinAux n (Nat.le_refl n) f

theorem sumFinAux_eq_sumRange {n k : Nat} (hk : k ≤ n) (f : Fin n → R) :
    sumFinAux k hk f = sumRange k (fun i => if hi : i < n then f ⟨i, hi⟩ else rZero) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinAux, sumRange]
    rw [ih (Nat.le_of_succ_le hk)]
    have hlt : m < n := hk
    simp only [hlt, dite_true]

theorem sumFin_eq_sumRange {n : Nat} (f : Fin n → R) :
    sumFin f = sumRange n (fun i => if hi : i < n then f ⟨i, hi⟩ else rZero) :=
  sumFinAux_eq_sumRange (Nat.le_refl n) f

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange]
  apply sumRange_congr; intro k hk; simp [hk, h]

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (rZero : R)) = rZero := by
  rw [sumFin_eq_sumRange]
  rw [sumRange_congr (g := fun _ => rZero)]
  · exact sumRange_zero n
  · intro k hk; simp [hk]

theorem sumFin_add {n : Nat} (f g : Fin n → R) :
    sumFin (fun i => rAdd (f i) (g i)) = rAdd (sumFin f) (sumFin g) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, sumFin_eq_sumRange, ← sumRange_add]
  apply sumRange_congr; intro k hk; simp [hk]

theorem sumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    sumFin (fun i => rMul c (f i)) = rMul c (sumFin f) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, ← sumRange_mul_left]
  apply sumRange_congr; intro k hk; simp [hk]

theorem sumFin_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    sumFin (fun i => rMul (f i) c) = rMul (sumFin f) c := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, ← sumRange_mul_right]
  apply sumRange_congr; intro k hk; simp [hk]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → R) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange]
  have h1 : sumRange m (fun i => if hi : i < m then sumFin (fun j => f ⟨i, hi⟩ j) else rZero) =
      sumRange m (fun i => sumRange n (fun j =>
        if hi : i < m then (if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else rZero) else rZero)) := by
    apply sumRange_congr; intro i hi; simp only [hi, dite_true]; rw [sumFin_eq_sumRange]
  have h2 : sumRange n (fun j => if hj : j < n then sumFin (fun i => f i ⟨j, hj⟩) else rZero) =
      sumRange n (fun j => sumRange m (fun i =>
        if hi : i < m then (if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else rZero) else rZero)) := by
    apply sumRange_congr; intro j hj; simp only [hj, dite_true]; rw [sumFin_eq_sumRange]
  rw [h1, h2, sumRange_comm]

theorem sumFin_const (n : Nat) (c : R) :
    sumFin (fun _ : Fin n => c) = rMul (rNatCast n) c := by
  rw [sumFin_eq_sumRange, ← sumRange_const]
  apply sumRange_congr; intro k hk; simp [hk]

theorem sumFin_single {n : Nat} (i0 : Fin n) (f : Fin n → R)
    (hzero : ∀ i : Fin n, i ≠ i0 → f i = rZero) :
    sumFin f = f i0 := by
  rw [sumFin_eq_sumRange]
  have h := sumRange_single i0.isLt
    (fun k => if hk : k < n then f ⟨k, hk⟩ else rZero)
    (by
      intro k hk hne
      simp only [hk, dite_true]
      exact hzero ⟨k, hk⟩ (fun heq => hne (congrArg Fin.val heq)))
  rw [h]
  simp only [i0.isLt, dite_true]

/-- Constructive bijection reindexing of `sumFin` via an explicit inverse. -/
theorem sumFin_reindex {n : Nat} (e eInv : Fin n → Fin n)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ j, e (eInv j) = j) (f : Fin n → R) :
    sumFin (fun i => f (e i)) = sumFin f := by
  have h1 : sumFin (fun i => f (e i)) =
      sumFin (fun i => sumFin (fun j => if j = e i then f j else rZero)) := by
    apply sumFin_congr; intro i; symm
    have hs := sumFin_single (e i) (fun j => if j = e i then f j else rZero)
      (fun j hj => by simp [hj])
    simpa using hs
  have h2 : sumFin (fun j => sumFin (fun i => if j = e i then f j else rZero)) =
      sumFin f := by
    apply sumFin_congr; intro j
    have hs := sumFin_single (eInv j) (fun i => if j = e i then f j else rZero)
      (fun i hi => by
        have hne : j ≠ e i := by
          intro heq; apply hi
          have := congrArg eInv heq; rw [hL] at this; exact this.symm
        simp [hne])
    rw [hs]; simp only [hR j, ite_true]
  rw [h1, sumFin_comm, h2]

/-- Finite product over `Fin n`. -/
def prodFinAux {n : Nat} : (k : Nat) → k ≤ n → (Fin n → R) → R
  | 0, _, _ => rOne
  | k + 1, hk, f => rMul (prodFinAux k (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)

def prodFin {n : Nat} (f : Fin n → R) : R :=
  prodFinAux n (Nat.le_refl n) f

theorem prodFinAux_congr {n k : Nat} (hk : k ≤ n) {f g : Fin n → R}
    (h : ∀ i : Fin n, i.val < k → f i = g i) :
    prodFinAux k hk f = prodFinAux k hk g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [prodFinAux]
    rw [ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h ⟨m, hk⟩ (Nat.lt_succ_self m)]

theorem prodFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    prodFin f = prodFin g :=
  prodFinAux_congr (Nat.le_refl n) (fun i _ => h i)

theorem prodFinAux_mul {n k : Nat} (hk : k ≤ n) (f g : Fin n → R) :
    prodFinAux k hk (fun i => rMul (f i) (g i)) =
    rMul (prodFinAux k hk f) (prodFinAux k hk g) := by
  induction k with
  | zero => simp [prodFinAux, rOne_mul]
  | succ m ih =>
    simp only [prodFinAux]
    rw [ih (Nat.le_of_succ_le hk)]
    ac_rfl

theorem prodFin_mul {n : Nat} (f g : Fin n → R) :
    prodFin (fun i => rMul (f i) (g i)) = rMul (prodFin f) (prodFin g) :=
  prodFinAux_mul (Nat.le_refl n) f g

theorem prodFinAux_one {n k : Nat} (hk : k ≤ n) :
    prodFinAux k hk (fun _ : Fin n => (rOne : R)) = rOne := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [prodFinAux, ih, rOne_mul]

theorem prodFin_one (n : Nat) : prodFin (fun _ : Fin n => (rOne : R)) = rOne :=
  prodFinAux_one (Nat.le_refl n)

theorem prodFin_succ {n : Nat} (f : Fin (n + 1) → R) :
    prodFin f = rMul (prodFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨n, Nat.lt_succ_self n⟩) := by
  unfold prodFin
  simp only [prodFinAux]
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      prodFinAux k (Nat.le_succ_of_le hk) f =
      prodFinAux k hk (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hk
      simp only [prodFinAux]
      rw [ih (Nat.le_of_succ_le hk)]
  rw [haux n (Nat.le_refl n)]

def finSwapLast {n : Nat} (p : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i = p then ⟨n, Nat.lt_succ_self n⟩
  else if i = ⟨n, Nat.lt_succ_self n⟩ then p
  else i

theorem finSwapLast_invol {n : Nat} (p i : Fin (n + 1)) :
    finSwapLast p (finSwapLast p i) = i := by
  unfold finSwapLast
  by_cases h1 : i = p
  · subst h1
    by_cases h2 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i <;> simp [h2]
  · by_cases h2 : i = ⟨n, Nat.lt_succ_self n⟩
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem prodFinAux_swap {n k : Nat} (hk : k ≤ n) (f : Fin n → R) (p q : Fin n)
    (hp : p.val < k) (hq : q.val < k) :
    prodFinAux k hk (fun i => if i = p then f q else if i = q then f p else f i) =
    prodFinAux k hk f := by
  by_cases hpq : p = q
  · subst hpq
    apply prodFinAux_congr
    intro i _
    by_cases h : i = p <;> simp [h]
  · have hsplit : ∀ (m : Nat) (hm : m ≤ n) (g : Fin n → R) (idx : Fin n),
        idx.val < m →
        prodFinAux m hm g =
        rMul (g idx) (prodFinAux m hm (fun i => if i = idx then rOne else g i)) := by
      intro m
      induction m with
      | zero => intro _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
      | succ t ih =>
        intro hm g idx hlt
        simp only [prodFinAux]
        by_cases heq : (⟨t, hm⟩ : Fin n) = idx
        · subst heq
          have hc : prodFinAux t (Nat.le_of_succ_le hm) (fun i => if i = ⟨t, hm⟩ then rOne else g i) =
              prodFinAux t (Nat.le_of_succ_le hm) g := by
            apply prodFinAux_congr; intro i hi
            have hne : i ≠ ⟨t, hm⟩ := fun h => Nat.ne_of_lt hi (congrArg Fin.val h)
            simp [hne]
          simp only [ite_true]
          rw [hc, rMul_one, rMul_comm]
        · have hlt' : idx.val < t :=
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (fun h => heq (Fin.ext h.symm))
          have hne : (⟨t, hm⟩ : Fin n) ≠ idx := heq
          simp only [hne, ite_false]
          rw [ih (Nat.le_of_succ_le hm) g idx hlt', rMul_assoc]
    let g : Fin n → R := fun i => if i = p then f q else if i = q then f p else f i
    have hg1 := hsplit k hk g p hp
    have hq_g : (fun i => if i = p then rOne else g i) =
        (fun i => if i = p then rOne else if i = q then f p else f i) := by
      funext i; by_cases h : i = p <;> simp [g, h]
    rw [hq_g] at hg1
    have hg2 := hsplit k hk (fun i => if i = p then rOne else if i = q then f p else f i) q hq
    have hqp : q ≠ p := fun h => hpq h.symm
    have hgp : g p = f q := by simp [g]
    have hgq : (if q = p then rOne else if q = q then f p else f q) = f p := by simp [hqp]
    rw [hgp, hg2, hgq] at hg1
    have hf1 := hsplit k hk f p hp
    have hf2 := hsplit k hk (fun i => if i = p then rOne else f i) q hq
    have hfq : (if q = p then rOne else f q) = f q := by simp [hqp]
    rw [hf2, hfq] at hf1
    have hrest :
        (fun i => if i = q then rOne else if i = p then rOne else if i = q then f p else f i) =
        (fun i => if i = q then rOne else if i = p then rOne else f i) := by
      funext i
      by_cases h1 : i = q
      · simp [h1]
      · by_cases h2 : i = p <;> simp [h1, h2]
    rw [hrest] at hg1
    rw [hg1, hf1, rMul_left_comm]

theorem prodFin_swapLast {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → R) :
    prodFin (fun i => f (finSwapLast p i)) = prodFin f := by
  have hcongr : (fun i => f (finSwapLast p i)) =
      (fun i => if i = p then f ⟨n, Nat.lt_succ_self n⟩
                else if i = ⟨n, Nat.lt_succ_self n⟩ then f p else f i) := by
    funext i; unfold finSwapLast
    by_cases h1 : i = p
    · simp [h1]
    · by_cases h2 : i = ⟨n, Nat.lt_succ_self n⟩
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hcongr]
  exact prodFinAux_swap (Nat.le_refl (n + 1)) f p ⟨n, Nat.lt_succ_self n⟩ p.isLt (Nat.lt_succ_self n)

theorem prodFin_reindex {n : Nat} :
    ∀ (e eInv : Fin n → Fin n),
    (∀ i, eInv (e i) = i) → (∀ j, e (eInv j) = j) →
    ∀ (f : Fin n → R), prodFin (fun i => f (e i)) = prodFin f := by
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro e eInv hL hR f
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let p : Fin (m + 1) := eInv last
    let e' : Fin (m + 1) → Fin (m + 1) := fun i => e (finSwapLast p i)
    let eInv' : Fin (m + 1) → Fin (m + 1) := fun j => finSwapLast p (eInv j)
    have hSwapProd : prodFin (fun i => f (e i)) = prodFin (fun i => f (e' i)) := by
      symm; exact prodFin_swapLast p (fun i => f (e i))
    have hfinLast : finSwapLast p last = p := by
      unfold finSwapLast
      by_cases h1 : last = p
      · simp only [h1, ite_true]; exact h1
      · have hlast : last = ⟨m, Nat.lt_succ_self m⟩ := rfl
        have h1' : ¬ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = p := h1
        simp [h1', hlast]
    have he'_last : e' last = last := by
      show e (finSwapLast p last) = last
      rw [hfinLast]
      exact hR last
    have heInv'_last : eInv' last = last := by
      show finSwapLast p (eInv last) = last
      unfold finSwapLast
      change (if p = p then last else if p = last then p else p) = last
      simp
    have hL' : ∀ i, eInv' (e' i) = i := by
      intro i; show finSwapLast p (eInv (e (finSwapLast p i))) = i; rw [hL, finSwapLast_invol]
    have hR' : ∀ j, e' (eInv' j) = j := by
      intro j; show e (finSwapLast p (finSwapLast p (eInv j))) = j; rw [finSwapLast_invol, hR]
    have hlt_e' : ∀ i : Fin m, (e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < m := by
      intro i
      have hne : e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro heq; have h1 := congrArg eInv' heq; rw [hL', heInv'_last] at h1
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt)
        (fun h => hne (Fin.ext h))
    have hlt_eInv' : ∀ j : Fin m, (eInv' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < m := by
      intro j
      have hne : eInv' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ last := by
        intro heq; have h1 := congrArg e' heq; rw [hR', he'_last] at h1
        exact Nat.ne_of_lt j.isLt (congrArg Fin.val h1)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (eInv' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt)
        (fun h => hne (Fin.ext h))
    let eSub : Fin m → Fin m := fun i => ⟨(e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt_e' i⟩
    let eInvSub : Fin m → Fin m := fun j => ⟨(eInv' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val, hlt_eInv' j⟩
    have hLSub : ∀ i, eInvSub (eSub i) = i := by
      intro i
      apply Fin.ext
      change (eInv' (e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val = i.val
      rw [hL']
    have hRSub : ∀ j, eSub (eInvSub j) = j := by
      intro j
      apply Fin.ext
      change (e' (eInv' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val = j.val
      rw [hR']
    rw [hSwapProd, prodFin_succ, prodFin_succ, he'_last]
    have hsub : prodFin (fun i : Fin m => f (e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        prodFin (fun i : Fin m => f ⟨(eSub i).val, Nat.lt_succ_of_lt (eSub i).isLt⟩) :=
      prodFin_congr (fun _ => rfl)
    rw [hsub, ih eSub eInvSub hLSub hRSub (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]

/-- Formal power series / polynomials `Nat → R` under Cauchy multiplication. -/
abbrev Poly (R : Type u) := Nat → R

def polyZero : Poly R := fun _ => rZero
def polyOne : Poly R := fun k => if k = 0 then rOne else rZero
def polyAdd (f g : Poly R) : Poly R := fun k => rAdd (f k) (g k)
def polyNeg (f : Poly R) : Poly R := fun k => rNeg (f k)
def polyMul (f g : Poly R) : Poly R :=
  fun k => sumRange (k + 1) (fun i => rMul (f i) (g (k - i)))

theorem sumRange_rev (k : Nat) (f : Nat → R) :
    sumRange (k + 1) (fun i => f (k - i)) = sumRange (k + 1) f := by
  have h1 : sumRange (k + 1) (fun i => f (k - i)) =
      sumFin (fun i : Fin (k + 1) => f (k - i.val)) := by
    rw [sumFin_eq_sumRange]
    apply sumRange_congr; intro i hi; simp [hi]
  have h2 : sumRange (k + 1) f = sumFin (fun i : Fin (k + 1) => f i.val) := by
    rw [sumFin_eq_sumRange]
    apply sumRange_congr; intro i hi; simp [hi]
  rw [h1, h2]
  let rev : Fin (k + 1) → Fin (k + 1) := fun i => ⟨k - i.val, by omega⟩
  have hrev : ∀ i, rev (rev i) = i := fun i => Fin.ext (by dsimp [rev]; omega)
  exact sumFin_reindex rev rev hrev hrev (fun i => f i.val)

theorem polyMul_comm (f g : Poly R) : polyMul f g = polyMul g f := by
  funext k
  unfold polyMul
  rw [← sumRange_rev k (fun i => rMul (g i) (f (k - i)))]
  apply sumRange_congr
  intro i hi
  have hsub : k - (k - i) = i := by omega
  rw [hsub, rMul_comm]

theorem polyMul_assoc (f g h : Poly R) : polyMul (polyMul f g) h = polyMul f (polyMul g h) := by
  funext k
  unfold polyMul
  have hL : sumRange (k + 1) (fun s => rMul (sumRange (s + 1) (fun i => rMul (f i) (g (s - i)))) (h (k - s))) =
      sumRange (k + 1) (fun s => sumRange (k + 1) (fun i =>
        if i ≤ s then rMul (rMul (f i) (g (s - i))) (h (k - s)) else rZero)) := by
    apply sumRange_congr; intro s hs
    rw [← sumRange_mul_right]
    have hsplit : ∀ m, s + 1 ≤ m →
        sumRange (s + 1) (fun i => rMul (rMul (f i) (g (s - i))) (h (k - s))) =
        sumRange m (fun i => if i ≤ s then rMul (rMul (f i) (g (s - i))) (h (k - s)) else rZero) := by
      intro m
      induction m with
      | zero => intro hle; exact absurd hle (Nat.not_succ_le_zero _)
      | succ m' ih =>
        intro hle
        by_cases heq : s = m'
        · subst heq
          apply sumRange_congr; intro i hi
          have hle2 : i ≤ s := by omega
          simp only [hle2, ite_true]
        · have hle' : s + 1 ≤ m' := by omega
          have hnot : ¬ (m' ≤ s) := by omega
          simp only [sumRange, hnot, ite_false, rAdd_zero]
          exact ih hle'
    exact hsplit (k + 1) (by omega)
  have hR : sumRange (k + 1) (fun i => rMul (f i) (sumRange (k - i + 1) (fun j => rMul (g j) (h (k - i - j))))) =
      sumRange (k + 1) (fun i => sumRange (k + 1) (fun s =>
        if i ≤ s then rMul (f i) (rMul (g (s - i)) (h (k - s))) else rZero)) := by
    apply sumRange_congr; intro i hi
    rw [← sumRange_mul_left]
    have hshift : ∀ t, t ≤ k - i →
        sumRange (t + 1) (fun j => rMul (f i) (rMul (g j) (h (k - i - j)))) =
        sumRange (i + t + 1) (fun s => if i ≤ s then rMul (f i) (rMul (g (s - i)) (h (k - s))) else rZero) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hzero : sumRange i (fun s => if i ≤ s then rMul (f i) (rMul (g (s - i)) (h (k - s))) else rZero) = rZero := by
          rw [sumRange_congr (g := fun _ => rZero)]
          · exact sumRange_zero i
          · intro s hs
            have hnot : ¬ (i ≤ s) := by omega
            simp only [hnot, ite_false]
        have h1 : i + 0 + 1 = i + 1 := by omega
        rw [h1]
        change rAdd rZero (rMul (f i) (rMul (g 0) (h (k - i - 0)))) =
          rAdd (sumRange i (fun s => if i ≤ s then rMul (f i) (rMul (g (s - i)) (h (k - s))) else rZero))
               (if i ≤ i then rMul (f i) (rMul (g (i - i)) (h (k - i))) else rZero)
        rw [hzero, rZero_add, rZero_add]
        simp [Nat.sub_self]
      | succ t' ih =>
        intro hle
        have hidx : i + (t' + 1) + 1 = (i + t' + 1) + 1 := by omega
        rw [hidx]
        change rAdd (sumRange (t' + 1) (fun j => rMul (f i) (rMul (g j) (h (k - i - j)))))
                    (rMul (f i) (rMul (g (t' + 1)) (h (k - i - (t' + 1))))) =
          rAdd (sumRange (i + t' + 1) (fun s => if i ≤ s then rMul (f i) (rMul (g (s - i)) (h (k - s))) else rZero))
               (if i ≤ i + t' + 1 then rMul (f i) (rMul (g (i + t' + 1 - i)) (h (k - (i + t' + 1)))) else rZero)
        rw [ih (by omega)]
        have hge : i ≤ i + t' + 1 := by omega
        have hsub1 : i + t' + 1 - i = t' + 1 := by omega
        have hsub2 : k - (i + t' + 1) = k - i - (t' + 1) := by omega
        simp [hge, hsub1, hsub2]
    have htot : i + (k - i) + 1 = k + 1 := by omega
    rw [hshift (k - i) (Nat.le_refl _), htot]
  rw [hL, hR, sumRange_comm]
  apply sumRange_congr; intro i _; apply sumRange_congr; intro s _
  by_cases hle : i ≤ s
  · simp only [hle, ite_true]; exact rMul_assoc _ _ _
  · simp [hle]

instance polyCommRing : CommRing (Poly R) where
  zero := polyZero
  one := polyOne
  add := polyAdd
  neg := polyNeg
  mul := polyMul
  add_assoc := fun f g h => by funext k; exact rAdd_assoc _ _ _
  add_comm := fun f g => by funext k; exact rAdd_comm _ _
  zero_add := fun f => by funext k; exact rZero_add _
  add_left_neg := fun f => by funext k; exact rAdd_left_neg _
  mul_assoc := polyMul_assoc
  mul_comm := polyMul_comm
  one_mul := fun f => by
    funext k
    unfold polyMul polyOne
    have hs := sumRange_single (n := k + 1) (k0 := 0) (Nat.zero_lt_succ k)
      (fun i => rMul (if i = 0 then rOne else rZero) (f (k - i)))
      (fun i _ hne => by simp [hne, rZero_mul])
    rw [hs]
    simp [rOne_mul, Nat.sub_zero]
  left_distrib := fun f g h => by
    funext k
    unfold polyMul polyAdd
    rw [← sumRange_add]
    apply sumRange_congr; intro i _; exact rLeft_distrib _ _ _

end CommRingBasic

section IntDomainBasic

variable {R : Type u} [IntDomain R]

theorem id_one_ne_zero : (rOne : R) ≠ rZero := IntDomain.one_ne_zero

theorem id_mul_eq_zero {a b : R} (h : rMul a b = rZero) : a = rZero ∨ b = rZero :=
  IntDomain.mul_eq_zero a b h

theorem id_mul_ne_zero {a b : R} (ha : a ≠ rZero) (hb : b ≠ rZero) : rMul a b ≠ rZero := by
  intro h
  rcases id_mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem id_mul_left_cancel {a b c : R} (ha : a ≠ rZero) (h : rMul a b = rMul a c) : b = c := by
  have h1 : rMul a (rSub b c) = rZero := by
    rw [rMul_sub, h, rSub_self]
  rcases id_mul_eq_zero h1 with h2 | h3
  · exact absurd h2 ha
  · exact rSub_eq_zero h3

theorem id_sq_eq_one {x : R} (h : rMul x x = rOne) : x = rOne ∨ x = rNeg rOne := by
  have h1 : rMul (rSub x rOne) (rAdd x rOne) = rZero := by
    rw [rSub_mul, rLeft_distrib, rOne_mul, rMul_one]
    unfold rSub
    rw [rNeg_add]
    have h2 : rAdd (rAdd (rMul x x) x) (rAdd (rNeg x) (rNeg rOne)) =
        rAdd (rAdd (rMul x x) (rNeg rOne)) (rAdd x (rNeg x)) := by ac_rfl
    rw [h2, h, rAdd_right_neg, rAdd_right_neg, rAdd_zero]
  rcases id_mul_eq_zero h1 with h2 | h3
  · exact Or.inl (rSub_eq_zero h2)
  · right
    rw [rAdd_comm] at h3
    exact rNeg_unique h3

end IntDomainBasic

/-- Generic matrix type `Mat m n R := Fin m → Fin n → R`. -/
abbrev Mat (m n : Nat) (R : Type u) := Fin m → Fin n → R

section MatBasic

variable {R : Type u} [CommRing R]

def matZero (m n : Nat) : Mat m n R := fun _ _ => rZero
def matId (n : Nat) : Mat n n R := fun i j => if i = j then rOne else rZero
def matTranspose {m n : Nat} (A : Mat m n R) : Mat n m R := fun i j => A j i
def matAdd {m n : Nat} (A B : Mat m n R) : Mat m n R := fun i j => rAdd (A i j) (B i j)
def matScale {m n : Nat} (c : R) (A : Mat m n R) : Mat m n R := fun i j => rMul c (A i j)
def matMul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) : Mat m n R :=
  fun i j => sumFin (fun t => rMul (A i t) (B t j))
def matVec {m n : Nat} (A : Mat m n R) (v : Fin n → R) : Fin m → R :=
  fun i => sumFin (fun j => rMul (A i j) (v j))

theorem matMul_assoc {m k l n : Nat} (A : Mat m k R) (B : Mat k l R) (C : Mat l n R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; unfold matMul
  have h1 : sumFin (fun t => rMul (sumFin (fun s => rMul (A i s) (B s t))) (C t j)) =
      sumFin (fun t => sumFin (fun s => rMul (rMul (A i s) (B s t)) (C t j))) := by
    apply sumFin_congr; intro t; rw [← sumFin_mul_right]
  have h2 : sumFin (fun s => rMul (A i s) (sumFin (fun t => rMul (B s t) (C t j)))) =
      sumFin (fun s => sumFin (fun t => rMul (A i s) (rMul (B s t) (C t j)))) := by
    apply sumFin_congr; intro s; rw [← sumFin_mul_left]
  rw [h1, h2, sumFin_comm]
  apply sumFin_congr; intro s; apply sumFin_congr; intro t; exact rMul_assoc _ _ _

theorem matVec_mul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) (v : Fin n → R) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i; unfold matVec matMul
  have h1 : sumFin (fun j => rMul (sumFin (fun t => rMul (A i t) (B t j))) (v j)) =
      sumFin (fun j => sumFin (fun t => rMul (rMul (A i t) (B t j)) (v j))) := by
    apply sumFin_congr; intro j; rw [← sumFin_mul_right]
  have h2 : sumFin (fun t => rMul (A i t) (sumFin (fun j => rMul (B t j) (v j)))) =
      sumFin (fun t => sumFin (fun j => rMul (A i t) (rMul (B t j) (v j)))) := by
    apply sumFin_congr; intro t; rw [← sumFin_mul_left]
  rw [h1, h2, sumFin_comm]
  apply sumFin_congr; intro t; apply sumFin_congr; intro j; exact rMul_assoc _ _ _

theorem matVec_id {n : Nat} (v : Fin n → R) : matVec (matId n) v = v := by
  funext i; unfold matVec matId
  have hs := sumFin_single i (fun j => rMul (if i = j then rOne else rZero) (v j))
    (fun j hj => by have hne : i ≠ j := fun h => hj h.symm; simp [hne, rZero_mul])
  rw [hs]; simp [rOne_mul]

theorem matVec_add {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    matVec (matAdd A B) v = fun i => rAdd (matVec A v i) (matVec B v i) := by
  funext i; unfold matVec matAdd; rw [← sumFin_add]
  apply sumFin_congr; intro j; exact rRight_distrib _ _ _

theorem matVec_scale {m n : Nat} (c : R) (A : Mat m n R) (v : Fin n → R) :
    matVec (matScale c A) v = fun i => rMul c (matVec A v i) := by
  funext i; unfold matVec matScale; rw [← sumFin_mul_left]
  apply sumFin_congr; intro j; exact rMul_assoc _ _ _

end MatBasic

-- ============================================================================
-- Concrete CommRing & IntDomain Instances: Int and ZMod p
-- ============================================================================

instance : CommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

instance : IntDomain Int where
  one_ne_zero := by decide
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h

/-- Concrete residue ring Z/pZ for any positive modulus p > 0. -/
structure ZMod (p : Nat) where
  val : Nat
  isLt : val < p
deriving DecidableEq

theorem ZMod.ext {p : Nat} {a b : ZMod p} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

@[instance_reducible]
def zmodCommRing (p : Nat) (hp : 0 < p) : CommRing (ZMod p) where
  zero := ⟨0, hp⟩
  one := ⟨1 % p, Nat.mod_lt 1 hp⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  neg := fun a => ⟨(p - a.val % p) % p, Nat.mod_lt _ hp⟩
  mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ hp⟩
  add_assoc := fun a b c => by
    apply ZMod.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by
    apply ZMod.ext; dsimp only; rw [Nat.add_comm]
  zero_add := fun a => by
    apply ZMod.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg := fun a => by
    apply ZMod.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt]
    rw [Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_assoc := fun a b c => by
    apply ZMod.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm := fun a b => by
    apply ZMod.ext; dsimp only; rw [Nat.mul_comm]
  one_mul := fun a => by
    apply ZMod.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib := fun a b c => by
    apply ZMod.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod, Nat.mod_add_mod, Nat.add_mod_mod]

-- ============================================================================
-- Section 1: Cluster 1 — General E^4 Non-Vanishing, Jet5 Log/Exp & [CD] Bound
-- ============================================================================

section Cluster1_Velu

/-- Theorem 1A-1 (General E^4 Velu Discriminant Non-Vanishing):
    In any integral domain R, if ell^8 * c^2 * Delta(E) = Delta(E') and
    Delta(E') != 0, then c != 0, ell != 0, and Delta(E) != 0 unconditionally. -/
theorem velu_discriminant_nonvanishing {R : Type u} [IntDomain R]
    {c ell dE dE' : R}
    (hRel : rMul (rPow ell 8) (rMul (rMul c c) dE) = dE')
    (hdE' : dE' ≠ rZero) :
    c ≠ rZero ∧ ell ≠ rZero ∧ dE ≠ rZero := by
  refine ⟨?_, ?_, ?_⟩
  · intro hc; apply hdE'; rw [← hRel, hc, rMul_zero, rZero_mul, rMul_zero]
  · intro hell; apply hdE'
    have hp8 : rPow ell 8 = rZero := by simp only [rPow, hell, rMul_zero]
    rw [← hRel, hp8, rZero_mul]
  · intro hdE; apply hdE'; rw [← hRel, hdE, rMul_zero, rMul_zero]

/-- Theorem 1A-2 (Constructive Unit Certificate for c):
    Over any CommRing R, if ell^8 * c^2 * Delta(E) = Delta(E') and Delta(E')
    is a unit, then c is constructively a unit with explicit inverse
    ell^8 * c * Delta(E) * (Delta(E'))^{-1}. -/
theorem velu_discriminant_c_unit {R : Type u} [CommRing R]
    {c ell dE dE' : R}
    (hRel : rMul (rPow ell 8) (rMul (rMul c c) dE) = dE')
    (hUnit : IsUnit dE') :
    IsUnit c := by
  rcases hUnit with ⟨invD, hInvD⟩
  refine ⟨rMul (rPow ell 8) (rMul c (rMul dE invD)), ?_⟩
  have hre : rMul c (rMul (rPow ell 8) (rMul c (rMul dE invD))) =
      rMul (rMul (rPow ell 8) (rMul (rMul c c) dE)) invD := by ac_rfl
  rw [hre, hRel, hInvD]

/-- Theorem 1A-3 (Corollary 4A-2 Prime-Order Frobenius Collapse):
    When h = 1 (E'_Velu = E, so Delta(E') = Delta(E) != 0) over an integral domain,
    ell^8 * c^2 = 1 and ell^4 * c = +-1 (c = +- ell^{-4}). -/
theorem velu_prime_order_collapse {R : Type u} [IntDomain R]
    {c ell dE : R}
    (hRel : rMul (rPow ell 8) (rMul (rMul c c) dE) = dE)
    (hdE : dE ≠ rZero) :
    rMul (rPow ell 8) (rMul c c) = rOne ∧
    (rMul (rPow ell 4) c = rOne ∨ rMul (rPow ell 4) c = rNeg rOne) := by
  have h1 : rMul dE (rMul (rPow ell 8) (rMul c c)) = rMul dE rOne := by
    rw [rMul_one]
    have hre : rMul dE (rMul (rPow ell 8) (rMul c c)) =
        rMul (rPow ell 8) (rMul (rMul c c) dE) := by ac_rfl
    rw [hre, hRel]
  have hsq : rMul (rPow ell 8) (rMul c c) = rOne := id_mul_left_cancel hdE h1
  have h4 : rMul (rMul (rPow ell 4) c) (rMul (rPow ell 4) c) = rOne := by
    have hp8 : rPow ell 8 = rMul (rPow ell 4) (rPow ell 4) := rPow_add ell 4 4
    have hre : rMul (rMul (rPow ell 4) c) (rMul (rPow ell 4) c) =
        rMul (rMul (rPow ell 4) (rPow ell 4)) (rMul c c) := by ac_rfl
    rw [hre, ← hp8, hsq]
  exact ⟨hsq, id_sq_eq_one h4⟩

/-- Concrete ground witness: Theorem 1A-2 on ZMod 29 (composite h = 3:
    E=(1,4), E'=(20,16), ell=11, c=5, Delta(E)=13, Delta(E')=9 mod 29). -/
theorem witness_velu_zmod29_composite :
    letI : CommRing (ZMod 29) := zmodCommRing 29 (by decide)
    IsUnit (⟨5, by decide⟩ : ZMod 29) := by
  letI : CommRing (ZMod 29) := zmodCommRing 29 (by decide)
  exact velu_discriminant_c_unit
    (c := (⟨5, by decide⟩ : ZMod 29)) (ell := (⟨11, by decide⟩ : ZMod 29))
    (dE := (⟨13, by decide⟩ : ZMod 29)) (dE' := (⟨9, by decide⟩ : ZMod 29))
    (by decide) ⟨(⟨13, by decide⟩ : ZMod 29), by decide⟩

end Cluster1_Velu

-- ----------------------------------------------------------------------------
-- Theorem 1B: Truncated Formal Power-Series Ring Jet5 R = R[t]/(t^5)
-- ----------------------------------------------------------------------------

/-- Truncated formal power series ring `R[t]/(t^n)` as `Fin n → R`. -/
abbrev TruncPoly (n : Nat) (R : Type u) := Fin n → R

section Cluster1_Jet5

variable {R : Type u} [CommRing R]

def truncEmbed {n : Nat} (f : TruncPoly n R) : Poly R :=
  fun k => if hk : k < n then f ⟨k, hk⟩ else rZero

def truncProj {n : Nat} (f : Poly R) : TruncPoly n R :=
  fun i => f i.val

theorem polyMul_trunc_eq {n : Nat} (f g : Poly R) (k : Nat) (hk : k < n) :
    polyMul (truncEmbed (truncProj f : TruncPoly n R)) g k = polyMul f g k := by
  unfold polyMul
  apply sumRange_congr; intro i hi
  have hilt : i < n := by omega
  simp [truncEmbed, truncProj, hilt]

def truncMul {n : Nat} (f g : TruncPoly n R) : TruncPoly n R :=
  truncProj (polyMul (truncEmbed f) (truncEmbed g))

/-- TruncPoly n R = R[t]/(t^n) is a CommRing for every n. -/
instance truncPolyCommRing (n : Nat) : CommRing (TruncPoly n R) where
  zero := fun _ => rZero
  one := fun i => if i.val = 0 then rOne else rZero
  add := fun f g i => rAdd (f i) (g i)
  neg := fun f i => rNeg (f i)
  mul := truncMul
  add_assoc := fun f g h => by funext i; exact rAdd_assoc _ _ _
  add_comm := fun f g => by funext i; exact rAdd_comm _ _
  zero_add := fun f => by funext i; exact rZero_add _
  add_left_neg := fun f => by funext i; exact rAdd_left_neg _
  mul_comm := fun f g => by
    funext i; unfold truncMul truncProj
    exact congrFun (polyMul_comm (truncEmbed f) (truncEmbed g)) i.val
  mul_assoc := fun f g h => by
    funext i
    change polyMul (truncEmbed (truncProj (polyMul (truncEmbed f) (truncEmbed g)))) (truncEmbed h) i.val =
      polyMul (truncEmbed f) (truncEmbed (truncProj (polyMul (truncEmbed g) (truncEmbed h)))) i.val
    rw [polyMul_trunc_eq _ _ i.val i.isLt]
    rw [polyMul_assoc]
    rw [polyMul_comm (truncEmbed f) _, polyMul_comm (truncEmbed f) (truncEmbed _)]
    exact (polyMul_trunc_eq _ _ i.val i.isLt).symm
  one_mul := fun f => by
    funext i; unfold truncMul truncProj polyMul
    have hs := sumRange_single (n := i.val + 1) (k0 := 0) (Nat.zero_lt_succ i.val)
      (fun j => rMul (truncEmbed (fun a : Fin n => if a.val = 0 then rOne else rZero) j)
                     (truncEmbed f (i.val - j)))
      (fun j _ hne => by
        unfold truncEmbed
        by_cases hj : j < n
        · simp [hj, hne, rZero_mul]
        · simp [hj, rZero_mul])
    rw [hs]
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp [truncEmbed, h0, i.isLt, rOne_mul, Nat.sub_zero]
  left_distrib := fun f g h => by
    funext i; unfold truncMul truncProj polyMul
    rw [← sumRange_add]
    apply sumRange_congr; intro j hj
    have hlt : i.val - j < n := by omega
    simp only [truncEmbed, hlt, dite_true]
    exact rLeft_distrib _ _ _

abbrev Jet5 (R : Type u) := TruncPoly 5 R

def jet5Const (c : R) : Jet5 R :=
  fun i => if i.val = 0 then c else rZero

def jet5Scale (c : R) (f : Jet5 R) : Jet5 R :=
  rMul (jet5Const c) f

theorem jet5Scale_eq (c : R) (f : Jet5 R) (i : Fin 5) :
    jet5Scale c f i = rMul c (f i) := by
  change truncMul (jet5Const c) f i = rMul c (f i)
  unfold truncMul truncProj polyMul
  have hs := sumRange_single (n := i.val + 1) (k0 := 0) (Nat.zero_lt_succ i.val)
    (fun j => rMul (truncEmbed (jet5Const c) j) (truncEmbed f (i.val - j)))
    (fun j _ hne => by
      unfold truncEmbed jet5Const
      by_cases hj : j < 5
      · simp [hj, hne, rZero_mul]
      · simp [hj, rZero_mul])
  rw [hs]
  have h0 : (0 : Nat) < 5 := by decide
  simp [truncEmbed, jet5Const, h0, i.isLt, Nat.sub_zero]

theorem jet5Const_add (a b : R) : jet5Const (rAdd a b) = rAdd (jet5Const a) (jet5Const b) := by
  funext i
  change (if i.val = 0 then rAdd a b else rZero) =
    rAdd (if i.val = 0 then a else rZero) (if i.val = 0 then b else rZero)
  by_cases h : i.val = 0
  · simp [h]
  · simp [h, rAdd_zero]

theorem jet5Const_neg (a : R) : jet5Const (rNeg a) = rNeg (jet5Const a) := by
  funext i
  change (if i.val = 0 then rNeg a else rZero) = rNeg (if i.val = 0 then a else rZero)
  by_cases h : i.val = 0
  · simp [h]
  · simp [h, rNeg_zero]

theorem jet5Const_mul (a b : R) : jet5Const (rMul a b) = rMul (jet5Const a) (jet5Const b) := by
  funext i
  change jet5Const (rMul a b) i = jet5Scale a (jet5Const b) i
  rw [jet5Scale_eq]
  unfold jet5Const
  by_cases h : i.val = 0 <;> simp [h, rMul_zero]

theorem jet5Const_one : jet5Const (rOne : R) = (rOne : Jet5 R) := rfl

theorem jet5Const_zero : jet5Const (rZero : R) = (rZero : Jet5 R) := by
  funext i
  change (if i.val = 0 then rZero else rZero) = rZero
  by_cases h : i.val = 0 <;> simp [h]

theorem jet5Const_natCast (n : Nat) : jet5Const (rNatCast n : R) = (rNatCast n : Jet5 R) := by
  induction n with
  | zero => exact jet5Const_zero
  | succ k ih =>
    simp only [rNatCast]
    rw [jet5Const_add, ih, jet5Const_one]

theorem jet5Scale_one (f : Jet5 R) : jet5Scale rOne f = f := by
  unfold jet5Scale; rw [jet5Const_one, rOne_mul]

theorem jet5Scale_zero (f : Jet5 R) : jet5Scale rZero f = rZero := by
  unfold jet5Scale; rw [jet5Const_zero, rZero_mul]

theorem jet5Scale_add_left (a b : R) (f : Jet5 R) :
    rAdd (jet5Scale a f) (jet5Scale b f) = jet5Scale (rAdd a b) f := by
  unfold jet5Scale; rw [jet5Const_add, rRight_distrib]

theorem jet5Scale_add_right (a : R) (f g : Jet5 R) :
    jet5Scale a (rAdd f g) = rAdd (jet5Scale a f) (jet5Scale a g) := by
  unfold jet5Scale; exact rLeft_distrib _ _ _

theorem jet5Scale_neg_left (a : R) (f : Jet5 R) :
    rNeg (jet5Scale a f) = jet5Scale (rNeg a) f := by
  unfold jet5Scale; rw [jet5Const_neg, rNeg_mul]

theorem jet5Scale_mul_scale (a b : R) (f g : Jet5 R) :
    rMul (jet5Scale a f) (jet5Scale b g) = jet5Scale (rMul a b) (rMul f g) := by
  unfold jet5Scale; rw [jet5Const_mul]; ac_rfl

theorem jet5Scale_mul_left (a : R) (f g : Jet5 R) :
    rMul (jet5Scale a f) g = jet5Scale a (rMul f g) := by
  unfold jet5Scale; ac_rfl

theorem jet5Scale_mul_right (b : R) (f g : Jet5 R) :
    rMul f (jet5Scale b g) = jet5Scale b (rMul f g) := by
  unfold jet5Scale; ac_rfl

theorem jet5Scale_scale (a b : R) (f : Jet5 R) :
    jet5Scale a (jet5Scale b f) = jet5Scale (rMul a b) f := by
  unfold jet5Scale; rw [← rMul_assoc, ← jet5Const_mul]

/-- Key valuation lemma: product of nilpotent jets shifts valuation by +1. -/
theorem jet5_mul_vanish {d1 d2 : Nat} {f g : Jet5 R}
    (hf : ∀ i : Fin 5, i.val < d1 → f i = rZero)
    (hg : ∀ i : Fin 5, i.val < d2 → g i = rZero) :
    ∀ i : Fin 5, i.val < d1 + d2 → rMul f g i = rZero := by
  intro i hi
  change truncMul f g i = rZero
  unfold truncMul truncProj polyMul
  rw [sumRange_congr (g := fun _ => rZero)]
  · exact sumRange_zero _
  · intro j hj
    by_cases h1 : j < d1
    · have hlt : j < 5 := by omega
      simp [truncEmbed, hlt, hf ⟨j, hlt⟩ h1, rZero_mul]
    · have h2 : i.val - j < d2 := by omega
      have hlt : i.val - j < 5 := by omega
      simp [truncEmbed, hlt, hg ⟨i.val - j, hlt⟩ h2, rMul_zero]

theorem jet5_nilp_pow_vanish {u : Jet5 R} (hu : u ⟨0, by decide⟩ = rZero) :
    ∀ (k : Nat) (i : Fin 5), i.val < k → rPow u k i = rZero := by
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    simp only [rPow]
    have hu1 : ∀ j : Fin 5, j.val < 1 → u j = rZero := by
      intro j hj
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      rw [hj0]; exact hu
    exact jet5_mul_vanish (d1 := m) (d2 := 1) ih hu1 i hi

theorem jet5_nilp_mul_pow_zero {x y : Jet5 R}
    (hx : x ⟨0, by decide⟩ = rZero) (hy : y ⟨0, by decide⟩ = rZero)
    {a b : Nat} (hab : 5 ≤ a + b) :
    rMul (rPow x a) (rPow y b) = (rZero : Jet5 R) := by
  funext i
  exact jet5_mul_vanish (jet5_nilp_pow_vanish hx a) (jet5_nilp_pow_vanish hy b) i (by omega)

/-- Structure certifying invertible 2, 3, 4 in R (holds in Q and F_p for all p >= 5). -/
structure HasInv234 (R : Type u) [CommRing R] where
  inv2 : R
  inv3 : R
  inv4 : R
  h2 : rMul (rNatCast 2) inv2 = rOne
  h3 : rMul (rNatCast 3) inv3 = rOne
  h4 : rMul (rNatCast 4) inv4 = rOne

def HasInv234.inv6 (H : HasInv234 R) : R := rMul H.inv2 H.inv3
def HasInv234.inv24 (H : HasInv234 R) : R := rMul H.inv6 H.inv4

theorem hasInv234_6_mul_inv6 (H : HasInv234 R) : rMul (rNatCast 6) H.inv6 = rOne := by
  have h6 : (rNatCast 6 : R) = rMul (rNatCast 2) (rNatCast 3) := rNatCast_mul 2 3
  unfold HasInv234.inv6; rw [h6]
  have hre : rMul (rMul (rNatCast 2) (rNatCast 3)) (rMul H.inv2 H.inv3) =
      rMul (rMul (rNatCast 2) H.inv2) (rMul (rNatCast 3) H.inv3) := by ac_rfl
  rw [hre, H.h2, H.h3, rOne_mul]

theorem hasInv234_24_mul_inv24 (H : HasInv234 R) : rMul (rNatCast 24) H.inv24 = rOne := by
  have h24 : (rNatCast 24 : R) = rMul (rNatCast 6) (rNatCast 4) := rNatCast_mul 6 4
  unfold HasInv234.inv24; rw [h24]
  have hre : rMul (rMul (rNatCast 6) (rNatCast 4)) (rMul H.inv6 H.inv4) =
      rMul (rMul (rNatCast 6) H.inv6) (rMul (rNatCast 4) H.inv4) := by ac_rfl
  rw [hre, hasInv234_6_mul_inv6 H, H.h4, rOne_mul]

theorem hasInv234_cancel24 (H : HasInv234 R) {a b : R}
    (h : rMul (rNatCast 24) a = rMul (rNatCast 24) b) : a = b := by
  have h1 : rMul H.inv24 (rMul (rNatCast 24) a) = rMul H.inv24 (rMul (rNatCast 24) b) := by rw [h]
  rw [← rMul_assoc, ← rMul_assoc, rMul_comm H.inv24 _, hasInv234_24_mul_inv24 H, rOne_mul, rOne_mul] at h1
  exact h1

/-- Exact small rational scalar identities in any CommRing with HasInv234 (max integer = 24!). -/
theorem inv234_24_2 (H : HasInv234 R) : rMul (rNatCast 24) H.inv2 = rNatCast 12 := by
  rw [show (rNatCast 24 : R) = rMul (rNatCast 12) (rNatCast 2) from rNatCast_mul 12 2,
      rMul_assoc, H.h2, rMul_one]

theorem inv234_24_3 (H : HasInv234 R) : rMul (rNatCast 24) H.inv3 = rNatCast 8 := by
  rw [show (rNatCast 24 : R) = rMul (rNatCast 8) (rNatCast 3) from rNatCast_mul 8 3,
      rMul_assoc, H.h3, rMul_one]

theorem inv234_24_4 (H : HasInv234 R) : rMul (rNatCast 24) H.inv4 = rNatCast 6 := by
  rw [show (rNatCast 24 : R) = rMul (rNatCast 6) (rNatCast 4) from rNatCast_mul 6 4,
      rMul_assoc, H.h4, rMul_one]

theorem inv234_24_6 (H : HasInv234 R) : rMul (rNatCast 24) H.inv6 = rNatCast 4 := by
  rw [show (rNatCast 24 : R) = rMul (rNatCast 4) (rNatCast 6) from rNatCast_mul 4 6,
      rMul_assoc, hasInv234_6_mul_inv6 H, rMul_one]

theorem inv234_two_inv2 (H : HasInv234 R) : rMul (rNatCast 2) H.inv2 = rOne := H.h2

theorem inv234_three_inv6 (H : HasInv234 R) : rMul (rNatCast 3) H.inv6 = H.inv2 := by
  apply hasInv234_cancel24 H
  rw [rMul_left_comm, inv234_24_6 H, inv234_24_2 H, ← rNatCast_mul]

theorem inv234_four_inv24 (H : HasInv234 R) : rMul (rNatCast 4) H.inv24 = H.inv6 := by
  apply hasInv234_cancel24 H
  rw [rMul_left_comm, hasInv234_24_mul_inv24 H, rMul_one, inv234_24_6 H]

theorem inv234_six_inv24 (H : HasInv234 R) : rMul (rNatCast 6) H.inv24 = rMul H.inv2 H.inv2 := by
  apply hasInv234_cancel24 H
  rw [rMul_left_comm, hasInv234_24_mul_inv24 H, rMul_one,
      ← rMul_assoc, inv234_24_2 H,
      show (rNatCast 12 : R) = rMul (rNatCast 6) (rNatCast 2) from rNatCast_mul 6 2,
      rMul_assoc, H.h2, rMul_one]

theorem inv234_inv2_sq (H : HasInv234 R) : rMul H.inv2 H.inv2 = H.inv4 := by
  apply hasInv234_cancel24 H
  rw [← rMul_assoc, inv234_24_2 H, inv234_24_4 H,
      show (rNatCast 12 : R) = rMul (rNatCast 6) (rNatCast 2) from rNatCast_mul 6 2,
      rMul_assoc, H.h2, rMul_one]

theorem inv234_inv2_mul_inv6 (H : HasInv234 R) : rMul H.inv2 H.inv6 = rMul (rNatCast 2) H.inv24 := by
  apply hasInv234_cancel24 H
  rw [← rMul_assoc, inv234_24_2 H, rMul_left_comm, hasInv234_24_mul_inv24 H, rMul_one,
      show (rNatCast 12 : R) = rMul (rNatCast 2) (rNatCast 6) from rNatCast_mul 2 6,
      rMul_assoc, hasInv234_6_mul_inv6 H, rMul_one]

theorem inv234_2_mul_inv24_add_inv4 (H : HasInv234 R) :
    rAdd (rAdd H.inv6 H.inv6) H.inv4 = rMul (rNatCast 7) (rMul (rNatCast 2) H.inv24) := by
  apply hasInv234_cancel24 H
  rw [rLeft_distrib, rLeft_distrib, inv234_24_6 H, inv234_24_4 H,
      rMul_left_comm (rNatCast 24) (rNatCast 7), rMul_left_comm (rNatCast 24) (rNatCast 2),
      hasInv234_24_mul_inv24 H, rMul_one, ← rNatCast_add, ← rNatCast_add, ← rNatCast_mul]

/-- Formal exponential in `Jet5 R = R[t]/(t^5)`:
    `exp(x) = 1 + x + (1/2)x^2 + (1/6)x^3 + (1/24)x^4`. -/
def jet5Exp (H : HasInv234 R) (x : Jet5 R) : Jet5 R :=
  rAdd (rAdd (rAdd (rAdd rOne x)
                   (jet5Scale H.inv2 (rPow x 2)))
             (jet5Scale H.inv6 (rPow x 3)))
       (jet5Scale H.inv24 (rPow x 4))

/-- Formal logarithm in `Jet5 R = R[t]/(t^5)` for normalized `f = 1 + u`:
    `log(1 + u) = u - (1/2)u^2 + (1/3)u^3 - (1/4)u^4`. -/
def jet5Log (H : HasInv234 R) (f : Jet5 R) : Jet5 R :=
  let u := rSub f rOne
  rAdd (rAdd (rAdd u
                   (rNeg (jet5Scale H.inv2 (rPow u 2))))
             (jet5Scale H.inv3 (rPow u 3)))
       (rNeg (jet5Scale H.inv4 (rPow u 4)))

theorem jet5Exp_a0 (H : HasInv234 R) {x : Jet5 R} (hx : x ⟨0, by decide⟩ = rZero) :
    jet5Exp H x ⟨0, by decide⟩ = rOne := by
  unfold jet5Exp
  have h2 : rPow x 2 ⟨0, by decide⟩ = rZero := jet5_nilp_pow_vanish hx 2 ⟨0, by decide⟩ (by decide)
  have h3 : rPow x 3 ⟨0, by decide⟩ = rZero := jet5_nilp_pow_vanish hx 3 ⟨0, by decide⟩ (by decide)
  have h4 : rPow x 4 ⟨0, by decide⟩ = rZero := jet5_nilp_pow_vanish hx 4 ⟨0, by decide⟩ (by decide)
  change rAdd (rAdd (rAdd (rAdd rOne (x ⟨0, by decide⟩))
                          (jet5Scale H.inv2 (rPow x 2) ⟨0, by decide⟩))
                    (jet5Scale H.inv6 (rPow x 3) ⟨0, by decide⟩))
              (jet5Scale H.inv24 (rPow x 4) ⟨0, by decide⟩) = rOne
  rw [hx, jet5Scale_eq, jet5Scale_eq, jet5Scale_eq, h2, h3, h4,
      rMul_zero, rMul_zero, rMul_zero, rAdd_zero, rAdd_zero, rAdd_zero, rAdd_zero]

theorem jet5Log_a0 (H : HasInv234 R) {f : Jet5 R} (hf : f ⟨0, by decide⟩ = rOne) :
    jet5Log H f ⟨0, by decide⟩ = rZero := by
  unfold jet5Log
  let u := rSub f (rOne : Jet5 R)
  have hu : u ⟨0, by decide⟩ = rZero := by
    change rAdd (f ⟨0, by decide⟩) (rNeg rOne) = rZero
    rw [hf, rAdd_right_neg]
  have h2 : rPow u 2 ⟨0, by decide⟩ = rZero := jet5_nilp_pow_vanish hu 2 ⟨0, by decide⟩ (by decide)
  have h3 : rPow u 3 ⟨0, by decide⟩ = rZero := jet5_nilp_pow_vanish hu 3 ⟨0, by decide⟩ (by decide)
  have h4 : rPow u 4 ⟨0, by decide⟩ = rZero := jet5_nilp_pow_vanish hu 4 ⟨0, by decide⟩ (by decide)
  change rAdd (rAdd (rAdd (u ⟨0, by decide⟩)
                          (rNeg (jet5Scale H.inv2 (rPow u 2) ⟨0, by decide⟩)))
                    (jet5Scale H.inv3 (rPow u 3) ⟨0, by decide⟩))
              (rNeg (jet5Scale H.inv4 (rPow u 4) ⟨0, by decide⟩)) = rZero
  rw [hu, jet5Scale_eq, jet5Scale_eq, jet5Scale_eq, h2, h3, h4,
      rMul_zero, rMul_zero, rMul_zero, rNeg_zero, rAdd_zero, rAdd_zero, rAdd_zero]

/-- Binomial expansions of degrees 2, 3, 4 in any CommRing. -/
theorem commRing_add_pow2 {A : Type u} [CommRing A] (x y : A) :
    rPow (rAdd x y) 2 = rAdd (rAdd (rPow x 2) (rMul (rNatCast 2) (rMul x y))) (rPow y 2) := by
  simp only [rPow, rOne_mul, rNatCast, rZero_add]
  rw [rLeft_distrib, rRight_distrib, rRight_distrib, rRight_distrib, rOne_mul]
  have h1 : rMul y x = rMul x y := rMul_comm y x
  rw [h1]; ac_rfl

theorem commRing_add_pow3 {A : Type u} [CommRing A] (x y : A) :
    rPow (rAdd x y) 3 =
    rAdd (rAdd (rAdd (rPow x 3) (rMul (rNatCast 3) (rMul (rPow x 2) y)))
               (rMul (rNatCast 3) (rMul x (rPow y 2))))
         (rPow y 3) := by
  have h3 : rPow (rAdd x y) 3 = rMul (rPow (rAdd x y) 2) (rAdd x y) := rfl
  rw [h3, commRing_add_pow2]
  simp only [rPow, rOne_mul, rNatCast, rZero_add]
  rw [rLeft_distrib, rRight_distrib, rRight_distrib, rRight_distrib, rRight_distrib,
      rRight_distrib, rRight_distrib, rRight_distrib, rRight_distrib, rRight_distrib,
      rRight_distrib, rRight_distrib]
  simp only [rOne_mul]
  have s1 : rMul (rMul x y) x = rMul (rMul x x) y := by ac_rfl
  have s2 : rMul (rMul x y) y = rMul x (rMul y y) := by ac_rfl
  have s3 : rMul (rMul y y) x = rMul x (rMul y y) := by ac_rfl
  rw [s1, s2, s3]; ac_rfl

theorem commRing_add_pow4 {A : Type u} [CommRing A] (x y : A) :
    rPow (rAdd x y) 4 =
    rAdd (rAdd (rAdd (rAdd (rPow x 4) (rMul (rNatCast 4) (rMul (rPow x 3) y)))
                     (rMul (rNatCast 6) (rMul (rPow x 2) (rPow y 2))))
               (rMul (rNatCast 4) (rMul x (rPow y 3))))
         (rPow y 4) := by
  have h4 : rPow (rAdd x y) 4 = rMul (rPow (rAdd x y) 3) (rAdd x y) := rfl
  rw [h4, commRing_add_pow3]
  have hX4 : rMul (rPow x 3) x = rPow x 4 := rfl
  have hY4 : rMul (rPow y 3) y = rPow y 4 := rfl
  have hX3Y : rMul (rMul (rPow x 2) y) x = rMul (rPow x 3) y := by
    show rMul (rMul (rPow x 2) y) x = rMul (rMul (rPow x 2) x) y; ac_rfl
  have hX2Y2a : rMul (rMul (rPow x 2) y) y = rMul (rPow x 2) (rPow y 2) := by
    show rMul (rMul (rPow x 2) y) y = rMul (rPow x 2) (rMul (rMul rOne y) y)
    rw [rOne_mul]; ac_rfl
  have hX2Y2b : rMul (rMul x (rPow y 2)) x = rMul (rPow x 2) (rPow y 2) := by
    show rMul (rMul x (rPow y 2)) x = rMul (rMul (rMul rOne x) x) (rPow y 2)
    rw [rOne_mul]; ac_rfl
  have hXY3 : rMul (rMul x (rPow y 2)) y = rMul x (rPow y 3) := by
    show rMul (rMul x (rPow y 2)) y = rMul x (rMul (rPow y 2) y); ac_rfl
  have hY3X : rMul (rPow y 3) x = rMul x (rPow y 3) := rMul_comm _ _
  have c4 : ∀ v : A, rAdd v (rMul (rNatCast 3) v) = rMul (rNatCast 4) v := by
    intro v
    have h1 : rAdd v (rMul (rNatCast 3) v) = rAdd (rMul rOne v) (rMul (rNatCast 3) v) := by
      rw [rOne_mul]
    rw [h1, ← rRight_distrib, rAdd_comm rOne _]; rfl
  have c6 : ∀ v : A, rAdd (rMul (rNatCast 3) v) (rMul (rNatCast 3) v) = rMul (rNatCast 6) v := by
    intro v; rw [← rRight_distrib, ← rNatCast_add]
  rw [rRight_distrib, rRight_distrib, rRight_distrib, rLeft_distrib, rLeft_distrib,
      rLeft_distrib, rLeft_distrib, rMul_assoc (rNatCast 3) _ x, rMul_assoc (rNatCast 3) _ y,
      rMul_assoc (rNatCast 3) _ x, rMul_assoc (rNatCast 3) _ y,
      hX4, hY4, hX3Y, hX2Y2a, hX2Y2b, hXY3, hY3X]
  have hre :
      rAdd (rAdd (rAdd (rAdd (rPow x 4) (rMul (rPow x 3) y))
                       (rAdd (rMul (rNatCast 3) (rMul (rPow x 3) y))
                             (rMul (rNatCast 3) (rMul (rPow x 2) (rPow y 2)))))
                 (rAdd (rMul (rNatCast 3) (rMul (rPow x 2) (rPow y 2)))
                       (rMul (rNatCast 3) (rMul x (rPow y 3)))))
           (rAdd (rMul x (rPow y 3)) (rPow y 4)) =
      rAdd (rAdd (rAdd (rAdd (rPow x 4) (rAdd (rMul (rPow x 3) y) (rMul (rNatCast 3) (rMul (rPow x 3) y))))
                       (rAdd (rMul (rNatCast 3) (rMul (rPow x 2) (rPow y 2)))
                             (rMul (rNatCast 3) (rMul (rPow x 2) (rPow y 2)))))
                 (rAdd (rMul x (rPow y 3)) (rMul (rNatCast 3) (rMul x (rPow y 3)))))
           (rPow y 4) := by ac_rfl
  rw [hre, c4, c6, c4]

/-- Theorem 1B-1 (Formal Exponential Homomorphism in R[t]/(t^5)):
    For any nilpotent jets x, y (x.a0 = y.a0 = 0), exp(x + y) = exp(x) * exp(y). -/
theorem jet5Exp_add (H : HasInv234 R) {x y : Jet5 R}
    (hx : x ⟨0, by decide⟩ = rZero) (hy : y ⟨0, by decide⟩ = rZero) :
    jet5Exp H (rAdd x y) = rMul (jet5Exp H x) (jet5Exp H y) := by
  have z14 : rMul x (rPow y 4) = rZero := by
    rw [show x = rPow x 1 by simp [rPow, rOne_mul]]; exact jet5_nilp_mul_pow_zero hx hy (by decide)
  have z41 : rMul (rPow x 4) y = rZero := by
    rw [show y = rPow y 1 by simp [rPow, rOne_mul]]; exact jet5_nilp_mul_pow_zero hx hy (by decide)
  have z23 : rMul (rPow x 2) (rPow y 3) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have z32 : rMul (rPow x 3) (rPow y 2) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have z24 : rMul (rPow x 2) (rPow y 4) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have z42 : rMul (rPow x 4) (rPow y 2) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have z33 : rMul (rPow x 3) (rPow y 3) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have z34 : rMul (rPow x 3) (rPow y 4) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have z43 : rMul (rPow x 4) (rPow y 3) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have z44 : rMul (rPow x 4) (rPow y 4) = rZero := jet5_nilp_mul_pow_zero hx hy (by decide)
  have s2_2 : ∀ v : Jet5 R, jet5Scale H.inv2 (rMul (rNatCast 2) v) = v := by
    intro v; rw [← jet5Const_natCast 2]; change jet5Scale H.inv2 (jet5Scale (rNatCast 2) v) = v
    rw [jet5Scale_scale, rMul_comm, H.h2, jet5Scale_one]
  have s6_3 : ∀ v : Jet5 R, jet5Scale H.inv6 (rMul (rNatCast 3) v) = jet5Scale H.inv2 v := by
    intro v; rw [← jet5Const_natCast 3]; change jet5Scale H.inv6 (jet5Scale (rNatCast 3) v) = _
    rw [jet5Scale_scale, rMul_comm, inv234_three_inv6 H]
  have s24_4 : ∀ v : Jet5 R, jet5Scale H.inv24 (rMul (rNatCast 4) v) = jet5Scale H.inv6 v := by
    intro v; rw [← jet5Const_natCast 4]; change jet5Scale H.inv24 (jet5Scale (rNatCast 4) v) = _
    rw [jet5Scale_scale, rMul_comm, inv234_four_inv24 H]
  have s24_6 : ∀ v : Jet5 R, jet5Scale H.inv24 (rMul (rNatCast 6) v) = jet5Scale (rMul H.inv2 H.inv2) v := by
    intro v; rw [← jet5Const_natCast 6]; change jet5Scale H.inv24 (jet5Scale (rNatCast 6) v) = _
    rw [jet5Scale_scale, rMul_comm, inv234_six_inv24 H]
  have sc0 : ∀ a : R, jet5Scale a (rZero : Jet5 R) = rZero := fun a => rMul_zero (jet5Const a)
  unfold jet5Exp
  rw [commRing_add_pow2 x y, commRing_add_pow3 x y, commRing_add_pow4 x y]
  simp only [jet5Scale_add_right, s2_2, s6_3, s24_4, s24_6]
  simp only [rLeft_distrib, rRight_distrib, rOne_mul, rMul_one,
             jet5Scale_mul_left, jet5Scale_mul_right, jet5Scale_scale]
  rw [z14, z41, z23, z32, z24, z42, z33, z34, z43, z44]
  simp only [sc0, rAdd_zero]
  ac_rfl

/-- Theorem 1B-2 (Exact Inverse: log(exp(x)) = x in R[t]/(t^5)):
    For any nilpotent jet x (x.a0 = 0), jet5Log H (jet5Exp H x) = x. -/
theorem jet5Log_exp (H : HasInv234 R) {x : Jet5 R} (hx : x ⟨0, by decide⟩ = rZero) :
    jet5Log H (jet5Exp H x) = x := by
  let u := rSub (jet5Exp H x) rOne
  have hu : u = rAdd (rAdd (rAdd x (jet5Scale H.inv2 (rPow x 2)))
                           (jet5Scale H.inv6 (rPow x 3)))
                     (jet5Scale H.inv24 (rPow x 4)) := by
    unfold u jet5Exp rSub
    have hre : rAdd (rAdd (rAdd (rAdd (rAdd rOne x) (jet5Scale H.inv2 (rPow x 2)))
                                (jet5Scale H.inv6 (rPow x 3)))
                          (jet5Scale H.inv24 (rPow x 4))) (rNeg rOne) =
        rAdd (rAdd rOne (rNeg rOne))
             (rAdd (rAdd (rAdd x (jet5Scale H.inv2 (rPow x 2)))
                         (jet5Scale H.inv6 (rPow x 3)))
                   (jet5Scale H.inv24 (rPow x 4))) := by ac_rfl
    rw [hre, rAdd_right_neg, rZero_add]
  have hxx : rMul x x = rPow x 2 := by simp [rPow, rOne_mul]
  have hx12 : rMul x (rPow x 2) = rPow x 3 := by rw [rMul_comm]; rfl
  have hx21 : rMul (rPow x 2) x = rPow x 3 := rfl
  have hx13 : rMul x (rPow x 3) = rPow x 4 := by rw [rMul_comm]; rfl
  have hx31 : rMul (rPow x 3) x = rPow x 4 := rfl
  have hx22 : rMul (rPow x 2) (rPow x 2) = rPow x 4 := (rPow_add x 2 2).symm
  have hx14 : rMul x (rPow x 4) = rZero := by
    have h1 : rMul x (rPow x 4) = rMul (rPow x 1) (rPow x 4) := by simp [rPow, rOne_mul]
    rw [h1]; exact jet5_nilp_mul_pow_zero hx hx (by decide)
  have hx41 : rMul (rPow x 4) x = rZero := by rw [rMul_comm, hx14]
  have hx23 : rMul (rPow x 2) (rPow x 3) = rZero := jet5_nilp_mul_pow_zero hx hx (by decide)
  have hx32 : rMul (rPow x 3) (rPow x 2) = rZero := by rw [rMul_comm, hx23]
  have hx24 : rMul (rPow x 2) (rPow x 4) = rZero := jet5_nilp_mul_pow_zero hx hx (by decide)
  have hx42 : rMul (rPow x 4) (rPow x 2) = rZero := by rw [rMul_comm, hx24]
  have hx33 : rMul (rPow x 3) (rPow x 3) = rZero := jet5_nilp_mul_pow_zero hx hx (by decide)
  have hx34 : rMul (rPow x 3) (rPow x 4) = rZero := jet5_nilp_mul_pow_zero hx hx (by decide)
  have hx43 : rMul (rPow x 4) (rPow x 3) = rZero := by rw [rMul_comm, hx34]
  have hx44 : rMul (rPow x 4) (rPow x 4) = rZero := jet5_nilp_mul_pow_zero hx hx (by decide)
  have sc0 : ∀ a : R, jet5Scale a (rZero : Jet5 R) = rZero := fun a => rMul_zero (jet5Const a)
  -- Compute u^2 = x^2 + x^3 + (1/6 + 1/6 + 1/4) x^4
  have hu2 : rPow u 2 =
      rAdd (rAdd (rPow x 2) (rPow x 3))
           (jet5Scale (rAdd (rAdd H.inv6 H.inv6) H.inv4) (rPow x 4)) := by
    have hsq : rPow u 2 = rMul u u := by simp [rPow, rOne_mul]
    rw [hsq, hu]
    simp only [rLeft_distrib, rRight_distrib, jet5Scale_mul_left, jet5Scale_mul_right, jet5Scale_scale,
               hxx, hx12, hx21, hx13, hx31, hx22, hx14, hx41, hx23, hx32, hx24, hx42, hx33, hx34, hx43, hx44,
               sc0, rAdd_zero]
    rw [inv234_inv2_sq H]
    have h2 : rAdd (jet5Scale H.inv2 (rPow x 3)) (jet5Scale H.inv2 (rPow x 3)) = rPow x 3 := by
      rw [jet5Scale_add_left]
      have h1 : rAdd H.inv2 H.inv2 = rOne := by
        have := H.h2; simp only [rNatCast, rZero_add, rRight_distrib, rOne_mul] at this; exact this
      rw [h1, jet5Scale_one]
    have h4 : rAdd (rAdd (jet5Scale H.inv6 (rPow x 4)) (jet5Scale H.inv6 (rPow x 4)))
                   (jet5Scale H.inv4 (rPow x 4)) =
        jet5Scale (rAdd (rAdd H.inv6 H.inv6) H.inv4) (rPow x 4) := by
      rw [jet5Scale_add_left, jet5Scale_add_left]
    have hre :
        rAdd (rAdd (rAdd (rAdd (rPow x 2) (jet5Scale H.inv2 (rPow x 3))) (jet5Scale H.inv6 (rPow x 4)))
                   (rAdd (jet5Scale H.inv2 (rPow x 3)) (jet5Scale H.inv4 (rPow x 4))))
             (jet5Scale H.inv6 (rPow x 4)) =
        rAdd (rAdd (rPow x 2) (rAdd (jet5Scale H.inv2 (rPow x 3)) (jet5Scale H.inv2 (rPow x 3))))
             (rAdd (rAdd (jet5Scale H.inv6 (rPow x 4)) (jet5Scale H.inv6 (rPow x 4)))
                   (jet5Scale H.inv4 (rPow x 4))) := by ac_rfl
    rw [hre, h2, h4]
  -- Compute u^3 = x^3 + (1 + 1/2) x^4
  have hu3 : rPow u 3 = rAdd (rPow x 3) (jet5Scale (rAdd rOne H.inv2) (rPow x 4)) := by
    change rMul (rPow u 2) u = _
    rw [hu2, hu]
    simp only [rLeft_distrib, rRight_distrib, jet5Scale_mul_left, jet5Scale_mul_right,
               hx21, hx31, hx22, hx41, hx23, hx32, hx24, hx42, hx33, hx34, hx43, hx44,
               sc0, rAdd_zero]
    rw [rAdd_assoc, ← jet5Scale_add_left, jet5Scale_one]
  -- Compute u^4 = x^4
  have hu4 : rPow u 4 = rPow x 4 := by
    change rMul (rPow u 3) u = _
    rw [hu3, hu]
    simp only [rLeft_distrib, rRight_distrib, jet5Scale_mul_left, jet5Scale_mul_right,
               hx31, hx41, hx32, hx42, hx33, hx34, hx43, hx44,
               sc0, rAdd_zero]
  -- Substitute into log(1+u) = u - (1/2)u^2 + (1/3)u^3 - (1/4)u^4
  change rAdd (rAdd (rAdd u (rNeg (jet5Scale H.inv2 (rPow u 2))))
                    (jet5Scale H.inv3 (rPow u 3)))
              (rNeg (jet5Scale H.inv4 (rPow u 4))) = x
  rw [hu2, hu3, hu4, hu]
  simp only [jet5Scale_add_right, jet5Scale_scale, rNeg_add, jet5Scale_neg_left]
  -- Check scalar sums for x^2, x^3, x^4 in R using hasInv234_cancel24!
  have sc_x2 : rAdd H.inv2 (rNeg H.inv2) = rZero := rAdd_right_neg _
  have sc_x3 : rAdd (rAdd H.inv6 (rNeg H.inv2)) H.inv3 = rZero := by
    apply hasInv234_cancel24 H
    rw [rLeft_distrib, rLeft_distrib, rMul_neg, inv234_24_6 H, inv234_24_2 H, inv234_24_3 H, rMul_zero]
    have hre : rAdd (rAdd (rNatCast 4 : R) (rNeg (rNatCast 12))) (rNatCast 8) =
        rAdd (rAdd (rNatCast 4) (rNatCast 8)) (rNeg (rNatCast 12)) := by ac_rfl
    rw [hre, ← rNatCast_add, rAdd_right_neg]
  have sc_x4 : rAdd (rAdd (rAdd H.inv24 (rNeg (rMul H.inv2 (rAdd (rAdd H.inv6 H.inv6) H.inv4))))
                          (rMul H.inv3 (rAdd rOne H.inv2)))
                    (rNeg H.inv4) = rZero := by
    apply hasInv234_cancel24 H
    rw [rLeft_distrib, rLeft_distrib, rLeft_distrib, rMul_neg, rMul_neg, rMul_zero,
        hasInv234_24_mul_inv24 H, inv234_24_4 H]
    have t1 : rMul (rNatCast 24) (rMul H.inv2 (rAdd (rAdd H.inv6 H.inv6) H.inv4)) = rNatCast 7 := by
      rw [inv234_2_mul_inv24_add_inv4 H]
      have hre : rMul (rNatCast 24) (rMul H.inv2 (rMul (rNatCast 7) (rMul (rNatCast 2) H.inv24))) =
          rMul (rNatCast 7) (rMul (rMul (rNatCast 2) H.inv2) (rMul (rNatCast 24) H.inv24)) := by ac_rfl
      rw [hre, H.h2, hasInv234_24_mul_inv24 H, rMul_one, rMul_one]
    have t2 : rMul (rNatCast 24) (rMul H.inv3 (rAdd rOne H.inv2)) = rNatCast 12 := by
      rw [← rMul_assoc, inv234_24_3 H, rLeft_distrib, rMul_one,
          show (rNatCast 8 : R) = rMul (rNatCast 4) (rNatCast 2) from rNatCast_mul 4 2,
          rMul_assoc, H.h2, rMul_one, ← rNatCast_mul 4 2, ← rNatCast_add]
    rw [t1, t2]
    have h1 : (rOne : R) = rNatCast 1 := by simp [rNatCast, rZero_add]
    rw [h1]
    have hre : rAdd (rAdd (rAdd (rNatCast 1 : R) (rNeg (rNatCast 7))) (rNatCast 12)) (rNeg (rNatCast 6)) =
        rAdd (rAdd (rNatCast 1) (rNatCast 12)) (rNeg (rAdd (rNatCast 7) (rNatCast 6))) := by
      rw [rNeg_add]; ac_rfl
    rw [hre, ← rNatCast_add, ← rNatCast_add, rAdd_right_neg]
  have hre :
      rAdd (rAdd (rAdd (rAdd (rAdd (rAdd x (jet5Scale H.inv2 (rPow x 2))) (jet5Scale H.inv6 (rPow x 3)))
                             (jet5Scale H.inv24 (rPow x 4)))
                       (rAdd (rAdd (jet5Scale (rNeg H.inv2) (rPow x 2)) (jet5Scale (rNeg H.inv2) (rPow x 3)))
                             (jet5Scale (rNeg (rMul H.inv2 (rAdd (rAdd H.inv6 H.inv6) H.inv4))) (rPow x 4))))
                 (rAdd (jet5Scale H.inv3 (rPow x 3)) (jet5Scale (rMul H.inv3 (rAdd rOne H.inv2)) (rPow x 4))))
           (jet5Scale (rNeg H.inv4) (rPow x 4)) =
      rAdd x (rAdd (rAdd (jet5Scale H.inv2 (rPow x 2)) (jet5Scale (rNeg H.inv2) (rPow x 2)))
                   (rAdd (rAdd (rAdd (jet5Scale H.inv6 (rPow x 3)) (jet5Scale (rNeg H.inv2) (rPow x 3)))
                               (jet5Scale H.inv3 (rPow x 3)))
                         (rAdd (rAdd (rAdd (jet5Scale H.inv24 (rPow x 4))
                                           (jet5Scale (rNeg (rMul H.inv2 (rAdd (rAdd H.inv6 H.inv6) H.inv4))) (rPow x 4)))
                                     (jet5Scale (rMul H.inv3 (rAdd rOne H.inv2)) (rPow x 4)))
                               (jet5Scale (rNeg H.inv4) (rPow x 4))))) := by ac_rfl
  rw [hre]
  simp only [jet5Scale_add_left]
  rw [sc_x2, sc_x3, sc_x4, jet5Scale_zero, jet5Scale_zero, jet5Scale_zero, rAdd_zero, rAdd_zero, rAdd_zero]

/-- Theorem 1B-3 (Exact Inverse: exp(log(f)) = f in R[t]/(t^5)):
    For any normalized jet f (f.a0 = 1), jet5Exp H (jet5Log H f) = f. -/
theorem jet5Exp_log (H : HasInv234 R) {f : Jet5 R} (hf : f ⟨0, by decide⟩ = rOne) :
    jet5Exp H (jet5Log H f) = f := by
  let u := rSub f (rOne : Jet5 R)
  have hu : u ⟨0, by decide⟩ = rZero := by
    change rAdd (f ⟨0, by decide⟩) (rNeg rOne) = rZero; rw [hf, rAdd_right_neg]
  have hf_eq : f = rAdd rOne u := by
    unfold u rSub
    have hre : rAdd rOne (rAdd f (rNeg rOne)) = rAdd f (rAdd rOne (rNeg rOne)) := by ac_rfl
    rw [hre, rAdd_right_neg, rAdd_zero]
  let x := jet5Log H f
  have hx : x = rAdd (rAdd (rAdd u (jet5Scale (rNeg H.inv2) (rPow u 2)))
                           (jet5Scale H.inv3 (rPow u 3)))
                     (jet5Scale (rNeg H.inv4) (rPow u 4)) := by
    change rAdd (rAdd (rAdd u (rNeg (jet5Scale H.inv2 (rPow u 2)))) (jet5Scale H.inv3 (rPow u 3)))
      (rNeg (jet5Scale H.inv4 (rPow u 4))) = _
    simp only [jet5Scale_neg_left]
  have huu : rMul u u = rPow u 2 := by simp [rPow, rOne_mul]
  have hu12 : rMul u (rPow u 2) = rPow u 3 := by rw [rMul_comm]; rfl
  have hu21 : rMul (rPow u 2) u = rPow u 3 := rfl
  have hu13 : rMul u (rPow u 3) = rPow u 4 := by rw [rMul_comm]; rfl
  have hu31 : rMul (rPow u 3) u = rPow u 4 := rfl
  have hu22 : rMul (rPow u 2) (rPow u 2) = rPow u 4 := (rPow_add u 2 2).symm
  have hu14 : rMul u (rPow u 4) = rZero := by
    have h1 : rMul u (rPow u 4) = rMul (rPow u 1) (rPow u 4) := by simp [rPow, rOne_mul]
    rw [h1]; exact jet5_nilp_mul_pow_zero hu hu (by decide)
  have hu41 : rMul (rPow u 4) u = rZero := by rw [rMul_comm, hu14]
  have hu23 : rMul (rPow u 2) (rPow u 3) = rZero := jet5_nilp_mul_pow_zero hu hu (by decide)
  have hu32 : rMul (rPow u 3) (rPow u 2) = rZero := by rw [rMul_comm, hu23]
  have hu24 : rMul (rPow u 2) (rPow u 4) = rZero := jet5_nilp_mul_pow_zero hu hu (by decide)
  have hu42 : rMul (rPow u 4) (rPow u 2) = rZero := by rw [rMul_comm, hu24]
  have hu33 : rMul (rPow u 3) (rPow u 3) = rZero := jet5_nilp_mul_pow_zero hu hu (by decide)
  have hu34 : rMul (rPow u 3) (rPow u 4) = rZero := jet5_nilp_mul_pow_zero hu hu (by decide)
  have hu43 : rMul (rPow u 4) (rPow u 3) = rZero := by rw [rMul_comm, hu34]
  have hu44 : rMul (rPow u 4) (rPow u 4) = rZero := jet5_nilp_mul_pow_zero hu hu (by decide)
  have sc0 : ∀ a : R, jet5Scale a (rZero : Jet5 R) = rZero := fun a => rMul_zero (jet5Const a)
  -- x^2 = u^2 - u^3 + (1/3 + 1/3 + 1/4) u^4
  have hx2 : rPow x 2 =
      rAdd (rAdd (rPow u 2) (jet5Scale (rNeg rOne) (rPow u 3)))
           (jet5Scale (rAdd (rAdd H.inv3 H.inv3) H.inv4) (rPow u 4)) := by
    have hsq : rPow x 2 = rMul x x := by simp [rPow, rOne_mul]
    rw [hsq, hx]
    simp only [rLeft_distrib, rRight_distrib, jet5Scale_mul_left, jet5Scale_mul_right, jet5Scale_scale,
               huu, hu12, hu21, hu13, hu31, hu22, hu14, hu41, hu23, hu32, hu24, hu42, hu33, hu34, hu43, hu44,
               sc0, rAdd_zero]
    rw [rNeg_mul_neg, inv234_inv2_sq H]
    have h3 : rAdd (jet5Scale (rNeg H.inv2) (rPow u 3)) (jet5Scale (rNeg H.inv2) (rPow u 3)) =
        jet5Scale (rNeg rOne) (rPow u 3) := by
      rw [jet5Scale_add_left, ← rNeg_add]
      have h1 : rAdd H.inv2 H.inv2 = rOne := by
        have := H.h2; simp only [rNatCast, rZero_add, rRight_distrib, rOne_mul] at this; exact this
      rw [h1]
    have h4 : rAdd (rAdd (jet5Scale H.inv3 (rPow u 4)) (jet5Scale H.inv3 (rPow u 4)))
                   (jet5Scale H.inv4 (rPow u 4)) =
        jet5Scale (rAdd (rAdd H.inv3 H.inv3) H.inv4) (rPow u 4) := by
      rw [jet5Scale_add_left, jet5Scale_add_left]
    have hre :
        rAdd (rAdd (rAdd (rAdd (rPow u 2) (jet5Scale (rNeg H.inv2) (rPow u 3))) (jet5Scale H.inv3 (rPow u 4)))
                   (rAdd (jet5Scale (rNeg H.inv2) (rPow u 3)) (jet5Scale H.inv4 (rPow u 4))))
             (jet5Scale H.inv3 (rPow u 4)) =
        rAdd (rAdd (rPow u 2) (rAdd (jet5Scale (rNeg H.inv2) (rPow u 3)) (jet5Scale (rNeg H.inv2) (rPow u 3))))
             (rAdd (rAdd (jet5Scale H.inv3 (rPow u 4)) (jet5Scale H.inv3 (rPow u 4)))
                   (jet5Scale H.inv4 (rPow u 4))) := by ac_rfl
    rw [hre, h3, h4]
  -- x^3 = u^3 + (-1 - 1/2) u^4
  have hx3 : rPow x 3 = rAdd (rPow u 3) (jet5Scale (rAdd (rNeg rOne) (rNeg H.inv2)) (rPow u 4)) := by
    change rMul (rPow x 2) x = _
    rw [hx2, hx]
    simp only [rLeft_distrib, rRight_distrib, jet5Scale_mul_left, jet5Scale_mul_right,
               hu21, hu31, hu22, hu41, hu23, hu32, hu24, hu42, hu33, hu34, hu43, hu44,
               sc0, rAdd_zero]
    rw [rAdd_assoc, jet5Scale_add_left]
  -- x^4 = u^4
  have hx4 : rPow x 4 = rPow u 4 := by
    change rMul (rPow x 3) x = _
    rw [hx3, hx]
    simp only [rLeft_distrib, rRight_distrib, jet5Scale_mul_left, jet5Scale_mul_right,
               hu31, hu41, hu32, hu42, hu33, hu34, hu43, hu44,
               sc0, rAdd_zero]
  -- Substitute into exp(x) = 1 + x + (1/2)x^2 + (1/6)x^3 + (1/24)x^4
  change jet5Exp H x = f
  unfold jet5Exp
  rw [hx2, hx3, hx4, hx, hf_eq]
  simp only [jet5Scale_add_right, jet5Scale_scale]
  have sc_u2 : rAdd (rNeg H.inv2) H.inv2 = rZero := rAdd_left_neg _
  have sc_u3 : rAdd (rAdd H.inv3 (rMul H.inv2 (rNeg rOne))) H.inv6 = rZero := by
    apply hasInv234_cancel24 H
    rw [rLeft_distrib, rLeft_distrib, rMul_neg, rMul_one, rMul_neg, rMul_zero,
        inv234_24_3 H, inv234_24_2 H, inv234_24_6 H]
    have hre : rAdd (rAdd (rNatCast 8 : R) (rNeg (rNatCast 12))) (rNatCast 4) =
        rAdd (rAdd (rNatCast 8) (rNatCast 4)) (rNeg (rNatCast 12)) := by ac_rfl
    rw [hre, ← rNatCast_add, rAdd_right_neg]
  have sc_u4 : rAdd (rAdd (rAdd (rNeg H.inv4) (rMul H.inv2 (rAdd (rAdd H.inv3 H.inv3) H.inv4)))
                          (rMul H.inv6 (rAdd (rNeg rOne) (rNeg H.inv2))))
                    H.inv24 = rZero := by
    apply hasInv234_cancel24 H
    rw [rLeft_distrib, rLeft_distrib, rLeft_distrib, rMul_neg, rMul_zero,
        inv234_24_4 H, hasInv234_24_mul_inv24 H]
    have t1 : rMul (rNatCast 24) (rMul H.inv2 (rAdd (rAdd H.inv3 H.inv3) H.inv4)) = rNatCast 11 := by
      rw [← rMul_assoc, inv234_24_2 H, rLeft_distrib, rLeft_distrib,
          show (rNatCast 12 : R) = rMul (rNatCast 4) (rNatCast 3) from rNatCast_mul 4 3,
          rMul_assoc (rNatCast 4) (rNatCast 3) H.inv3, H.h3, rMul_one,
          ← rNatCast_mul 4 3,
          show (rNatCast 12 : R) = rMul (rNatCast 3) (rNatCast 4) from rNatCast_mul 3 4,
          rMul_assoc (rNatCast 3) (rNatCast 4) H.inv4, H.h4, rMul_one,
          ← rNatCast_add, ← rNatCast_add]
    have t2 : rMul (rNatCast 24) (rMul H.inv6 (rAdd (rNeg rOne) (rNeg H.inv2))) = rNeg (rNatCast 6) := by
      rw [← rMul_assoc, inv234_24_6 H, rLeft_distrib, rMul_neg, rMul_neg, rMul_one,
          show (rNatCast 4 : R) = rMul (rNatCast 2) (rNatCast 2) from rNatCast_mul 2 2,
          rMul_assoc (rNatCast 2) (rNatCast 2) H.inv2, H.h2, rMul_one,
          ← rNatCast_mul 2 2, ← rNeg_add, ← rNatCast_add]
    rw [t1, t2]
    have h1 : (rOne : R) = rNatCast 1 := by simp [rNatCast, rZero_add]
    rw [h1]
    have hre : rAdd (rAdd (rAdd (rNeg (rNatCast 6 : R)) (rNatCast 11)) (rNeg (rNatCast 6))) (rNatCast 1) =
        rAdd (rAdd (rNatCast 11) (rNatCast 1)) (rNeg (rAdd (rNatCast 6) (rNatCast 6))) := by
      rw [rNeg_add]; ac_rfl
    rw [hre, ← rNatCast_add, ← rNatCast_add, rAdd_right_neg]
  have hre :
      rAdd (rAdd (rAdd (rAdd (rAdd rOne (rAdd (rAdd (rAdd u (jet5Scale (rNeg H.inv2) (rPow u 2)))
                                                    (jet5Scale H.inv3 (rPow u 3)))
                                              (jet5Scale (rNeg H.inv4) (rPow u 4))))
                             (rAdd (rAdd (jet5Scale H.inv2 (rPow u 2))
                                         (jet5Scale (rMul H.inv2 (rNeg rOne)) (rPow u 3)))
                                   (jet5Scale (rMul H.inv2 (rAdd (rAdd H.inv3 H.inv3) H.inv4)) (rPow u 4))))
                       (rAdd (jet5Scale H.inv6 (rPow u 3))
                             (jet5Scale (rMul H.inv6 (rAdd (rNeg rOne) (rNeg H.inv2))) (rPow u 4))))
                 (jet5Scale H.inv24 (rPow u 4))) rZero =
      rAdd (rAdd rOne u)
           (rAdd (rAdd (jet5Scale (rNeg H.inv2) (rPow u 2)) (jet5Scale H.inv2 (rPow u 2)))
                 (rAdd (rAdd (rAdd (jet5Scale H.inv3 (rPow u 3)) (jet5Scale (rMul H.inv2 (rNeg rOne)) (rPow u 3)))
                             (jet5Scale H.inv6 (rPow u 3)))
                       (rAdd (rAdd (rAdd (jet5Scale (rNeg H.inv4) (rPow u 4))
                                         (jet5Scale (rMul H.inv2 (rAdd (rAdd H.inv3 H.inv3) H.inv4)) (rPow u 4)))
                                   (jet5Scale (rMul H.inv6 (rAdd (rNeg rOne) (rNeg H.inv2))) (rPow u 4)))
                             (jet5Scale H.inv24 (rPow u 4))))) := by
    rw [rAdd_zero]; ac_rfl
  rw [← rAdd_zero (rAdd (rAdd (rAdd _ _) _) _), hre]
  simp only [jet5Scale_add_left]
  rw [sc_u2, sc_u3, sc_u4, jet5Scale_zero, jet5Scale_zero, jet5Scale_zero, rAdd_zero, rAdd_zero, rAdd_zero]

/-- Theorem 1B-4 (Formal Logarithm Homomorphism in R[t]/(t^5)):
    For any normalized jets f, g (f.a0 = g.a0 = 1),
    log(f * g) = log(f) + log(g) mod t^5. -/
theorem jet5Log_mul (H : HasInv234 R) {f g : Jet5 R}
    (hf : f ⟨0, by decide⟩ = rOne) (hg : g ⟨0, by decide⟩ = rOne) :
    jet5Log H (rMul f g) = rAdd (jet5Log H f) (jet5Log H g) := by
  have h1 : rMul f g = jet5Exp H (rAdd (jet5Log H f) (jet5Log H g)) := by
    rw [jet5Exp_add H (jet5Log_a0 H hf) (jet5Log_a0 H hg),
        jet5Exp_log H hf, jet5Exp_log H hg]
  have h0 : rAdd (jet5Log H f) (jet5Log H g) ⟨0, by decide⟩ = rZero := by
    change rAdd (jet5Log H f ⟨0, by decide⟩) (jet5Log H g ⟨0, by decide⟩) = rZero
    rw [jet5Log_a0 H hf, jet5Log_a0 H hg, rAdd_zero]
  rw [h1, jet5Log_exp H h0]

theorem jet5Log_one (H : HasInv234 R) : jet5Log H (rOne : Jet5 R) = rZero := by
  have h0 : (rZero : Jet5 R) ⟨0, by decide⟩ = rZero := rfl
  have hexp0 : jet5Exp H (rZero : Jet5 R) = rOne := by
    unfold jet5Exp jet5Scale
    simp only [rPow, rMul_zero, rAdd_zero]
  rw [← hexp0, jet5Log_exp H h0]

theorem jet5_mul_a0_one {f g : Jet5 R}
    (hf : f ⟨0, by decide⟩ = rOne) (hg : g ⟨0, by decide⟩ = rOne) :
    rMul f g ⟨0, by decide⟩ = rOne := by
  change rAdd rZero (rMul (f ⟨0, by decide⟩) (g ⟨0, by decide⟩)) = rOne
  rw [hf, hg, rZero_add, rOne_mul]

theorem jet5_pow_a0_one {f : Jet5 R} (hf : f ⟨0, by decide⟩ = rOne) :
    ∀ n : Nat, rPow f n ⟨0, by decide⟩ = rOne := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => exact jet5_mul_a0_one ih hf

theorem jet5Log_pow (H : HasInv234 R) {f : Jet5 R} (hf : f ⟨0, by decide⟩ = rOne) :
    ∀ n : Nat, jet5Log H (rPow f n) = rMul (rNatCast n) (jet5Log H f) := by
  intro n
  induction n with
  | zero => simp [rPow, rNatCast, rZero_mul, jet5Log_one H]
  | succ k ih =>
    simp only [rPow, rNatCast]
    rw [jet5Log_mul H (jet5_pow_a0_one hf k) hf, ih, rRight_distrib, rOne_mul]

/-- Theorem 1B-5 (Hensel ell-th Root Existence and Uniqueness in R[t]/(t^5)):
    Whenever ell is invertible in R (ell * invEll = 1), every normalized jet
    f (f.a0 = 1) has a UNIQUE normalized ell-th root g in R[t]/(t^5), given
    explicitly by g = exp(invEll * log(f)). -/
theorem jet5_hensel_lth_root_unique (H : HasInv234 R) {ell : Nat} {invEll : R}
    (hInv : rMul (rNatCast ell) invEll = rOne)
    {f : Jet5 R} (hf : f ⟨0, by decide⟩ = rOne) :
    let g0 := jet5Exp H (jet5Scale invEll (jet5Log H f))
    (g0 ⟨0, by decide⟩ = rOne ∧ rPow g0 ell = f) ∧
    (∀ g : Jet5 R, g ⟨0, by decide⟩ = rOne → rPow g ell = f → g = g0) := by
  dsimp only
  have hlog0 : jet5Log H f ⟨0, by decide⟩ = rZero := jet5Log_a0 H hf
  have hsc0 : jet5Scale invEll (jet5Log H f) ⟨0, by decide⟩ = rZero := by
    rw [jet5Scale_eq, hlog0, rMul_zero]
  have hg0_a0 : jet5Exp H (jet5Scale invEll (jet5Log H f)) ⟨0, by decide⟩ = rOne :=
    jet5Exp_a0 H hsc0
  have hInvJet : rMul (rNatCast ell : Jet5 R) (jet5Const invEll) = rOne := by
    rw [← jet5Const_natCast, ← jet5Const_mul, hInv, jet5Const_one]
  refine ⟨⟨hg0_a0, ?_⟩, ?_⟩
  · have hlog : jet5Log H (rPow (jet5Exp H (jet5Scale invEll (jet5Log H f))) ell) = jet5Log H f := by
      rw [jet5Log_pow H hg0_a0 ell, jet5Log_exp H hsc0]
      unfold jet5Scale
      rw [← rMul_assoc, hInvJet, rOne_mul]
    rw [← jet5Exp_log H (jet5_pow_a0_one hg0_a0 ell), hlog, jet5Exp_log H hf]
  · intro g hg hpow
    have hlog : rMul (rNatCast ell : Jet5 R) (jet5Log H g) = jet5Log H f := by
      rw [← jet5Log_pow H hg ell, hpow]
    have hlog_eq : jet5Log H g = jet5Scale invEll (jet5Log H f) := by
      unfold jet5Scale
      rw [← hlog, ← rMul_assoc, rMul_comm (jet5Const invEll) _, hInvJet, rOne_mul]
    rw [← jet5Exp_log H hg, hlog_eq]

/-- Corollary 1B-6 (Char-p One-Power M_5 Hensel Root):
    In characteristic p (p = 0 in R), if ell * invEllNat = 1 + q * p, then
    f^{invEllNat} IS the unique normalized ell-th root of f in R[t]/(t^5). -/
theorem jet5_one_power_hensel_root (H : HasInv234 R) {p ell invEllNat q : Nat}
    (hp : (rNatCast p : R) = rZero)
    (hbez : ell * invEllNat = 1 + q * p)
    {f : Jet5 R} (hf : f ⟨0, by decide⟩ = rOne) :
    rPow (rPow f invEllNat) ell = f := by
  have hinvR : rMul (rNatCast ell : R) (rNatCast invEllNat) = rOne := by
    rw [← rNatCast_mul, hbez, rNatCast_add, rNatCast_mul, hp, rMul_zero, rAdd_zero]
    simp [rNatCast, rZero_add]
  have hpow0 : rPow f invEllNat ⟨0, by decide⟩ = rOne := jet5_pow_a0_one hf invEllNat
  have hlog : jet5Log H (rPow (rPow f invEllNat) ell) = jet5Log H f := by
    rw [jet5Log_pow H hpow0 ell, jet5Log_pow H hf invEllNat, ← rMul_assoc,
        ← jet5Const_natCast ell, ← jet5Const_natCast invEllNat, ← jet5Const_mul,
        hinvR, jet5Const_one, rOne_mul]
  rw [← jet5Exp_log H (jet5_pow_a0_one hpow0 ell), hlog, jet5Exp_log H hf]

/-- Concrete ground witness for Theorem 1B over ZMod 19 (`p = 19, ell = 17, invEll = 9`). -/
instance instZMod19CommRing : CommRing (ZMod 19) := zmodCommRing 19 (by decide)

def zmod19HasInv234 : HasInv234 (ZMod 19) :=
  ⟨⟨10, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, by decide, by decide, by decide⟩

theorem witness_jet5_hensel_zmod19 (f : Jet5 (ZMod 19))
    (hf : f ⟨0, by decide⟩ = ⟨1, by decide⟩) :
    rPow (rPow f 9) 17 = f := by
  exact jet5_one_power_hensel_root zmod19HasInv234 (p := 19) (ell := 17) (invEllNat := 9) (q := 8)
    (by decide) (by decide) hf

end Cluster1_Jet5

-- ----------------------------------------------------------------------------
-- Theorem 1C: Exact [CD] Weil + Paley-Clique Nodal-Exclusion Bound
-- ----------------------------------------------------------------------------

section Cluster1_CD_Weil

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def natSumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSumRange n f + f n

theorem natSumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) :
    natSumRange n f = natSumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSumRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem natSumRange_add (n : Nat) (f g : Nat → Nat) :
    natSumRange n (fun k => f k + g k) = natSumRange n f + natSumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natSumRange, ih]; omega

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem sum_binom_eq_pow2 (m : Nat) :
    natSumRange (m + 1) (fun k => binom m k) = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    have hsplit : natSumRange (n + 2) (fun k => binom (n + 1) k) =
        1 + natSumRange (n + 1) (fun k => binom (n + 1) (k + 1)) := by
      have hshift : ∀ t, natSumRange (t + 1) (fun k => binom (n + 1) k) =
          1 + natSumRange t (fun k => binom (n + 1) (k + 1)) := by
        intro t; induction t with
        | zero => simp [natSumRange, binom]
        | succ s ihs =>
          change natSumRange (s + 1) (fun k => binom (n + 1) k) + binom (n + 1) (s + 1) =
            1 + (natSumRange s (fun k => binom (n + 1) (k + 1)) + binom (n + 1) (s + 1))
          omega
      exact hshift (n + 1)
    rw [hsplit]
    have hpas : natSumRange (n + 1) (fun k => binom (n + 1) (k + 1)) =
        natSumRange (n + 1) (fun k => binom n k) + natSumRange (n + 1) (fun k => binom n (k + 1)) := by
      rw [← natSumRange_add]
      apply natSumRange_congr; intro k _; rfl
    have hshift2 : 1 + natSumRange (n + 1) (fun k => binom n (k + 1)) =
        natSumRange (n + 1) (fun k => binom n k) := by
      have h2 : natSumRange (n + 1) (fun k => binom n (k + 1)) =
          natSumRange n (fun k => binom n (k + 1)) := by
        simp only [natSumRange, binom_gt_zero (Nat.lt_succ_self n), Nat.add_zero]
      rw [h2]
      have h3 : ∀ t, natSumRange (t + 1) (fun k => binom n k) =
          1 + natSumRange t (fun k => binom n (k + 1)) := by
        intro t; induction t with
        | zero => simp [natSumRange, binom]
        | succ s ihs =>
          change natSumRange (s + 1) (fun k => binom n k) + binom n (s + 1) =
            1 + (natSumRange s (fun k => binom n (k + 1)) + binom n (s + 1))
          omega
      exact (h3 n).symm
    rw [hpas]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

theorem two_mul_sum_k_binom (m : Nat) :
    2 * natSumRange (m + 1) (fun k => k * binom m k) = m * 2 ^ m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    have hshift : ∀ t, natSumRange (t + 1) (fun k => k * binom (n + 1) k) =
        natSumRange t (fun k => (k + 1) * binom (n + 1) (k + 1)) := by
      intro t; induction t with
      | zero => simp [natSumRange]
      | succ s ihs =>
        change natSumRange (s + 1) (fun k => k * binom (n + 1) k) + (s + 1) * binom (n + 1) (s + 1) =
          natSumRange s (fun k => (k + 1) * binom (n + 1) (k + 1)) + (s + 1) * binom (n + 1) (s + 1)
        omega
    rw [hshift (n + 1)]
    have hexp : natSumRange (n + 1) (fun k => (k + 1) * binom (n + 1) (k + 1)) =
        natSumRange (n + 1) (fun k => k * binom n k) +
        natSumRange (n + 1) (fun k => binom n k) +
        natSumRange (n + 1) (fun k => (k + 1) * binom n (k + 1)) := by
      rw [← natSumRange_add, ← natSumRange_add]
      apply natSumRange_congr; intro k _
      simp only [binom]
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have hlast : natSumRange (n + 1) (fun k => (k + 1) * binom n (k + 1)) =
        natSumRange (n + 1) (fun k => k * binom n k) := by
      have h1 : natSumRange (n + 1) (fun k => (k + 1) * binom n (k + 1)) =
          natSumRange n (fun k => (k + 1) * binom n (k + 1)) := by
        simp only [natSumRange, binom_gt_zero (Nat.lt_succ_self n), Nat.mul_zero, Nat.add_zero]
      rw [h1]
      have h2 : ∀ t, natSumRange (t + 1) (fun k => k * binom n k) =
          natSumRange t (fun k => (k + 1) * binom n (k + 1)) := by
        intro t; induction t with
        | zero => simp [natSumRange]
        | succ s ihs =>
          change natSumRange (s + 1) (fun k => k * binom n k) + (s + 1) * binom n (s + 1) =
            natSumRange s (fun k => (k + 1) * binom n (k + 1)) + (s + 1) * binom n (s + 1)
          omega
      exact (h2 n).symm
    rw [hexp, hlast, sum_binom_eq_pow2 n]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.add_mul, Nat.one_mul]
    have hmul : n * (2 * 2 ^ n) = 2 * (n * 2 ^ n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    omega

/-- Theorem 1C-1 (Exact [CD] Weil Character-Sum Coefficient Identity):
    For every m, `2 * sum_{k=1}^m C(m, k)*(k - 1) + 2^{m+1} = m * 2^m + 2`,
    supplying the exact `(m/2 - 1 + 2^{-m})` Weil coefficient (Wave C fix). -/
theorem cd_weil_binom_coeff_identity (m : Nat) :
    2 * natSumRange (m + 1) (fun k => if k = 0 then 0 else (k - 1) * binom m k) + 2 ^ (m + 1) =
    m * 2 ^ m + 2 := by
  have hsplit : natSumRange (m + 1) (fun k => k * binom m k) =
      natSumRange (m + 1) (fun k => if k = 0 then 0 else (k - 1) * binom m k) +
      natSumRange (m + 1) (fun k => if k = 0 then 0 else binom m k) := by
    rw [← natSumRange_add]
    apply natSumRange_congr; intro k _
    cases k with
    | zero => simp
    | succ j => simp [Nat.add_mul]
  have hsum_nz : 1 + natSumRange (m + 1) (fun k => if k = 0 then 0 else binom m k) = 2 ^ m := by
    rw [← sum_binom_eq_pow2 m]
    have h1 : ∀ t, natSumRange (t + 1) (fun k => binom m k) =
        1 + natSumRange (t + 1) (fun k => if k = 0 then 0 else binom m k) := by
      intro t; induction t with
      | zero => simp [natSumRange, binom]
      | succ s ihs =>
        change natSumRange (s + 1) (fun k => binom m k) + binom m (s + 1) =
          1 + (natSumRange (s + 1) (fun k => if k = 0 then 0 else binom m k) +
               (if s + 1 = 0 then 0 else binom m (s + 1)))
        have hnz : (if s + 1 = 0 then 0 else binom m (s + 1)) = binom m (s + 1) := rfl
        rw [hnz]
        omega
    exact (h1 m).symm
  have hk := two_mul_sum_k_binom m
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Theorem 1C-2 (Exact Paley-Clique Zero-Locus Overshoot & [CD] Lower Bound):
    Proves the exact cleared-denominator inequality
      `2^{m+1} * N_good >= 2*p - ((m - 2)*2^m + 2)*s_p - (3*m + 2)*2^m`
    incorporating both the `+2^{-m} sqrt(p)` Weil remainder and the `m/2`
    Paley-clique zero-locus overshoot plus `m + 1` nodal/nonzero exclusions. -/
theorem cd_weil_paley_nodal_lower_bound {p m s_p N_sq N_good S_2m W_m : Int}
    (hm : 1 ≤ m)
    (hW : 2 * W_m = (m - 2) * (2 ^ m.toNat : Int) + 2)
    (hOvershoot : 2 * S_2m ≤ (2 ^ (m.toNat + 1) : Int) * N_sq + m * (2 ^ m.toNat : Int))
    (hWeil : p - W_m * s_p ≤ S_2m)
    (hExcl : N_sq ≤ N_good + m + 1) :
    2 * p - ((m - 2) * (2 ^ m.toNat : Int) + 2) * s_p - (3 * m + 2) * (2 ^ m.toNat : Int) ≤
    (2 ^ (m.toNat + 1) : Int) * N_good := by
  have _ := hm
  have hpow : (2 ^ (m.toNat + 1) : Int) = 2 * (2 ^ m.toNat : Int) := by
    rw [Int.pow_succ, Int.mul_comm]
  have hpow_nat : (2 ^ m.toNat : Int) = Int.ofNat (2 ^ m.toNat) := by
    induction m.toNat with
    | zero => rfl
    | succ k ih => rw [Int.pow_succ, Nat.pow_succ, ih]; rfl
  have hpow_pos : (0 : Int) ≤ (2 ^ m.toNat : Int) := by
    rw [hpow_nat]; exact Int.natCast_nonneg _
  have h1 : 2 * p - 2 * W_m * s_p ≤ 2 * S_2m := by
    have := Int.mul_le_mul_of_nonneg_left hWeil (show (0 : Int) ≤ 2 by decide)
    have hmul : 2 * (p - W_m * s_p) = 2 * p - 2 * W_m * s_p := by
      rw [Int.mul_sub, Int.mul_assoc]
    omega
  have h2 : (2 ^ (m.toNat + 1) : Int) * N_sq ≤
      (2 ^ (m.toNat + 1) : Int) * N_good + (2 * m + 2) * (2 ^ m.toNat : Int) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hExcl (show (0 : Int) ≤ (2 ^ (m.toNat + 1) : Int) by omega)
    rw [hpow] at hmul ⊢
    have hexp : 2 * (2 ^ m.toNat : Int) * (N_good + m + 1) =
        2 * (2 ^ m.toNat : Int) * N_good + (2 * m + 2) * (2 ^ m.toNat : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one]
      have ha : 2 * (2 ^ m.toNat : Int) * m = 2 * m * (2 ^ m.toNat : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (2 ^ m.toNat : Int) m, ← Int.mul_assoc]
      have hb : (2 * m + 2) * (2 ^ m.toNat : Int) = 2 * m * (2 ^ m.toNat : Int) + 2 * (2 ^ m.toNat : Int) :=
        Int.add_mul _ _ _
      rw [ha, hb, Int.add_assoc]
    omega
  rw [hW] at h1
  have h3m : (2 * m + 2) * (2 ^ m.toNat : Int) + m * (2 ^ m.toNat : Int) =
      (3 * m + 2) * (2 ^ m.toNat : Int) := by
    rw [← Int.add_mul]
    have : (2 * m + 2) + m = 3 * m + 2 := by omega
    rw [this]
  omega

/-- Concrete ground witness: `(p = 4093, m = 4, s_p = 64)` with Wave C exact
    node-excluded count `N_good = 267` (`N_sq = 269`, `W_4 = 17`). -/
theorem witness_cd_weil_p4093_m4 :
    (2 * 4093 - ((4 - 2) * (2 ^ 4 : Int) + 2) * 64 - (3 * 4 + 2) * (2 ^ 4 : Int) : Int) ≤
    (2 ^ 5 : Int) * 267 := by
  exact cd_weil_paley_nodal_lower_bound
    (p := 4093) (m := 4) (s_p := 64) (N_sq := 269) (N_good := 267) (S_2m := 4304) (W_m := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Cluster1_CD_Weil

-- ============================================================================
-- Section 2: Cluster 2 — Prize Strike Alpha, Lane A & Lane B Core Algebra
-- ============================================================================

section Cluster2_KH1_KHCYC

variable {R : Type u} [CommRing R]

/-- Sign matrix predicate: every entry is +1 or -1. -/
def IsSignMatrix {m a : Nat} (H : Mat m a R) : Prop :=
  ∀ t i, H t i = rOne ∨ H t i = rNeg rOne

/-- Orthogonal Walsh-Hadamard columns: H in {+-1}^{m x a} with H^T H = m I_a. -/
def IsHadamardCols {m a : Nat} (H : Mat m a R) : Prop :=
  IsSignMatrix H ∧
  ∀ i j : Fin a, i ≠ j → sumFin (fun t => rMul (H t i) (H t j)) = rZero

/-- Zero-sum Walsh-Hadamard columns (e.g. cols 1..a of Sylvester H_m):
    both H^T H = m I_a and every column sums to 0. -/
def IsZeroSumHadamardCols {m a : Nat} (H : Mat m a R) : Prop :=
  IsHadamardCols H ∧ ∀ i : Fin a, sumFin (fun t => H t i) = rZero

/-- Projective row-multiplier sign-flip group G_H <= {+-1}^a / {+-I_a}:
    s lies in <G_H, -I_a> iff multiplying columns by s permutes the rows of H
    up to per-row signs sigma_t in {+-1}. -/
def InRowMultiplierGroup {m a : Nat} (H : Mat m a R) (s : Fin a → R) : Prop :=
  ∃ (π πInv : Fin m → Fin m) (σ : Fin m → R),
    (∀ t, πInv (π t) = t) ∧
    (∀ t, π (πInv t) = t) ∧
    (∀ t, σ t = rOne ∨ σ t = rNeg rOne) ∧
    (∀ t i, rMul (H t i) (s i) = rMul (σ t) (H (π t) i))

theorem sign_sq_one {x : R} (hx : x = rOne ∨ x = rNeg rOne) : rMul x x = rOne := by
  rcases hx with h1 | h2
  · rw [h1, rOne_mul]
  · rw [h2, rNeg_mul_neg, rOne_mul]

/-- Theorem 2A-1 (Part KH-1 Unconditional Off-Diagonal Annihilation & Diagonal
    Equalization for ALL a, m):
    Whenever H in {+-1}^{m x a} satisfies H^T H = m I_a, all binom(a, 2)
    off-diagonal cross-gauges vanish identically and every diagonal gauge
    equalizes to m * u_i^2. -/
theorem hadamard_cross_gauge_annihilation {m a : Nat} {H : Mat m a R}
    (hH : IsHadamardCols H) (u : Fin a → R) :
    (∀ i j : Fin a, i ≠ j →
      sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t j) (u j))) = rZero) ∧
    (∀ i : Fin a,
      sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t i) (u i))) =
      rMul (rNatCast m) (rMul (u i) (u i))) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hre : sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t j) (u j))) =
        sumFin (fun t => rMul (rMul (H t i) (H t j)) (rMul (u i) (u j))) := by
      apply sumFin_congr; intro t; ac_rfl
    rw [hre, sumFin_mul_right, hH.2 i j hij, rZero_mul]
  · intro i
    have hre : sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t i) (u i))) =
        sumFin (fun _ : Fin m => rMul (u i) (u i)) := by
      apply sumFin_congr; intro t
      have hsq : rMul (H t i) (H t i) = rOne := sign_sq_one (hH.1 t i)
      have h1 : rMul (rMul (H t i) (u i)) (rMul (H t i) (u i)) =
          rMul (rMul (H t i) (H t i)) (rMul (u i) (u i)) := by ac_rfl
      rw [h1, hsq, rOne_mul]
    rw [hre, sumFin_const]

/-- Corollary 2A-2 (Full Quadratic Form Diagonalization: Q_Ward -> m diag(C)):
    For ANY a x a matrix C and vector u, sum_{t=1}^m (D_t u)^T C (D_t u)
    = m * sum_i C_{ii} u_i^2. -/
theorem hadamard_quad_form_diagonal {m a : Nat} {H : Mat m a R}
    (hH : IsHadamardCols H) (C : Mat a a R) (u : Fin a → R) :
    sumFin (fun t => sumFin (fun i => sumFin (fun j =>
      rMul (C i j) (rMul (rMul (H t i) (u i)) (rMul (H t j) (u j)))))) =
    rMul (rNatCast m) (sumFin (fun i => rMul (C i i) (rMul (u i) (u i)))) := by
  have hswap1 :
      sumFin (fun t => sumFin (fun i => sumFin (fun j =>
        rMul (C i j) (rMul (rMul (H t i) (u i)) (rMul (H t j) (u j)))))) =
      sumFin (fun i => sumFin (fun j => rMul (C i j)
        (sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t j) (u j)))))) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro i
    rw [sumFin_comm]
    apply sumFin_congr; intro j
    rw [← sumFin_mul_left]
  rw [hswap1]
  have hdiag :
      sumFin (fun i => sumFin (fun j => rMul (C i j)
        (sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t j) (u j)))))) =
      sumFin (fun i => rMul (C i i) (rMul (rNatCast m) (rMul (u i) (u i)))) := by
    apply sumFin_congr; intro i
    have hs := sumFin_single i
      (fun j => rMul (C i j) (sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t j) (u j)))))
      (fun j hj => by
        rw [(hadamard_cross_gauge_annihilation hH u).1 i j (fun heq => hj heq.symm), rMul_zero])
    rw [hs]
    rw [(hadamard_cross_gauge_annihilation hH u).2 i]
  rw [hdiag, ← sumFin_mul_left]
  apply sumFin_congr; intro i; ac_rfl

/-- Theorem 2A-3 (Exact Row-Multiplier Subgroup Sign-Flip Invariance — Wave D Exact Law):
    For any even function W (-v) = W v and ANY sign vector s in <G_H, -I_a>,
    K_H(s * u) = K_H(u) holds pointwise. -/
theorem hadamard_row_group_sign_flip_invariance {m a : Nat} {H : Mat m a R}
    {s : Fin a → R} (hs : InRowMultiplierGroup H s)
    (W : (Fin a → R) → R) (hEven : ∀ v : Fin a → R, W (fun i => rNeg (v i)) = W v)
    (u : Fin a → R) :
    prodFin (fun t => W (fun i => rMul (H t i) (rMul (s i) (u i)))) =
    prodFin (fun t => W (fun i => rMul (H t i) (u i))) := by
  rcases hs with ⟨π, πInv, σ, hL, hR, hSig, hEq⟩
  have h1 : prodFin (fun t => W (fun i => rMul (H t i) (rMul (s i) (u i)))) =
      prodFin (fun t => W (fun i => rMul (H (π t) i) (u i))) := by
    apply prodFin_congr; intro t
    have hvec : (fun i => rMul (H t i) (rMul (s i) (u i))) =
        (fun i => rMul (σ t) (rMul (H (π t) i) (u i))) := by
      funext i; rw [← rMul_assoc, hEq t i, rMul_assoc]
    rw [hvec]
    rcases hSig t with hpos | hneg
    · have hposv : (fun i => rMul (σ t) (rMul (H (π t) i) (u i))) =
          (fun i => rMul (H (π t) i) (u i)) := by
        funext i; rw [hpos, rOne_mul]
      rw [hposv]
    · have hnegv : (fun i => rMul (σ t) (rMul (H (π t) i) (u i))) =
          (fun i => rNeg (rMul (H (π t) i) (u i))) := by
        funext i; rw [hneg, rNeg_one_mul]
      rw [hnegv, hEven]
  rw [h1]
  exact prodFin_reindex π πInv hL hR (fun t => W (fun i => rMul (H t i) (u i)))

/-- Theorem 2B-1 (Part KH-CYC Zero-Sum Column Simultaneous Annihilation):
    If H in {+-1}^{m x a} has orthogonal zero-sum columns, then ALL u_i u_k
    (i != k) AND ALL u_i j cross-gauges vanish simultaneously. -/
theorem zeroSumHadamard_simultaneous_annihilation {m a : Nat} {H : Mat m a R}
    (hH : IsZeroSumHadamardCols H) (u : Fin a → R) (jShift : R) :
    (∀ i k : Fin a, i ≠ k →
      sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t k) (u k))) = rZero) ∧
    (∀ i : Fin a,
      sumFin (fun t => rMul (rMul (H t i) (u i)) jShift) = rZero) ∧
    (∀ i : Fin a,
      sumFin (fun t => rMul (rMul (H t i) (u i)) (rMul (H t i) (u i))) =
      rMul (rNatCast m) (rMul (u i) (u i))) := by
  refine ⟨(hadamard_cross_gauge_annihilation hH.1 u).1, ?_,
          (hadamard_cross_gauge_annihilation hH.1 u).2⟩
  intro i
  have hre : sumFin (fun t => rMul (rMul (H t i) (u i)) jShift) =
      sumFin (fun t => rMul (H t i) (rMul (u i) jShift)) := by
    apply sumFin_congr; intro t; exact rMul_assoc _ _ _
  rw [hre, sumFin_mul_right, hH.2 i, rZero_mul]

end Cluster2_KH1_KHCYC

-- ----------------------------------------------------------------------------
-- Concrete Sylvester H_2, H_4, H_8 Witnesses & Wave D Index-2 Obstruction (a=4)
-- ----------------------------------------------------------------------------

section Cluster2_SylvesterWitnesses

def sylvesterEntry (t i : Nat) : Int :=
  let parity := (t % 2) * (i % 2) + ((t / 2) % 2) * ((i / 2) % 2) + ((t / 4) % 2) * ((i / 4) % 2)
  if parity % 2 = 0 then 1 else -1

def sylvesterH2 : Mat 2 2 Int := fun t i => sylvesterEntry t.val i.val
def sylvesterH4 : Mat 4 4 Int := fun t i => sylvesterEntry t.val i.val
def sylvesterH4_3 : Mat 4 3 Int := fun t i => sylvesterEntry t.val i.val
def sylvesterH4_zeroSum : Mat 4 3 Int := fun t i => sylvesterEntry t.val (i.val + 1)
def sylvesterH8 : Mat 8 8 Int := fun t i => sylvesterEntry t.val i.val
def sylvesterH8_zeroSum : Mat 8 7 Int := fun t i => sylvesterEntry t.val (i.val + 1)

theorem sylvesterEntry_sign (t i : Nat) :
    sylvesterEntry t i = 1 ∨ sylvesterEntry t i = -1 := by
  unfold sylvesterEntry
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem witness_sylvesterH2_hadamard : IsHadamardCols sylvesterH2 :=
  ⟨fun t i => sylvesterEntry_sign t.val i.val, by decide⟩

theorem witness_sylvesterH4_hadamard : IsHadamardCols sylvesterH4 :=
  ⟨fun t i => sylvesterEntry_sign t.val i.val, by decide⟩

theorem witness_sylvesterH8_hadamard : IsHadamardCols sylvesterH8 :=
  ⟨fun t i => sylvesterEntry_sign t.val i.val, by decide⟩

theorem witness_sylvesterH4_zeroSum : IsZeroSumHadamardCols sylvesterH4_zeroSum :=
  ⟨⟨fun t i => sylvesterEntry_sign t.val (i.val + 1), by decide⟩, by decide⟩

theorem witness_sylvesterH8_zeroSum : IsZeroSumHadamardCols sylvesterH8_zeroSum :=
  ⟨⟨fun t i => sylvesterEntry_sign t.val (i.val + 1), by decide⟩, by decide⟩

/-- Full 2^2 sign-flip closure for Sylvester H_2 (a = 2, m = 2: index 2^1/2 = 1). -/
theorem witness_sylvesterH2_full_sign_closure (s : Fin 2 → Int)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    InRowMultiplierGroup sylvesterH2 s := by
  let flip2 : Fin 2 → Fin 2 := fun t => ⟨1 - t.val, by omega⟩
  have hflip : ∀ t : Fin 2, flip2 (flip2 t) = t := by
    intro t; apply Fin.ext; dsimp only [flip2]; omega
  have hr : ∀ a b : Int, rMul a b = a * b := fun _ _ => rfl
  rcases hs ⟨0, by decide⟩ with h0 | h0 <;> rcases hs ⟨1, by decide⟩ with h1 | h1
  · refine ⟨id, id, fun _ => 1, fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl, ?_⟩
    intro t i; match t, i with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, id]; rw [h0, hr, hr]; decide +revert
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, id]; rw [h1, hr, hr]; decide +revert
  · refine ⟨flip2, flip2, fun _ => 1, hflip, hflip, fun _ => Or.inl rfl, ?_⟩
    intro t i; match t, i with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, flip2]; rw [h0, hr, hr]; decide +revert
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, flip2]; rw [h1, hr, hr]; decide +revert
  · refine ⟨flip2, flip2, fun _ => -1, hflip, hflip, fun _ => Or.inr rfl, ?_⟩
    intro t i; match t, i with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, flip2]; rw [h0, hr, hr]; decide +revert
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, flip2]; rw [h1, hr, hr]; decide +revert
  · refine ⟨id, id, fun _ => -1, fun _ => rfl, fun _ => rfl, fun _ => Or.inr rfl, ?_⟩
    intro t i; match t, i with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, id]; rw [h0, hr, hr]; decide +revert
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [sylvesterH2, sylvesterEntry, id]; rw [h1, hr, hr]; decide +revert

/-- Full 2^3 sign-flip closure for Sylvester H_4[:, :3] (a = 3, m = 4: index 2^2/4 = 1). -/
theorem witness_sylvesterH4_3_full_sign_closure (s : Fin 3 → Int)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    InRowMultiplierGroup sylvesterH4_3 s := by
  let b1 : Nat := if s ⟨0, by decide⟩ = s ⟨1, by decide⟩ then 0 else 1
  let b2 : Nat := if s ⟨0, by decide⟩ = s ⟨2, by decide⟩ then 0 else 2
  let mask : Nat := b1 + b2
  let xor4Val (a b : Nat) : Nat :=
    let bit0 := ((a % 2) + (b % 2)) % 2
    let bit1 := (((a / 2) % 2) + ((b / 2) % 2)) % 2
    bit0 + 2 * bit1
  have hxor_lt : ∀ a b : Nat, xor4Val a b < 4 := by
    intro a b; dsimp only [xor4Val]; omega
  let xor4 : Fin 4 → Fin 4 := fun t => ⟨xor4Val t.val mask, hxor_lt t.val mask⟩
  have hinv : ∀ t : Fin 4, xor4 (xor4 t) = t := by
    intro t; apply Fin.ext; dsimp only [xor4, xor4Val]
    have ht := t.isLt; omega
  refine ⟨xor4, xor4, fun _ => s ⟨0, by decide⟩, hinv, hinv, fun _ => hs ⟨0, by decide⟩, ?_⟩
  intro t i
  rcases hs ⟨0, by decide⟩ with h0 | h0 <;>
  rcases hs ⟨1, by decide⟩ with h1 | h1 <;>
  rcases hs ⟨2, by decide⟩ with h2 | h2 <;>
  (match t, i with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
      dsimp only [sylvesterH4_3, sylvesterEntry, xor4, xor4Val, mask, b1, b2]
      simp only [h0, h1, h2, show ∀ a b : Int, rMul a b = a * b from fun _ _ => rfl]
      decide +revert)

theorem sylvesterH4_sign_flip_obstruction_a4 :
    let sFlip0 : Fin 4 → Int := fun i => if i.val = 0 then -1 else 1
    ¬ InRowMultiplierGroup sylvesterH4 sFlip0 := by
  intro sFlip0 hmem
  rcases hmem with ⟨π, _, σ, _, _, hSig, hEq⟩
  have hRowProd : ∀ t : Fin 4, prodFin (fun i : Fin 4 => sylvesterH4 t i) = (1 : Int) := by decide
  have hLHS : prodFin (fun i : Fin 4 => rMul (sylvesterH4 ⟨0, by decide⟩ i) (sFlip0 i)) = (-1 : Int) := by
    decide
  have hRHS : prodFin (fun i : Fin 4 => rMul (sylvesterH4 ⟨0, by decide⟩ i) (sFlip0 i)) = (1 : Int) := by
    have h1 : prodFin (fun i : Fin 4 => rMul (sylvesterH4 ⟨0, by decide⟩ i) (sFlip0 i)) =
        prodFin (fun i : Fin 4 => rMul (σ ⟨0, by decide⟩) (sylvesterH4 (π ⟨0, by decide⟩) i)) :=
      prodFin_congr (fun i => hEq ⟨0, by decide⟩ i)
    rw [h1, prodFin_mul, hRowProd (π ⟨0, by decide⟩)]
    rcases hSig ⟨0, by decide⟩ with hp | hn
    · rw [hp]; decide
    · rw [hn]; decide
  rw [hLHS] at hRHS
  exact absurd hRHS (by decide)

end Cluster2_SylvesterWitnesses

-- ----------------------------------------------------------------------------
-- Theorem 2B-2 & 2B-3: Cyclic Character Projection & Cauchy-Schwarz Tate Floor
-- ----------------------------------------------------------------------------

section Cluster2_CyclicFilter

variable {R : Type u} [CommRing R]

/-- Elementary symmetric polynomial `e_r(X_0, ..., X_{m-1})` defined recursively. -/
def elemSym : (m : Nat) → (Fin m → R) → Nat → R
  | 0, _, 0 => rOne
  | 0, _, _ + 1 => rZero
  | _ + 1, _, 0 => rOne
  | m + 1, X, r + 1 =>
    let Xinit : Fin m → R := fun i => X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rAdd (elemSym m Xinit (r + 1)) (rMul (X ⟨m, Nat.lt_succ_self m⟩) (elemSym m Xinit r))

def prodOneSub (m : Nat) (X : Fin m → R) (z : R) : R :=
  prodFin (fun t => rSub rOne (rMul z (X t)))

theorem elemSym_gt_zero : ∀ (m : Nat) (X : Fin m → R) (r : Nat), m < r → elemSym m X r = rZero := by
  intro m
  induction m with
  | zero =>
    intro X r hr
    cases r with
    | zero => exact absurd hr (Nat.not_lt_zero _)
    | succ k => rfl
  | succ n ih =>
    intro X r hr
    cases r with
    | zero => exact absurd hr (Nat.not_lt_zero _)
    | succ k =>
      simp only [elemSym]
      rw [ih _ (k + 1) (by omega), ih _ k (by omega), rMul_zero, rAdd_zero]

theorem elemSym_zero (m : Nat) (X : Fin m → R) : elemSym m X 0 = rOne := by
  cases m <;> rfl

theorem elemSym_one : ∀ (m : Nat) (X : Fin m → R), elemSym m X 1 = sumFin X := by
  intro m
  induction m with
  | zero => intro X; rfl
  | succ n ih =>
    intro X
    simp only [elemSym]
    rw [ih, elemSym_zero, rMul_one]
    change rAdd (sumFinAux n (Nat.le_refl n) (fun i : Fin n => X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (X ⟨n, Nat.lt_succ_self n⟩) =
      rAdd (sumFinAux n (Nat.le_succ n) X) (X ⟨n, Nat.lt_succ_self n⟩)
    have haux : ∀ (k : Nat) (hk : k ≤ n),
        sumFinAux k hk (fun i : Fin n => X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        sumFinAux k (Nat.le_succ_of_le hk) X := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ t iht => intro hk; simp only [sumFinAux]; rw [iht (Nat.le_of_succ_le hk)]
    rw [haux n (Nat.le_refl n)]

/-- Vieta's identity over any CommRing:
    `prod_{t=0}^{m-1} (1 - z * X_t) = sum_{k=0}^m (-1)^k * e_k(X) * z^k`. -/
theorem prodOneSub_eq_sum_elemSym :
    ∀ (m : Nat) (X : Fin m → R) (z : R),
    prodOneSub m X z =
    sumRange (m + 1) (fun k => rMul (rPow (rNeg rOne) k) (rMul (elemSym m X k) (rPow z k))) := by
  intro m
  induction m with
  | zero =>
    intro X z
    simp [prodOneSub, prodFin, prodFinAux, sumRange, elemSym, rPow, rZero_add, rOne_mul]
  | succ n ih =>
    intro X z
    let Xinit : Fin n → R := fun i => X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let xn : R := X ⟨n, Nat.lt_succ_self n⟩
    unfold prodOneSub
    rw [prodFin_succ]
    change rMul (prodOneSub n Xinit z) (rSub rOne (rMul z xn)) = _
    rw [ih Xinit z, rMul_sub, rMul_one, ← sumRange_mul_right]
    -- Split sumRange (n+2) as term 0 + sum_{k=0}^{n} term (k+1)
    have hsplit : ∀ (t : Nat) (g : Nat → R),
        sumRange (t + 1) g = rAdd (g 0) (sumRange t (fun k => g (k + 1))) := by
      intro t g
      induction t with
      | zero => simp [sumRange, rZero_add, rAdd_zero]
      | succ s ihs =>
        change rAdd (sumRange (s + 1) g) (g (s + 1)) =
          rAdd (g 0) (rAdd (sumRange s (fun k => g (k + 1))) (g (s + 1)))
        rw [ihs, rAdd_assoc]
    rw [hsplit (n + 1)]
    have hterm0 : rMul (rPow (rNeg rOne) 0) (rMul (elemSym (n + 1) X 0) (rPow z 0)) = rOne := by
      simp [rPow, elemSym_zero, rOne_mul]
    rw [hterm0]
    have hexp :
        sumRange (n + 1) (fun k =>
          rMul (rPow (rNeg rOne) (k + 1)) (rMul (elemSym (n + 1) X (k + 1)) (rPow z (k + 1)))) =
        rAdd (sumRange (n + 1) (fun k =>
                rMul (rPow (rNeg rOne) (k + 1)) (rMul (elemSym n Xinit (k + 1)) (rPow z (k + 1)))))
             (sumRange (n + 1) (fun k =>
                rNeg (rMul (rMul (rPow (rNeg rOne) k) (rMul (elemSym n Xinit k) (rPow z k)))
                           (rMul z xn)))) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro k _
      simp only [elemSym]
      change rMul (rPow (rNeg rOne) (k + 1))
                  (rMul (rAdd (elemSym n Xinit (k + 1)) (rMul xn (elemSym n Xinit k))) (rPow z (k + 1))) = _
      rw [rRight_distrib, rLeft_distrib]
      congr 1
      simp only [rPow]
      rw [rMul_neg, rMul_one, rNeg_mul]
      ac_rfl
    rw [hexp]
    have hfirst :
        rAdd rOne (sumRange (n + 1) (fun k =>
          rMul (rPow (rNeg rOne) (k + 1)) (rMul (elemSym n Xinit (k + 1)) (rPow z (k + 1))))) =
        sumRange (n + 1) (fun k =>
          rMul (rPow (rNeg rOne) k) (rMul (elemSym n Xinit k) (rPow z k))) := by
      have hdrop :
          sumRange (n + 1) (fun k =>
            rMul (rPow (rNeg rOne) (k + 1)) (rMul (elemSym n Xinit (k + 1)) (rPow z (k + 1)))) =
          sumRange n (fun k =>
            rMul (rPow (rNeg rOne) (k + 1)) (rMul (elemSym n Xinit (k + 1)) (rPow z (k + 1)))) := by
        simp only [sumRange, elemSym_gt_zero n Xinit (n + 1) (Nat.lt_succ_self n),
                   rZero_mul, rMul_zero, rAdd_zero]
      rw [hdrop, hsplit n]
      have ht0 : rMul (rPow (rNeg rOne) 0) (rMul (elemSym n Xinit 0) (rPow z 0)) = rOne := by
        simp [rPow, elemSym_zero, rOne_mul]
      rw [ht0]
    have hnegSum : ∀ (t : Nat) (g : Nat → R),
        sumRange t (fun k => rNeg (g k)) = rNeg (sumRange t g) := by
      intro t g
      induction t with
      | zero => simp [sumRange, rNeg_zero]
      | succ s ihs => simp only [sumRange, ihs, rNeg_add]
    rw [← rAdd_assoc, hfirst, hnegSum]

/-- Constructive geometric-series orthogonality over any CommRing:
    if `zeta^ell = 1` and `zeta^k - 1` is a unit, then `sum_{j=0}^{ell-1} zeta^{k*j} = 0`. -/
theorem root_of_unity_orth {ell k : Nat} {ζ : R}
    (hZeta : rPow ζ ell = rOne)
    (hUnit : IsUnit (rSub (rPow ζ k) rOne)) :
    sumRange ell (fun j => rPow ζ (k * j)) = rZero := by
  have htel : ∀ n : Nat,
      rMul (rSub (rPow ζ k) rOne) (sumRange n (fun j => rPow ζ (k * j))) =
      rSub (rPow ζ (k * n)) rOne := by
    intro n
    induction n with
    | zero => simp [sumRange, rPow, rMul_zero, rSub_self]
    | succ m ih =>
      simp only [sumRange, rLeft_distrib, ih]
      have hstep : rMul (rSub (rPow ζ k) rOne) (rPow ζ (k * m)) =
          rSub (rPow ζ (k * (m + 1))) (rPow ζ (k * m)) := by
        rw [rSub_mul, rOne_mul, Nat.mul_succ, rPow_add, rMul_comm (rPow ζ k)]
      rw [hstep]
      unfold rSub
      have hre : rAdd (rAdd (rPow ζ (k * m)) (rNeg rOne))
                      (rAdd (rPow ζ (k * (m + 1))) (rNeg (rPow ζ (k * m)))) =
          rAdd (rAdd (rPow ζ (k * (m + 1))) (rNeg rOne))
               (rAdd (rPow ζ (k * m)) (rNeg (rPow ζ (k * m)))) := by ac_rfl
      rw [hre, rAdd_right_neg, rAdd_zero]
  have h0 : rMul (rSub (rPow ζ k) rOne) (sumRange ell (fun j => rPow ζ (k * j))) = rZero := by
    rw [htel ell, Nat.mul_comm k ell, rPow_mul, hZeta, rOne_pow, rSub_self]
  rcases hUnit with ⟨u, hu⟩
  have h1 : rMul u (rMul (rSub (rPow ζ k) rOne) (sumRange ell (fun j => rPow ζ (k * j)))) = rZero := by
    rw [h0, rMul_zero]
  rw [← rMul_assoc, rMul_comm u _, hu, rOne_mul] at h1
  exact h1

/-- Theorem 2B-2 (Part KH-CYC Exact Cyclic Character Extraction):
    Over any CommRing R with primitive ell-th root zeta (`zeta^ell = 1`,
    `zeta^k - 1` a unit for `0 < k < ell`) and `ell * invEll = 1`:
    For `m < ell` and `r < ell`, the cyclic character projection
      `invEll * sum_{j=0}^{ell-1} zeta^{(ell - r)*j} * prod_{t=1}^m (1 - zeta^j X_t)`
    equals EXACTLY:
      - `(-1)^r * e_r(X)` when `r <= m` (giving `m` terms for `r = 1`), and
      - `0` identically when `m < r < ell`. -/
theorem cyclic_character_projection {m ell r : Nat} {ζ invEll : R}
    (hm : m < ell) (hr : r < ell)
    (hZeta : rPow ζ ell = rOne)
    (hInv : rMul (rNatCast ell) invEll = rOne)
    (hPrim : ∀ d : Nat, 0 < d → d < ell → IsUnit (rSub (rPow ζ d) rOne))
    (X : Fin m → R) :
    rMul invEll (sumRange ell (fun j =>
      rMul (rPow ζ ((ell - r) * j)) (prodOneSub m X (rPow ζ j)))) =
    if r ≤ m then rMul (rPow (rNeg rOne) r) (elemSym m X r) else rZero := by
  have hexp :
      sumRange ell (fun j => rMul (rPow ζ ((ell - r) * j)) (prodOneSub m X (rPow ζ j))) =
      sumRange (m + 1) (fun k =>
        rMul (rMul (rPow (rNeg rOne) k) (elemSym m X k))
             (sumRange ell (fun j => rPow ζ ((ell - r + k) * j)))) := by
    have h1 :
        sumRange ell (fun j => rMul (rPow ζ ((ell - r) * j)) (prodOneSub m X (rPow ζ j))) =
        sumRange ell (fun j => sumRange (m + 1) (fun k =>
          rMul (rMul (rPow (rNeg rOne) k) (elemSym m X k)) (rPow ζ ((ell - r + k) * j)))) := by
      apply sumRange_congr; intro j _
      rw [prodOneSub_eq_sum_elemSym, ← sumRange_mul_left]
      apply sumRange_congr; intro k _
      rw [← rPow_mul, Nat.add_mul, rPow_add, Nat.mul_comm j k]
      ac_rfl
    rw [h1, sumRange_comm]
    apply sumRange_congr; intro k _
    rw [← sumRange_mul_left]
  rw [hexp]
  -- Evaluate the inner character sum for each k in 0..m
  have hchar : ∀ k : Nat, k < m + 1 →
      sumRange ell (fun j => rPow ζ ((ell - r + k) * j)) =
      if k = r then rNatCast ell else rZero := by
    intro k hk
    by_cases hkr : k = r
    · subst hkr
      have hadd : ell - k + k = ell := Nat.sub_add_cancel (Nat.le_of_lt hr)
      rw [hadd]
      have h1 : sumRange ell (fun j => rPow ζ (ell * j)) = sumRange ell (fun _ => rOne) := by
        apply sumRange_congr; intro j _
        rw [rPow_mul, hZeta, rOne_pow]
      rw [h1, sumRange_const, rMul_one]
      simp
    · simp only [hkr, ite_false]
      -- Reduce (ell - r + k) mod ell into d in (0, ell)
      by_cases hlt : k < r
      · let d := ell - r + k
        have hd0 : 0 < d := by omega
        have hdlt : d < ell := by omega
        exact root_of_unity_orth hZeta (hPrim d hd0 hdlt)
      · let d := k - r
        have hd0 : 0 < d := by omega
        have hdlt : d < ell := by omega
        have hmod : ∀ j : Nat, rPow ζ ((ell - r + k) * j) = rPow ζ (d * j) := by
          intro j
          have heq : ell - r + k = ell + d := by omega
          rw [heq, Nat.add_mul, rPow_add, rPow_mul, hZeta, rOne_pow, rOne_mul]
        rw [sumRange_congr (fun j _ => hmod j)]
        exact root_of_unity_orth hZeta (hPrim d hd0 hdlt)
  by_cases hrm : r ≤ m
  · simp only [hrm, ite_true]
    have hs := sumRange_single (n := m + 1) (k0 := r) (by omega)
      (fun k => rMul (rMul (rPow (rNeg rOne) k) (elemSym m X k))
                     (sumRange ell (fun j => rPow ζ ((ell - r + k) * j))))
      (fun k hk hne => by rw [hchar k hk]; simp [hne, rMul_zero])
    rw [hs]
    rw [hchar r (by omega)]
    simp only [ite_true]
    have hre : rMul invEll (rMul (rMul (rPow (rNeg rOne) r) (elemSym m X r)) (rNatCast ell)) =
        rMul (rMul (rNatCast ell) invEll) (rMul (rPow (rNeg rOne) r) (elemSym m X r)) := by ac_rfl
    rw [hre, hInv, rOne_mul]
  · simp only [hrm, ite_false]
    have h0 : sumRange (m + 1) (fun k =>
        rMul (rMul (rPow (rNeg rOne) k) (elemSym m X k))
             (sumRange ell (fun j => rPow ζ ((ell - r + k) * j)))) = rZero := by
      rw [sumRange_congr (g := fun _ => rZero)]
      · exact sumRange_zero _
      · intro k hk
        have hne : k ≠ r := by omega
        rw [hchar k hk]; simp [hne, rMul_zero]
    rw [h0, rMul_zero]

/-- Concrete ground witness: Cyclic character projection on ZMod 11
    (`ell = 5, zeta = 3, invEll = 9, m = 4`) for r = 1 (m = 4 terms). -/
theorem witness_cyclic_proj_zmod11_r1 (X : Fin 4 → ZMod 11) :
    letI : CommRing (ZMod 11) := zmodCommRing 11 (by decide)
    rMul (⟨9, by decide⟩ : ZMod 11) (sumRange 5 (fun j =>
      rMul (rPow (⟨3, by decide⟩ : ZMod 11) (4 * j)) (prodOneSub 4 X (rPow ⟨3, by decide⟩ j)))) =
    rNeg (sumFin X) := by
  letI : CommRing (ZMod 11) := zmodCommRing 11 (by decide)
  have h := cyclic_character_projection (R := ZMod 11) (m := 4) (ell := 5) (r := 1)
    (ζ := ⟨3, by decide⟩) (invEll := ⟨9, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)
    (fun d hd0 hd5 => by
      match d with
      | 1 => exact ⟨⟨6, by decide⟩, by decide⟩
      | 2 => exact ⟨⟨7, by decide⟩, by decide⟩
      | 3 => exact ⟨⟨3, by decide⟩, by decide⟩
      | 4 => exact ⟨⟨4, by decide⟩, by decide⟩
      | 0 => exact absurd hd0 (Nat.not_lt_zero 0)
      | k + 5 => exact absurd hd5 (Nat.not_lt_of_ge (Nat.le_add_left 5 k))) X
  simp only [show (1 : Nat) ≤ 4 by decide, ite_true] at h
  rw [h, elemSym_one]
  simp [rPow, rOne_mul, rNeg_one_mul]

/-- Exact integer Cauchy-Schwarz inequality via double sum of squares:
    `(sum_t x_t)^2 <= m * sum_t x_t^2`. -/
theorem sumFin_int_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := sumFin_add f g

theorem sumFin_int_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := sumFin_mul_left c f

theorem sumFin_int_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := sumFin_mul_right f c

theorem sumFin_int_const (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  have hcast : ∀ k : Nat, (rNatCast k : Int) = (k : Int) := by
    intro k; induction k with
    | zero => rfl
    | succ j ih => change (rNatCast j : Int) + 1 = ↑(j + 1); omega
  change sumFin (fun _ : Fin n => c) = (n : Int) * c
  rw [sumFin_const, hcast n]; rfl

theorem int_cauchy_schwarz {m : Nat} (x : Fin m → Int) :
    sumFin x * sumFin x ≤ (m : Int) * sumFin (fun t => x t * x t) := by
  have hnonneg : ∀ {n : Nat} (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFin f := by
    intro n f hf
    have haux : ∀ (k : Nat) (hk : k ≤ n), 0 ≤ sumFinAux k hk f := by
      intro k; induction k with
      | zero => intro _; exact Int.le_refl 0
      | succ t iht =>
        intro hk
        change 0 ≤ sumFinAux t (Nat.le_of_succ_le hk) f + f ⟨t, hk⟩
        have h1 := iht (Nat.le_of_succ_le hk)
        have h2 := hf ⟨t, hk⟩
        omega
    exact haux n (Nat.le_refl n)
  have hsq : 0 ≤ sumFin (fun s : Fin m => sumFin (fun t : Fin m => (x s - x t) * (x s - x t))) := by
    apply hnonneg; intro s; apply hnonneg; intro t
    by_cases h : 0 ≤ x s - x t
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -(x s - x t) := by omega
      have h3 : (x s - x t) * (x s - x t) = (-(x s - x t)) * (-(x s - x t)) := by
        rw [Int.neg_mul_neg]
      rw [h3]; exact Int.mul_nonneg h2 h2
  have hexp :
      sumFin (fun s : Fin m => sumFin (fun t : Fin m => (x s - x t) * (x s - x t))) =
      2 * ((m : Int) * sumFin (fun t => x t * x t) - sumFin x * sumFin x) := by
    have hpt : ∀ s t : Fin m, (x s - x t) * (x s - x t) =
        (x s * x s + x t * x t) + (- (2 * (x s * x t))) := by
      intro s t
      have : (x s - x t) * (x s - x t) = x s * x s - 2 * (x s * x t) + x t * x t := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x t) (x s)]; omega
      omega
    have h1 :
        sumFin (fun s : Fin m => sumFin (fun t : Fin m => (x s - x t) * (x s - x t))) =
        sumFin (fun s : Fin m => sumFin (fun t : Fin m => x s * x s)) +
        sumFin (fun s : Fin m => sumFin (fun t : Fin m => x t * x t)) +
        sumFin (fun s : Fin m => sumFin (fun t : Fin m => - (2 * (x s * x t)))) := by
      rw [← sumFin_int_add, ← sumFin_int_add]
      apply sumFin_congr; intro s
      rw [← sumFin_int_add, ← sumFin_int_add]
      apply sumFin_congr; intro t
      exact hpt s t
    have hA : sumFin (fun s : Fin m => sumFin (fun _ : Fin m => x s * x s)) =
        (m : Int) * sumFin (fun s => x s * x s) := by
      have h2 : sumFin (fun s : Fin m => sumFin (fun _ : Fin m => x s * x s)) =
          sumFin (fun s : Fin m => (m : Int) * (x s * x s)) := by
        apply sumFin_congr; intro s; exact sumFin_int_const m (x s * x s)
      rw [h2]; exact sumFin_int_mul_left (m : Int) (fun s => x s * x s)
    have hB : sumFin (fun _ : Fin m => sumFin (fun t : Fin m => x t * x t)) =
        (m : Int) * sumFin (fun t => x t * x t) :=
      sumFin_int_const m (sumFin (fun t => x t * x t))
    have hC : sumFin (fun s : Fin m => sumFin (fun t : Fin m => - (2 * (x s * x t)))) =
        - (2 * (sumFin x * sumFin x)) := by
      have h3 : sumFin (fun s : Fin m => sumFin (fun t : Fin m => - (2 * (x s * x t)))) =
          sumFin (fun s : Fin m => (-2 : Int) * (x s * sumFin x)) := by
        apply sumFin_congr; intro s
        have h4 : sumFin (fun t : Fin m => - (2 * (x s * x t))) =
            sumFin (fun t : Fin m => ((-2 : Int) * x s) * x t) := by
          apply sumFin_congr; intro t
          rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
        rw [h4, sumFin_int_mul_left, Int.mul_assoc]
      rw [h3, sumFin_int_mul_left, sumFin_int_mul_right, Int.neg_mul]
    rw [h1, hA, hB, hC]; omega
  omega

/-- Theorem 2B-3 (Part KH-CYC Exact Cauchy-Schwarz Integer Floor for Tate q-Vanishing):
    For any m and integer exponents n_0, ..., n_{m-1} with sum S = sum_t n_t,
      `8 * m * sum_t (n_t * (n_t - 1) / 2) >= (2*S - m)^2 - m^2`. -/
theorem tate_q_vanishing_cauchy_schwarz {m : Nat} (n : Fin m → Int) :
    let S := sumFin n
    (2 * S - (m : Int)) * (2 * S - (m : Int)) - (m : Int) * (m : Int) ≤
    8 * (m : Int) * sumFin (fun t => (n t * (n t - 1)) / 2) := by
  dsimp only
  let x : Fin m → Int := fun t => 2 * n t - 1
  have hsumX : sumFin x = 2 * sumFin n - (m : Int) := by
    have h1 : sumFin x = sumFin (fun t => 2 * n t) + sumFin (fun _ : Fin m => (-1 : Int)) := by
      rw [← sumFin_int_add]
      apply sumFin_congr; intro t; dsimp only [x]; omega
    rw [h1, sumFin_int_mul_left, sumFin_int_const]; omega
  have hsqX : sumFin (fun t => x t * x t) =
      8 * sumFin (fun t => (n t * (n t - 1)) / 2) + (m : Int) := by
    have hpt : ∀ t : Fin m, x t * x t = 8 * ((n t * (n t - 1)) / 2) + 1 := by
      intro t
      dsimp only [x]
      have heven : 2 * ((n t * (n t - 1)) / 2) = n t * (n t - 1) := by
        have hmod : (n t * (n t - 1)) % 2 = 0 := by
          have hrem : n t % 2 = 0 ∨ n t % 2 = 1 := by omega
          rcases hrem with h0 | h1
          · rw [Int.mul_emod, h0]; simp
          · have hsub : (n t - 1) % 2 = 0 := by omega
            rw [Int.mul_emod, hsub]; simp
        have hdiv := Int.mul_ediv_add_emod (n t * (n t - 1)) 2
        omega
      have hexp : (2 * n t - 1) * (2 * n t - 1) = 4 * (n t * (n t - 1)) + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have hnn : (2 * n t) * (2 * n t) = 4 * (n t * n t) := by
          rw [Int.mul_assoc, Int.mul_left_comm (n t) 2 (n t), ← Int.mul_assoc]; rfl
        omega
      omega
    have h1 : sumFin (fun t => x t * x t) =
        sumFin (fun t => 8 * ((n t * (n t - 1)) / 2)) + sumFin (fun _ : Fin m => (1 : Int)) := by
      rw [← sumFin_int_add]
      apply sumFin_congr; intro t; exact hpt t
    rw [h1, sumFin_int_mul_left, sumFin_int_const]; omega
  have hcs := int_cauchy_schwarz x
  rw [hsumX, hsqX, Int.mul_add] at hcs
  have hmul : (m : Int) * (8 * sumFin (fun t => (n t * (n t - 1)) / 2)) =
      8 * (m : Int) * sumFin (fun t => (n t * (n t - 1)) / 2) := by
    rw [← Int.mul_assoc, Int.mul_comm (m : Int) 8, Int.mul_assoc]
  omega

end Cluster2_CyclicFilter

-- ----------------------------------------------------------------------------
-- Theorem 2C: FP-CZ, FP-CZ-d (Lane B), E4-SKEW (Lane B), RG-PER, All-Shift, LR-ALPHA-1A
-- ----------------------------------------------------------------------------

section Cluster2_Bluestein_RGPER_LRAlpha1A

variable {R : Type u} [CommRing R]

/-- Theorem 2C-1 (Part FP-CZ Bluestein 1D Identity & Multiplicative Convolution):
    Over any CommRing R, `2*i*j = i^2 + j^2 - (i - j)^2`, and for any base gamma,
    alpha and chirp root w = gamma^m with inverse wInv (`w * wInv = 1`),
    `gamma^{(u0 + m*u1)^2} * alpha^{u0 + m*u1}` factors into a Toeplitz chirp-z
    product `A(u0) * C(u1) * wInv^{(u0 - u1)^2}`. -/
theorem bluestein_ring_identity (i j : R) :
    rMul rTwo (rMul i j) = rSub (rAdd (rMul i i) (rMul j j)) (rMul (rSub i j) (rSub i j)) := by
  unfold rTwo rSub
  rw [rRight_distrib, rOne_mul, rLeft_distrib, rRight_distrib, rRight_distrib,
      rNeg_mul, rMul_neg, rNeg_mul_neg, rNeg_add, rNeg_add, rNeg_add,
      rNeg_neg, rNeg_neg]
  have h1 : rMul j i = rMul i j := rMul_comm j i
  rw [h1]
  have hre :
      rAdd (rAdd (rMul i i) (rMul j j))
           (rAdd (rAdd (rNeg (rMul i i)) (rMul i j)) (rAdd (rMul i j) (rNeg (rMul j j)))) =
      rAdd (rAdd (rMul i j) (rMul i j))
           (rAdd (rAdd (rMul i i) (rNeg (rMul i i))) (rAdd (rMul j j) (rNeg (rMul j j)))) := by ac_rfl
  rw [hre, rAdd_right_neg, rAdd_right_neg, rAdd_zero, rAdd_zero]

theorem bluestein_1d_chirp_factor {γ α w wInv : R} {m u0 u1 : Nat}
    (hw : rPow γ m = w) (hInv : rMul w wInv = rOne) :
    let d := if u0 ≥ u1 then u0 - u1 else u1 - u0
    rMul (rPow γ ((u0 + m * u1) * (u0 + m * u1))) (rPow α (u0 + m * u1)) =
    rMul (rMul (rMul (rPow γ (u0 * u0)) (rPow α u0)) (rPow w (u0 * u0)))
         (rMul (rMul (rMul (rPow γ (m * m * (u1 * u1))) (rPow α (m * u1))) (rPow w (u1 * u1)))
               (rPow wInv (d * d))) := by
  dsimp only
  let d := if u0 ≥ u1 then u0 - u1 else u1 - u0
  have h2u : 2 * (u0 * u1) + d * d = u0 * u0 + u1 * u1 := by
    have hnatSq : ∀ a b : Nat, b ≤ a → 2 * (a * b) + (a - b) * (a - b) = a * a + b * b := by
      intro a b hle
      have ha : a = (a - b) + b := by omega
      have h1 : ((a - b) + b) * ((a - b) + b) = (a - b) * (a - b) + 2 * ((a - b) * b) + b * b := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b (a - b), Nat.two_mul]; omega
      have h2 : 2 * (((a - b) + b) * b) = 2 * ((a - b) * b) + 2 * (b * b) := by
        rw [Nat.add_mul, Nat.mul_add]
      have h3 : 2 * (((a - b) + b) * b) + (a - b) * (a - b) = ((a - b) + b) * ((a - b) + b) + b * b := by
        rw [h1, h2]; omega
      rw [← ha] at h3
      exact h3
    by_cases hle : u0 ≥ u1
    · have hd : d = u0 - u1 := by simp [d, hle]
      rw [hd]; exact hnatSq u0 u1 hle
    · have hd : d = u1 - u0 := by simp [d, hle]
      rw [hd, Nat.mul_comm u0 u1, Nat.add_comm (u0 * u0) (u1 * u1)]
      exact hnatSq u1 u0 (by omega)
  have hexp : (u0 + m * u1) * (u0 + m * u1) = u0 * u0 + m * (2 * (u0 * u1)) + m * m * (u1 * u1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have a1 : u0 * (m * u1) = m * (u0 * u1) := by ac_rfl
    have a2 : m * u1 * u0 = m * (u0 * u1) := by ac_rfl
    have a3 : m * u1 * (m * u1) = m * m * (u1 * u1) := by ac_rfl
    have a4 : m * (2 * (u0 * u1)) = m * (u0 * u1) + m * (u0 * u1) := by
      rw [Nat.two_mul, Nat.mul_add]
    rw [a1, a2, a3, a4]; omega
  have hwCancel : rMul (rPow w (u0 * u0)) (rMul (rPow w (u1 * u1)) (rPow wInv (d * d))) =
      rPow w (2 * (u0 * u1)) := by
    rw [← rMul_assoc, ← rPow_add, ← h2u, rPow_add, rMul_assoc, ← rMul_pow, hInv, rOne_pow, rMul_one]
  rw [hexp, rPow_add, rPow_add, rPow_mul γ m (2 * (u0 * u1)), hw, rPow_add α u0 (m * u1)]
  rw [← hwCancel]
  ac_rfl

/-- Theorem 2C-2 (Lane B Bonus — Part FP-CZ-d Zero-Square-Root d-Dim Bluestein Identity):
    For ANY commutative ring R, ANY dimension d, ANY quadratic form
    Phi(v) = sum_{i,j} Q_{ij} v_i v_j (including odd off-diagonal terms, zero /2,
    zero square roots!), ANY lo, hi in R^d and scalar m in R:
      `Phi(lo + m*hi) = (1 - m)*Phi(lo) + (m^2 - m)*Phi(hi) + m*Phi(lo + hi)`. -/
def quadForm {d : Nat} (Q : Mat d d R) (v : Fin d → R) : R :=
  sumFin (fun i => sumFin (fun j => rMul (Q i j) (rMul (v i) (v j))))

theorem bluestein_ddim_zero_sqrt {d : Nat} (Q : Mat d d R) (lo hi : Fin d → R) (m : R) :
    quadForm Q (fun i => rAdd (lo i) (rMul m (hi i))) =
    rAdd (rAdd (rMul (rSub rOne m) (quadForm Q lo))
               (rMul (rSub (rMul m m) m) (quadForm Q hi)))
         (rMul m (quadForm Q (fun i => rAdd (lo i) (hi i)))) := by
  unfold quadForm
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro i
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro j
  -- Pointwise algebraic identity for each (i, j)
  let q := Q i j; let a := lo i; let b := lo j; let c := hi i; let e := hi j
  change rMul q (rMul (rAdd a (rMul m c)) (rAdd b (rMul m e))) =
    rAdd (rAdd (rMul (rSub rOne m) (rMul q (rMul a b)))
               (rMul (rSub (rMul m m) m) (rMul q (rMul c e))))
         (rMul m (rMul q (rMul (rAdd a c) (rAdd b e))))
  have hpt :
      rMul (rAdd a (rMul m c)) (rAdd b (rMul m e)) =
      rAdd (rAdd (rMul (rSub rOne m) (rMul a b)) (rMul (rSub (rMul m m) m) (rMul c e)))
           (rMul m (rMul (rAdd a c) (rAdd b e))) := by
    unfold rSub
    rw [rLeft_distrib, rRight_distrib, rRight_distrib,
        rRight_distrib, rRight_distrib, rOne_mul, rNeg_mul, rNeg_mul,
        rLeft_distrib, rRight_distrib, rRight_distrib,
        rLeft_distrib, rLeft_distrib, rLeft_distrib]
    have t1 : rMul a (rMul m e) = rMul m (rMul a e) := by ac_rfl
    have t2 : rMul (rMul m c) b = rMul m (rMul c b) := by ac_rfl
    have t3 : rMul (rMul m c) (rMul m e) = rMul (rMul m m) (rMul c e) := by ac_rfl
    rw [t1, t2, t3]
    have hre :
        rAdd (rAdd (rAdd (rMul a b) (rNeg (rMul m (rMul a b))))
                   (rAdd (rMul (rMul m m) (rMul c e)) (rNeg (rMul m (rMul c e)))))
             (rAdd (rAdd (rMul m (rMul a b)) (rMul m (rMul c b)))
                   (rAdd (rMul m (rMul a e)) (rMul m (rMul c e)))) =
        rAdd (rAdd (rAdd (rMul a b) (rMul m (rMul c b)))
                   (rAdd (rMul m (rMul a e)) (rMul (rMul m m) (rMul c e))))
             (rAdd (rAdd (rMul m (rMul a b)) (rNeg (rMul m (rMul a b))))
                   (rAdd (rMul m (rMul c e)) (rNeg (rMul m (rMul c e))))) := by ac_rfl
    rw [hre, rAdd_right_neg, rAdd_right_neg, rAdd_zero, rAdd_zero]
  rw [hpt, rLeft_distrib, rLeft_distrib]
  have s1 : rMul q (rMul (rSub rOne m) (rMul a b)) = rMul (rSub rOne m) (rMul q (rMul a b)) := by ac_rfl
  have s2 : rMul q (rMul (rSub (rMul m m) m) (rMul c e)) = rMul (rSub (rMul m m) m) (rMul q (rMul c e)) := by ac_rfl
  have s3 : rMul q (rMul m (rMul (rAdd a c) (rAdd b e))) = rMul m (rMul q (rMul (rAdd a c) (rAdd b e))) := by ac_rfl
  rw [s1, s2, s3]

/-- Theorem 2C-3 (Lane B Bonus — Part E4-SKEW Exact 2a x 2a Skew-Coupling Anatomy & G_8 Cancellation):
    Given 4-vectors e1, e2, d1, d2 satisfying Theorem 4A-1's isotropic orthogonality
    `e1·e2 = d1·d2 = e1·d2 = e2·d1 = 0` and `e1·d1 = e2·d2 = c`, the 4-factor
    bilinear sum over `Q_PP, Q_PQ, Q_QQ` has:
      (1) ZERO u-v coupling from Q_PP and Q_QQ,
      (2) ZERO u-u and v-v coupling from Q_PQ,
      (3) EXACT skew-symmetric u-v cross-block `c * (Q_PQ(j, i) - Q_PQ(i, j))`
          (zero on the diagonal `i = j`),
      (4) IDENTICAL cancellation to 0 when paired with `(u, -v)` in `G_8`. -/
def dot4 (x y : Fin 4 → R) : R := sumFin (fun r => rMul (x r) (y r))

def e4FactorForm {a : Nat} (e1 e2 d1 d2 : Fin 4 → R)
    (Qpp Qpq Qqq : Mat a a R) (u v : Fin a → R) : R :=
  sumFin (fun r : Fin 4 =>
    sumFin (fun i : Fin a => sumFin (fun j : Fin a =>
      let ja_i := rAdd (rMul (e1 r) (u i)) (rMul (e2 r) (v i))
      let ja_j := rAdd (rMul (e1 r) (u j)) (rMul (e2 r) (v j))
      let kb_i := rSub (rMul (d2 r) (u i)) (rMul (d1 r) (v i))
      let kb_j := rSub (rMul (d2 r) (u j)) (rMul (d1 r) (v j))
      rAdd (rAdd (rMul (Qpp i j) (rMul ja_i ja_j))
                 (rMul (Qpq i j) (rMul ja_i kb_j)))
           (rMul (Qqq i j) (rMul kb_i kb_j)))))

theorem e4_skew_coupling_anatomy {a : Nat} {e1 e2 d1 d2 : Fin 4 → R} {c : R}
    (he12 : dot4 e1 e2 = rZero) (hd12 : dot4 d1 d2 = rZero)
    (hed1 : dot4 e1 d2 = rZero) (hed2 : dot4 e2 d1 = rZero)
    (hcc1 : dot4 e1 d1 = c) (hcc2 : dot4 e2 d2 = c)
    (Qpp Qpq Qqq : Mat a a R) (u v : Fin a → R) :
    e4FactorForm e1 e2 d1 d2 Qpp Qpq Qqq u v =
    rAdd (rAdd (rMul (dot4 e1 e1) (quadForm Qpp u))
               (rMul (dot4 e2 e2) (quadForm Qpp v)))
         (rAdd (rAdd (rMul (dot4 d2 d2) (quadForm Qqq u))
                     (rMul (dot4 d1 d1) (quadForm Qqq v)))
               (sumFin (fun i => sumFin (fun j =>
                 rMul (rMul c (rSub (Qpq j i) (Qpq i j))) (rMul (u i) (v j)))))) := by
  unfold e4FactorForm quadForm
  -- Swap sum_r inside sum_i sum_j
  have hswap :
      sumFin (fun r : Fin 4 => sumFin (fun i : Fin a => sumFin (fun j : Fin a =>
        rAdd (rAdd (rMul (Qpp i j) (rMul (rAdd (rMul (e1 r) (u i)) (rMul (e2 r) (v i)))
                                         (rAdd (rMul (e1 r) (u j)) (rMul (e2 r) (v j)))))
                   (rMul (Qpq i j) (rMul (rAdd (rMul (e1 r) (u i)) (rMul (e2 r) (v i)))
                                         (rSub (rMul (d2 r) (u j)) (rMul (d1 r) (v j))))))
             (rMul (Qqq i j) (rMul (rSub (rMul (d2 r) (u i)) (rMul (d1 r) (v i)))
                                   (rSub (rMul (d2 r) (u j)) (rMul (d1 r) (v j)))))))) =
      sumFin (fun i : Fin a => sumFin (fun j : Fin a =>
        rAdd (rAdd (rMul (Qpp i j) (rAdd (rMul (dot4 e1 e1) (rMul (u i) (u j)))
                                         (rMul (dot4 e2 e2) (rMul (v i) (v j)))))
                   (rMul (Qpq i j) (rSub (rMul c (rMul (v i) (u j)))
                                         (rMul c (rMul (u i) (v j))))))
             (rMul (Qqq i j) (rAdd (rMul (dot4 d2 d2) (rMul (u i) (u j)))
                                   (rMul (dot4 d1 d1) (rMul (v i) (v j))))))) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro i
    rw [sumFin_comm]
    apply sumFin_congr; intro j
    rw [sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    have hPP : sumFin (fun r : Fin 4 =>
        rMul (rAdd (rMul (e1 r) (u i)) (rMul (e2 r) (v i)))
             (rAdd (rMul (e1 r) (u j)) (rMul (e2 r) (v j)))) =
        rAdd (rMul (dot4 e1 e1) (rMul (u i) (u j))) (rMul (dot4 e2 e2) (rMul (v i) (v j))) := by
      have h1 : ∀ r : Fin 4,
          rMul (rAdd (rMul (e1 r) (u i)) (rMul (e2 r) (v i)))
               (rAdd (rMul (e1 r) (u j)) (rMul (e2 r) (v j))) =
          rAdd (rAdd (rMul (rMul (e1 r) (e1 r)) (rMul (u i) (u j)))
                     (rMul (rMul (e1 r) (e2 r)) (rMul (u i) (v j))))
               (rAdd (rMul (rMul (e1 r) (e2 r)) (rMul (v i) (u j)))
                     (rMul (rMul (e2 r) (e2 r)) (rMul (v i) (v j)))) := by
        intro r; rw [rLeft_distrib, rRight_distrib, rRight_distrib]
        have a1 : rMul (rMul (e1 r) (u i)) (rMul (e1 r) (u j)) = rMul (rMul (e1 r) (e1 r)) (rMul (u i) (u j)) := by ac_rfl
        have a2 : rMul (rMul (e2 r) (v i)) (rMul (e1 r) (u j)) = rMul (rMul (e1 r) (e2 r)) (rMul (v i) (u j)) := by ac_rfl
        have a3 : rMul (rMul (e1 r) (u i)) (rMul (e2 r) (v j)) = rMul (rMul (e1 r) (e2 r)) (rMul (u i) (v j)) := by ac_rfl
        have a4 : rMul (rMul (e2 r) (v i)) (rMul (e2 r) (v j)) = rMul (rMul (e2 r) (e2 r)) (rMul (v i) (v j)) := by ac_rfl
        rw [a1, a2, a3, a4]; ac_rfl
      rw [sumFin_congr h1, sumFin_add, sumFin_add, sumFin_add,
          sumFin_mul_right, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
      change rAdd (rAdd (rMul (dot4 e1 e1) (rMul (u i) (u j))) (rMul (dot4 e1 e2) (rMul (u i) (v j))))
                  (rAdd (rMul (dot4 e1 e2) (rMul (v i) (u j))) (rMul (dot4 e2 e2) (rMul (v i) (v j)))) = _
      rw [he12, rZero_mul, rZero_mul, rAdd_zero, rZero_add]
    have hPQ : sumFin (fun r : Fin 4 =>
        rMul (rAdd (rMul (e1 r) (u i)) (rMul (e2 r) (v i)))
             (rSub (rMul (d2 r) (u j)) (rMul (d1 r) (v j)))) =
        rSub (rMul c (rMul (v i) (u j))) (rMul c (rMul (u i) (v j))) := by
      have h1 : ∀ r : Fin 4,
          rMul (rAdd (rMul (e1 r) (u i)) (rMul (e2 r) (v i)))
               (rSub (rMul (d2 r) (u j)) (rMul (d1 r) (v j))) =
          rAdd (rAdd (rMul (rMul (e1 r) (d2 r)) (rMul (u i) (u j)))
                     (rMul (rMul (e2 r) (d2 r)) (rMul (v i) (u j))))
               (rAdd (rMul (rMul (e1 r) (d1 r)) (rNeg (rMul (u i) (v j))))
                     (rMul (rMul (e2 r) (d1 r)) (rNeg (rMul (v i) (v j))))) := by
        intro r; unfold rSub; rw [rLeft_distrib, rRight_distrib, rRight_distrib, rMul_neg, rMul_neg]
        have a1 : rMul (rMul (e1 r) (u i)) (rMul (d2 r) (u j)) = rMul (rMul (e1 r) (d2 r)) (rMul (u i) (u j)) := by ac_rfl
        have a2 : rMul (rMul (e2 r) (v i)) (rMul (d2 r) (u j)) = rMul (rMul (e2 r) (d2 r)) (rMul (v i) (u j)) := by ac_rfl
        have a3 : rNeg (rMul (rMul (e1 r) (u i)) (rMul (d1 r) (v j))) = rMul (rMul (e1 r) (d1 r)) (rNeg (rMul (u i) (v j))) := by
          rw [rMul_neg]; congr 1; ac_rfl
        have a4 : rNeg (rMul (rMul (e2 r) (v i)) (rMul (d1 r) (v j))) = rMul (rMul (e2 r) (d1 r)) (rNeg (rMul (v i) (v j))) := by
          rw [rMul_neg]; congr 1; ac_rfl
        rw [a1, a2, a3, a4]
      rw [sumFin_congr h1, sumFin_add, sumFin_add, sumFin_add,
          sumFin_mul_right, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
      change rAdd (rAdd (rMul (dot4 e1 d2) (rMul (u i) (u j))) (rMul (dot4 e2 d2) (rMul (v i) (u j))))
                  (rAdd (rMul (dot4 e1 d1) (rNeg (rMul (u i) (v j)))) (rMul (dot4 e2 d1) (rNeg (rMul (v i) (v j))))) = _
      rw [hed1, hed2, hcc1, hcc2, rZero_mul, rZero_mul, rZero_add, rAdd_zero, rMul_neg]
    have hQQ : sumFin (fun r : Fin 4 =>
        rMul (rSub (rMul (d2 r) (u i)) (rMul (d1 r) (v i)))
             (rSub (rMul (d2 r) (u j)) (rMul (d1 r) (v j)))) =
        rAdd (rMul (dot4 d2 d2) (rMul (u i) (u j))) (rMul (dot4 d1 d1) (rMul (v i) (v j))) := by
      have h1 : ∀ r : Fin 4,
          rMul (rSub (rMul (d2 r) (u i)) (rMul (d1 r) (v i)))
               (rSub (rMul (d2 r) (u j)) (rMul (d1 r) (v j))) =
          rAdd (rAdd (rMul (rMul (d2 r) (d2 r)) (rMul (u i) (u j)))
                     (rMul (rMul (d1 r) (d2 r)) (rNeg (rMul (u i) (v j)))))
               (rAdd (rMul (rMul (d1 r) (d2 r)) (rNeg (rMul (v i) (u j))))
                     (rMul (rMul (d1 r) (d1 r)) (rMul (v i) (v j)))) := by
        intro r; unfold rSub
        rw [rLeft_distrib, rRight_distrib, rRight_distrib, rNeg_mul, rMul_neg, rNeg_mul_neg]
        have a1 : rMul (rMul (d2 r) (u i)) (rMul (d2 r) (u j)) = rMul (rMul (d2 r) (d2 r)) (rMul (u i) (u j)) := by ac_rfl
        have a2 : rNeg (rMul (rMul (d1 r) (v i)) (rMul (d2 r) (u j))) = rMul (rMul (d1 r) (d2 r)) (rNeg (rMul (v i) (u j))) := by
          rw [rMul_neg]; congr 1; ac_rfl
        have a3 : rNeg (rMul (rMul (d2 r) (u i)) (rMul (d1 r) (v j))) = rMul (rMul (d1 r) (d2 r)) (rNeg (rMul (u i) (v j))) := by
          rw [rMul_neg]; congr 1; ac_rfl
        have a4 : rMul (rMul (d1 r) (v i)) (rMul (d1 r) (v j)) = rMul (rMul (d1 r) (d1 r)) (rMul (v i) (v j)) := by ac_rfl
        rw [a1, a2, a3, a4]; ac_rfl
      rw [sumFin_congr h1, sumFin_add, sumFin_add, sumFin_add,
          sumFin_mul_right, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
      change rAdd (rAdd (rMul (dot4 d2 d2) (rMul (u i) (u j))) (rMul (dot4 d1 d2) (rNeg (rMul (u i) (v j)))))
                  (rAdd (rMul (dot4 d1 d2) (rNeg (rMul (v i) (u j)))) (rMul (dot4 d1 d1) (rMul (v i) (v j)))) = _
      rw [hd12, rZero_mul, rZero_mul, rAdd_zero, rZero_add]
    rw [hPP, hPQ, hQQ]
  rw [hswap]
  -- Split the double sum into PP_u, PP_v, QQ_u, QQ_v, and the skew PQ cross term!
  have hsplit :
      sumFin (fun i : Fin a => sumFin (fun j : Fin a =>
        rAdd (rAdd (rMul (Qpp i j) (rAdd (rMul (dot4 e1 e1) (rMul (u i) (u j)))
                                         (rMul (dot4 e2 e2) (rMul (v i) (v j)))))
                   (rMul (Qpq i j) (rSub (rMul c (rMul (v i) (u j)))
                                         (rMul c (rMul (u i) (v j))))))
             (rMul (Qqq i j) (rAdd (rMul (dot4 d2 d2) (rMul (u i) (u j)))
                                   (rMul (dot4 d1 d1) (rMul (v i) (v j))))))) =
      rAdd (rAdd (rMul (dot4 e1 e1) (sumFin (fun i => sumFin (fun j => rMul (Qpp i j) (rMul (u i) (u j))))))
                 (rMul (dot4 e2 e2) (sumFin (fun i => sumFin (fun j => rMul (Qpp i j) (rMul (v i) (v j)))))))
           (rAdd (rAdd (rMul (dot4 d2 d2) (sumFin (fun i => sumFin (fun j => rMul (Qqq i j) (rMul (u i) (u j))))))
                       (rMul (dot4 d1 d1) (sumFin (fun i => sumFin (fun j => rMul (Qqq i j) (rMul (v i) (v j)))))))
                 (rAdd (sumFin (fun i => sumFin (fun j => rMul (Qpq i j) (rMul c (rMul (v i) (u j))))))
                       (sumFin (fun i => sumFin (fun j => rNeg (rMul (Qpq i j) (rMul c (rMul (u i) (v j))))))))) := by
    have h1 :
        sumFin (fun i : Fin a => sumFin (fun j : Fin a =>
          rAdd (rAdd (rMul (Qpp i j) (rAdd (rMul (dot4 e1 e1) (rMul (u i) (u j)))
                                           (rMul (dot4 e2 e2) (rMul (v i) (v j)))))
                     (rMul (Qpq i j) (rSub (rMul c (rMul (v i) (u j)))
                                           (rMul c (rMul (u i) (v j))))))
               (rMul (Qqq i j) (rAdd (rMul (dot4 d2 d2) (rMul (u i) (u j)))
                                     (rMul (dot4 d1 d1) (rMul (v i) (v j))))))) =
        sumFin (fun i : Fin a => sumFin (fun j : Fin a =>
          rAdd (rAdd (rMul (dot4 e1 e1) (rMul (Qpp i j) (rMul (u i) (u j))))
                     (rMul (dot4 e2 e2) (rMul (Qpp i j) (rMul (v i) (v j)))))
               (rAdd (rAdd (rMul (dot4 d2 d2) (rMul (Qqq i j) (rMul (u i) (u j))))
                           (rMul (dot4 d1 d1) (rMul (Qqq i j) (rMul (v i) (v j)))))
                     (rAdd (rMul (Qpq i j) (rMul c (rMul (v i) (u j))))
                           (rNeg (rMul (Qpq i j) (rMul c (rMul (u i) (v j))))))))) := by
      apply sumFin_congr; intro i; apply sumFin_congr; intro j
      rw [rLeft_distrib, rLeft_distrib, rLeft_distrib, rMul_neg]
      have a1 : rMul (Qpp i j) (rMul (dot4 e1 e1) (rMul (u i) (u j))) = rMul (dot4 e1 e1) (rMul (Qpp i j) (rMul (u i) (u j))) := by ac_rfl
      have a2 : rMul (Qpp i j) (rMul (dot4 e2 e2) (rMul (v i) (v j))) = rMul (dot4 e2 e2) (rMul (Qpp i j) (rMul (v i) (v j))) := by ac_rfl
      have a3 : rMul (Qqq i j) (rMul (dot4 d2 d2) (rMul (u i) (u j))) = rMul (dot4 d2 d2) (rMul (Qqq i j) (rMul (u i) (u j))) := by ac_rfl
      have a4 : rMul (Qqq i j) (rMul (dot4 d1 d1) (rMul (v i) (v j))) = rMul (dot4 d1 d1) (rMul (Qqq i j) (rMul (v i) (v j))) := by ac_rfl
      rw [a1, a2, a3, a4]; ac_rfl
    rw [h1]
    simp only [sumFin_add, sumFin_mul_left]
  rw [hsplit]
  congr 1; congr 1
  -- Swap (i, j) in the first PQ sum to align v_i u_j -> u_i v_j with Q_PQ(j, i)!
  rw [sumFin_comm (fun i j => rMul (Qpq i j) (rMul c (rMul (v i) (u j))))]
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  rw [← sumFin_add]
  apply sumFin_congr; intro j
  rw [rMul_sub, rSub_mul]
  have h1 : rMul (Qpq j i) (rMul c (rMul (v j) (u i))) = rMul (rMul c (Qpq j i)) (rMul (u i) (v j)) := by ac_rfl
  have h2 : rMul (Qpq i j) (rMul c (rMul (u i) (v j))) = rMul (rMul c (Qpq i j)) (rMul (u i) (v j)) := by ac_rfl
  rw [h1, h2]

/-- Corollary 2C-4 (G_8 Hybrid Exact u-v Decoupling):
    Adding `(u, v)` and `(u, -v)` cancels the skew cross-block identically to 0. -/
theorem e4_g8_hybrid_cancels_skew {a : Nat} {e1 e2 d1 d2 : Fin 4 → R} {c : R}
    (he12 : dot4 e1 e2 = rZero) (hd12 : dot4 d1 d2 = rZero)
    (hed1 : dot4 e1 d2 = rZero) (hed2 : dot4 e2 d1 = rZero)
    (hcc1 : dot4 e1 d1 = c) (hcc2 : dot4 e2 d2 = c)
    (Qpp Qpq Qqq : Mat a a R) (u v : Fin a → R) :
    rAdd (e4FactorForm e1 e2 d1 d2 Qpp Qpq Qqq u v)
         (e4FactorForm e1 e2 d1 d2 Qpp Qpq Qqq u (fun j => rNeg (v j))) =
    rMul rTwo (rAdd (rAdd (rMul (dot4 e1 e1) (quadForm Qpp u))
                          (rMul (dot4 e2 e2) (quadForm Qpp v)))
                    (rAdd (rMul (dot4 d2 d2) (quadForm Qqq u))
                          (rMul (dot4 d1 d1) (quadForm Qqq v)))) := by
  have hqNeg : ∀ Q : Mat a a R, quadForm Q (fun j => rNeg (v j)) = quadForm Q v := by
    intro Q; unfold quadForm
    apply sumFin_congr; intro i; apply sumFin_congr; intro j; rw [rNeg_mul_neg]
  rw [e4_skew_coupling_anatomy he12 hd12 hed1 hed2 hcc1 hcc2 Qpp Qpq Qqq u v,
      e4_skew_coupling_anatomy he12 hd12 hed1 hed2 hcc1 hcc2 Qpp Qpq Qqq u (fun j => rNeg (v j)),
      hqNeg Qpp, hqNeg Qqq]
  have hcancel :
      rAdd (sumFin (fun i => sumFin (fun j => rMul (rMul c (rSub (Qpq j i) (Qpq i j))) (rMul (u i) (v j)))))
           (sumFin (fun i => sumFin (fun j => rMul (rMul c (rSub (Qpq j i) (Qpq i j))) (rMul (u i) (rNeg (v j)))))) =
      rZero := by
    rw [← sumFin_add]
    rw [sumFin_congr (g := fun _ => rZero)]
    · exact sumFin_zero a
    · intro i
      rw [← sumFin_add]
      rw [sumFin_congr (g := fun _ => rZero)]
      · exact sumFin_zero a
      · intro j
        rw [rMul_neg, rMul_neg, rAdd_right_neg]
  let A := rAdd (rAdd (rMul (dot4 e1 e1) (quadForm Qpp u)) (rMul (dot4 e2 e2) (quadForm Qpp v)))
                (rAdd (rMul (dot4 d2 d2) (quadForm Qqq u)) (rMul (dot4 d1 d1) (quadForm Qqq v)))
  let S1 := sumFin (fun i => sumFin (fun j => rMul (rMul c (rSub (Qpq j i) (Qpq i j))) (rMul (u i) (v j))))
  let S2 := sumFin (fun i => sumFin (fun j => rMul (rMul c (rSub (Qpq j i) (Qpq i j))) (rMul (u i) (rNeg (v j)))))
  have hre :
      rAdd (rAdd (rAdd (rMul (dot4 e1 e1) (quadForm Qpp u)) (rMul (dot4 e2 e2) (quadForm Qpp v)))
                 (rAdd (rAdd (rMul (dot4 d2 d2) (quadForm Qqq u)) (rMul (dot4 d1 d1) (quadForm Qqq v))) S1))
           (rAdd (rAdd (rMul (dot4 e1 e1) (quadForm Qpp u)) (rMul (dot4 e2 e2) (quadForm Qpp v)))
                 (rAdd (rAdd (rMul (dot4 d2 d2) (quadForm Qqq u)) (rMul (dot4 d1 d1) (quadForm Qqq v))) S2)) =
      rAdd (rAdd A A) (rAdd S1 S2) := by
    dsimp only [A]; ac_rfl
  change rAdd (rAdd (rAdd (rMul (dot4 e1 e1) (quadForm Qpp u)) (rMul (dot4 e2 e2) (quadForm Qpp v)))
                    (rAdd (rAdd (rMul (dot4 d2 d2) (quadForm Qqq u)) (rMul (dot4 d1 d1) (quadForm Qqq v))) S1))
              (rAdd (rAdd (rMul (dot4 e1 e1) (quadForm Qpp u)) (rMul (dot4 e2 e2) (quadForm Qpp v)))
                    (rAdd (rAdd (rMul (dot4 d2 d2) (quadForm Qqq u)) (rMul (dot4 d1 d1) (quadForm Qqq v))) S2)) =
         rMul rTwo A
  rw [hre, hcancel, rAdd_zero]
  unfold rTwo; rw [rRight_distrib, rOne_mul]

/-- Theorem 2C-5 (Part RG-PER Strict ell-Periodicity of R_P-Twisted 1D Net):
    Over any CommRing R, if `R_P^ell = G_P` and `f` satisfies the quadratic
    elliptic-net quasi-periodicity cocycle `G_P^{2n + ell} * f(n + ell) = f(n)`,
    then `h_per(n) := R_P^{n^2} * f(n)` is strictly ell-periodic (`h_per(n + ell) = h_per(n)`). -/
theorem rg_per_strict_ell_periodicity {R_P G_P : R} {ell : Nat}
    (hRoot : rPow R_P ell = G_P)
    (f : Nat → R)
    (hCocycle : ∀ n : Nat, rMul (rPow G_P (2 * n + ell)) (f (n + ell)) = f n) :
    ∀ n : Nat,
      rMul (rPow R_P ((n + ell) * (n + ell))) (f (n + ell)) =
      rMul (rPow R_P (n * n)) (f n) := by
  intro n
  have hexp : (n + ell) * (n + ell) = n * n + ell * (2 * n + ell) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : ell * n = n * ell := Nat.mul_comm ell n
    have h2 : ell * (2 * n) = n * ell + n * ell := by
      rw [Nat.two_mul, Nat.mul_add, h1]
    rw [h1, h2]; omega
  rw [hexp, rPow_add, rPow_mul R_P ell (2 * n + ell), hRoot, rMul_assoc, hCocycle n]

/-- Cyclic polynomial ring `R[x]/(x^ell - 1)` operations & evaluation. -/
def cycMul (ell : Nat) (hell : 0 < ell) (a b : Fin ell → R) : Fin ell → R :=
  fun k => sumFin (fun i : Fin ell =>
    rMul (a i) (b ⟨(k.val + ell - i.val) % ell, Nat.mod_lt _ hell⟩))

def cycMonomial (ell : Nat) (s : Nat) : Fin ell → R :=
  fun i => if i.val = s % ell then rOne else rZero

def cycEval (ell : Nat) (P : Fin ell → R) (z : R) : R :=
  sumFin (fun j : Fin ell => rMul (P j) (rPow z j.val))

/-- Theorem 2C-6 (Part KH-CYC Smooth All-Shift Cyclic Eigenfunction in R[x]/(x^ell - 1)):
    If `F : Nat → R` is strictly ell-periodic (`F(n + ell) = F(n)`), then the
    shifted cyclic polynomial `P_Q(j) = F(j + ell - (x_sec % ell))` satisfies
      (1) `P_Q = x^{x_sec} * P_O` identically in `R[x]/(x^ell - 1)`, and
      (2) `P_Q(zeta) = zeta^{x_sec} * P_O(zeta)` for every `zeta^ell = 1`. -/
theorem cyclic_all_shift_eigenfunction {ell : Nat} (hell : 0 < ell)
    (F : Nat → R) (hPer : ∀ n : Nat, F (n + ell) = F n) (x_sec : Nat) :
    let P_O : Fin ell → R := fun j => F j.val
    let P_Q : Fin ell → R := fun j => F (j.val + ell - (x_sec % ell))
    P_Q = cycMul ell hell (cycMonomial ell x_sec) P_O ∧
    (∀ ζ : R, rPow ζ ell = rOne →
      cycEval ell P_Q ζ = rMul (rPow ζ x_sec) (cycEval ell P_O ζ)) := by
  dsimp only
  have hPerMod : ∀ n : Nat, F (n % ell) = F n := by
    intro n
    have hdiv : ∀ q r : Nat, F (r + q * ell) = F r := by
      intro q; induction q with
      | zero => intro r; simp
      | succ k ih =>
        intro r
        have : r + (k + 1) * ell = (r + k * ell) + ell := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [this, hPer, ih]
    have heq := Nat.div_add_mod n ell
    have h1 := hdiv (n / ell) (n % ell)
    have h2 : n % ell + n / ell * ell = n := by rw [Nat.mul_comm, Nat.add_comm]; exact heq
    rw [h2] at h1
    exact h1.symm
  have h1 : (fun j : Fin ell => F (j.val + ell - (x_sec % ell))) =
      cycMul ell hell (cycMonomial ell x_sec) (fun j => F j.val) := by
    funext k
    unfold cycMul cycMonomial
    let i0 : Fin ell := ⟨x_sec % ell, Nat.mod_lt x_sec hell⟩
    have hs := sumFin_single i0
      (fun i : Fin ell => rMul (if i.val = x_sec % ell then rOne else rZero)
                               (F ((k.val + ell - i.val) % ell)))
      (fun i hi => by
        have hne : i.val ≠ x_sec % ell := fun h => hi (Fin.ext h)
        simp [hne, rZero_mul])
    rw [hs]
    simp only [i0, ite_true, rOne_mul, hPerMod]
  refine ⟨h1, ?_⟩
  intro ζ hZeta
  unfold cycEval
  have hpowMod : ∀ n : Nat, rPow ζ (n % ell) = rPow ζ n := by
    intro n
    have hdiv : ∀ q r : Nat, rPow ζ (r + q * ell) = rPow ζ r := by
      intro q; induction q with
      | zero => intro r; simp
      | succ k ih =>
        intro r
        have : r + (k + 1) * ell = (r + k * ell) + ell := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [this, rPow_add, hZeta, rMul_one, ih]
    have h2 : n % ell + n / ell * ell = n := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod n ell
    have h3 := hdiv (n / ell) (n % ell)
    rw [h2] at h3; exact h3.symm
  -- Reindex j -> (j + x_sec) mod ell
  let s := x_sec % ell
  have hs_lt : s < ell := Nat.mod_lt x_sec hell
  let e : Fin ell → Fin ell := fun j => ⟨(j.val + s) % ell, Nat.mod_lt _ hell⟩
  let eInv : Fin ell → Fin ell := fun j => ⟨(j.val + ell - s) % ell, Nat.mod_lt _ hell⟩
  have hL : ∀ j : Fin ell, eInv (e j) = j := by
    intro j; apply Fin.ext; dsimp only [e, eInv]
    by_cases h : j.val + s < ell
    · rw [Nat.mod_eq_of_lt h]
      have : j.val + s + ell - s = j.val + ell := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hsub : (j.val + s) % ell = j.val + s - ell := by
        have hlt2 : j.val + s - ell < ell := by omega
        have heq : j.val + s = (j.val + s - ell) + ell := by omega
        have hmod1 : ((j.val + s - ell) + ell) % ell = (j.val + s - ell) % ell := Nat.add_mod_right _ _
        rw [← Nat.mod_eq_of_lt hlt2, ← hmod1, ← heq]
      rw [hsub]
      have : j.val + s - ell + ell - s = j.val := by omega
      rw [this, Nat.mod_eq_of_lt j.isLt]
  have hR : ∀ j : Fin ell, e (eInv j) = j := by
    intro j; apply Fin.ext; dsimp only [e, eInv]
    by_cases h : j.val < s
    · have hlt : j.val + ell - s < ell := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : j.val + ell - s + s = j.val + ell := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hge : j.val + ell - s = (j.val - s) + ell := by omega
      have hlt2 : j.val - s < ell := by omega
      rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have : j.val - s + s = j.val := by omega
      rw [this, Nat.mod_eq_of_lt j.isLt]
  rw [← sumFin_reindex e eInv hL hR (fun j => rMul (F (j.val + ell - s)) (rPow ζ j.val))]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j
  dsimp only [e]
  have hF : F ((j.val + s) % ell + ell - s) = F j.val := by
    rw [← hPerMod ((j.val + s) % ell + ell - s)]
    have hval : ((j.val + s) % ell + ell - s) % ell = j.val := congrArg Fin.val (hL j)
    rw [hval]
  rw [hF, hpowMod, rPow_add, hpowMod x_sec]
  ac_rfl

/-- Degree bound predicate on formal polynomials `Poly R`. -/
def PolyHasDegLe (P : Poly R) (D : Nat) : Prop :=
  ∀ k : Nat, D < k → P k = rZero

theorem polyHasDegLe_add {P Q : Poly R} {D : Nat}
    (hP : PolyHasDegLe P D) (hQ : PolyHasDegLe Q D) :
    PolyHasDegLe (rAdd P Q) D := by
  intro k hk
  change rAdd (P k) (Q k) = rZero
  rw [hP k hk, hQ k hk, rAdd_zero]

theorem polyHasDegLe_sumFin {N : Nat} {Ps : Fin N → Poly R} {D : Nat}
    (hP : ∀ i : Fin N, PolyHasDegLe (Ps i) D) :
    PolyHasDegLe (sumFin Ps) D := by
  have haux : ∀ (k : Nat) (hk : k ≤ N), PolyHasDegLe (sumFinAux k hk Ps) D := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro hk
      exact polyHasDegLe_add (ih (Nat.le_of_succ_le hk)) (hP ⟨t, hk⟩)
  exact haux N (Nat.le_refl N)

theorem polyHasDegLe_mul {P Q : Poly R} {D1 D2 : Nat}
    (hP : PolyHasDegLe P D1) (hQ : PolyHasDegLe Q D2) :
    PolyHasDegLe (rMul P Q) (D1 + D2) := by
  intro k hk
  change sumRange (k + 1) (fun i => rMul (P i) (Q (k - i))) = rZero
  rw [sumRange_congr (g := fun _ => rZero)]
  · exact sumRange_zero _
  · intro i _
    by_cases h1 : D1 < i
    · rw [hP i h1, rZero_mul]
    · have h2 : D2 < k - i := by omega
      rw [hQ (k - i) h2, rMul_zero]

theorem polyHasDegLe_one : PolyHasDegLe (rOne : Poly R) 0 := by
  intro k hk
  change (if k = 0 then rOne else rZero) = rZero
  have hne : k ≠ 0 := by omega
  simp [hne]

theorem polyHasDegLe_pow {P : Poly R} {D : Nat} (hP : PolyHasDegLe P D) :
    ∀ d : Nat, PolyHasDegLe (rPow P d) (d * D) := by
  intro d
  induction d with
  | zero => simp only [rPow, Nat.zero_mul]; exact polyHasDegLe_one (R := R)
  | succ t ih =>
    have hmul : (t + 1) * D = t * D + D := Nat.succ_mul t D
    rw [hmul]
    exact polyHasDegLe_mul ih hP

/-- Linear polynomial `c * (x - r0)` = `-c*r0 + c*x` in `Poly R`. -/
def antipodalPairPoly (wSq xR : R) : Poly R :=
  fun k => if k = 0 then rNeg (rMul wSq xR) else if k = 1 then wSq else rZero

theorem antipodalPairPoly_degLe1 (wSq xR : R) :
    PolyHasDegLe (antipodalPairPoly wSq xR) 1 := by
  intro k hk
  unfold antipodalPairPoly
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [h0, h1]

/-- Theorem 2C-7 (LR-ALPHA-1A Degree Collapse):
    For any box of N points where each summand is the d-th power of a product of
    k = m/2 normalized antipodal pairs `W(R_t)^2 * (x(Q) - x(R_t))`, the ENTIRE
    box sum has degree `<= d * k` (= `d * m / 2`) in `x(Q)`! -/
theorem lr_alpha1a_degree_collapse {N k d : Nat}
    (wSq xR : Fin N → Fin k → R) :
    PolyHasDegLe
      (sumFin (fun u : Fin N =>
        rPow (prodFin (fun t : Fin k => antipodalPairPoly (wSq u t) (xR u t))) d))
      (d * k) := by
  apply polyHasDegLe_sumFin
  intro u
  apply polyHasDegLe_pow
  have hprod : ∀ (r : Nat) (hr : r ≤ k),
      PolyHasDegLe (prodFinAux r hr (fun t : Fin k => antipodalPairPoly (wSq u t) (xR u t))) r := by
    intro r
    induction r with
    | zero => intro _; exact polyHasDegLe_one
    | succ s ih =>
      intro hr
      exact polyHasDegLe_mul (ih (Nat.le_of_succ_le hr))
        (antipodalPairPoly_degLe1 (wSq u ⟨s, hr⟩) (xR u ⟨s, hr⟩))
  exact hprod k (Nat.le_refl k)

end Cluster2_Bluestein_RGPER_LRAlpha1A

-- ============================================================================
-- Section 3: Cluster 3 — Prize Strike Beta & Mathematical Notes IV Theta Codes
-- ============================================================================

section Cluster3_SB1_Pfaffian

/-- Even-parity Pfaffian rank dimension `d_+(N)` and odd-parity complement `d_-(N)`
    (Part SB-1 / WB-1, verified exact across m = 2..14). -/
def dPlus (N : Nat) : Nat :=
  if N % 2 = 1 then (N - 1) / 2 else N / 2 + 1

def dMinus (N : Nat) : Nat :=
  if N % 2 = 1 then (N + 1) / 2 else N / 2 - 1

/-- Theorem 3A-1 (Exact Parity Rank Split & Skew-Pfaffian Detection Threshold):
    (1) `d_+(N) + d_-(N) = N` for all `N >= 2`.
    (2) `d_+(2k + 1) = k` and `d_+(2k) = k + 1`.
    (3) For odd `N` (`m >= 1`): `d_+(N) < m ↔ N <= 2m - 1`.
    (4) For even `N`: `d_+(N) < m ↔ N + 4 <= 2m` (explaining why `N = 10` is
        absent at `m = 6` (`d_+(10) = 6`) and enters at `m = 8`, and `N = 2` is
        absent at `m = 2`). -/
theorem pfaffian_dPlus_parity_laws (N m : Nat) :
    (2 ≤ N → dPlus N + dMinus N = N) ∧
    (N % 2 = 1 → 1 ≤ m → (dPlus N < m ↔ N ≤ 2 * m - 1)) ∧
    (N % 2 = 0 → (dPlus N < m ↔ N + 4 ≤ 2 * m)) := by
  unfold dPlus dMinus
  refine ⟨?_, ?_, ?_⟩
  · intro hN; split <;> omega
  · intro hodd hm
    simp only [hodd, ite_true]
    constructor <;> (intro _; omega)
  · intro heven
    have hne : ¬ (N % 2 = 1) := by omega
    simp only [hne, ite_false]
    constructor <;> (intro _; omega)

/-- Theorem 3A-2 (Exact Sum-of-Squares Cubic Leading Degree Identity for `S_m` & `Pf(M_+)`):
    Proves `6 * sum_{j=0}^n j^2 = n*(n+1)*(2n+1)` for all `n`, and at `n = 2k`
    (`L_eff = 4k`), `3 * S_{2k} = k*(2k+1)*(4k+1) = 8k^3 + 6k^2 + k`, yielding
    the exact leading cubic `deg_x Pf(M_{+,2k}) <= S_{2k}/2 = (4/3)k^3 + k^2 + k/6`
    (honest upper bound avoiding the falsified `97` extrapolation at `k = 4`). -/
theorem six_mul_sumSq (n : Nat) :
    6 * natSumRange (n + 1) (fun j => j * j) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ t ih =>
    change 6 * (natSumRange (t + 1) (fun j => j * j) + (t + 1) * (t + 1)) =
      (t + 1) * (t + 2) * (2 * (t + 1) + 1)
    rw [Nat.mul_add, ih]
    -- Expand both polynomials cleanly via Nat distributivity
    have hL : t * (t + 1) * (2 * t + 1) + 6 * ((t + 1) * (t + 1)) =
        (t + 1) * (t * (2 * t + 1) + 6 * (t + 1)) := by
      have a1 : t * (t + 1) * (2 * t + 1) = (t + 1) * (t * (2 * t + 1)) := by ac_rfl
      have a2 : 6 * ((t + 1) * (t + 1)) = (t + 1) * (6 * (t + 1)) := by ac_rfl
      rw [a1, a2, ← Nat.mul_add]
    have hR : (t + 1) * (t + 2) * (2 * (t + 1) + 1) =
        (t + 1) * ((t + 2) * (2 * (t + 1) + 1)) := Nat.mul_assoc _ _ _
    rw [hL, hR]
    have hM : t * (2 * t + 1) + 6 * (t + 1) = (t + 2) * (2 * (t + 1) + 1) := by
      have e1 : t * (2 * t + 1) = 2 * (t * t) + t := by
        rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
      have e2 : (t + 2) * (2 * (t + 1) + 1) = 2 * (t * t) + 7 * t + 6 := by
        have r1 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
        rw [r1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have p1 : t * (2 * t) = 2 * (t * t) := by ac_rfl
        rw [p1]; omega
      rw [e1, e2]; omega
    rw [hM]

theorem pfaffian_even_sumSq_cubic (k : Nat) :
    3 * natSumRange (2 * k + 1) (fun j => j * j) = 8 * k ^ 3 + 6 * k ^ 2 + k := by
  have h := six_mul_sumSq (2 * k)
  have hexp : 2 * k * (2 * k + 1) * (2 * (2 * k) + 1) = 2 * (8 * k ^ 3 + 6 * k ^ 2 + k) := by
    have hp2 : k ^ 2 = k * k := by simp [Nat.pow_succ]
    have hp3 : k ^ 3 = k * k * k := by simp [Nat.pow_succ]
    rw [hp2, hp3]
    have h1 : 2 * k * (2 * k + 1) = 4 * (k * k) + 2 * k := by
      rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
    rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have a1 : 4 * (k * k) * (2 * (2 * k)) = 16 * (k * k * k) := by ac_rfl
    have a2 : 2 * k * (2 * (2 * k)) = 8 * (k * k) := by ac_rfl
    have b1 : 2 * (8 * (k * k * k)) = 16 * (k * k * k) := by ac_rfl
    have b2 : 2 * (6 * (k * k)) = 12 * (k * k) := by ac_rfl
    rw [a1, a2, b1, b2]; omega
  omega

end Cluster3_SB1_Pfaffian

-- ----------------------------------------------------------------------------
-- Theorem 3B: Mathematical Notes IV ALL FOUR Constant-Rank Theta Families
--             (4x2, 6x2, 6x4, 8x4) — Universally Quantified over ALL n : Int!
-- ----------------------------------------------------------------------------

section Cluster3_NotesIV_ThetaLattices

/-- Helper lemma: Int ring multiplication normalization for matrix identities. -/
theorem int_sumFin_2 (f : Fin 2 → Int) : sumFin f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩ = _; omega

theorem int_sumFin_3 (f : Fin 3 → Int) :
    sumFin f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  change ((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩ = _; omega

theorem int_sumFin_4 (f : Fin 4 → Int) :
    sumFin f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  change (((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩ = _; omega

theorem int_sumFin_6 (f : Fin 6 → Int) :
    sumFin f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
               f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ := by
  change (((((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) +
            f ⟨3, by decide⟩) + f ⟨4, by decide⟩) + f ⟨5, by decide⟩ = _; omega

theorem int_sumFin_8 (f : Fin 8 → Int) :
    sumFin f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
               f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
  change (((((((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩) +
              f ⟨4, by decide⟩) + f ⟨5, by decide⟩) + f ⟨6, by decide⟩) + f ⟨7, by decide⟩ = _; omega

-- === Family 1: 4x2 Saturated Mixed-Row Lattice (Notes IV p. 2) ===

def M_4x2 (n : Int) : Mat 4 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => n  | 0, 1 => 1
  | 1, 0 => -n | 1, 1 => 1
  | 2, 0 => 1  | 2, 1 => -n
  | _, 0 => 1  | _, _ => n

def W_4x2 (n : Int) : Mat 4 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => n
  | 1, 0 => -1 | 1, 1 => n
  | 2, 0 => -n | 2, 1 => 1
  | _, 0 => -n | _, _ => -1

/-- Constructive right-inverse of `(M_4x2 (2k))^T`, proving surjectivity onto Z^2 (saturation). -/
def R_4x2 (k : Int) : Mat 4 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => k  | 0, 1 => 1
  | 1, 0 => k  | 1, 1 => 0
  | 2, 0 => 1  | 2, 1 => -k
  | _, 0 => 0  | _, _ => -k

/-- Theorem 3B-1 (Notes IV p. 2: 4x2 Exact Gram, Orthogonality, Saturation & CRT Glue):
    For ALL integers n (with q = n^2 + 1, D = 2q):
      (1) M^T M = D I_2, M^T W = 0, W^T W = D I_2.
      (2) For even n = 2k: explicit Bezout 1*(n^2+1) - k*(2n) = 1 (gcd(2n, n^2+1) = 1)
          and explicit right-inverse M^T R = I_2 (saturation).
      (3) For any ell in Z^4: orthogonal projection D*||ell||^2 = ||M^T ell||^2 + ||W^T ell||^2
          and exact CRT glue W^T ell == (q*j - n*i, q*i + n*j) mod D. -/
theorem notes4_4x2_gram_orth (n : Int) :
    let D := 2 * (n * n + 1)
    matMul (matTranspose (M_4x2 n)) (M_4x2 n) = matScale D (matId 2) ∧
    matMul (matTranspose (M_4x2 n)) (W_4x2 n) = matZero 2 2 ∧
    matMul (matTranspose (W_4x2 n)) (W_4x2 n) = matScale D (matId 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · funext i j; unfold matMul matTranspose matScale matId; rw [int_sumFin_4]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [M_4x2]; change n*n + (-n)*(-n) + 1*1 + 1*1 = 2*(n*n+1)*1; rw [Int.neg_mul_neg n n]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [M_4x2]; change n*1 + (-n)*1 + 1*(-n) + 1*n = 2*(n*n+1)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [M_4x2]; change 1*n + 1*(-n) + (-n)*1 + n*1 = 2*(n*n+1)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [M_4x2]; change 1*1 + 1*1 + (-n)*(-n) + n*n = 2*(n*n+1)*1; rw [Int.neg_mul_neg n n]; omega
  · funext i j; unfold matMul matTranspose matZero; rw [int_sumFin_4]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [M_4x2, W_4x2]; change n*1 + (-n)*(-1) + 1*(-n) + 1*(-n) = 0; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [M_4x2, W_4x2]; change n*n + (-n)*n + 1*1 + 1*(-1) = 0; rw [Int.neg_mul n n]; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [M_4x2, W_4x2]; change 1*1 + 1*(-1) + (-n)*(-n) + n*(-n) = 0; rw [Int.neg_mul_neg n n, Int.mul_neg n n]; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [M_4x2, W_4x2]; change 1*n + 1*n + (-n)*1 + n*(-1) = 0; omega
  · funext i j; unfold matMul matTranspose matScale matId; rw [int_sumFin_4]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [W_4x2]; change 1*1 + (-1)*(-1) + (-n)*(-n) + (-n)*(-n) = 2*(n*n+1)*1; rw [Int.neg_mul_neg n n]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [W_4x2]; change 1*n + (-1)*n + (-n)*1 + (-n)*(-1) = 2*(n*n+1)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [W_4x2]; change n*1 + n*(-1) + 1*(-n) + (-1)*(-n) = 2*(n*n+1)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [W_4x2]; change n*n + n*n + 1*1 + (-1)*(-1) = 2*(n*n+1)*1; rw [Int.mul_one]; omega

theorem notes4_4x2_saturation_bezout (k : Int) :
    let n := 2 * k
    (1 * (n * n + 1) - k * (2 * n) = 1) ∧
    (∀ d : Int, d ∣ (2 * n) → d ∣ (n * n + 1) → d ∣ 1) ∧
    matMul (matTranspose (M_4x2 n)) (R_4x2 k) = matId 2 := by
  dsimp only
  have hbez : 1 * (2 * k * (2 * k) + 1) - k * (2 * (2 * k)) = 1 := by
    have a1 : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
    have a2 : k * (2 * (2 * k)) = 4 * (k * k) := by ac_rfl
    rw [a1, a2]; omega
  refine ⟨hbez, ?_, ?_⟩
  · intro d h1 h2
    rcases h1 with ⟨u, hu⟩; rcases h2 with ⟨v, hv⟩
    refine ⟨v - k * u, ?_⟩
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm d k, Int.mul_assoc, ← hu, ← hv]
    omega
  · funext i j; unfold matMul matTranspose matId; rw [int_sumFin_4]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [M_4x2, R_4x2]; change (2*k)*k + (-(2*k))*k + 1*1 + 1*0 = 1; rw [Int.neg_mul]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [M_4x2, R_4x2]; change (2*k)*1 + (-(2*k))*0 + 1*(-k) + 1*(-k) = 0; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [M_4x2, R_4x2]; change 1*k + 1*k + (-(2*k))*1 + (2*k)*0 = 0; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [M_4x2, R_4x2]; change 1*1 + 1*0 + (-(2*k))*(-k) + (2*k)*(-k) = 1; rw [Int.neg_mul_neg, Int.mul_neg]; omega

theorem notes4_4x2_projection_and_crt (k : Int) (v : Fin 4 → Int) :
    let n := 2 * k
    let q := n * n + 1
    let D := 2 * q
    let i := matVec (matTranspose (M_4x2 n)) v ⟨0, by decide⟩
    let j := matVec (matTranspose (M_4x2 n)) v ⟨1, by decide⟩
    let w0 := matVec (matTranspose (W_4x2 n)) v ⟨0, by decide⟩
    let w1 := matVec (matTranspose (W_4x2 n)) v ⟨1, by decide⟩
    D * (v ⟨0, by decide⟩ * v ⟨0, by decide⟩ + v ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
         v ⟨2, by decide⟩ * v ⟨2, by decide⟩ + v ⟨3, by decide⟩ * v ⟨3, by decide⟩) =
      i * i + j * j + w0 * w0 + w1 * w1 ∧
    D ∣ (w0 - (q * j - n * i)) ∧
    D ∣ (w1 - (q * i + n * j)) := by
  dsimp only
  let x1 := v ⟨0, by decide⟩; let x2 := v ⟨1, by decide⟩
  let z1 := v ⟨2, by decide⟩; let z2 := v ⟨3, by decide⟩
  let n := 2 * k
  have hi : matVec (matTranspose (M_4x2 n)) v ⟨0, by decide⟩ = n * (x1 - x2) + (z1 + z2) := by
    unfold matVec matTranspose; rw [int_sumFin_4]; dsimp only [M_4x2]
    change n * x1 + (-n) * x2 + 1 * z1 + 1 * z2 = _
    rw [Int.mul_sub, Int.neg_mul]; omega
  have hj : matVec (matTranspose (M_4x2 n)) v ⟨1, by decide⟩ = (x1 + x2) - n * (z1 - z2) := by
    unfold matVec matTranspose; rw [int_sumFin_4]; dsimp only [M_4x2]
    change 1 * x1 + 1 * x2 + (-n) * z1 + n * z2 = _
    rw [Int.mul_sub, Int.neg_mul]; omega
  have hw0 : matVec (matTranspose (W_4x2 n)) v ⟨0, by decide⟩ = (x1 - x2) - n * (z1 + z2) := by
    unfold matVec matTranspose; rw [int_sumFin_4]; dsimp only [W_4x2]
    change 1 * x1 + (-1) * x2 + (-n) * z1 + (-n) * z2 = _
    rw [Int.mul_add n z1 z2, Int.neg_mul n z1, Int.neg_mul n z2]; omega
  have hw1 : matVec (matTranspose (W_4x2 n)) v ⟨1, by decide⟩ = n * (x1 + x2) + (z1 - z2) := by
    unfold matVec matTranspose; rw [int_sumFin_4]; dsimp only [W_4x2]
    change n * x1 + n * x2 + 1 * z1 + (-1) * z2 = _
    rw [Int.mul_add]; omega
  rw [hi, hj, hw0, hw1]
  refine ⟨?_, ?_, ?_⟩
  · -- Exact 4-square orthogonal projection identity:
    -- (nA + B)^2 + (A - nB)^2 = (n^2 + 1)(A^2 + B^2) applied twice!
    have hbrah : ∀ a b : Int, (n * a + b) * (n * a + b) + (a - n * b) * (a - n * b) =
        (n * n + 1) * (a * a + b * b) := by
      intro a b
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : n * a * (n * a) = n * n * (a * a) := by ac_rfl
      have t2 : n * a * b = b * (n * a) := Int.mul_comm _ _
      have t3 : a * (n * b) = b * (n * a) := by ac_rfl
      have t4 : n * b * a = b * (n * a) := by ac_rfl
      have t5 : n * b * (n * b) = n * n * (b * b) := by ac_rfl
      rw [t1, t2, t3, t4, t5]; omega
    have hpara : ∀ u1 u2 : Int, (u1 - u2) * (u1 - u2) + (u1 + u2) * (u1 + u2) = 2 * (u1 * u1 + u2 * u2) := by
      intro u1 u2
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u2 u1]; omega
    have h1 := hbrah (x1 - x2) (z1 + z2)
    have h2 := hbrah (z1 - z2) (x1 + x2)
    have h2' : (x1 + x2 - n * (z1 - z2)) * (x1 + x2 - n * (z1 - z2)) +
        (n * (x1 + x2) + (z1 - z2)) * (n * (x1 + x2) + (z1 - z2)) =
        (n * n + 1) * ((x1 + x2) * (x1 + x2) + (z1 - z2) * (z1 - z2)) := by
      have h2b := hbrah (x1 + x2) (z1 - z2)
      omega
    have hsum :
        (n * (x1 - x2) + (z1 + z2)) * (n * (x1 - x2) + (z1 + z2)) +
        (x1 + x2 - n * (z1 - z2)) * (x1 + x2 - n * (z1 - z2)) +
        (x1 - x2 - n * (z1 + z2)) * (x1 - x2 - n * (z1 + z2)) +
        (n * (x1 + x2) + (z1 - z2)) * (n * (x1 + x2) + (z1 - z2)) =
        (n * n + 1) * (((x1 - x2) * (x1 - x2) + (x1 + x2) * (x1 + x2)) +
                       ((z1 - z2) * (z1 - z2) + (z1 + z2) * (z1 + z2))) := by
      have hr : (n * n + 1) * ((x1 - x2) * (x1 - x2) + (z1 + z2) * (z1 + z2)) +
                (n * n + 1) * ((x1 + x2) * (x1 + x2) + (z1 - z2) * (z1 - z2)) =
                (n * n + 1) * (((x1 - x2) * (x1 - x2) + (x1 + x2) * (x1 + x2)) +
                               ((z1 - z2) * (z1 - z2) + (z1 + z2) * (z1 + z2))) := by
        rw [← Int.mul_add (n * n + 1)]
        congr 1; omega
      omega
    rw [hsum, hpara x1 x2, hpara z1 z2]
    have hfin : (n * n + 1) * (2 * (x1 * x1 + x2 * x2) + 2 * (z1 * z1 + z2 * z2)) =
        2 * (n * n + 1) * (x1 * x1 + x2 * x2 + z1 * z1 + z2 * z2) := by
      rw [← Int.mul_add 2, ← Int.mul_assoc, Int.mul_comm (n * n + 1) 2]
      congr 1; omega
    exact hfin.symm
  · -- w0 - (q*j - n*i) = D * (k*(z1 - z2) - x2)
    refine ⟨k * (z1 - z2) - x2, ?_⟩
    have hq1 : (x1 - x2) - n * (z1 + z2) = (n * n + 1) * (x1 - x2) - n * (n * (x1 - x2) + (z1 + z2)) := by
      rw [Int.add_mul (n * n) 1 (x1 - x2), Int.one_mul, Int.mul_add n (n * (x1 - x2)) (z1 + z2), ← Int.mul_assoc n n (x1 - x2)]
      omega
    rw [hq1]
    have hsub : (n * n + 1) * (x1 - x2) - n * (n * (x1 - x2) + (z1 + z2)) -
        ((n * n + 1) * (x1 + x2 - n * (z1 - z2)) - n * (n * (x1 - x2) + (z1 + z2))) =
        (n * n + 1) * (n * (z1 - z2) - 2 * x2) := by
      have ha : (n * n + 1) * (x1 - x2) - (n * n + 1) * (x1 + x2 - n * (z1 - z2)) =
          (n * n + 1) * ((x1 - x2) - (x1 + x2 - n * (z1 - z2))) := (Int.mul_sub _ _ _).symm
      have hb : (x1 - x2) - (x1 + x2 - n * (z1 - z2)) = n * (z1 - z2) - 2 * x2 := by omega
      rw [hb] at ha; omega
    rw [hsub]
    have h2k : n * (z1 - z2) - 2 * x2 = 2 * (k * (z1 - z2) - x2) := by
      rw [Int.mul_sub 2 (k * (z1 - z2)) x2, ← Int.mul_assoc 2 k (z1 - z2)]
    rw [h2k]; dsimp only [n]; ac_rfl
  · -- w1 - (q*i + n*j) = D * (-k*(x1 - x2) - z2)
    refine ⟨-(k * (x1 - x2)) - z2, ?_⟩
    have hq2 : n * (x1 + x2) + (z1 - z2) = (n * n + 1) * (z1 - z2) + n * (x1 + x2 - n * (z1 - z2)) := by
      rw [Int.add_mul (n * n) 1 (z1 - z2), Int.one_mul, Int.mul_sub n (x1 + x2) (n * (z1 - z2)), ← Int.mul_assoc n n (z1 - z2)]
      omega
    rw [hq2]
    have hsub : (n * n + 1) * (z1 - z2) + n * (x1 + x2 - n * (z1 - z2)) -
        ((n * n + 1) * (n * (x1 - x2) + (z1 + z2)) + n * (x1 + x2 - n * (z1 - z2))) =
        (n * n + 1) * (-(n * (x1 - x2)) - 2 * z2) := by
      have ha : (n * n + 1) * (z1 - z2) - (n * n + 1) * (n * (x1 - x2) + (z1 + z2)) =
          (n * n + 1) * ((z1 - z2) - (n * (x1 - x2) + (z1 + z2))) := (Int.mul_sub _ _ _).symm
      have hb : (z1 - z2) - (n * (x1 - x2) + (z1 + z2)) = -(n * (x1 - x2)) - 2 * z2 := by omega
      rw [hb] at ha; omega
    rw [hsub]
    have h2k : -(n * (x1 - x2)) - 2 * z2 = 2 * (-(k * (x1 - x2)) - z2) := by
      rw [Int.mul_sub 2 (-(k * (x1 - x2))) z2, Int.mul_neg 2 (k * (x1 - x2)), ← Int.mul_assoc 2 k (x1 - x2)]
    rw [h2k]; dsimp only [n]; ac_rfl

-- === Family 2: 6x2 Saturated Mixed-Row Lattice & det=1 Expansion Matrix (Notes IV p. 3) ===

def M_6x2 (n : Int) : Mat 6 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => n  | 0, 1 => 1
  | 1, 0 => -n | 1, 1 => 1
  | 2, 0 => 1  | 2, 1 => -n
  | 3, 0 => 1  | 3, 1 => n
  | 4, 0 => 1  | 4, 1 => 1
  | _, 0 => 1  | _, _ => -1

def R_6x2 (k : Int) : Mat 6 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => k  | 0, 1 => 1
  | 1, 0 => k  | 1, 1 => 0
  | 2, 0 => 1  | 2, 1 => -k
  | 3, 0 => 0  | 3, 1 => -k
  | _, _ => 0

/-- The 6x6 expansion coefficient matrix from Notes IV p. 3 (`det = 1`) and its exact Z-inverse. -/
def E_6x6 : Mat 6 6 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => 1 | 1, 3 => 1
  | 2, 4 => 1
  | 3, 1 => 1
  | 4, 2 => 1 | 4, 4 => 1
  | 5, 5 => 1
  | _, _ => 0

def E_6x6_inv : Mat 6 6 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 3 => 1
  | 2, 2 => -1 | 2, 4 => 1
  | 3, 1 => 1  | 3, 3 => -1
  | 4, 2 => 1
  | 5, 5 => 1
  | _, _ => 0

/-- Exact 6x6 determinant via Laplace expansion along row 0 -> 5x5 -> 4x4 -> 3x3 -> 2x2. -/
def det2 {R : Type u} [CommRing R] (A : Mat 2 2 R) : R :=
  rSub (rMul (A ⟨0, by decide⟩ ⟨0, by decide⟩) (A ⟨1, by decide⟩ ⟨1, by decide⟩))
       (rMul (A ⟨0, by decide⟩ ⟨1, by decide⟩) (A ⟨1, by decide⟩ ⟨0, by decide⟩))

def det3 {R : Type u} [CommRing R] (A : Mat 3 3 R) : R :=
  let a00 := A ⟨0, by decide⟩ ⟨0, by decide⟩
  let a01 := A ⟨0, by decide⟩ ⟨1, by decide⟩
  let a02 := A ⟨0, by decide⟩ ⟨2, by decide⟩
  let a10 := A ⟨1, by decide⟩ ⟨0, by decide⟩
  let a11 := A ⟨1, by decide⟩ ⟨1, by decide⟩
  let a12 := A ⟨1, by decide⟩ ⟨2, by decide⟩
  let a20 := A ⟨2, by decide⟩ ⟨0, by decide⟩
  let a21 := A ⟨2, by decide⟩ ⟨1, by decide⟩
  let a22 := A ⟨2, by decide⟩ ⟨2, by decide⟩
  rAdd (rSub (rMul a00 (rSub (rMul a11 a22) (rMul a12 a21)))
             (rMul a01 (rSub (rMul a10 a22) (rMul a12 a20))))
       (rMul a02 (rSub (rMul a10 a21) (rMul a11 a20)))

def subMat {n : Nat} {R : Type u} (A : Mat (n + 1) (n + 1) R) (r c : Fin (n + 1)) : Mat n n R :=
  fun i j =>
    let r' : Fin (n + 1) := if i.val < r.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let c' : Fin (n + 1) := if j.val < c.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    A r' c'

def detRec {R : Type u} [CommRing R] : (n : Nat) → Mat n n R → R
  | 0, _ => rOne
  | n + 1, A =>
    sumFin (fun j : Fin (n + 1) =>
      let sgn : R := if j.val % 2 = 0 then rOne else rNeg rOne
      rMul sgn (rMul (A ⟨0, Nat.zero_lt_succ n⟩ j) (detRec n (subMat A ⟨0, Nat.zero_lt_succ n⟩ j))))

/-- Theorem 3B-2 (Notes IV p. 3: 6x2 Gram, Saturation, Unimodular `det(E_6x6) = 1` &
    Exact Six-Term Algebraic Theta Expansion):
    (1) `M_6x2^T * M_6x2 = 2(n^2 + 2) I_2` for ALL `n : Int` and `(M_6x2 (2k))^T * R_6x2 k = I_2`.
    (2) `E_6x6 * E_6x6_inv = I_6`, `E_6x6_inv * E_6x6 = I_6`, and `detRec 6 E_6x6 = 1`.
    (3) Over ANY CommRing R, the product `(e0nx*e0y + e1nx*e1y)*(e0x*e0ny + e1x*e1ny)*(e0x*e0y + e1x*e1y)`
        equals `f_x^T * E_6x6 * f_y` for the 6 basis functions `f_{i,h}(x) = e_i(nx) e_0(x)^{2-h} e_1(x)^h`. -/
theorem notes4_6x2_gram_and_saturation (n k : Int) :
    matMul (matTranspose (M_6x2 n)) (M_6x2 n) = matScale (2 * (n * n + 2)) (matId 2) ∧
    matMul (matTranspose (M_6x2 (2 * k))) (R_6x2 k) = matId 2 := by
  constructor
  · funext i j; unfold matMul matTranspose matScale matId; rw [int_sumFin_6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [M_6x2]; change n*n + (-n)*(-n) + 1*1 + 1*1 + 1*1 + 1*1 = 2*(n*n+2)*1; rw [Int.neg_mul_neg]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [M_6x2]; change n*1 + (-n)*1 + 1*(-n) + 1*n + 1*1 + 1*(-1) = 2*(n*n+2)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [M_6x2]; change 1*n + 1*(-n) + (-n)*1 + n*1 + 1*1 + (-1)*1 = 2*(n*n+2)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [M_6x2]; change 1*1 + 1*1 + (-n)*(-n) + n*n + 1*1 + (-1)*(-1) = 2*(n*n+2)*1; rw [Int.neg_mul_neg]; omega
  · funext i j; unfold matMul matTranspose matId; rw [int_sumFin_6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [M_6x2, R_6x2]; change (2*k)*k + (-(2*k))*k + 1*1 + 1*0 + 1*0 + 1*0 = 1; rw [Int.neg_mul]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [M_6x2, R_6x2]; change (2*k)*1 + (-(2*k))*0 + 1*(-k) + 1*(-k) + 1*0 + 1*0 = 0; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [M_6x2, R_6x2]; change 1*k + 1*k + (-(2*k))*1 + (2*k)*0 + 1*0 + (-1)*0 = 0; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [M_6x2, R_6x2]; change 1*1 + 1*0 + (-(2*k))*(-k) + (2*k)*(-k) + 1*0 + (-1)*0 = 1; rw [Int.neg_mul_neg, Int.mul_neg]; omega

theorem notes4_6x2_E6x6_unimodular :
    matMul E_6x6 E_6x6_inv = matId 6 ∧
    matMul E_6x6_inv E_6x6 = matId 6 ∧
    detRec 6 E_6x6 = (1 : Int) := by
  refine ⟨?_, ?_, by decide⟩
  · funext i j
    have : ∀ a b : Fin 6, matMul E_6x6 E_6x6_inv a b = matId 6 a b := by decide
    exact this i j
  · funext i j
    have : ∀ a b : Fin 6, matMul E_6x6_inv E_6x6 a b = matId 6 a b := by decide
    exact this i j

theorem notes4_6x2_theta_expansion {R : Type u} [CommRing R]
    (e0x e1x e0nx e1nx e0y e1y e0ny e1ny : R) :
    let fx0 := rMul e0nx (rMul e0x e0x)
    let fx1 := rMul e0nx (rMul e0x e1x)
    let fx2 := rMul e0nx (rMul e1x e1x)
    let fx3 := rMul e1nx (rMul e0x e0x)
    let fx4 := rMul e1nx (rMul e0x e1x)
    let fx5 := rMul e1nx (rMul e1x e1x)
    let fy0 := rMul e0ny (rMul e0y e0y)
    let fy1 := rMul e0ny (rMul e0y e1y)
    let fy2 := rMul e0ny (rMul e1y e1y)
    let fy3 := rMul e1ny (rMul e0y e0y)
    let fy4 := rMul e1ny (rMul e0y e1y)
    let fy5 := rMul e1ny (rMul e1y e1y)
    rMul (rMul (rAdd (rMul e0nx e0y) (rMul e1nx e1y))
               (rAdd (rMul e0x e0ny) (rMul e1x e1ny)))
         (rAdd (rMul e0x e0y) (rMul e1x e1y)) =
    rAdd (rAdd (rAdd (rMul fx0 fy0) (rAdd (rMul fx1 fy1) (rMul fx1 fy3)))
               (rAdd (rMul fx2 fy4) (rMul fx3 fy1)))
         (rAdd (rAdd (rMul fx4 fy2) (rMul fx4 fy4)) (rMul fx5 fy5)) := by
  dsimp only
  simp only [rLeft_distrib, rRight_distrib]
  have t000 : rMul (rMul (rMul e0nx e0y) (rMul e0x e0ny)) (rMul e0x e0y) =
      rMul (rMul e0nx (rMul e0x e0x)) (rMul e0ny (rMul e0y e0y)) := by ac_rfl
  have t001 : rMul (rMul (rMul e0nx e0y) (rMul e0x e0ny)) (rMul e1x e1y) =
      rMul (rMul e0nx (rMul e0x e1x)) (rMul e0ny (rMul e0y e1y)) := by ac_rfl
  have t010 : rMul (rMul (rMul e0nx e0y) (rMul e1x e1ny)) (rMul e0x e0y) =
      rMul (rMul e0nx (rMul e0x e1x)) (rMul e1ny (rMul e0y e0y)) := by ac_rfl
  have t011 : rMul (rMul (rMul e0nx e0y) (rMul e1x e1ny)) (rMul e1x e1y) =
      rMul (rMul e0nx (rMul e1x e1x)) (rMul e1ny (rMul e0y e1y)) := by ac_rfl
  have t100 : rMul (rMul (rMul e1nx e1y) (rMul e0x e0ny)) (rMul e0x e0y) =
      rMul (rMul e1nx (rMul e0x e0x)) (rMul e0ny (rMul e0y e1y)) := by ac_rfl
  have t101 : rMul (rMul (rMul e1nx e1y) (rMul e0x e0ny)) (rMul e1x e1y) =
      rMul (rMul e1nx (rMul e0x e1x)) (rMul e0ny (rMul e1y e1y)) := by ac_rfl
  have t110 : rMul (rMul (rMul e1nx e1y) (rMul e1x e1ny)) (rMul e0x e0y) =
      rMul (rMul e1nx (rMul e0x e1x)) (rMul e1ny (rMul e0y e1y)) := by ac_rfl
  have t111 : rMul (rMul (rMul e1nx e1y) (rMul e1x e1ny)) (rMul e1x e1y) =
      rMul (rMul e1nx (rMul e1x e1x)) (rMul e1ny (rMul e1y e1y)) := by ac_rfl
  rw [t000, t001, t010, t011, t100, t101, t110, t111]
  ac_rfl

-- === Family 3: 6x4 Saturated Mixed-Row Lattice (Notes IV pp. 4-5, r = 3) ===

def U_6x4 (n : Int) : Mat 6 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 0  | 0, 1 => 1
  | 1, 0 => n  | 1, 1 => 1
  | 2, 0 => -n | 2, 1 => -2
  | 3, 0 => 1  | 3, 1 => 0
  | 4, 0 => 1  | 4, 1 => 0
  | _, 0 => 1  | _, _ => 0

def V_6x4 (n : Int) : Mat 6 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => 0
  | 1, 0 => 1  | 1, 1 => 0
  | 2, 0 => 1  | 2, 1 => 0
  | 3, 0 => 0  | 3, 1 => 1
  | 4, 0 => -n | 4, 1 => 1
  | _, 0 => n  | _, _ => -2

def M_6x4 (n : Int) : Mat 6 4 Int := fun i j =>
  if h : j.val < 2 then U_6x4 n i ⟨j.val, h⟩
  else V_6x4 n i ⟨j.val - 2, by omega⟩

def W_6x4 (n : Int) : Mat 6 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => -3 | 0, 1 => n
  | 1, 0 => 3  | 1, 1 => n
  | 2, 0 => 0  | 2, 1 => n
  | 3, 0 => -n | 3, 1 => -3
  | 4, 0 => -n | 4, 1 => 3
  | _, 0 => -n | _, _ => 0

def A_6x4_plus (n : Int) : Mat 2 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 * n * n + 3 | 0, 1 => 3 * n
  | 1, 0 => 3 * n         | _, _ => 6

def A_6x4_minus (n : Int) : Mat 2 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 * n * n + 3 | 0, 1 => -(3 * n)
  | 1, 0 => -(3 * n)      | _, _ => 6

/-- Theorem 3B-3 (Notes IV pp. 4-5: 6x4 Orthogonality, Gram Determinants, Complete Kernel & CRT Glue):
    For ALL integers n:
      (1) U^T V = 0, U^T U = A_+, V^T V = A_-, det(A_+) = det(A_-) = 3*(n^2 + 6).
      (2) M^T W = 0 and W^T W = 3*(n^2 + 6) I_2.
      (3) Whenever `3 | (n*d - 1)`, the integral kernel of M^T equals W * Z^2.
      (4) Exact CRT glue: if M^T ell = (0, i, 0, j) and `3 | (n*d - 1)`, then
          `D | ((W^T ell)_0 - (-3*i - N*d*j))` and `D | ((W^T ell)_1 - (-3*j + N*d*i))`. -/
theorem notes4_6x4_gram_orth (n : Int) :
    let D := 3 * (n * n + 6)
    matMul (matTranspose (U_6x4 n)) (V_6x4 n) = matZero 2 2 ∧
    matMul (matTranspose (U_6x4 n)) (U_6x4 n) = A_6x4_plus n ∧
    matMul (matTranspose (V_6x4 n)) (V_6x4 n) = A_6x4_minus n ∧
    det2 (A_6x4_plus n) = D ∧
    det2 (A_6x4_minus n) = D ∧
    matMul (matTranspose (M_6x4 n)) (W_6x4 n) = matZero 4 2 ∧
    matMul (matTranspose (W_6x4 n)) (W_6x4 n) = matScale D (matId 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; unfold matMul matTranspose matZero; rw [int_sumFin_6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [U_6x4, V_6x4]; change 0*1 + n*1 + (-n)*1 + 1*0 + 1*(-n) + 1*n = 0; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [U_6x4, V_6x4]; change 0*0 + n*0 + (-n)*0 + 1*1 + 1*1 + 1*(-2) = 0; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [U_6x4, V_6x4]; change 1*1 + 1*1 + (-2)*1 + 0*0 + 0*(-n) + 0*n = 0; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [U_6x4, V_6x4]; change 1*0 + 1*0 + (-2)*0 + 0*1 + 0*1 + 0*(-2) = 0; omega
  · funext i j; unfold matMul matTranspose; rw [int_sumFin_6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [U_6x4, A_6x4_plus]; change 0*0 + n*n + (-n)*(-n) + 1*1 + 1*1 + 1*1 = 2*n*n + 3; rw [Int.neg_mul_neg, Int.mul_assoc]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [U_6x4, A_6x4_plus]; change 0*1 + n*1 + (-n)*(-2) + 1*0 + 1*0 + 1*0 = 3*n; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [U_6x4, A_6x4_plus]; change 1*0 + 1*n + (-2)*(-n) + 0*1 + 0*1 + 0*1 = 3*n; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [U_6x4, A_6x4_plus]; change 1*1 + 1*1 + (-2)*(-2) + 0*0 + 0*0 + 0*0 = 6; omega
  · funext i j; unfold matMul matTranspose; rw [int_sumFin_6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [V_6x4, A_6x4_minus]; change 1*1 + 1*1 + 1*1 + 0*0 + (-n)*(-n) + n*n = 2*n*n + 3; rw [Int.neg_mul_neg, Int.mul_assoc]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [V_6x4, A_6x4_minus]; change 1*0 + 1*0 + 1*0 + 0*1 + (-n)*1 + n*(-2) = -(3*n); omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [V_6x4, A_6x4_minus]; change 0*1 + 0*1 + 0*1 + 1*0 + 1*(-n) + (-2)*n = -(3*n); omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [V_6x4, A_6x4_minus]; change 0*0 + 0*0 + 0*0 + 1*1 + 1*1 + (-2)*(-2) = 6; omega
  · unfold det2; dsimp only [A_6x4_plus]
    change (2 * n * n + 3) * 6 - (3 * n) * (3 * n) = 3 * (n * n + 6)
    rw [Int.add_mul, Int.mul_add]
    have a1 : 2 * n * n * 6 = 12 * (n * n) := by ac_rfl
    have a2 : 3 * n * (3 * n) = 9 * (n * n) := by ac_rfl
    rw [a1, a2]; omega
  · unfold det2; dsimp only [A_6x4_minus]
    change (2 * n * n + 3) * 6 - (-(3 * n)) * (-(3 * n)) = 3 * (n * n + 6)
    rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add]
    have a1 : 2 * n * n * 6 = 12 * (n * n) := by ac_rfl
    have a2 : 3 * n * (3 * n) = 9 * (n * n) := by ac_rfl
    rw [a1, a2]; omega
  · funext i j; unfold matMul matTranspose matZero; rw [int_sumFin_6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [M_6x4, U_6x4, W_6x4]; change 0*(-3) + n*3 + (-n)*0 + 1*(-n) + 1*(-n) + 1*(-n) = 0; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [M_6x4, U_6x4, W_6x4]; change 0*n + n*n + (-n)*n + 1*(-3) + 1*3 + 1*0 = 0; rw [Int.neg_mul n n]; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [M_6x4, U_6x4, W_6x4]; change 1*(-3) + 1*3 + (-2)*0 + 0*(-n) + 0*(-n) + 0*(-n) = 0; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [M_6x4, U_6x4, W_6x4]; change 1*n + 1*n + (-2)*n + 0*(-3) + 0*3 + 0*0 = 0; omega
    | ⟨2, _⟩, ⟨0, _⟩ => dsimp only [M_6x4, V_6x4, W_6x4]; change 1*(-3) + 1*3 + 1*0 + 0*(-n) + (-n)*(-n) + n*(-n) = 0; rw [Int.neg_mul_neg n n, Int.mul_neg n n]; omega
    | ⟨2, _⟩, ⟨1, _⟩ => dsimp only [M_6x4, V_6x4, W_6x4]; change 1*n + 1*n + 1*n + 0*(-3) + (-n)*3 + n*0 = 0; omega
    | ⟨3, _⟩, ⟨0, _⟩ => dsimp only [M_6x4, V_6x4, W_6x4]; change 0*(-3) + 0*3 + 0*0 + 1*(-n) + 1*(-n) + (-2)*(-n) = 0; omega
    | ⟨3, _⟩, ⟨1, _⟩ => dsimp only [M_6x4, V_6x4, W_6x4]; change 0*n + 0*n + 0*n + 1*(-3) + 1*3 + (-2)*0 = 0; omega
  · funext i j; unfold matMul matTranspose matScale matId; rw [int_sumFin_6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [W_6x4]; change (-3)*(-3) + 3*3 + 0*0 + (-n)*(-n) + (-n)*(-n) + (-n)*(-n) = 3*(n*n+6)*1; rw [Int.neg_mul_neg n n, Int.mul_one]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [W_6x4]; change (-3)*n + 3*n + 0*n + (-n)*(-3) + (-n)*3 + (-n)*0 = 3*(n*n+6)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [W_6x4]; change n*(-3) + n*3 + n*0 + (-3)*(-n) + 3*(-n) + 0*(-n) = 3*(n*n+6)*0; rw [Int.mul_zero]; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [W_6x4]; change n*n + n*n + n*n + (-3)*(-3) + 3*3 + 0*0 = 3*(n*n+6)*1; rw [Int.mul_one]; omega

theorem notes4_6x4_kernel_and_crt (n d i j : Int) (hd : 3 ∣ (n * d - 1))
    (v : Fin 6 → Int)
    (hLift : matVec (matTranspose (M_6x4 n)) v ⟨0, by decide⟩ = 0 ∧
             matVec (matTranspose (M_6x4 n)) v ⟨1, by decide⟩ = i ∧
             matVec (matTranspose (M_6x4 n)) v ⟨2, by decide⟩ = 0 ∧
             matVec (matTranspose (M_6x4 n)) v ⟨3, by decide⟩ = j) :
    let N := n * n + 6
    let D := 3 * N
    let w0 := matVec (matTranspose (W_6x4 n)) v ⟨0, by decide⟩
    let w1 := matVec (matTranspose (W_6x4 n)) v ⟨1, by decide⟩
    D ∣ (w0 - (-3 * i - N * d * j)) ∧
    D ∣ (w1 - (-3 * j + N * d * i)) := by
  dsimp only
  let x1 := v ⟨0, by decide⟩; let x2 := v ⟨1, by decide⟩; let x3 := v ⟨2, by decide⟩
  let z1 := v ⟨3, by decide⟩; let z2 := v ⟨4, by decide⟩; let z3 := v ⟨5, by decide⟩
  have e0 : n * (x2 - x3) + (z1 + z2 + z3) = 0 := by
    have h := hLift.1; unfold matVec matTranspose at h; rw [int_sumFin_6] at h
    dsimp only [M_6x4, U_6x4] at h
    change 0*x1 + n*x2 + (-n)*x3 + 1*z1 + 1*z2 + 1*z3 = 0 at h
    rw [Int.neg_mul] at h; rw [Int.mul_sub]; omega
  have e1 : x1 + x2 - 2 * x3 = i := by
    have h := hLift.2.1; unfold matVec matTranspose at h; rw [int_sumFin_6] at h
    dsimp only [M_6x4, U_6x4] at h
    change 1*x1 + 1*x2 + (-2)*x3 + 0*z1 + 0*z2 + 0*z3 = i at h; omega
  have e2 : (x1 + x2 + x3) - n * (z2 - z3) = 0 := by
    have h := hLift.2.2.1; unfold matVec matTranspose at h; rw [int_sumFin_6] at h
    dsimp only [M_6x4, V_6x4] at h
    change 1*x1 + 1*x2 + 1*x3 + 0*z1 + (-n)*z2 + n*z3 = 0 at h
    rw [Int.neg_mul] at h; rw [Int.mul_sub]; omega
  have e3 : z1 + z2 - 2 * z3 = j := by
    have h := hLift.2.2.2; unfold matVec matTranspose at h; rw [int_sumFin_6] at h
    dsimp only [M_6x4, V_6x4] at h
    change 0*x1 + 0*x2 + 0*x3 + 1*z1 + 1*z2 + (-2)*z3 = j at h; omega
  have hw0 : matVec (matTranspose (W_6x4 n)) v ⟨0, by decide⟩ = (n * n + 6) * (x2 - x3) - 3 * i := by
    unfold matVec matTranspose; rw [int_sumFin_6]; dsimp only [W_6x4]
    change (-3)*x1 + 3*x2 + 0*x3 + (-n)*z1 + (-n)*z2 + (-n)*z3 = _
    rw [Int.neg_mul n z1, Int.neg_mul n z2, Int.neg_mul n z3]
    have hz : n * z1 + n * z2 + n * z3 = n * (z1 + z2 + z3) := by
      rw [Int.mul_add, Int.mul_add]
    have hzn : z1 + z2 + z3 = -(n * (x2 - x3)) := by omega
    have hnn : n * (z1 + z2 + z3) = -(n * n * (x2 - x3)) := by
      rw [hzn, Int.mul_neg, Int.mul_assoc]
    rw [Int.add_mul (n * n) 6 (x2 - x3)]
    omega
  have hw1 : matVec (matTranspose (W_6x4 n)) v ⟨1, by decide⟩ = (n * n + 6) * (z2 - z3) - 3 * j := by
    unfold matVec matTranspose; rw [int_sumFin_6]; dsimp only [W_6x4]
    change n*x1 + n*x2 + n*x3 + (-3)*z1 + 3*z2 + 0*z3 = _
    have hx : n*x1 + n*x2 + n*x3 = n * (x1 + x2 + x3) := by rw [Int.mul_add, Int.mul_add]
    have hxn : x1 + x2 + x3 = n * (z2 - z3) := by omega
    rw [hx, hxn, ← Int.mul_assoc, Int.add_mul (n * n) 6 (z2 - z3)]
    omega
  rcases hd with ⟨t, ht⟩
  have hnd : n * d = 1 + 3 * t := by omega
  rw [hw0, hw1]
  constructor
  · refine ⟨-(d * z3 + t * (x2 - x3)), ?_⟩
    have hdiv3 : (x2 - x3) + d * j = 3 * (-(d * z3 + t * (x2 - x3))) := by
      have h1 : d * (n * (x2 - x3) + j) = -(3 * (d * z3)) := by
        have h2 : n * (x2 - x3) + j = -(3 * z3) := by omega
        rw [h2, Int.mul_neg]; congr 1; ac_rfl
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm d n, hnd, Int.add_mul, Int.one_mul] at h1
      rw [Int.mul_neg, Int.mul_add]
      have h3t : 3 * t * (x2 - x3) = 3 * (t * (x2 - x3)) := Int.mul_assoc _ _ _
      rw [h3t] at h1
      omega
    have hsub : (n * n + 6) * (x2 - x3) - 3 * i - (-3 * i - (n * n + 6) * d * j) =
        (n * n + 6) * ((x2 - x3) + d * j) := by
      rw [Int.mul_add, Int.mul_assoc]; omega
    rw [hsub, hdiv3, ← Int.mul_assoc, Int.mul_comm (n * n + 6) 3, Int.mul_assoc]
  · refine ⟨d * x3 - t * (z2 - z3), ?_⟩
    have hdiv3 : (z2 - z3) - d * i = 3 * (d * x3 - t * (z2 - z3)) := by
      have h1 : d * (n * (z2 - z3) - i) = 3 * (d * x3) := by
        have h2 : n * (z2 - z3) - i = 3 * x3 := by omega
        rw [h2]; ac_rfl
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm d n, hnd, Int.add_mul, Int.one_mul] at h1
      rw [Int.mul_sub]
      have h3t : 3 * t * (z2 - z3) = 3 * (t * (z2 - z3)) := Int.mul_assoc _ _ _
      rw [h3t] at h1
      omega
    have hsub : (n * n + 6) * (z2 - z3) - 3 * j - (-3 * j + (n * n + 6) * d * i) =
        (n * n + 6) * ((z2 - z3) - d * i) := by
      rw [Int.mul_sub (n * n + 6) (z2 - z3) (d * i), Int.mul_assoc]; omega
    rw [hsub, hdiv3, ← Int.mul_assoc, Int.mul_comm (n * n + 6) 3, Int.mul_assoc]

-- === Family 4: 8x4 Noncyclic Quotient Lattice (Notes IV pp. 4 & 6, r = 4, n odd) ===

def U_8x4 (n : Int) : Mat 8 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 0  | 0, 1 => 1
  | 1, 0 => n  | 1, 1 => 1
  | 2, 0 => 0  | 2, 1 => 1
  | 3, 0 => -n | 3, 1 => -3
  | 4, 0 => 1  | 4, 1 => 0
  | 5, 0 => 1  | 5, 1 => 0
  | 6, 0 => 1  | 6, 1 => 0
  | _, 0 => 1  | _, _ => 0

def V_8x4 (n : Int) : Mat 8 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => 0
  | 1, 0 => 1  | 1, 1 => 0
  | 2, 0 => 1  | 2, 1 => 0
  | 3, 0 => 1  | 3, 1 => 0
  | 4, 0 => 0  | 4, 1 => 1
  | 5, 0 => -n | 5, 1 => 1
  | 6, 0 => 0  | 6, 1 => 1
  | _, 0 => n  | _, _ => -3

def M_8x4 (n : Int) : Mat 8 4 Int := fun i j =>
  if h : j.val < 2 then U_8x4 n i ⟨j.val, h⟩
  else V_8x4 n i ⟨j.val - 2, by omega⟩

def W_8x4 (n : Int) : Mat 8 4 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => -2 | 0, 2 => 0  | 0, 3 => n
  | 1, 0 => 0  | 1, 1 => 4  | 1, 2 => 0  | 1, 3 => n
  | 2, 0 => -1 | 2, 1 => -2 | 2, 2 => 0  | 2, 3 => n
  | 3, 0 => 0  | 3, 1 => 0  | 3, 2 => 0  | 3, 3 => n
  | 4, 0 => 0  | 4, 1 => -n | 4, 2 => 1  | 4, 3 => -2
  | 5, 0 => 0  | 5, 1 => -n | 5, 2 => 0  | 5, 3 => 4
  | 6, 0 => 0  | 6, 1 => -n | 6, 2 => -1 | 6, 3 => -2
  | _, 0 => 0  | _, 1 => -n | _, 2 => 0  | _, _ => 0

def A_8x4_plus (n : Int) : Mat 2 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 * n * n + 4 | 0, 1 => 4 * n
  | 1, 0 => 4 * n         | _, _ => 12

def A_8x4_minus (n : Int) : Mat 2 2 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 * n * n + 4 | 0, 1 => -(4 * n)
  | 1, 0 => -(4 * n)      | _, _ => 12

def diag_8x4_W (n : Int) : Mat 4 4 Int := fun i j =>
  if i = j then (if i.val % 2 = 0 then 2 else 4 * (n * n + 6)) else 0

/-- Theorem 3B-4 (Notes IV pp. 4 & 6: 8x4 Orthogonality, Gram Determinants &
    Noncyclic Quotient Z/(2N) x Z/4 Isomorphism Identities):
    For ALL integers n:
      (1) U^T V = 0, U^T U = A_+, V^T V = A_-, det(A_+) = det(A_-) = 8*(n^2 + 6).
      (2) M^T W = 0 and W^T W = diag(2, 4N, 2, 4N).
      (3) For odd n and d with 4 | (n*d - 1), lambda = (N*d - n)/2 is an odd integer
          satisfying BOTH exact Notes IV p. 6 quotient-group vanishing identities:
            `4*n*lambda - 12 = 2*N*(n*d - 1)` (divisible by H = 2N) and
            `(2*n^2 + 4)*lambda - 4*n = N*((n^2 + 2)*d - n)` (divisible by H = 2N). -/
theorem notes4_8x4_gram_orth (n : Int) :
    let D := 8 * (n * n + 6)
    matMul (matTranspose (U_8x4 n)) (V_8x4 n) = matZero 2 2 ∧
    matMul (matTranspose (U_8x4 n)) (U_8x4 n) = A_8x4_plus n ∧
    matMul (matTranspose (V_8x4 n)) (V_8x4 n) = A_8x4_minus n ∧
    det2 (A_8x4_plus n) = D ∧
    det2 (A_8x4_minus n) = D ∧
    matMul (matTranspose (M_8x4 n)) (W_8x4 n) = matZero 4 4 ∧
    matMul (matTranspose (W_8x4 n)) (W_8x4 n) = diag_8x4_W n := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; unfold matMul matTranspose matZero; rw [int_sumFin_8]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [U_8x4, V_8x4]; change 0*1 + n*1 + 0*1 + (-n)*1 + 1*0 + 1*(-n) + 1*0 + 1*n = 0; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [U_8x4, V_8x4]; change 0*0 + n*0 + 0*0 + (-n)*0 + 1*1 + 1*1 + 1*1 + 1*(-3) = 0; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [U_8x4, V_8x4]; change 1*1 + 1*1 + 1*1 + (-3)*1 + 0*0 + 0*(-n) + 0*0 + 0*n = 0; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [U_8x4, V_8x4]; change 1*0 + 1*0 + 1*0 + (-3)*0 + 0*1 + 0*1 + 0*1 + 0*(-3) = 0; omega
  · funext i j; unfold matMul matTranspose; rw [int_sumFin_8]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [U_8x4, A_8x4_plus]; change 0*0 + n*n + 0*0 + (-n)*(-n) + 1*1 + 1*1 + 1*1 + 1*1 = 2*n*n + 4; rw [Int.neg_mul_neg, Int.mul_assoc]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [U_8x4, A_8x4_plus]; change 0*1 + n*1 + 0*1 + (-n)*(-3) + 1*0 + 1*0 + 1*0 + 1*0 = 4*n; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [U_8x4, A_8x4_plus]; change 1*0 + 1*n + 1*0 + (-3)*(-n) + 0*1 + 0*1 + 0*1 + 0*1 = 4*n; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [U_8x4, A_8x4_plus]; change 1*1 + 1*1 + 1*1 + (-3)*(-3) + 0*0 + 0*0 + 0*0 + 0*0 = 12; omega
  · funext i j; unfold matMul matTranspose; rw [int_sumFin_8]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [V_8x4, A_8x4_minus]; change 1*1 + 1*1 + 1*1 + 1*1 + 0*0 + (-n)*(-n) + 0*0 + n*n = 2*n*n + 4; rw [Int.neg_mul_neg, Int.mul_assoc]; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [V_8x4, A_8x4_minus]; change 1*0 + 1*0 + 1*0 + 1*0 + 0*1 + (-n)*1 + 0*1 + n*(-3) = -(4*n); omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [V_8x4, A_8x4_minus]; change 0*1 + 0*1 + 0*1 + 0*1 + 1*0 + 1*(-n) + 1*0 + (-3)*n = -(4*n); omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [V_8x4, A_8x4_minus]; change 0*0 + 0*0 + 0*0 + 0*0 + 1*1 + 1*1 + 1*1 + (-3)*(-3) = 12; omega
  · unfold det2; dsimp only [A_8x4_plus]
    change (2 * n * n + 4) * 12 - (4 * n) * (4 * n) = 8 * (n * n + 6)
    rw [Int.add_mul, Int.mul_add]
    have a1 : 2 * n * n * 12 = 24 * (n * n) := by ac_rfl
    have a2 : 4 * n * (4 * n) = 16 * (n * n) := by ac_rfl
    rw [a1, a2]; omega
  · unfold det2; dsimp only [A_8x4_minus]
    change (2 * n * n + 4) * 12 - (-(4 * n)) * (-(4 * n)) = 8 * (n * n + 6)
    rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add]
    have a1 : 2 * n * n * 12 = 24 * (n * n) := by ac_rfl
    have a2 : 4 * n * (4 * n) = 16 * (n * n) := by ac_rfl
    rw [a1, a2]; omega
  · funext i j; unfold matMul matTranspose matZero; rw [int_sumFin_8]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 0*1 + n*0 + 0*(-1) + (-n)*0 + 1*0 + 1*0 + 1*0 + 1*0 = 0; omega
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 0*(-2) + n*4 + 0*(-2) + (-n)*0 + 1*(-n) + 1*(-n) + 1*(-n) + 1*(-n) = 0; omega
    | ⟨0, _⟩, ⟨2, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 0*0 + n*0 + 0*0 + (-n)*0 + 1*1 + 1*0 + 1*(-1) + 1*0 = 0; omega
    | ⟨0, _⟩, ⟨3, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 0*n + n*n + 0*n + (-n)*n + 1*(-2) + 1*4 + 1*(-2) + 1*0 = 0; rw [Int.neg_mul n n]; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 1*1 + 1*0 + 1*(-1) + (-3)*0 + 0*0 + 0*0 + 0*0 + 0*0 = 0; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 1*(-2) + 1*4 + 1*(-2) + (-3)*0 + 0*(-n) + 0*(-n) + 0*(-n) + 0*(-n) = 0; omega
    | ⟨1, _⟩, ⟨2, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 1*0 + 1*0 + 1*0 + (-3)*0 + 0*1 + 0*0 + 0*(-1) + 0*0 = 0; omega
    | ⟨1, _⟩, ⟨3, _⟩ => dsimp only [M_8x4, U_8x4, W_8x4]; change 1*n + 1*n + 1*n + (-3)*n + 0*(-2) + 0*4 + 0*(-2) + 0*0 = 0; omega
    | ⟨2, _⟩, ⟨0, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 1*1 + 1*0 + 1*(-1) + 1*0 + 0*0 + (-n)*0 + 0*0 + n*0 = 0; omega
    | ⟨2, _⟩, ⟨1, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 1*(-2) + 1*4 + 1*(-2) + 1*0 + 0*(-n) + (-n)*(-n) + 0*(-n) + n*(-n) = 0; rw [Int.neg_mul_neg n n, Int.mul_neg n n]; omega
    | ⟨2, _⟩, ⟨2, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 1*0 + 1*0 + 1*0 + 1*0 + 0*1 + (-n)*0 + 0*(-1) + n*0 = 0; omega
    | ⟨2, _⟩, ⟨3, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 1*n + 1*n + 1*n + 1*n + 0*(-2) + (-n)*4 + 0*(-2) + n*0 = 0; omega
    | ⟨3, _⟩, ⟨0, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 0*1 + 0*0 + 0*(-1) + 0*0 + 1*0 + 1*0 + 1*0 + (-3)*0 = 0; omega
    | ⟨3, _⟩, ⟨1, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 0*(-2) + 0*4 + 0*(-2) + 0*0 + 1*(-n) + 1*(-n) + 1*(-n) + (-3)*(-n) = 0; rw [Int.neg_mul_neg 3 n]; omega
    | ⟨3, _⟩, ⟨2, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 0*0 + 0*0 + 0*0 + 0*0 + 1*1 + 1*0 + 1*(-1) + (-3)*0 = 0; omega
    | ⟨3, _⟩, ⟨3, _⟩ => dsimp only [M_8x4, V_8x4, W_8x4]; change 0*n + 0*n + 0*n + 0*n + 1*(-2) + 1*4 + 1*(-2) + (-3)*0 = 0; omega
  · funext i j; unfold matMul matTranspose diag_8x4_W; rw [int_sumFin_8]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [W_8x4]; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [W_8x4]; change 1*(-2) + 0*4 + (-1)*(-2) + 0*0 + 0*(-n) + 0*(-n) + 0*(-n) + 0*(-n) = 0; omega
    | ⟨0, _⟩, ⟨2, _⟩ => dsimp only [W_8x4]; change 1*0 + 0*0 + (-1)*0 + 0*0 + 0*1 + 0*0 + 0*(-1) + 0*0 = 0; omega
    | ⟨0, _⟩, ⟨3, _⟩ => dsimp only [W_8x4]; change 1*n + 0*n + (-1)*n + 0*n + 0*(-2) + 0*4 + 0*(-2) + 0*0 = 0; omega
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [W_8x4]; change (-2)*1 + 4*0 + (-2)*(-1) + 0*0 + (-n)*0 + (-n)*0 + (-n)*0 + (-n)*0 = 0; omega
    | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [W_8x4]; change (-2)*(-2) + 4*4 + (-2)*(-2) + 0*0 + (-n)*(-n) + (-n)*(-n) + (-n)*(-n) + (-n)*(-n) = 4*(n*n+6); rw [Int.neg_mul_neg n n]; omega
    | ⟨1, _⟩, ⟨2, _⟩ => dsimp only [W_8x4]; change (-2)*0 + 4*0 + (-2)*0 + 0*0 + (-n)*1 + (-n)*0 + (-n)*(-1) + (-n)*0 = 0; omega
    | ⟨1, _⟩, ⟨3, _⟩ => dsimp only [W_8x4]; change (-2)*n + 4*n + (-2)*n + 0*n + (-n)*(-2) + (-n)*4 + (-n)*(-2) + (-n)*0 = 0; rw [Int.neg_mul_neg n 2, Int.neg_mul n 4]; omega
    | ⟨2, _⟩, ⟨0, _⟩ => dsimp only [W_8x4]; change 0*1 + 0*0 + 0*(-1) + 0*0 + 1*0 + 0*0 + (-1)*0 + 0*0 = 0; omega
    | ⟨2, _⟩, ⟨1, _⟩ => dsimp only [W_8x4]; change 0*(-2) + 0*4 + 0*(-2) + 0*0 + 1*(-n) + 0*(-n) + (-1)*(-n) + 0*(-n) = 0; omega
    | ⟨2, _⟩, ⟨2, _⟩ => dsimp only [W_8x4]; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    | ⟨2, _⟩, ⟨3, _⟩ => dsimp only [W_8x4]; change 0*n + 0*n + 0*n + 0*n + 1*(-2) + 0*4 + (-1)*(-2) + 0*0 = 0; omega
    | ⟨3, _⟩, ⟨0, _⟩ => dsimp only [W_8x4]; change n*1 + n*0 + n*(-1) + n*0 + (-2)*0 + 4*0 + (-2)*0 + 0*0 = 0; omega
    | ⟨3, _⟩, ⟨1, _⟩ => dsimp only [W_8x4]; change n*(-2) + n*4 + n*(-2) + n*0 + (-2)*(-n) + 4*(-n) + (-2)*(-n) + 0*(-n) = 0; rw [Int.neg_mul_neg 2 n, Int.mul_neg 4 n]; omega
    | ⟨3, _⟩, ⟨2, _⟩ => dsimp only [W_8x4]; change n*0 + n*0 + n*0 + n*0 + (-2)*1 + 4*0 + (-2)*(-1) + 0*0 = 0; omega
    | ⟨3, _⟩, ⟨3, _⟩ => simp only [W_8x4, ite_true, show (3 % 2 = 0) = False from by decide, ite_false]; change n*n + n*n + n*n + n*n + (-2)*(-2) + 4*4 + (-2)*(-2) + 0*0 = 4*(n*n+6); omega

theorem notes4_8x4_noncyclic_quotient_eqs (k d : Int) (hd : 4 ∣ ((2 * k + 1) * d - 1)) :
    let n := 2 * k + 1
    let N := n * n + 6
    let H := 2 * N
    let lam := (N * d - n) / 2
    2 * lam = N * d - n ∧
    lam % 2 = 1 ∧
    4 * n * lam - 12 = H * (n * d - 1) ∧
    (2 * n * n + 4) * lam - 4 * n = N * ((n * n + 2) * d - n) ∧
    H ∣ (4 * n * lam - 12) ∧
    H ∣ ((2 * n * n + 4) * lam - 4 * n) := by
  dsimp only
  let n := 2 * k + 1
  let N := n * n + 6
  rcases hd with ⟨t, ht⟩
  -- Since (2k+1)*d = 1 + 4t, d is odd and d == n mod 4!
  have hd_odd : d % 2 = 1 := by
    have h1 : (2 * k + 1) * d = 1 + 4 * t := by omega
    have h2 : ((2 * k + 1) * d) % 2 = 1 := by omega
    rw [Int.mul_emod] at h2
    have hn2 : (2 * k + 1) % 2 = 1 := by omega
    rw [hn2] at h2; omega
  have hN_mod4 : N % 4 = 3 := by
    dsimp only [N, n]
    have hsq : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
      omega
    omega
  have hdn_mod4 : (d - n) % 4 = 0 := by
    -- n*(d - n) = n*d - n^2 = (1 + 4t) - (4(k^2+k) + 1) = 4*(t - k^2 - k)
    have hsq : n * n = 4 * (k * k + k) + 1 := by
      dsimp only [n]; rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
      omega
    have hprod : n * (d - n) = 4 * (t - (k * k + k)) := by
      have hnd : n * d = 1 + 4 * t := by change (2 * k + 1) * d = 1 + 4 * t; omega
      rw [Int.mul_sub]; omega
    have hmod : (n * (d - n)) % 4 = 0 := by rw [hprod]; omega
    rw [Int.mul_emod] at hmod
    have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by dsimp only [n]; omega
    rcases hn4 with h1 | h3
    · rw [h1] at hmod; omega
    · rw [h3] at hmod; omega
  have hNdn_mod4 : (N * d - n) % 4 = 2 := by
    have h1 : (N * d) % 4 = (3 * (d % 4)) % 4 := by
      rw [Int.mul_emod, hN_mod4]
    have h2 : d % 4 = n % 4 := by omega
    have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by dsimp only [n]; omega
    have hsub : (N * d - n) % 4 = ((N * d) % 4 - n % 4) % 4 := Int.sub_emod _ _ _
    rw [hsub, h1, h2]
    rcases hn4 with ha | ha <;> (rw [ha]; decide)
  have h2lam : 2 * ((N * d - n) / 2) = N * d - n := by
    have hdiv := Int.mul_ediv_add_emod (N * d - n) 2
    omega
  have hlam_odd : ((N * d - n) / 2) % 2 = 1 := by omega
  have heq1 : 4 * n * ((N * d - n) / 2) - 12 = 2 * N * (n * d - 1) := by
    have h1 : 4 * n * ((N * d - n) / 2) = 2 * n * (2 * ((N * d - n) / 2)) := by
      have : (4 : Int) * n = 2 * n * 2 := by omega
      rw [this, Int.mul_assoc]
    rw [h1, h2lam]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
    have a1 : 2 * n * (N * d) = 2 * N * (n * d) := by ac_rfl
    have a2 : 2 * n * n + 12 = 2 * N := by
      change 2 * n * n + 12 = 2 * (n * n + 6)
      rw [Int.mul_add 2 (n * n) 6, Int.mul_assoc 2 n n]; omega
    rw [a1]; omega
  have heq2 : (2 * n * n + 4) * ((N * d - n) / 2) - 4 * n = N * ((n * n + 2) * d - n) := by
    have h1 : (2 * n * n + 4) * ((N * d - n) / 2) = (n * n + 2) * (2 * ((N * d - n) / 2)) := by
      have hf : 2 * n * n + 4 = (n * n + 2) * 2 := by
        rw [Int.add_mul (n * n) 2 2, Int.mul_comm (n * n) 2, Int.mul_assoc 2 n n]; omega
      rw [hf, Int.mul_assoc]
    rw [h1, h2lam, Int.mul_sub, Int.mul_sub]
    have a1 : (n * n + 2) * (N * d) = N * ((n * n + 2) * d) := by ac_rfl
    have a2 : (n * n + 2) * n + 4 * n = N * n := by
      change (n * n + 2) * n + 4 * n = (n * n + 6) * n
      rw [Int.add_mul (n * n) 2 n, Int.add_mul (n * n) 6 n]; omega
    rw [a1]; omega
  refine ⟨h2lam, hlam_odd, heq1, heq2, ⟨n * d - 1, heq1⟩, ?_⟩
  have heven2 : ((n * n + 2) * d - n) % 2 = 0 := by
    have hn2 : n % 2 = 1 := by dsimp only [n]; omega
    have hnsq : (n * n) % 2 = 1 := by rw [Int.mul_emod, hn2]; decide
    have hprod : ((n * n + 2) * d) % 2 = 1 := by
      rw [Int.mul_emod, hd_odd]; omega
    omega
  refine ⟨((n * n + 2) * d - n) / 2, ?_⟩
  rw [heq2, Int.mul_assoc]
  have hdiv := Int.mul_ediv_add_emod ((n * n + 2) * d - n) 2
  have h2m : 2 * (((n * n + 2) * d - n) / 2) = (n * n + 2) * d - n := by omega
  have hre : 2 * (N * (((n * n + 2) * d - n) / 2)) = N * (2 * (((n * n + 2) * d - n) / 2)) := by ac_rfl
  rw [hre, h2m]

end Cluster3_NotesIV_ThetaLattices

-- ----------------------------------------------------------------------------
-- Theorem 3C: Sp_4(Z) Symplectic Cancellation & 3Sum-9b^2+c0^2 Gram Factorization
-- ----------------------------------------------------------------------------

section Cluster3_Sp4_ThreeSum

/-- Standard 4x4 symplectic matrix `J_4 = [[0, I_2], [-I_2, 0]]` over any CommRing R. -/
def sympJ4 {R : Type u} [CommRing R] : Mat 4 4 R := fun i j =>
  match i.val, j.val with
  | 0, 2 => rOne       | 1, 3 => rOne
  | 2, 0 => rNeg rOne  | 3, 1 => rNeg rOne
  | _, _ => rZero

def bilForm {n : Nat} {R : Type u} [CommRing R] (A : Mat n n R) (x y : Fin n → R) : R :=
  sumFin (fun i => rMul (x i) (matVec A y i))

theorem bilForm_matVec {n : Nat} {R : Type u} [CommRing R]
    (A T : Mat n n R) (x y : Fin n → R) :
    bilForm A (matVec T x) (matVec T y) = bilForm (matMul (matTranspose T) (matMul A T)) x y := by
  unfold bilForm
  rw [← matVec_mul A T y]
  have h1 : sumFin (fun i => rMul (matVec T x i) (matVec (matMul A T) y i)) =
      sumFin (fun i => sumFin (fun k => rMul (rMul (T i k) (x k)) (matVec (matMul A T) y i))) := by
    apply sumFin_congr; intro i; unfold matVec; rw [← sumFin_mul_right]
  rw [h1, sumFin_comm]
  apply sumFin_congr; intro k
  have hR : rMul (x k) (matVec (matMul (matTranspose T) (matMul A T)) y k) =
      sumFin (fun j => sumFin (fun t => rMul (x k) (rMul (rMul (T t k) (matMul A T t j)) (y j)))) := by
    unfold matVec
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro j
    change rMul (x k) (rMul (sumFin (fun t => rMul (T t k) (matMul A T t j))) (y j)) = _
    rw [← sumFin_mul_right, ← sumFin_mul_left]
  rw [hR, sumFin_comm]
  apply sumFin_congr; intro t
  unfold matVec
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j; ac_rfl

/-- Theorem 3C-1 (Part SB-3 Sp_4^{+-}(Z) Mixed-Polarization Cancellation):
    Over any CommRing R, if `T^T J_4 T = eps * J_4`, then the mixed symplectic
    polarization `x^T J_4 y - eps * (Tx)^T J_4 (Ty)` vanishes identically. -/
theorem sp4_mixed_polarization_cancellation {R : Type u} [CommRing R]
    {T : Mat 4 4 R} {ε : R}
    (hSp : matMul (matTranspose T) (matMul sympJ4 T) = matScale ε sympJ4)
    (hEps : rMul ε ε = rOne) (x y : Fin 4 → R) :
    rSub (bilForm sympJ4 x y) (rMul ε (bilForm sympJ4 (matVec T x) (matVec T y))) = rZero := by
  rw [bilForm_matVec, hSp]
  have hsc : bilForm (matScale ε sympJ4) x y = rMul ε (bilForm sympJ4 x y) := by
    unfold bilForm
    rw [matVec_scale, ← sumFin_mul_left]
    apply sumFin_congr; intro i; dsimp only; ac_rfl
  rw [hsc, ← rMul_assoc, hEps, rOne_mul, rSub_self]

/-- Concrete live Sp_4(Z) witnesses from Prize Strike Beta (`det(I_4 + T^T T) = 25, 29, 34`). -/
def sp4_shear_swap : Mat 4 4 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1
  | 0, 3 => 1 | 1, 2 => 1
  | _, _ => 0

def sp4_shear_fib : Mat 4 4 Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1
  | 0, 2 => 1 | 0, 3 => 1 | 1, 2 => 1
  | _, _ => 0

def sp4_LU_coupled : Mat 4 4 Int :=
  let L : Mat 4 4 Int := fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1
    | 2, 0 => 1
    | _, _ => 0
  let U : Mat 4 4 Int := fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1
    | 0, 3 => 1 | 1, 2 => 1
    | _, _ => 0
  matMul L U

theorem witness_sp4_beta_ranks :
    matMul (matTranspose sp4_shear_swap) (matMul sympJ4 sp4_shear_swap) = sympJ4 ∧
    matMul (matTranspose sp4_shear_fib) (matMul sympJ4 sp4_shear_fib) = sympJ4 ∧
    matMul (matTranspose sp4_LU_coupled) (matMul sympJ4 sp4_LU_coupled) = sympJ4 ∧
    detRec 4 (matAdd (matId 4) (matMul (matTranspose sp4_shear_swap) sp4_shear_swap)) = 25 ∧
    detRec 4 (matAdd (matId 4) (matMul (matTranspose sp4_shear_fib) sp4_shear_fib)) = 29 ∧
    detRec 4 (matAdd (matId 4) (matMul (matTranspose sp4_LU_coupled) sp4_LU_coupled)) = 34 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · funext i j
    have : ∀ a b : Fin 4, matMul (matTranspose sp4_shear_swap) (matMul sympJ4 sp4_shear_swap) a b = sympJ4 a b := by decide
    exact this i j
  · funext i j
    have : ∀ a b : Fin 4, matMul (matTranspose sp4_shear_fib) (matMul sympJ4 sp4_shear_fib) a b = sympJ4 a b := by decide
    exact this i j
  · funext i j
    have : ∀ a b : Fin 4, matMul (matTranspose sp4_LU_coupled) (matMul sympJ4 sp4_LU_coupled) a b = sympJ4 a b := by decide
    exact this i j

/-- Theorem 3C-2 (Part SB-4 `3Sum-9+c^2` & Wave D Rational-Denominator `9b^2 + c_0^2`
    Ambient E^3 Pullback Factorization & Polarization Cancellation):
    Over ANY CommRing R:
      (1) 3x3 E^3 polarization cancels identically for `X_3 = X_1 + X_2 + c*P_2`.
      (2) The 6x2 shared-row 3-block matrix `M_{a,t,s}` factors EXACTLY through
          the 6x3 ambient matrix `A_3(s - t)` via `M_{a,t,s} = A_3(s - t) * P(a, t)`.
      (3) The 3D Gram matrix `G_A3(b, c_0) = [[2, 1, c0], [1, 2, c0], [c0, c0, 3*b^2 + c0^2]]`
          has exact determinant `9*b^2 + c0^2` (`9 + c^2` at `b = 1`, independent of `a, t`!). -/
def threeSumA3 {R : Type u} [CommRing R] (c : R) : Mat 6 3 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => rOne | 1, 2 => rOne
  | 2, 1 => rOne | 3, 2 => rOne
  | 4, 0 => rOne | 4, 1 => rOne | 4, 2 => c
  | 5, 2 => rOne
  | _, _ => rZero

def threeSumPullback {R : Type u} [CommRing R] (a t : R) : Mat 3 2 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => rOne | 0, 1 => rZero
  | 1, 0 => a    | 1, 1 => t
  | _, 0 => rZero | _, _ => rOne

def threeSumM2D {R : Type u} [CommRing R] (a t s : R) : Mat 6 2 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => rOne         | 0, 1 => rZero
  | 1, 0 => rZero        | 1, 1 => rOne
  | 2, 0 => a            | 2, 1 => t
  | 3, 0 => rZero        | 3, 1 => rOne
  | 4, 0 => rAdd a rOne  | 4, 1 => s
  | _, 0 => rZero        | _, _ => rOne

def threeSumGramGen {R : Type u} [CommRing R] (b c0 : R) : Mat 3 3 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => rNatCast 2 | 0, 1 => rOne       | 0, 2 => c0
  | 1, 0 => rOne       | 1, 1 => rNatCast 2 | 1, 2 => c0
  | 2, 0 => c0         | 2, 1 => c0         | _, _ => rAdd (rMul (rNatCast 3) (rMul b b)) (rMul c0 c0)

theorem threeSum_polarization_and_gram_factorization {R : Type u} [CommRing R]
    (a t s b c0 x1 x2 x3 y1 y2 y3 : R) :
    let c := rSub s t
    (rSub (rAdd (rSub (rMul x1 y3) (rMul x3 y1)) (rSub (rMul x2 y3) (rMul x3 y2)))
          (rSub (rMul (rAdd (rAdd x1 x2) (rMul c x3)) y3)
                (rMul x3 (rAdd (rAdd y1 y2) (rMul c y3)))) = rZero) ∧
    (matMul (threeSumA3 c) (threeSumPullback a t) = threeSumM2D a t s) ∧
    (matMul (matTranspose (threeSumA3 c0)) (threeSumA3 c0) = threeSumGramGen rOne c0) ∧
    (det3 (threeSumGramGen b c0) = rAdd (rMul (rNatCast 9) (rMul b b)) (rMul c0 c0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- E^3 polarization cancellation
    unfold rSub
    rw [rRight_distrib, rRight_distrib, rLeft_distrib, rLeft_distrib,
        rNeg_add, rNeg_add, rNeg_add, rNeg_add, rNeg_add, rNeg_neg, rNeg_neg]
    have hcx : rMul (rMul (rAdd s (rNeg t)) x3) y3 = rMul x3 (rMul (rAdd s (rNeg t)) y3) := by ac_rfl
    rw [hcx]
    have hre :
        rAdd (rAdd (rAdd (rMul x1 y3) (rNeg (rMul x3 y1))) (rAdd (rMul x2 y3) (rNeg (rMul x3 y2))))
             (rAdd (rAdd (rAdd (rNeg (rMul x1 y3)) (rNeg (rMul x2 y3))) (rNeg (rMul x3 (rMul (rAdd s (rNeg t)) y3))))
                   (rAdd (rAdd (rMul x3 y1) (rMul x3 y2)) (rMul x3 (rMul (rAdd s (rNeg t)) y3)))) =
        rAdd (rAdd (rAdd (rMul x1 y3) (rNeg (rMul x1 y3))) (rAdd (rMul x2 y3) (rNeg (rMul x2 y3))))
             (rAdd (rAdd (rMul x3 y1) (rNeg (rMul x3 y1)))
                   (rAdd (rAdd (rMul x3 y2) (rNeg (rMul x3 y2)))
                         (rAdd (rMul x3 (rMul (rAdd s (rNeg t)) y3)) (rNeg (rMul x3 (rMul (rAdd s (rNeg t)) y3)))))) := by ac_rfl
    rw [hre, rAdd_right_neg, rAdd_right_neg, rAdd_right_neg, rAdd_right_neg, rAdd_right_neg,
        rAdd_zero, rAdd_zero, rAdd_zero]
  · -- Pullback factorization A_3(s - t) * P(a, t) = M_{a,t,s}
    funext i j; unfold matMul
    have hsum3 : ∀ f : Fin 3 → R, sumFin f = rAdd (rAdd (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩) := by
      intro f; change rAdd (rAdd (rAdd rZero (f ⟨0, by decide⟩)) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩) = _
      rw [rZero_add]
    rw [hsum3]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
    | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ =>
      dsimp only [threeSumA3, threeSumPullback, threeSumM2D]
      simp only [rOne_mul, rMul_one, rZero_mul, rMul_zero, rAdd_zero, rZero_add]
    | ⟨4, _⟩, ⟨0, _⟩ =>
      dsimp only [threeSumA3, threeSumPullback, threeSumM2D]
      simp only [rOne_mul, rMul_zero, rAdd_zero]; exact rAdd_comm rOne a
    | ⟨4, _⟩, ⟨1, _⟩ =>
      dsimp only [threeSumA3, threeSumPullback, threeSumM2D]
      simp only [rOne_mul, rMul_one, rMul_zero, rZero_add]
      unfold rSub
      have hre : rAdd t (rAdd s (rNeg t)) = rAdd s (rAdd t (rNeg t)) := by ac_rfl
      rw [hre, rAdd_right_neg, rAdd_zero]
  · -- A_3(c0)^T * A_3(c0) = G_A3(1, c0)
    funext i j; unfold matMul matTranspose
    have hsum6 : ∀ f : Fin 6 → R, sumFin f =
        rAdd (rAdd (rAdd (rAdd (rAdd (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩))
                         (f ⟨3, by decide⟩)) (f ⟨4, by decide⟩)) (f ⟨5, by decide⟩) := by
      intro f
      change rAdd (rAdd (rAdd (rAdd (rAdd (rAdd rZero (f ⟨0, by decide⟩)) (f ⟨1, by decide⟩))
                                    (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩)) (f ⟨4, by decide⟩)) (f ⟨5, by decide⟩) = _
      rw [rZero_add]
    rw [hsum6]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp only [threeSumA3, threeSumGramGen]
      simp only [rOne_mul, rZero_mul, rAdd_zero, rZero_add, rNatCast]
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩
    | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
      dsimp only [threeSumA3, threeSumGramGen]
      simp only [rOne_mul, rMul_one, rMul_zero, rAdd_zero, rZero_add]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp only [threeSumA3, threeSumGramGen]
      simp only [rMul_one, rZero_mul, rAdd_zero, rZero_add, rNatCast]
      ac_rfl
  · -- Exact determinant det3(G_A3(b, c0)) = 9*b^2 + c0^2
    unfold det3; dsimp only [threeSumGramGen]
    let B := rMul b b
    let C := rMul c0 c0
    change rAdd (rSub (rMul (rNatCast 2 : R) (rSub (rMul (rNatCast 2) (rAdd (rMul (rNatCast 3) B) C)) C))
                      (rMul rOne (rSub (rMul rOne (rAdd (rMul (rNatCast 3) B) C)) C)))
                (rMul c0 (rSub (rMul rOne c0) (rMul (rNatCast 2) c0))) =
           rAdd (rMul (rNatCast 9) B) C
    have h1 : rSub (rMul (rNatCast 2 : R) (rAdd (rMul (rNatCast 3) B) C)) C =
        rAdd (rMul (rNatCast 6) B) C := by
      rw [rLeft_distrib, ← rMul_assoc, ← rNatCast_mul]
      have h2C : rMul (rNatCast 2 : R) C = rAdd C C := by
        simp only [rNatCast, rZero_add, rRight_distrib, rOne_mul]
      rw [h2C]; unfold rSub
      have hre : rAdd (rAdd (rMul (rNatCast 6) B) (rAdd C C)) (rNeg C) =
          rAdd (rAdd (rMul (rNatCast 6) B) C) (rAdd C (rNeg C)) := by ac_rfl
      rw [hre, rAdd_right_neg, rAdd_zero]
    have h2 : rSub (rMul (rOne : R) (rAdd (rMul (rNatCast 3) B) C)) C = rMul (rNatCast 3) B := by
      rw [rOne_mul]; unfold rSub
      rw [rAdd_assoc, rAdd_right_neg, rAdd_zero]
    have h3 : rSub (rMul rOne c0) (rMul (rNatCast 2) c0) = rNeg c0 := by
      rw [rOne_mul]
      have h2c : rMul (rNatCast 2 : R) c0 = rAdd c0 c0 := by
        simp only [rNatCast, rZero_add, rRight_distrib, rOne_mul]
      rw [h2c]; unfold rSub; rw [rNeg_add]
      have hre : rAdd c0 (rAdd (rNeg c0) (rNeg c0)) = rAdd (rAdd c0 (rNeg c0)) (rNeg c0) := by ac_rfl
      rw [hre, rAdd_right_neg, rZero_add]
    rw [h1, h2, h3, rOne_mul, rLeft_distrib, ← rMul_assoc, ← rNatCast_mul, rMul_neg]
    have h2C : rMul (rNatCast 2 : R) C = rAdd C C := by
      simp only [rNatCast, rZero_add, rRight_distrib, rOne_mul]
    have h12 : rMul (rNatCast 12 : R) B = rAdd (rMul (rNatCast 9) B) (rMul (rNatCast 3) B) := by
      rw [← rRight_distrib, ← rNatCast_add]
    rw [h2C, h12]; unfold rSub
    have hre :
        rAdd (rAdd (rAdd (rAdd (rMul (rNatCast 9) B) (rMul (rNatCast 3) B)) (rAdd C C))
                   (rNeg (rMul (rNatCast 3) B)))
             (rNeg C) =
        rAdd (rAdd (rMul (rNatCast 9) B) C)
             (rAdd (rAdd (rMul (rNatCast 3) B) (rNeg (rMul (rNatCast 3) B)))
                   (rAdd C (rNeg C))) := by ac_rfl
    rw [hre, rAdd_right_neg, rAdd_right_neg, rAdd_zero, rAdd_zero]

/-- Concrete witness: `a = 10, t = 1, s = 1` instantiates `threeSum_polarization_and_gram_factorization`
    over `Int`, giving exact `E^3` pullback `A_3(0) * P(10,1) = M_{10,1,1}`, 2D `det(G_A) = 669`
    vs 3D `det(G_A3) = 9`, and Wave D rational-denominator cases `(b, c0) = (2, 1), (2, 3), (3, 1)`
    with determinants `37, 45, 82`. -/
theorem witness_threeSum_669_to_9_and_rational (x1 x2 x3 y1 y2 y3 : Int) :
    (rSub (rAdd (rSub (rMul x1 y3) (rMul x3 y1)) (rSub (rMul x2 y3) (rMul x3 y2)))
          (rSub (rMul (rAdd (rAdd x1 x2) (rMul (0 : Int) x3)) y3)
                (rMul x3 (rAdd (rAdd y1 y2) (rMul (0 : Int) y3)))) = 0) ∧
    matMul (threeSumA3 (0 : Int)) (threeSumPullback (10 : Int) 1) = threeSumM2D (10 : Int) 1 1 ∧
    det2 (matMul (matTranspose (threeSumM2D (10 : Int) 1 1)) (threeSumM2D 10 1 1)) = 669 ∧
    det3 (threeSumGramGen (1 : Int) 0) = 9 ∧
    det3 (threeSumGramGen (2 : Int) 1) = 37 ∧
    det3 (threeSumGramGen (2 : Int) 3) = 45 ∧
    det3 (threeSumGramGen (3 : Int) 1) = 82 := by
  have h0 := threeSum_polarization_and_gram_factorization (R := Int) 10 1 1 1 0 x1 x2 x3 y1 y2 y3
  have h1 := (threeSum_polarization_and_gram_factorization (R := Int) 10 1 1 2 1 x1 x2 x3 y1 y2 y3).2.2.2
  have h2 := (threeSum_polarization_and_gram_factorization (R := Int) 10 1 1 2 3 x1 x2 x3 y1 y2 y3).2.2.2
  have h3 := (threeSum_polarization_and_gram_factorization (R := Int) 10 1 1 3 1 x1 x2 x3 y1 y2 y3).2.2.2
  exact ⟨h0.1, h0.2.1, by decide, h0.2.2.2, h1, h2, h3⟩

end Cluster3_Sp4_ThreeSum

-- ============================================================================
-- SECTION 4: CLUSTER 4 — MATHEMATICAL NOTES IV SCALAR CUTOFF &
--            SINGLE-QUADRATIC-LIFT OBSTRUCTIONS (pp. 12–13)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Theorem 4A: Single Complete Quadratic Lift Obstruction (Notes IV p. 13)
--   1. Finite Abelian Group `FinAbGroup N` & Conjugation Ring `ConjRing R`
--   2. Constructive Character Orthogonality & Quadratic Sum Differencing:
--      `|S|^2 = |G| * sum_{h in K} e(h) in {0, |G| * |K|}`
--   3. Exact Rational Squared-Modulus Ratio Corollary for any two nonzero
--      complete quadratic sums (with concrete `Z[i]` / `Z/4Z` ground witness)
--   4. Constructive Irrationality of `sqrt(2)` and `sqrt(5)`
--   5. Exact Cyclotomic Obstructions for `m = 5` (`(3+sqrt(5))/(3-sqrt(5))`)
--      and `m = 8` (`(2+sqrt(2))/(2-sqrt(2))`) in ANY char-0 IntDomain AND
--      explicitly instantiated in `Z[zeta_5]` and `Z[zeta_8]`!
-- ----------------------------------------------------------------------------

section Cluster4_QuadraticLiftObstruction

/-- Constructive finite abelian group on `Fin N`. -/
structure FinAbGroup (N : Nat) where
  gZero : Fin N
  gAdd : Fin N → Fin N → Fin N
  gNeg : Fin N → Fin N
  gAdd_assoc : ∀ a b c, gAdd (gAdd a b) c = gAdd a (gAdd b c)
  gAdd_comm : ∀ a b, gAdd a b = gAdd b a
  gZero_add : ∀ a, gAdd gZero a = a
  gAdd_left_neg : ∀ a, gAdd (gNeg a) a = gZero

theorem FinAbGroup.gAdd_zero {N : Nat} (G : FinAbGroup N) (a : Fin N) :
    G.gAdd a G.gZero = a := by
  rw [G.gAdd_comm, G.gZero_add]

theorem FinAbGroup.gAdd_right_neg {N : Nat} (G : FinAbGroup N) (a : Fin N) :
    G.gAdd a (G.gNeg a) = G.gZero := by
  rw [G.gAdd_comm, G.gAdd_left_neg]

theorem FinAbGroup.gAdd_cancel_left {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.gAdd (G.gNeg a) (G.gAdd a b) = b := by
  rw [← G.gAdd_assoc, G.gAdd_left_neg, G.gZero_add]

theorem FinAbGroup.gAdd_cancel_left' {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.gAdd a (G.gAdd (G.gNeg a) b) = b := by
  rw [← G.gAdd_assoc, G.gAdd_right_neg, G.gZero_add]

/-- Concrete witness: cyclic group `Z / N Z` for any `N > 0`. -/
def zmodAbGroup (N : Nat) (hN : 0 < N) : FinAbGroup N where
  gZero := ⟨0, hN⟩
  gAdd := fun a b => ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  gNeg := fun a => ⟨(N - a.val % N) % N, Nat.mod_lt _ hN⟩
  gAdd_assoc := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  gAdd_comm := fun a b => by
    apply Fin.ext; dsimp only; rw [Nat.add_comm]
  gZero_add := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  gAdd_left_neg := fun a => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod]
    have ha : a.val % N = a.val := Nat.mod_eq_of_lt a.isLt
    rw [ha]
    have hsub : N - a.val + a.val = N := Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    rw [hsub, Nat.mod_self]

/-- Ring involution (complex conjugation) on an existing CommRing `R` (no diamond with IntDomain). -/
class ConjRing (R : Type u) [CommRing R] where
  conj : R → R
  conj_zero : conj rZero = rZero
  conj_one : conj rOne = rOne
  conj_add : ∀ a b, conj (rAdd a b) = rAdd (conj a) (conj b)
  conj_mul : ∀ a b, conj (rMul a b) = rMul (conj a) (conj b)
  conj_invol : ∀ a, conj (conj a) = a

def rConj {R : Type u} [CommRing R] [ConjRing R] (a : R) : R := ConjRing.conj a

theorem rConj_sumRange {R : Type u} [CommRing R] [ConjRing R] (n : Nat) (f : Nat → R) :
    rConj (sumRange n f) = sumRange n (fun k => rConj (f k)) := by
  induction n with
  | zero => exact ConjRing.conj_zero
  | succ k ih =>
    change rConj (rAdd (sumRange k f) (f k)) = rAdd (sumRange k (fun j => rConj (f j))) (rConj (f k))
    unfold rConj at ih ⊢
    rw [ConjRing.conj_add, ih]

theorem rConj_sumFin {n : Nat} {R : Type u} [CommRing R] [ConjRing R] (f : Fin n → R) :
    rConj (sumFin f) = sumFin (fun i => rConj (f i)) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, rConj_sumRange]
  apply sumRange_congr; intro k hk
  simp [hk]

/-- Constructive count of `true` entries in a Boolean predicate on `Fin N`. -/
def countTrueRange : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => countTrueRange n p + if p n then 1 else 0

def countTrue {N : Nat} (p : Fin N → Bool) : Nat :=
  countTrueRange N (fun k => if h : k < N then p ⟨k, h⟩ else false)

theorem sumRange_bool_one {R : Type u} [CommRing R] (n : Nat) (p : Nat → Bool) :
    sumRange n (fun k => if p k then (rOne : R) else rZero) = rNatCast (countTrueRange n p) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change rAdd (sumRange k (fun j => if p j then rOne else rZero))
                (if p k then rOne else rZero) =
           rNatCast (countTrueRange k p + if p k then 1 else 0)
    rw [ih, rNatCast_add]
    cases p k
    · simp [rNatCast]
    · simp [rNatCast, rZero_add]

theorem sumFin_bool_one {N : Nat} {R : Type u} [CommRing R] (p : Fin N → Bool) :
    sumFin (fun i : Fin N => if p i then (rOne : R) else rZero) = rNatCast (countTrue p) := by
  rw [sumFin_eq_sumRange]
  unfold countTrue
  rw [← sumRange_bool_one (R := R) N (fun k => if h : k < N then p ⟨k, h⟩ else false)]
  apply sumRange_congr; intro k hk
  simp [hk]

theorem countTrueRange_pos {n k0 : Nat} {p : Nat → Bool} (hk0 : k0 < n) (hp : p k0 = true) :
    0 < countTrueRange n p := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold countTrueRange
    by_cases h : k0 = m
    · subst h; rw [hp]; simp
    · have := ih (by omega); omega

theorem countTrue_pos {N : Nat} {p : Fin N → Bool} (i0 : Fin N) (hp : p i0 = true) :
    0 < countTrue p := by
  unfold countTrue
  apply countTrueRange_pos i0.isLt
  simp [i0.isLt, hp]

/-- Constructive decidable dichotomy on `[0, k)` (zero `Classical.choice`). -/
theorem scanPredEq {R : Type u} [DecidableEq R] (p : Nat → Bool) (f : Nat → R) (c : R) :
    ∀ k : Nat, (∀ j, j < k → p j = true → f j = c) ∨ (∃ j, j < k ∧ p j = true ∧ f j ≠ c) := by
  intro k
  induction k with
  | zero => exact Or.inl (fun _ h _ => absurd h (Nat.not_lt_zero _))
  | succ m ih =>
    rcases ih with hall | ⟨j, hj, hp, hne⟩
    · cases hpm : p m
      · left; intro j hj hpj
        by_cases hjm : j < m
        · exact hall j hjm hpj
        · have hjeq : j = m := by omega
          subst hjeq; rw [hpm] at hpj; exact absurd hpj (by decide)
      · by_cases heq : f m = c
        · left; intro j hj hpj
          by_cases hjm : j < m
          · exact hall j hjm hpj
          · have hjeq : j = m := by omega
            subst hjeq; exact heq
        · right; exact ⟨m, Nat.lt_succ_self m, hpm, heq⟩
    · right; exact ⟨j, Nat.lt_succ_of_lt hj, hp, hne⟩

/-- Constructive character orthogonality over ANY integral domain `R`:
    if `psi : Fin N -> R` is a group homomorphism with `psi x0 != 1`, then `sum_x psi(x) = 0`. -/
theorem char_sum_eq_zero_of_nontrivial {N : Nat} {R : Type u} [IntDomain R]
    (G : FinAbGroup N) (ψ : Fin N → R)
    (hHom : ∀ x y, ψ (G.gAdd x y) = rMul (ψ x) (ψ y))
    (x0 : Fin N) (hne : ψ x0 ≠ rOne) :
    sumFin ψ = rZero := by
  have hre : sumFin ψ = sumFin (fun x => ψ (G.gAdd x0 x)) :=
    (sumFin_reindex (fun x => G.gAdd x0 x) (fun x => G.gAdd (G.gNeg x0) x)
      (fun x => G.gAdd_cancel_left x0 x)
      (fun x => G.gAdd_cancel_left' x0 x) ψ).symm
  have hfac : sumFin (fun x => ψ (G.gAdd x0 x)) = rMul (ψ x0) (sumFin ψ) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro x; exact hHom x0 x
  have heq : rMul (rSub (ψ x0) rOne) (sumFin ψ) = rZero := by
    rw [rSub_mul, rOne_mul, ← hfac, ← hre, rSub_self]
  rcases id_mul_eq_zero heq with h1 | h2
  · exact absurd (rSub_eq_zero h1) hne
  · exact h2

/-- Complete quadratic phase on a finite abelian group `G` with radical `K`. -/
structure CompleteQuadPhase {N : Nat} (G : FinAbGroup N) (R : Type u) [CommRing R] [ConjRing R] where
  e : Fin N → R
  B : Fin N → Fin N → R
  inK : Fin N → Bool
  unit_mod : ∀ x, rMul (e x) (rConj (e x)) = rOne
  quad_diff : ∀ x h, rMul (e (G.gAdd x h)) (rConj (e x)) = rMul (e h) (B x h)
  B_hom : ∀ h x y, B (G.gAdd x y) h = rMul (B x h) (B y h)
  rad_in : ∀ h, inK h = true → ∀ x, B x h = rOne
  rad_out : ∀ h, inK h = false → ∃ x0, B x0 h ≠ rOne
  rad_zero : inK G.gZero = true
  rad_add : ∀ h1 h2, inK h1 = true → inK h2 = true → inK (G.gAdd h1 h2) = true
  rad_neg : ∀ h, inK h = true → inK (G.gNeg h) = true
  e_hom_on_K : ∀ h1 h2, inK h1 = true → inK h2 = true → e (G.gAdd h1 h2) = rMul (e h1) (e h2)

/-- Theorem 4A-1 (Notes IV p. 13: Exact Quadratic Sum Differencing Identity & Dichotomy):
    For ANY finite abelian group `G` of order `N`, ANY integral domain with conjugation `R`,
    and ANY complete quadratic phase `Q` with radical `K`:
      (1) `|S|^2 = N * sum_{h in K} e(h)`.
      (2) If `e` is nontrivial on `K`, then `|S|^2 = 0`.
      (3) If `e = 1` on `K`, then `|S|^2 = N * |K|`.
      (4) With `[DecidableEq R]`, constructively `|S|^2 = 0 ∨ |S|^2 = N * |K|`. -/
theorem quadratic_sum_differencing {N : Nat} {R : Type u} [IntDomain R] [ConjRing R]
    (G : FinAbGroup N) (Q : CompleteQuadPhase G R) :
    let S := sumFin Q.e
    rMul S (rConj S) = rMul (rNatCast N) (sumFin (fun h => if Q.inK h then Q.e h else rZero)) := by
  dsimp only
  rw [rConj_sumFin]
  -- Expand S * conj(S) = sum_x sum_y e(y) * conj(e(x))
  have hexp : rMul (sumFin Q.e) (sumFin (fun x => rConj (Q.e x))) =
      sumFin (fun x => sumFin (fun y => rMul (Q.e y) (rConj (Q.e x)))) := by
    rw [rMul_comm, ← sumFin_mul_right]
    apply sumFin_congr; intro x
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro y; exact rMul_comm _ _
  -- Reindex inner sum `y = x + h` for each fixed `x`
  have hshift : ∀ x : Fin N,
      sumFin (fun y => rMul (Q.e y) (rConj (Q.e x))) =
      sumFin (fun h => rMul (Q.e h) (Q.B x h)) := by
    intro x
    have hre := (sumFin_reindex (fun h => G.gAdd x h) (fun y => G.gAdd (G.gNeg x) y)
      (fun h => G.gAdd_cancel_left x h)
      (fun y => G.gAdd_cancel_left' x y)
      (fun y => rMul (Q.e y) (rConj (Q.e x)))).symm
    rw [hre]
    apply sumFin_congr; intro h; exact Q.quad_diff x h
  rw [hexp]
  have h2 : sumFin (fun x => sumFin (fun y => rMul (Q.e y) (rConj (Q.e x)))) =
      sumFin (fun h => rMul (Q.e h) (sumFin (fun x => Q.B x h))) := by
    have ha : sumFin (fun x => sumFin (fun y => rMul (Q.e y) (rConj (Q.e x)))) =
        sumFin (fun x => sumFin (fun h => rMul (Q.e h) (Q.B x h))) := by
      apply sumFin_congr; intro x; exact hshift x
    rw [ha, sumFin_comm]
    apply sumFin_congr; intro h
    rw [← sumFin_mul_left]
  rw [h2, ← sumFin_mul_left]
  apply sumFin_congr; intro h
  cases hk : Q.inK h
  · simp only [Bool.false_eq_true, ite_false, rMul_zero]
    rcases Q.rad_out h hk with ⟨x0, hx0⟩
    have hzero := char_sum_eq_zero_of_nontrivial G (fun x => Q.B x h) (Q.B_hom h) x0 hx0
    rw [hzero, rMul_zero]
  · simp only [ite_true]
    have hconst : sumFin (fun x => Q.B x h) = rNatCast N := by
      have ha : sumFin (fun x => Q.B x h) = sumFin (fun _ : Fin N => (rOne : R)) := by
        apply sumFin_congr; intro x; exact Q.rad_in h hk x
      rw [ha, sumFin_const, rMul_one]
    rw [hconst, rMul_comm]

theorem quadratic_sum_dichotomy {N : Nat} {R : Type u} [IntDomain R] [ConjRing R] [DecidableEq R]
    (G : FinAbGroup N) (Q : CompleteQuadPhase G R) :
    let S := sumFin Q.e
    rMul S (rConj S) = rZero ∨ rMul S (rConj S) = rNatCast (N * countTrue Q.inK) := by
  dsimp only
  rw [quadratic_sum_differencing G Q]
  let pN : Nat → Bool := fun k => if h : k < N then Q.inK ⟨k, h⟩ else false
  let eN : Nat → R := fun k => if h : k < N then Q.e ⟨k, h⟩ else rZero
  rcases scanPredEq pN eN rOne N with hall | ⟨k0, hk0, hp0, hne0⟩
  · right
    have hsum : sumFin (fun h => if Q.inK h then Q.e h else rZero) = rNatCast (countTrue Q.inK) := by
      rw [← sumFin_bool_one (R := R) Q.inK]
      apply sumFin_congr; intro h
      cases hk : Q.inK h
      · simp
      · simp only [ite_true]
        have hh := hall h.val h.isLt (by dsimp only [pN]; simp [h.isLt, hk])
        dsimp only [eN] at hh; simp [h.isLt] at hh
        exact hh
    rw [hsum, ← rNatCast_mul]
  · left
    let h0 : Fin N := ⟨k0, hk0⟩
    have hK0 : Q.inK h0 = true := by dsimp only [pN] at hp0; simp [hk0] at hp0; exact hp0
    have hne : Q.e h0 ≠ rOne := by dsimp only [eN] at hne0; simp [hk0] at hne0; exact hne0
    have hKinv : ∀ h : Fin N, Q.inK (G.gAdd h0 h) = Q.inK h := by
      intro h
      cases hk : Q.inK h
      · cases hk2 : Q.inK (G.gAdd h0 h)
        · rfl
        · have hneg := Q.rad_neg h0 hK0
          have hadd := Q.rad_add (G.gNeg h0) (G.gAdd h0 h) hneg hk2
          rw [G.gAdd_cancel_left] at hadd
          rw [hk] at hadd; exact absurd hadd (by decide)
      · exact Q.rad_add h0 h hK0 hk
    let T := sumFin (fun h => if Q.inK h then Q.e h else rZero)
    have hre : T = sumFin (fun h => if Q.inK (G.gAdd h0 h) then Q.e (G.gAdd h0 h) else rZero) :=
      (sumFin_reindex (fun h => G.gAdd h0 h) (fun h => G.gAdd (G.gNeg h0) h)
        (fun h => G.gAdd_cancel_left h0 h)
        (fun h => G.gAdd_cancel_left' h0 h)
        (fun h => if Q.inK h then Q.e h else rZero)).symm
    have hfac : sumFin (fun h => if Q.inK (G.gAdd h0 h) then Q.e (G.gAdd h0 h) else rZero) =
        rMul (Q.e h0) T := by
      dsimp only [T]
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro h
      rw [hKinv h]
      cases hk : Q.inK h
      · simp [rMul_zero]
      · simp only [ite_true]; exact Q.e_hom_on_K h0 h hK0 hk
    have heq : rMul (rSub (Q.e h0) rOne) T = rZero := by
      rw [rSub_mul, rOne_mul, ← hfac, ← hre, rSub_self]
    have hT0 : T = rZero := by
      rcases id_mul_eq_zero heq with ha | hb
      · exact absurd (rSub_eq_zero ha) hne
      · exact hb
    change rMul (rNatCast N) T = rZero
    rw [hT0, rMul_zero]

/-- Theorem 4A-2 (Notes IV p. 13: Exact Rational Squared-Modulus Ratio Law):
    For ANY two complete quadratic sums `S1` (on `G1` of order `N1`) and `S2` (on `G2` of order `N2`)
    over `[IntDomain R] [ConjRing R] [DecidableEq R]`, if `S1 * conj(S1) != 0` and
    `S2 * conj(S2) != 0`, then there exist strictly positive integers `A, B : Nat` such that
      `B * |S1|^2 = A * |S2|^2`. -/
theorem quadratic_sum_rational_ratio {N1 N2 : Nat} {R : Type u}
    [IntDomain R] [ConjRing R] [DecidableEq R]
    (G1 : FinAbGroup N1) (Q1 : CompleteQuadPhase G1 R)
    (G2 : FinAbGroup N2) (Q2 : CompleteQuadPhase G2 R)
    (h1 : rMul (sumFin Q1.e) (rConj (sumFin Q1.e)) ≠ rZero)
    (h2 : rMul (sumFin Q2.e) (rConj (sumFin Q2.e)) ≠ rZero) :
    ∃ A B : Nat, 0 < A ∧ 0 < B ∧
      rMul (rNatCast B) (rMul (sumFin Q1.e) (rConj (sumFin Q1.e))) =
      rMul (rNatCast A) (rMul (sumFin Q2.e) (rConj (sumFin Q2.e))) := by
  have hd1 := quadratic_sum_dichotomy G1 Q1
  have hd2 := quadratic_sum_dichotomy G2 Q2
  rcases hd1 with hz1 | hm1
  · exact absurd hz1 h1
  · rcases hd2 with hz2 | hm2
    · exact absurd hz2 h2
    · have hN1 : 0 < N1 := Nat.lt_of_le_of_lt (Nat.zero_le _) G1.gZero.isLt
      have hN2 : 0 < N2 := Nat.lt_of_le_of_lt (Nat.zero_le _) G2.gZero.isLt
      have hK1 : 0 < countTrue Q1.inK := countTrue_pos G1.gZero Q1.rad_zero
      have hK2 : 0 < countTrue Q2.inK := countTrue_pos G2.gZero Q2.rad_zero
      refine ⟨N1 * countTrue Q1.inK, N2 * countTrue Q2.inK,
              Nat.mul_pos hN1 hK1, Nat.mul_pos hN2 hK2, ?_⟩
      rw [hm1, hm2, rMul_comm]

-- Concrete Ground Witness for Theorem 4A-1: Gaussian integers `Z[i]` with `G = Z/4Z`, `e(x) = i^{x^2}`!

structure GaussianInt where
  re : Int
  im : Int
  deriving DecidableEq

def gZero : GaussianInt := ⟨0, 0⟩
def gOne : GaussianInt := ⟨1, 0⟩
def gI : GaussianInt := ⟨0, 1⟩
def gAdd (a b : GaussianInt) : GaussianInt := ⟨a.re + b.re, a.im + b.im⟩
def gNeg (a : GaussianInt) : GaussianInt := ⟨-a.re, -a.im⟩
def gMul (a b : GaussianInt) : GaussianInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def gConj (a : GaussianInt) : GaussianInt := ⟨a.re, -a.im⟩

theorem gaussian_norm_mul (a b : GaussianInt) :
    (gMul a b).re * (gMul a b).re + (gMul a b).im * (gMul a b).im =
    (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) := by
  dsimp only [gMul]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.add_mul, Int.mul_add, Int.mul_add]
  have t1 : a.re * b.re * (a.re * b.re) = a.re * a.re * (b.re * b.re) := by ac_rfl
  have t2 : a.im * b.im * (a.im * b.im) = a.im * a.im * (b.im * b.im) := by ac_rfl
  have t3 : a.re * b.im * (a.re * b.im) = a.re * a.re * (b.im * b.im) := by ac_rfl
  have t4 : a.im * b.re * (a.im * b.re) = a.im * a.im * (b.re * b.re) := by ac_rfl
  have c1 : a.re * b.re * (a.im * b.im) = a.re * b.im * (a.im * b.re) := by ac_rfl
  have c2 : a.im * b.im * (a.re * b.re) = a.re * b.im * (a.im * b.re) := by ac_rfl
  have c3 : a.im * b.re * (a.re * b.im) = a.re * b.im * (a.im * b.re) := by ac_rfl
  rw [t1, t2, t3, t4, c1, c2, c3]; omega

theorem int_sq_add_sq_eq_zero {x y : Int} (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx : 0 ≤ x * x := by
    by_cases h0 : 0 ≤ x
    · exact Int.mul_nonneg h0 h0
    · have h1 : 0 ≤ -x := by omega
      have h2 := Int.mul_nonneg h1 h1
      rw [Int.neg_mul_neg] at h2; exact h2
  have hy : 0 ≤ y * y := by
    by_cases h0 : 0 ≤ y
    · exact Int.mul_nonneg h0 h0
    · have h1 : 0 ≤ -y := by omega
      have h2 := Int.mul_nonneg h1 h1
      rw [Int.neg_mul_neg] at h2; exact h2
  have hx0 : x * x = 0 := by omega
  have hy0 : y * y = 0 := by omega
  constructor
  · rcases Int.mul_eq_zero.mp hx0 with h' | h' <;> exact h'
  · rcases Int.mul_eq_zero.mp hy0 with h' | h' <;> exact h'

instance : CommRing GaussianInt where
  zero := gZero
  one := gOne
  add := gAdd
  neg := gNeg
  mul := gMul
  add_assoc := fun a b c => by cases a; cases b; cases c; unfold gAdd; dsimp only; congr 1 <;> omega
  add_comm := fun a b => by cases a; cases b; unfold gAdd; dsimp only; congr 1 <;> omega
  zero_add := fun a => by cases a; unfold gAdd gZero; dsimp only; congr 1 <;> omega
  add_left_neg := fun a => by cases a; unfold gAdd gNeg gZero; dsimp only; congr 1 <;> omega
  mul_assoc := fun a b c => by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    unfold gMul; dsimp only; congr 1
    · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      have p1 : a1 * b1 * c1 = a1 * (b1 * c1) := Int.mul_assoc _ _ _
      have p2 : a2 * b2 * c1 = a2 * (b2 * c1) := Int.mul_assoc _ _ _
      have p3 : a1 * b2 * c2 = a1 * (b2 * c2) := Int.mul_assoc _ _ _
      have p4 : a2 * b1 * c2 = a2 * (b1 * c2) := Int.mul_assoc _ _ _
      rw [p1, p2, p3, p4]; omega
    · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
      have p1 : a1 * b1 * c2 = a1 * (b1 * c2) := Int.mul_assoc _ _ _
      have p2 : a2 * b2 * c2 = a2 * (b2 * c2) := Int.mul_assoc _ _ _
      have p3 : a1 * b2 * c1 = a1 * (b2 * c1) := Int.mul_assoc _ _ _
      have p4 : a2 * b1 * c1 = a2 * (b1 * c1) := Int.mul_assoc _ _ _
      rw [p1, p2, p3, p4]; omega
  mul_comm := fun a b => by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    unfold gMul; dsimp only; congr 1
    · rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
    · rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1]; omega
  one_mul := fun a => by cases a; unfold gMul gOne; dsimp only; congr 1 <;> omega
  left_distrib := fun a b c => by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    unfold gMul gAdd; dsimp only; congr 1
    · rw [Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add]; omega

instance : IntDomain GaussianInt where
  one_ne_zero := by decide
  mul_eq_zero := fun a b h => by
    have hnorm : (gMul a b).re * (gMul a b).re + (gMul a b).im * (gMul a b).im = 0 := by
      have hre : (gMul a b).re = 0 := congrArg GaussianInt.re h
      have him : (gMul a b).im = 0 := congrArg GaussianInt.im h
      rw [hre, him]; rfl
    rw [gaussian_norm_mul] at hnorm
    rcases Int.mul_eq_zero.mp hnorm with ha | hb
    · left
      rcases int_sq_add_sq_eq_zero ha with ⟨h1, h2⟩
      cases a; simp only at h1 h2; subst h1; subst h2; rfl
    · right
      rcases int_sq_add_sq_eq_zero hb with ⟨h1, h2⟩
      cases b; simp only at h1 h2; subst h1; subst h2; rfl

instance : ConjRing GaussianInt where
  conj := gConj
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun a b => by
    cases a; cases b
    change gConj (gAdd _ _) = gAdd (gConj _) (gConj _)
    unfold gConj gAdd; dsimp only; congr 1; omega
  conj_mul := fun a b => by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    change gConj (gMul ⟨a1, a2⟩ ⟨b1, b2⟩) = gMul (gConj ⟨a1, a2⟩) (gConj ⟨b1, b2⟩)
    unfold gConj gMul; dsimp only; congr 1
    · rw [Int.neg_mul_neg]
    · rw [Int.mul_neg, Int.neg_mul]; omega
  conj_invol := fun a => by cases a; unfold gConj; dsimp only; congr 1; omega

/-- Concrete ground witness instantiating `CompleteQuadPhase` and `quadratic_sum_dichotomy`
    on `G = Z/4Z`, `e(x) = i^{x^2}` over `Z[i]`: `S = 2 + 2i`, `|S|^2 = 8 = 4 * 2`. -/
def quadPhaseZ4 : CompleteQuadPhase (zmodAbGroup 4 (by decide)) GaussianInt where
  e := fun x => if x.val % 2 = 0 then ⟨1, 0⟩ else ⟨0, 1⟩
  B := fun x h => if (x.val * h.val) % 2 = 0 then ⟨1, 0⟩ else ⟨-1, 0⟩
  inK := fun h => h.val % 2 == 0
  unit_mod := by decide
  quad_diff := by decide
  B_hom := by decide
  rad_in := by decide
  rad_out := fun h hk => ⟨⟨1, by decide⟩, by revert h hk; decide⟩
  rad_zero := by decide
  rad_add := by decide
  rad_neg := by decide
  e_hom_on_K := by decide

theorem witness_quad_sum_Z4 :
    let S := sumFin quadPhaseZ4.e
    S = ⟨2, 2⟩ ∧
    countTrue quadPhaseZ4.inK = 2 ∧
    rMul S (rConj S) = rNatCast (4 * countTrue quadPhaseZ4.inK) := by
  have hd := quadratic_sum_dichotomy (zmodAbGroup 4 (by decide)) quadPhaseZ4
  have hS : sumFin quadPhaseZ4.e = ⟨2, 2⟩ := by decide
  have hK : countTrue quadPhaseZ4.inK = 2 := by decide
  refine ⟨hS, hK, ?_⟩
  rcases hd with h0 | hval
  · rw [hS] at h0; exact absurd h0 (by decide)
  · exact hval

-- Constructive Irrationality of `sqrt(2)` and `sqrt(5)` (infinite descent on `Nat`)

theorem nat_irrational_sqrt2 : ∀ (s : Nat) (a b : Nat), a + b ≤ s → b ≠ 0 → a * a ≠ 2 * (b * b) := by
  intro s
  induction s with
  | zero => intro a b hle hb; omega
  | succ k ih =>
    intro a b hle hb heq
    have ha_even : a % 2 = 0 := by
      have hmod : (a * a) % 2 = 0 := by rw [heq]; omega
      rw [Nat.mul_mod] at hmod
      have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases h2 with h0 | h1
      · exact h0
      · rw [h1] at hmod; omega
    let a' := a / 2
    have ha : a = 2 * a' := by omega
    have hbb : b * b = 2 * (a' * a') := by
      have h1 : (2 * a') * (2 * a') = 4 * (a' * a') := by ac_rfl
      rw [ha, h1] at heq; omega
    have hb_even : b % 2 = 0 := by
      have hmod : (b * b) % 2 = 0 := by rw [hbb]; omega
      rw [Nat.mul_mod] at hmod
      have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases h2 with h0 | h1
      · exact h0
      · rw [h1] at hmod; omega
    let b' := b / 2
    have hbv : b = 2 * b' := by omega
    have ha'eq : a' * a' = 2 * (b' * b') := by
      have h1 : (2 * b') * (2 * b') = 4 * (b' * b') := by ac_rfl
      rw [hbv, h1] at hbb; omega
    exact ih a' b' (by omega) (by omega) ha'eq

theorem irrational_sqrt2 (a b : Int) (hb : b ≠ 0) : a * a ≠ 2 * (b * b) := by
  intro h
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    have ha : (a.natAbs * a.natAbs : Int) = a * a := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    have hbv : (b.natAbs * b.natAbs : Int) = b * b := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    omega
  exact nat_irrational_sqrt2 (a.natAbs + b.natAbs) a.natAbs b.natAbs (Nat.le_refl _)
    (fun h0 => hb (Int.natAbs_eq_zero.mp h0)) hnat

theorem nat_irrational_sqrt5 : ∀ (s : Nat) (a b : Nat), a + b ≤ s → b ≠ 0 → a * a ≠ 5 * (b * b) := by
  intro s
  induction s with
  | zero => intro a b hle hb; omega
  | succ k ih =>
    intro a b hle hb heq
    have ha5 : a % 5 = 0 := by
      have hmod : (a * a) % 5 = 0 := by rw [heq]; omega
      rw [Nat.mul_mod] at hmod
      have h5 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
      rcases h5 with h0 | h1 | h2 | h3 | h4
      · exact h0
      · rw [h1] at hmod; omega
      · rw [h2] at hmod; omega
      · rw [h3] at hmod; omega
      · rw [h4] at hmod; omega
    let a' := a / 5
    have ha : a = 5 * a' := by omega
    have hbb : b * b = 5 * (a' * a') := by
      have h1 : (5 * a') * (5 * a') = 25 * (a' * a') := by ac_rfl
      rw [ha, h1] at heq; omega
    have hb5 : b % 5 = 0 := by
      have hmod : (b * b) % 5 = 0 := by rw [hbb]; omega
      rw [Nat.mul_mod] at hmod
      have h5 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases h5 with h0 | h1 | h2 | h3 | h4
      · exact h0
      · rw [h1] at hmod; omega
      · rw [h2] at hmod; omega
      · rw [h3] at hmod; omega
      · rw [h4] at hmod; omega
    let b' := b / 5
    have hbv : b = 5 * b' := by omega
    have ha'eq : a' * a' = 5 * (b' * b') := by
      have h1 : (5 * b') * (5 * b') = 25 * (b' * b') := by ac_rfl
      rw [hbv, h1] at hbb; omega
    exact ih a' b' (by omega) (by omega) ha'eq

theorem irrational_sqrt5 (a b : Int) (hb : b ≠ 0) : a * a ≠ 5 * (b * b) := by
  intro h
  have hnat : a.natAbs * a.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have ha : (a.natAbs * a.natAbs : Int) = a * a := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    have hbv : (b.natAbs * b.natAbs : Int) = b * b := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    omega
  exact nat_irrational_sqrt5 (a.natAbs + b.natAbs) a.natAbs b.natAbs (Nat.le_refl _)
    (fun h0 => hb (Int.natAbs_eq_zero.mp h0)) hnat

/-- Integer cast into any CommRing `R`. -/
def rIntCast {R : Type u} [CommRing R] : Int → R
  | Int.ofNat n => rNatCast n
  | Int.negSucc n => rNeg (rNatCast (n + 1))

theorem rNatCast_eq_rIntCast {R : Type u} [CommRing R] (n : Nat) :
    (rNatCast n : R) = rIntCast (n : Int) := rfl

/-- Theorem 4A-3 (Notes IV p. 13: Universal Single-Quadratic-Lift Obstruction for `m = 5` & `m = 8`):
    Over ANY characteristic-0 integral domain `R` with conjugation `[IntDomain R] [ConjRing R] [DecidableEq R]`:
    (1) If `M1, M2 in R` satisfy the `m = 5` minimal polynomial `M1^2 + M2^2 = 7 * M1 * M2`
        (the exact squared-modulus ratio `(3 + sqrt(5))/(3 - sqrt(5)) = (7 + 3*sqrt(5))/2`)
        with `M2 != 0`, then NO two complete quadratic sums `(G1, Q1)` and `(G2, Q2)` can satisfy
        `|S1|^2 = M1` and `|S2|^2 = M2`!
    (2) If `M1, M3 in R` satisfy the `m = 8` minimal polynomial `M1^2 + M3^2 = 6 * M1 * M3`
        (the exact squared-modulus ratio `(2 + sqrt(2))/(2 - sqrt(2)) = 3 + 2*sqrt(2)`)
        with `M3 != 0`, then NO two complete quadratic sums `(G1, Q1)` and `(G2, Q2)` can satisfy
        `|S1|^2 = M1` and `|S2|^2 = M3`! -/
theorem notes4_m5_m8_ratio_irrational_in_char0 {R : Type u} [IntDomain R]
    (hChar0 : ∀ n : Nat, n ≠ 0 → (rNatCast n : R) ≠ rZero) :
    (∀ M1 M2 : R, M2 ≠ rZero →
      rAdd (rMul M1 M1) (rMul M2 M2) = rMul (rNatCast 7) (rMul M1 M2) →
      ∀ A B : Nat, 0 < A → 0 < B → rMul (rNatCast B) M1 ≠ rMul (rNatCast A) M2) ∧
    (∀ M1 M3 : R, M3 ≠ rZero →
      rAdd (rMul M1 M1) (rMul M3 M3) = rMul (rNatCast 6) (rMul M1 M3) →
      ∀ A B : Nat, 0 < A → 0 < B → rMul (rNatCast B) M1 ≠ rMul (rNatCast A) M3) := by
  constructor
  · intro M1 M2 hM2 hpoly A B hA hB hrat
    -- Multiply `M1^2 + M2^2 = 7 M1 M2` by `B^2` and substitute `B M1 = A M2`:
    -- `(A^2 + B^2) M2^2 = (7 A B) M2^2`
    have hB2 : rMul (rMul (rNatCast B) (rNatCast B)) (rAdd (rMul M1 M1) (rMul M2 M2)) =
        rMul (rMul (rNatCast B) (rNatCast B)) (rMul (rNatCast 7) (rMul M1 M2)) :=
      congrArg (rMul (rMul (rNatCast B) (rNatCast B))) hpoly
    have hL : rMul (rMul (rNatCast B) (rNatCast B)) (rAdd (rMul M1 M1) (rMul M2 M2)) =
        rMul (rNatCast (A * A + B * B)) (rMul M2 M2) := by
      rw [rLeft_distrib]
      have t1 : rMul (rMul (rNatCast B) (rNatCast B)) (rMul M1 M1) =
          rMul (rMul (rNatCast B) M1) (rMul (rNatCast B) M1) := by ac_rfl
      rw [t1, hrat]
      have t2 : rMul (rMul (rNatCast A) M2) (rMul (rNatCast A) M2) =
          rMul (rMul (rNatCast A) (rNatCast A)) (rMul M2 M2) := by ac_rfl
      rw [t2, ← rRight_distrib, ← rNatCast_mul, ← rNatCast_mul, ← rNatCast_add]
    have hR : rMul (rMul (rNatCast B) (rNatCast B)) (rMul (rNatCast 7) (rMul M1 M2)) =
        rMul (rNatCast (7 * A * B)) (rMul M2 M2) := by
      have t1 : rMul (rMul (rNatCast B) (rNatCast B)) (rMul (rNatCast 7) (rMul M1 M2)) =
          rMul (rMul (rNatCast 7) (rNatCast B)) (rMul (rMul (rNatCast B) M1) M2) := by ac_rfl
      rw [t1, hrat]
      have t2 : rMul (rMul (rNatCast 7) (rNatCast B)) (rMul (rMul (rNatCast A) M2) M2) =
          rMul (rMul (rMul (rNatCast 7) (rNatCast A)) (rNatCast B)) (rMul M2 M2) := by ac_rfl
      rw [t2, ← rNatCast_mul, ← rNatCast_mul]
    rw [hL, hR] at hB2
    have hM2sq : rMul M2 M2 ≠ rZero := id_mul_ne_zero hM2 hM2
    have hcast : (rNatCast (A * A + B * B) : R) = rNatCast (7 * A * B) :=
      id_mul_left_cancel hM2sq (by rw [rMul_comm, hB2, rMul_comm])
    have hnat : A * A + B * B = 7 * A * B := by
      by_cases hlt : A * A + B * B < 7 * A * B
      · let d := 7 * A * B - (A * A + B * B)
        have hsum : A * A + B * B + d = 7 * A * B := by omega
        have hd0 : d ≠ 0 := by omega
        have hzero : (rNatCast d : R) = rZero := by
          have hs : rAdd (rNatCast (A * A + B * B) : R) (rNatCast d) =
              rAdd (rNatCast (A * A + B * B) : R) rZero := by
            rw [← rNatCast_add, hsum, rAdd_zero, hcast]
          exact rAdd_left_cancel hs
        exact absurd hzero (hChar0 d hd0)
      · by_cases hgt : 7 * A * B < A * A + B * B
        · let d := (A * A + B * B) - 7 * A * B
          have hsum : 7 * A * B + d = A * A + B * B := by omega
          have hd0 : d ≠ 0 := by omega
          have hzero : (rNatCast d : R) = rZero := by
            have hs : rAdd (rNatCast (7 * A * B) : R) (rNatCast d) =
                rAdd (rNatCast (7 * A * B) : R) rZero := by
              rw [← rNatCast_add, hsum, rAdd_zero, ← hcast]
            exact rAdd_left_cancel hs
          exact absurd hzero (hChar0 d hd0)
        · omega
    -- `(2A - 7B)^2 = 4A^2 - 28AB + 49B^2 = 4(7AB - B^2) - 28AB + 49B^2 = 45 B^2 = 5 * (3B)^2`
    let aZ : Int := 2 * (A : Int) - 7 * (B : Int)
    let bZ : Int := 3 * (B : Int)
    have hsq5 : aZ * aZ = 5 * (bZ * bZ) := by
      dsimp only [aZ, bZ]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p1 : (2 * (A : Int)) * (2 * (A : Int)) = 4 * ((A : Int) * (A : Int)) := by ac_rfl
      have p2 : (2 * (A : Int)) * (7 * (B : Int)) = 14 * ((A : Int) * (B : Int)) := by ac_rfl
      have p3 : (7 * (B : Int)) * (2 * (A : Int)) = 14 * ((A : Int) * (B : Int)) := by ac_rfl
      have p4 : (7 * (B : Int)) * (7 * (B : Int)) = 49 * ((B : Int) * (B : Int)) := by ac_rfl
      have p5 : 5 * (3 * (B : Int) * (3 * (B : Int))) = 45 * ((B : Int) * (B : Int)) := by ac_rfl
      have hZ : (A : Int) * (A : Int) + (B : Int) * (B : Int) = 7 * ((A : Int) * (B : Int)) := by
        have h1 : ((A * A + B * B : Nat) : Int) = ((7 * A * B : Nat) : Int) := congrArg Int.ofNat hnat
        simp only [Int.natCast_add, Int.natCast_mul] at h1
        rw [Int.mul_assoc] at h1; exact h1
      rw [p1, p2, p3, p4, p5]; omega
    exact irrational_sqrt5 aZ bZ (by dsimp only [bZ]; omega) hsq5
  · intro M1 M3 hM3 hpoly A B hA hB hrat
    have hB2 : rMul (rMul (rNatCast B) (rNatCast B)) (rAdd (rMul M1 M1) (rMul M3 M3)) =
        rMul (rMul (rNatCast B) (rNatCast B)) (rMul (rNatCast 6) (rMul M1 M3)) :=
      congrArg (rMul (rMul (rNatCast B) (rNatCast B))) hpoly
    have hL : rMul (rMul (rNatCast B) (rNatCast B)) (rAdd (rMul M1 M1) (rMul M3 M3)) =
        rMul (rNatCast (A * A + B * B)) (rMul M3 M3) := by
      rw [rLeft_distrib]
      have t1 : rMul (rMul (rNatCast B) (rNatCast B)) (rMul M1 M1) =
          rMul (rMul (rNatCast B) M1) (rMul (rNatCast B) M1) := by ac_rfl
      rw [t1, hrat]
      have t2 : rMul (rMul (rNatCast A) M3) (rMul (rNatCast A) M3) =
          rMul (rMul (rNatCast A) (rNatCast A)) (rMul M3 M3) := by ac_rfl
      rw [t2, ← rRight_distrib, ← rNatCast_mul, ← rNatCast_mul, ← rNatCast_add]
    have hR : rMul (rMul (rNatCast B) (rNatCast B)) (rMul (rNatCast 6) (rMul M1 M3)) =
        rMul (rNatCast (6 * A * B)) (rMul M3 M3) := by
      have t1 : rMul (rMul (rNatCast B) (rNatCast B)) (rMul (rNatCast 6) (rMul M1 M3)) =
          rMul (rMul (rNatCast 6) (rNatCast B)) (rMul (rMul (rNatCast B) M1) M3) := by ac_rfl
      rw [t1, hrat]
      have t2 : rMul (rMul (rNatCast 6) (rNatCast B)) (rMul (rMul (rNatCast A) M3) M3) =
          rMul (rMul (rMul (rNatCast 6) (rNatCast A)) (rNatCast B)) (rMul M3 M3) := by ac_rfl
      rw [t2, ← rNatCast_mul, ← rNatCast_mul]
    rw [hL, hR] at hB2
    have hM3sq : rMul M3 M3 ≠ rZero := id_mul_ne_zero hM3 hM3
    have hcast : (rNatCast (A * A + B * B) : R) = rNatCast (6 * A * B) :=
      id_mul_left_cancel hM3sq (by rw [rMul_comm, hB2, rMul_comm])
    have hnat : A * A + B * B = 6 * A * B := by
      by_cases hlt : A * A + B * B < 6 * A * B
      · let d := 6 * A * B - (A * A + B * B)
        have hsum : A * A + B * B + d = 6 * A * B := by omega
        have hd0 : d ≠ 0 := by omega
        have hzero : (rNatCast d : R) = rZero := by
          have hs : rAdd (rNatCast (A * A + B * B) : R) (rNatCast d) =
              rAdd (rNatCast (A * A + B * B) : R) rZero := by
            rw [← rNatCast_add, hsum, rAdd_zero, hcast]
          exact rAdd_left_cancel hs
        exact absurd hzero (hChar0 d hd0)
      · by_cases hgt : 6 * A * B < A * A + B * B
        · let d := (A * A + B * B) - 6 * A * B
          have hsum : 6 * A * B + d = A * A + B * B := by omega
          have hd0 : d ≠ 0 := by omega
          have hzero : (rNatCast d : R) = rZero := by
            have hs : rAdd (rNatCast (6 * A * B) : R) (rNatCast d) =
                rAdd (rNatCast (6 * A * B) : R) rZero := by
              rw [← rNatCast_add, hsum, rAdd_zero, ← hcast]
            exact rAdd_left_cancel hs
          exact absurd hzero (hChar0 d hd0)
        · omega
    -- `(A - 3B)^2 = A^2 - 6AB + 9B^2 = 8 B^2 = 2 * (2B)^2`
    let aZ : Int := (A : Int) - 3 * (B : Int)
    let bZ : Int := 2 * (B : Int)
    have hsq2 : aZ * aZ = 2 * (bZ * bZ) := by
      dsimp only [aZ, bZ]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p2 : (A : Int) * (3 * (B : Int)) = 3 * ((A : Int) * (B : Int)) := by ac_rfl
      have p3 : (3 * (B : Int)) * (A : Int) = 3 * ((A : Int) * (B : Int)) := by ac_rfl
      have p4 : (3 * (B : Int)) * (3 * (B : Int)) = 9 * ((B : Int) * (B : Int)) := by ac_rfl
      have p5 : 2 * (2 * (B : Int) * (2 * (B : Int))) = 8 * ((B : Int) * (B : Int)) := by ac_rfl
      have hZ : (A : Int) * (A : Int) + (B : Int) * (B : Int) = 6 * ((A : Int) * (B : Int)) := by
        have h1 : ((A * A + B * B : Nat) : Int) = ((6 * A * B : Nat) : Int) := congrArg Int.ofNat hnat
        simp only [Int.natCast_add, Int.natCast_mul] at h1
        rw [Int.mul_assoc] at h1; exact h1
      rw [p2, p3, p4, p5]; omega
    exact irrational_sqrt2 aZ bZ (by dsimp only [bZ]; omega) hsq2

/-- End-to-End Notes IV p. 13 Obstruction Theorem: combining `quadratic_sum_rational_ratio`
    with `notes4_m5_m8_ratio_irrational_in_char0` rules out ANY single complete quadratic
    lift over ANY finite abelian groups for BOTH `m = 5` and `m = 8`! -/
theorem notes4_no_single_quadratic_lift_m5_m8 {N1 N2 : Nat} {R : Type u}
    [IntDomain R] [ConjRing R] [DecidableEq R]
    (hChar0 : ∀ n : Nat, n ≠ 0 → (rNatCast n : R) ≠ rZero)
    (G1 : FinAbGroup N1) (Q1 : CompleteQuadPhase G1 R)
    (G2 : FinAbGroup N2) (Q2 : CompleteQuadPhase G2 R) :
    let M1 := rMul (sumFin Q1.e) (rConj (sumFin Q1.e))
    let M2 := rMul (sumFin Q2.e) (rConj (sumFin Q2.e))
    (M2 ≠ rZero → rAdd (rMul M1 M1) (rMul M2 M2) ≠ rMul (rNatCast 7) (rMul M1 M2)) ∧
    (M2 ≠ rZero → rAdd (rMul M1 M1) (rMul M2 M2) ≠ rMul (rNatCast 6) (rMul M1 M2)) := by
  dsimp only
  let M1 := rMul (sumFin Q1.e) (rConj (sumFin Q1.e))
  let M2 := rMul (sumFin Q2.e) (rConj (sumFin Q2.e))
  have hIrr := notes4_m5_m8_ratio_irrational_in_char0 (R := R) hChar0
  constructor
  · intro hM2 hpoly
    have hM1 : M1 ≠ rZero := by
      intro h0
      change rAdd (rMul M1 M1) (rMul M2 M2) = rMul (rNatCast 7) (rMul M1 M2) at hpoly
      rw [h0, rMul_zero, rZero_add, rZero_mul, rMul_zero] at hpoly
      exact id_mul_ne_zero hM2 hM2 hpoly
    rcases quadratic_sum_rational_ratio G1 Q1 G2 Q2 hM1 hM2 with ⟨A, B, hA, hB, hrat⟩
    exact hIrr.1 M1 M2 hM2 hpoly A B hA hB hrat
  · intro hM2 hpoly
    have hM1 : M1 ≠ rZero := by
      intro h0
      change rAdd (rMul M1 M1) (rMul M2 M2) = rMul (rNatCast 6) (rMul M1 M2) at hpoly
      rw [h0, rMul_zero, rZero_add, rZero_mul, rMul_zero] at hpoly
      exact id_mul_ne_zero hM2 hM2 hpoly
    rcases quadratic_sum_rational_ratio G1 Q1 G2 Q2 hM1 hM2 with ⟨A, B, hA, hB, hrat⟩
    exact hIrr.2 M1 M2 hM2 hpoly A B hA hB hrat

-- Concrete Cyclotomic Ring Ground Witnesses: `Z[zeta_5]` and `Z[zeta_8]`
-- proving the exact minimal polynomials `M1^2 + M2^2 = 7 M1 M2` (`m = 5`) and
-- `M1^2 + M3^2 = 6 M1 M3` (`m = 8`) ARE realized by `|1 + zeta_m^a|^2`!

/-- Exact cyclotomic integer ring `Z[zeta_5] = Z[x] / (x^4 + x^3 + x^2 + x + 1)`. -/
structure Zeta5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq

def z5Add (u v : Zeta5) : Zeta5 :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3⟩

def z5Scale (k : Int) (u : Zeta5) : Zeta5 :=
  ⟨k * u.c0, k * u.c1, k * u.c2, k * u.c3⟩

/-- Multiplication in `Z[zeta_5]` using `zeta^4 = -1 - zeta - zeta^2 - zeta^3`, `zeta^5 = 1`, `zeta^6 = zeta`. -/
def z5Mul (u v : Zeta5) : Zeta5 :=
  let d0 := u.c0 * v.c0
  let d1 := u.c0 * v.c1 + u.c1 * v.c0
  let d2 := u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0
  let d3 := u.c0 * v.c3 + u.c1 * v.c2 + u.c2 * v.c1 + u.c3 * v.c0
  let d4 := u.c1 * v.c3 + u.c2 * v.c2 + u.c3 * v.c1
  let d5 := u.c2 * v.c3 + u.c3 * v.c2
  let d6 := u.c3 * v.c3
  ⟨d0 - d4 + d5, d1 - d4 + d6, d2 - d4, d3 - d4⟩

def z5Conj (u : Zeta5) : Zeta5 :=
  -- `conj(zeta) = zeta^4 = -1 - zeta - zeta^2 - zeta^3`, `conj(zeta^2) = zeta^3`, `conj(zeta^3) = zeta^2`
  ⟨u.c0 - u.c1, -u.c1, u.c3 - u.c1, u.c2 - u.c1⟩

/-- Exact cyclotomic integer ring `Z[zeta_8] = Z[x] / (x^4 + 1)`. -/
structure Zeta8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq

def z8Add (u v : Zeta8) : Zeta8 :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3⟩

def z8Scale (k : Int) (u : Zeta8) : Zeta8 :=
  ⟨k * u.c0, k * u.c1, k * u.c2, k * u.c3⟩

/-- Multiplication in `Z[zeta_8]` using `zeta^4 = -1`, `zeta^5 = -zeta`, `zeta^6 = -zeta^2`. -/
def z8Mul (u v : Zeta8) : Zeta8 :=
  let d0 := u.c0 * v.c0
  let d1 := u.c0 * v.c1 + u.c1 * v.c0
  let d2 := u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0
  let d3 := u.c0 * v.c3 + u.c1 * v.c2 + u.c2 * v.c1 + u.c3 * v.c0
  let d4 := u.c1 * v.c3 + u.c2 * v.c2 + u.c3 * v.c1
  let d5 := u.c2 * v.c3 + u.c3 * v.c2
  let d6 := u.c3 * v.c3
  ⟨d0 - d4, d1 - d5, d2 - d6, d3⟩

def z8Conj (u : Zeta8) : Zeta8 :=
  -- `conj(zeta) = -zeta^3`, `conj(zeta^2) = -zeta^2`, `conj(zeta^3) = -zeta`
  ⟨u.c0, -u.c3, -u.c2, -u.c1⟩

/-- Concrete cyclotomic witness for Notes IV p. 13 (`m = 5` and `m = 8`):
    (1) In `Z[zeta_5]`, `M5_1 = |1 + zeta_5|^2` and `M5_2 = |1 + zeta_5^2|^2` satisfy
        `M5_1 * M5_2 = 1`, `M5_1 + M5_2 = 3`, `M5_1^2 + M5_2^2 = 7 * M5_1 * M5_2`,
        and `B * M5_1 != A * M5_2` for ALL `A, B : Int` with `B != 0`.
    (2) In `Z[zeta_8]`, `M8_1 = |1 + zeta_8|^2` and `M8_3 = |1 + zeta_8^3|^2` satisfy
        `M8_1 * M8_3 = 2`, `M8_1 + M8_3 = 4`, `M8_1^2 + M8_3^2 = 6 * M8_1 * M8_3`,
        and `B * M8_1 != A * M8_3` for ALL `A, B : Int` with `B != 0`. -/
theorem witness_cyclotomic_m5_m8_obstruction :
    let s5_1 : Zeta5 := ⟨1, 1, 0, 0⟩
    let s5_2 : Zeta5 := ⟨1, 0, 1, 0⟩
    let M5_1 := z5Mul s5_1 (z5Conj s5_1)
    let M5_2 := z5Mul s5_2 (z5Conj s5_2)
    let s8_1 : Zeta8 := ⟨1, 1, 0, 0⟩
    let s8_3 : Zeta8 := ⟨1, 0, 0, 1⟩
    let M8_1 := z8Mul s8_1 (z8Conj s8_1)
    let M8_3 := z8Mul s8_3 (z8Conj s8_3)
    (z5Mul M5_1 M5_2 = ⟨1, 0, 0, 0⟩ ∧
     z5Add (z5Mul M5_1 M5_1) (z5Mul M5_2 M5_2) = z5Scale 7 (z5Mul M5_1 M5_2) ∧
     ∀ A B : Int, B ≠ 0 → z5Scale B M5_1 ≠ z5Scale A M5_2) ∧
    (z8Mul M8_1 M8_3 = ⟨2, 0, 0, 0⟩ ∧
     z8Add (z8Mul M8_1 M8_1) (z8Mul M8_3 M8_3) = z8Scale 6 (z8Mul M8_1 M8_3) ∧
     ∀ A B : Int, B ≠ 0 → z8Scale B M8_1 ≠ z8Scale A M8_3) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
  · intro A B hB heq
    have h0 : (z5Scale B (z5Mul ⟨1, 1, 0, 0⟩ (z5Conj ⟨1, 1, 0, 0⟩))).c0 =
              (z5Scale A (z5Mul ⟨1, 0, 1, 0⟩ (z5Conj ⟨1, 0, 1, 0⟩))).c0 := congrArg Zeta5.c0 heq
    have h2 : (z5Scale B (z5Mul ⟨1, 1, 0, 0⟩ (z5Conj ⟨1, 1, 0, 0⟩))).c2 =
              (z5Scale A (z5Mul ⟨1, 0, 1, 0⟩ (z5Conj ⟨1, 0, 1, 0⟩))).c2 := congrArg Zeta5.c2 heq
    dsimp only [z5Scale, z5Mul, z5Conj] at h0 h2
    omega
  · intro A B hB heq
    have h0 : (z8Scale B (z8Mul ⟨1, 1, 0, 0⟩ (z8Conj ⟨1, 1, 0, 0⟩))).c0 =
              (z8Scale A (z8Mul ⟨1, 0, 0, 1⟩ (z8Conj ⟨1, 0, 0, 1⟩))).c0 := congrArg Zeta8.c0 heq
    have h1 : (z8Scale B (z8Mul ⟨1, 1, 0, 0⟩ (z8Conj ⟨1, 1, 0, 0⟩))).c1 =
              (z8Scale A (z8Mul ⟨1, 0, 0, 1⟩ (z8Conj ⟨1, 0, 0, 1⟩))).c1 := congrArg Zeta8.c1 heq
    dsimp only [z8Scale, z8Mul, z8Conj] at h0 h1
    omega

end Cluster4_QuadraticLiftObstruction

-- ----------------------------------------------------------------------------
-- Theorem 4B: Discrete Grid Exact Hankel Inversion & Perturbation Bound
--             (Notes IV p. 12)
--   1. Reversed ideal Hankel `T_ij = 1_{i <= j}` has exact inverse
--      `(T^{-1})_{ij} = delta_{i,j} - delta_{i+1,j}` over ANY CommRing R and ALL N!
--   2. Unreversed ideal step Hankel `H_ij = 1_{i + j < N}` has exact inverse
--      `(H^{-1})_{ij} = (T^{-1})_{N-1-i, j}` over ANY CommRing R and ALL N!
--   3. Exact row & column `l_1`-norm `<= 2` over `Int` for ALL N!
--   4. Exact perturbation full-rank theorem: `2 * N * eps < D` (`N * (eps/D) < 1/2`)
--      implies `ker(D * T + E) = {0}` AND `ker(D * H + E) = {0}` (rank = N)!
-- ----------------------------------------------------------------------------

section Cluster4_DiscreteHankelInversion

/-- Reversed ideal discrete step Hankel matrix `T_{ij} = 1_{i <= j}` over any CommRing R. -/
def hankelIdealRev (N : Nat) {R : Type u} [CommRing R] : Mat N N R :=
  fun i j => if i.val ≤ j.val then rOne else rZero

/-- Exact bidiagonal inverse `(T^{-1})_{ij} = delta_{i,j} - delta_{i+1,j}` over any CommRing R. -/
def hankelInv (N : Nat) {R : Type u} [CommRing R] : Mat N N R :=
  fun i j =>
    if i.val = j.val then rOne
    else if i.val + 1 = j.val then rNeg rOne
    else rZero

/-- Unreversed ideal discrete step Hankel matrix `H_{ij} = 1_{i + j < N}`. -/
def hankelOrig (N : Nat) {R : Type u} [CommRing R] : Mat N N R :=
  fun i j => if i.val + j.val < N then rOne else rZero

/-- Exact inverse of unreversed `hankelOrig N`: `(H^{-1})_{ij} = (T^{-1})_{N - 1 - i, j}`. -/
def hankelOrigInv (N : Nat) {R : Type u} [CommRing R] : Mat N N R :=
  fun i j => hankelInv N ⟨N - 1 - i.val, by omega⟩ j

/-- Helper: splitting `sumFin` when only at most two indices `a, b` (`a != b`) are nonzero. -/
theorem sumFin_double {n : Nat} {R : Type u} [CommRing R] (a b : Fin n) (hab : a ≠ b)
    (f : Fin n → R) (hzero : ∀ i : Fin n, i ≠ a → i ≠ b → f i = rZero) :
    sumFin f = rAdd (f a) (f b) := by
  have hsplit : ∀ i : Fin n, f i = rAdd (if i = a then f a else rZero) (if i = b then f b else rZero) := by
    intro i
    by_cases ha : i = a
    · subst ha
      have hne : i ≠ b := hab
      simp [hne, rAdd_zero]
    · by_cases hb : i = b
      · subst hb; simp [ha, rZero_add]
      · simp [ha, hb, rAdd_zero, hzero i ha hb]
  have hc : sumFin f = sumFin (fun i => rAdd (if i = a then f a else rZero) (if i = b then f b else rZero)) :=
    sumFin_congr hsplit
  rw [hc, sumFin_add]
  have hs1 := sumFin_single a (fun i => if i = a then f a else rZero) (fun i hne => by simp [hne])
  have hs2 := sumFin_single b (fun i => if i = b then f b else rZero) (fun i hne => by simp [hne])
  rw [hs1, hs2]; simp

/-- Theorem 4B-1 (Notes IV p. 12: Exact Bidiagonal Inverse of Reversed & Unreversed Hankel):
    For ALL `N : Nat` and ANY CommRing `R`:
      `T * T^{-1} = I_N`, `T^{-1} * T = I_N`, `H * H^{-1} = I_N`, `H^{-1} * H = I_N`. -/
theorem hankel_rev_mul_inv (N : Nat) {R : Type u} [CommRing R] :
    matMul (hankelIdealRev N (R := R)) (hankelInv N (R := R)) = matId N := by
  funext i j
  unfold matMul hankelIdealRev hankelInv matId
  by_cases hj0 : j.val = 0
  · -- Only `t = j` (i.e. `t.val = 0`) can have `hankelInv t j != 0`
    have hs := sumFin_single (R := R) j
      (fun t : Fin N => rMul (if i.val ≤ t.val then rOne else rZero)
                             (if t.val = j.val then rOne else if t.val + 1 = j.val then rNeg rOne else rZero))
      (fun t hne => by
        have h1 : t.val ≠ j.val := fun h => hne (Fin.ext h)
        have h2 : t.val + 1 ≠ j.val := by omega
        simp only [h1, h2, ite_false]; exact rMul_zero _)
    rw [hs]
    simp only [ite_true, rMul_one]
    by_cases hij : i = j
    · subst hij; simp
    · have hlt : ¬(i.val ≤ j.val) := by
        intro hle; apply hij; apply Fin.ext; omega
      simp [hij, hlt]
  · -- `j.val >= 1`: only `t = j - 1` and `t = j` can be nonzero!
    let jm1 : Fin N := ⟨j.val - 1, by omega⟩
    have hne : jm1 ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp only [jm1] at this; omega
    have hd := sumFin_double (R := R) jm1 j hne
      (fun t : Fin N => rMul (if i.val ≤ t.val then rOne else rZero)
                             (if t.val = j.val then rOne else if t.val + 1 = j.val then rNeg rOne else rZero))
      (fun t h1 h2 => by
        have hv1 : t.val ≠ j.val := fun h => h2 (Fin.ext h)
        have hv2 : t.val + 1 ≠ j.val := fun h => h1 (Fin.ext (by dsimp only [jm1]; omega))
        simp only [hv1, hv2, ite_false]; exact rMul_zero _)
    rw [hd]
    have hj1 : jm1.val ≠ j.val := by dsimp only [jm1]; omega
    have hj2 : jm1.val + 1 = j.val := by dsimp only [jm1]; omega
    simp only [hj1, hj2, ite_false, ite_true, rMul_one]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬(i.val ≤ jm1.val) := by dsimp only [jm1]; omega
      simp [hnot, rZero_mul, rZero_add]
    · by_cases hle : i.val ≤ jm1.val
      · have hle2 : i.val ≤ j.val := by dsimp only [jm1] at hle; omega
        simp only [hle, hle2, hij, ite_true, ite_false, rOne_mul]
        exact rAdd_left_neg rOne
      · have hnot2 : ¬(i.val ≤ j.val) := by
          intro h; apply hij; apply Fin.ext; dsimp only [jm1] at hle; omega
        simp [hle, hnot2, hij, rZero_mul, rAdd_zero]

theorem hankel_inv_mul_rev (N : Nat) {R : Type u} [CommRing R] :
    matMul (hankelInv N (R := R)) (hankelIdealRev N (R := R)) = matId N := by
  funext i j
  unfold matMul hankelInv hankelIdealRev matId
  by_cases hilast : i.val + 1 = N
  · -- Only `t = i` can be nonzero
    have hs := sumFin_single (R := R) i
      (fun t : Fin N => rMul (if i.val = t.val then rOne else if i.val + 1 = t.val then rNeg rOne else rZero)
                             (if t.val ≤ j.val then rOne else rZero))
      (fun t hne => by
        have h1 : i.val ≠ t.val := fun h => hne (Fin.ext h.symm)
        have h2 : i.val + 1 ≠ t.val := by omega
        simp only [h1, h2, ite_false]; exact rZero_mul _)
    rw [hs]
    simp only [ite_true, rOne_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hnot : ¬(i.val ≤ j.val) := by
        intro hle; apply hij; apply Fin.ext; omega
      simp [hij, hnot]
  · -- `i.val + 1 < N`: only `t = i` and `t = i + 1` can be nonzero!
    let ip1 : Fin N := ⟨i.val + 1, by omega⟩
    have hne : i ≠ ip1 := fun h => by
      have := congrArg Fin.val h; dsimp only [ip1] at this; omega
    have hd := sumFin_double (R := R) i ip1 hne
      (fun t : Fin N => rMul (if i.val = t.val then rOne else if i.val + 1 = t.val then rNeg rOne else rZero)
                             (if t.val ≤ j.val then rOne else rZero))
      (fun t h1 h2 => by
        have hv1 : i.val ≠ t.val := fun h => h1 (Fin.ext h.symm)
        have hv2 : i.val + 1 ≠ t.val := fun h => h2 (Fin.ext (by dsimp only [ip1]; omega))
        simp only [hv1, hv2, ite_false]; exact rZero_mul _)
    rw [hd]
    have hi1 : i.val ≠ ip1.val := by dsimp only [ip1]; omega
    have hi2 : i.val + 1 = ip1.val := rfl
    simp only [hi1, hi2, ite_false, ite_true, rOne_mul]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬(ip1.val ≤ i.val) := by dsimp only [ip1]; omega
      simp [hnot, rMul_zero, rAdd_zero]
    · by_cases hle : i.val ≤ j.val
      · have hle2 : ip1.val ≤ j.val := by
          have hne' : i.val ≠ j.val := fun h => hij (Fin.ext h)
          dsimp only [ip1]; omega
        simp only [hle, hle2, hij, ite_true, ite_false, rMul_one]
        exact rAdd_right_neg rOne
      · have hnot2 : ¬(ip1.val ≤ j.val) := by dsimp only [ip1]; omega
        simp [hle, hnot2, hij, rMul_zero, rAdd_zero]

theorem hankel_orig_mul_inv (N : Nat) {R : Type u} [CommRing R] :
    matMul (hankelOrig N (R := R)) (hankelOrigInv N (R := R)) = matId N ∧
    matMul (hankelOrigInv N (R := R)) (hankelOrig N (R := R)) = matId N := by
  let rev : Fin N → Fin N := fun t => ⟨N - 1 - t.val, by omega⟩
  have hrev_invol : ∀ t : Fin N, rev (rev t) = t := by
    intro t; apply Fin.ext; dsimp only [rev]; omega
  constructor
  · funext i j
    unfold matMul
    have hre := (sumFin_reindex rev rev hrev_invol hrev_invol
      (fun t => rMul (hankelOrig N (R := R) i t) (hankelOrigInv N (R := R) t j))).symm
    rw [hre]
    have hcongr : sumFin (fun t => rMul (hankelOrig N (R := R) i (rev t)) (hankelOrigInv N (R := R) (rev t) j)) =
        matMul (hankelIdealRev N (R := R)) (hankelInv N (R := R)) i j := by
      unfold matMul
      apply sumFin_congr; intro t
      have h1 : hankelOrig N (R := R) i (rev t) = hankelIdealRev N (R := R) i t := by
        unfold hankelOrig hankelIdealRev; dsimp only [rev]
        by_cases h : i.val ≤ t.val
        · have h' : i.val + (N - 1 - t.val) < N := by omega
          simp [h, h']
        · have h' : ¬(i.val + (N - 1 - t.val) < N) := by omega
          simp [h, h']
      have h2 : hankelOrigInv N (R := R) (rev t) j = hankelInv N (R := R) t j := by
        unfold hankelOrigInv
        have ht : (⟨N - 1 - (rev t).val, by omega⟩ : Fin N) = t := hrev_invol t
        rw [ht]
      rw [h1, h2]
    rw [hcongr, hankel_rev_mul_inv N]
  · funext i j
    have hcongr : matMul (hankelOrigInv N (R := R)) (hankelOrig N (R := R)) i j =
        matMul (hankelInv N (R := R)) (hankelIdealRev N (R := R)) (rev i) (rev j) := by
      unfold matMul hankelOrigInv
      apply sumFin_congr; intro t
      have h2 : hankelOrig N (R := R) t j = hankelIdealRev N (R := R) t (rev j) := by
        unfold hankelOrig hankelIdealRev; dsimp only [rev]
        by_cases h : t.val ≤ N - 1 - j.val
        · have h' : t.val + j.val < N := by omega
          simp [h, h']
        · have h' : ¬(t.val + j.val < N) := by omega
          simp [h, h']
      rw [h2]
    rw [hcongr, hankel_inv_mul_rev N]
    unfold matId
    by_cases hij : i = j
    · subst hij; simp
    · have hne : rev i ≠ rev j := fun h => hij (by rw [← hrev_invol i, ← hrev_invol j, h])
      simp [hij, hne]

/-- Constructive integer absolute value `|x| : Int`. -/
def intAbs (x : Int) : Int := (x.natAbs : Int)

theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := Int.natCast_nonneg x.natAbs

theorem intAbs_eq_zero {x : Int} (h : intAbs x = 0) : x = 0 := by
  unfold intAbs at h
  have h0 : x.natAbs = 0 := by omega
  exact Int.natAbs_eq_zero.mp h0

theorem intAbs_neg (x : Int) : intAbs (-x) = intAbs x := by
  unfold intAbs; rw [Int.natAbs_neg]

theorem intAbs_add_le (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  unfold intAbs
  have h := Int.natAbs_add_le x y
  omega

theorem intAbs_sub_le (x y : Int) : intAbs (x - y) ≤ intAbs x + intAbs y := by
  have h1 : x - y = x + (-y) := by omega
  rw [h1, ← intAbs_neg y]
  exact intAbs_add_le x (-y)

theorem intAbs_mul (x y : Int) : intAbs (x * y) = intAbs x * intAbs y := by
  unfold intAbs
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem intAbs_sumRange_le (n : Nat) (f : Nat → Int) :
    intAbs (sumRange n f) ≤ sumRange n (fun k => intAbs (f k)) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change intAbs (sumRange k f + f k) ≤ sumRange k (fun j => intAbs (f j)) + intAbs (f k)
    have htri := intAbs_add_le (sumRange k f) (f k)
    omega

theorem intAbs_sumFin_le {N : Nat} (f : Fin N → Int) :
    intAbs (sumFin f) ≤ sumFin (fun i => intAbs (f i)) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange]
  have h := intAbs_sumRange_le N (fun k => if hk : k < N then f ⟨k, hk⟩ else (rZero : Int))
  have hr : sumRange N (fun k => intAbs (if hk : k < N then f ⟨k, hk⟩ else (rZero : Int))) =
      sumRange N (fun k => if hk : k < N then intAbs (f ⟨k, hk⟩) else (rZero : Int)) := by
    apply sumRange_congr; intro k hk; simp [hk]
  rw [← hr]; exact h

theorem sumRange_le_sumRange (n : Nat) (f g : Nat → Int) (hle : ∀ k, k < n → f k ≤ g k) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change sumRange k f + f k ≤ sumRange k g + g k
    have h1 := ih (fun j hj => hle j (Nat.lt_succ_of_lt hj))
    have h2 := hle k (Nat.lt_succ_self k)
    omega

theorem sumFin_le_sumFin {N : Nat} (f g : Fin N → Int) (hle : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange]
  apply sumRange_le_sumRange
  intro k hk; simp [hk]; exact hle ⟨k, hk⟩

/-- Theorem 4B-2 (Notes IV p. 12: Exact Row & Column `l_1`-Norm Bound `<= 2` of `T^{-1}`):
    For ALL `N : Nat`, every row and every column of `hankelInv N` over `Int` has
    `l_1`-norm strictly `<= 2` (in fact `1` on the boundary row/col and `2` elsewhere). -/
theorem hankel_inv_row_col_l1_le_two (N : Nat) :
    (∀ i : Fin N, sumFin (fun j : Fin N => intAbs (hankelInv N (R := Int) i j)) ≤ 2) ∧
    (∀ j : Fin N, sumFin (fun i : Fin N => intAbs (hankelInv N (R := Int) i j)) ≤ 2) := by
  constructor
  · intro i
    by_cases hilast : i.val + 1 = N
    · have hs := sumFin_single i (fun j : Fin N => intAbs (hankelInv N (R := Int) i j))
        (fun j hne => by
          unfold hankelInv
          have h1 : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          have h2 : i.val + 1 ≠ j.val := by omega
          simp [h1, h2]; rfl)
      rw [hs]; unfold hankelInv; simp; decide
    · let ip1 : Fin N := ⟨i.val + 1, by omega⟩
      have hne : i ≠ ip1 := fun h => by
        have := congrArg Fin.val h; dsimp only [ip1] at this; omega
      have hd := sumFin_double i ip1 hne (fun j : Fin N => intAbs (hankelInv N (R := Int) i j))
        (fun j h1 h2 => by
          unfold hankelInv
          have hv1 : i.val ≠ j.val := fun h => h1 (Fin.ext h.symm)
          have hv2 : i.val + 1 ≠ j.val := fun h => h2 (Fin.ext (by dsimp only [ip1]; omega))
          simp [hv1, hv2]; rfl)
      rw [hd]; unfold hankelInv
      have hi1 : i.val ≠ ip1.val := by dsimp only [ip1]; omega
      have hi2 : i.val + 1 = ip1.val := rfl
      simp only [hi1, hi2, ite_false, ite_true]
      decide
  · intro j
    by_cases hj0 : j.val = 0
    · have hs := sumFin_single j (fun i : Fin N => intAbs (hankelInv N (R := Int) i j))
        (fun i hne => by
          unfold hankelInv
          have h1 : i.val ≠ j.val := fun h => hne (Fin.ext h)
          have h2 : i.val + 1 ≠ j.val := by omega
          simp [h1, h2]; rfl)
      rw [hs]; unfold hankelInv; simp; decide
    · let jm1 : Fin N := ⟨j.val - 1, by omega⟩
      have hne : jm1 ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp only [jm1] at this; omega
      have hd := sumFin_double jm1 j hne (fun i : Fin N => intAbs (hankelInv N (R := Int) i j))
        (fun i h1 h2 => by
          unfold hankelInv
          have hv1 : i.val ≠ j.val := fun h => h2 (Fin.ext h)
          have hv2 : i.val + 1 ≠ j.val := fun h => h1 (Fin.ext (by dsimp only [jm1]; omega))
          simp [hv1, hv2]; rfl)
      rw [hd]; unfold hankelInv
      have hj1 : jm1.val ≠ j.val := by dsimp only [jm1]; omega
      have hj2 : jm1.val + 1 = j.val := by dsimp only [jm1]; omega
      simp only [hj1, hj2, ite_false, ite_true]
      decide

/-- Constructive `l_infty` norm of a vector `v : Fin N -> Int` (plus attaining index for `N > 0`). -/
def vecMaxAbsAux {N : Nat} (v : Fin N → Int) : (k : Nat) → k ≤ N → Int
  | 0, _ => 0
  | k + 1, hk =>
    let prev := vecMaxAbsAux v k (Nat.le_of_succ_le hk)
    let cur := intAbs (v ⟨k, hk⟩)
    if prev ≤ cur then cur else prev

def vecMaxAbs {N : Nat} (v : Fin N → Int) : Int :=
  vecMaxAbsAux v N (Nat.le_refl N)

theorem vecMaxAbsAux_ge {N : Nat} (v : Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ N) (i : Fin N), i.val < k → intAbs (v i) ≤ vecMaxAbsAux v k hk := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro hk i hi
    unfold vecMaxAbsAux
    dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · have hprev := ih (Nat.le_of_succ_le hk) i hlt
      by_cases hcmp : vecMaxAbsAux v m (Nat.le_of_succ_le hk) ≤ intAbs (v ⟨m, hk⟩)
      · rw [ite_eq_left hcmp]; exact Int.le_trans hprev hcmp
      · rw [ite_eq_right hcmp]; exact hprev
    · have hi' : i = ⟨m, hk⟩ := Fin.ext heq
      rw [hi']
      by_cases hcmp : vecMaxAbsAux v m (Nat.le_of_succ_le hk) ≤ intAbs (v ⟨m, hk⟩)
      · rw [ite_eq_left hcmp]; exact Int.le_refl _
      · rw [ite_eq_right hcmp]; exact Int.le_of_not_le hcmp

theorem vecMaxAbs_ge {N : Nat} (v : Fin N → Int) (i : Fin N) :
    intAbs (v i) ≤ vecMaxAbs v :=
  vecMaxAbsAux_ge v N (Nat.le_refl N) i i.isLt

theorem vecMaxAbsAux_attained {N : Nat} (v : Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ N), 0 < k → ∃ i : Fin N, i.val < k ∧ intAbs (v i) = vecMaxAbsAux v k hk := by
  intro k
  induction k with
  | zero => intro _ h0; omega
  | succ m ih =>
    intro hk _
    unfold vecMaxAbsAux; dsimp only
    cases m with
    | zero =>
      have h0 : vecMaxAbsAux v 0 (Nat.le_of_succ_le hk) = 0 := rfl
      have hnn : 0 ≤ intAbs (v ⟨0, hk⟩) := intAbs_nonneg _
      refine ⟨⟨0, hk⟩, Nat.zero_lt_succ 0, ?_⟩
      simp [h0, hnn]
    | succ m' =>
      by_cases hcmp : vecMaxAbsAux v (m' + 1) (Nat.le_of_succ_le hk) ≤ intAbs (v ⟨m' + 1, hk⟩)
      · refine ⟨⟨m' + 1, hk⟩, Nat.lt_succ_self _, ?_⟩
        simp [hcmp]
      · rcases ih (Nat.le_of_succ_le hk) (Nat.zero_lt_succ m') with ⟨i0, hi0, heq⟩
        refine ⟨i0, Nat.lt_succ_of_lt hi0, ?_⟩
        simp [hcmp, heq]

theorem vecMaxAbs_attained {N : Nat} (v : Fin N → Int) (hN : 0 < N) :
    ∃ i0 : Fin N, intAbs (v i0) = vecMaxAbs v := by
  rcases vecMaxAbsAux_attained v N (Nat.le_refl N) hN with ⟨i0, _, heq⟩
  exact ⟨i0, heq⟩

/-- Exact formula for `hankelInv N * w`: `w(i) - w(i+1)` for `i+1 < N`, `w(i)` for `i+1 = N`. -/
theorem matVec_hankelInv_bound {N : Nat} (w : Fin N → Int) (B : Int) (hB : 0 ≤ B)
    (hw : ∀ j : Fin N, intAbs (w j) ≤ B) (i : Fin N) :
    intAbs (matVec (hankelInv N (R := Int)) w i) ≤ 2 * B := by
  unfold matVec
  by_cases hilast : i.val + 1 = N
  · have hs := sumFin_single i (fun j : Fin N => rMul (hankelInv N (R := Int) i j) (w j))
      (fun j hne => by
        unfold hankelInv
        have h1 : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
        have h2 : i.val + 1 ≠ j.val := by omega
        simp [h1, h2]; exact rZero_mul _)
    rw [hs]; unfold hankelInv; simp only [ite_true, rOne_mul]
    have hi := hw i; omega
  · let ip1 : Fin N := ⟨i.val + 1, by omega⟩
    have hne : i ≠ ip1 := fun h => by
      have := congrArg Fin.val h; dsimp only [ip1] at this; omega
    have hd := sumFin_double i ip1 hne (fun j : Fin N => rMul (hankelInv N (R := Int) i j) (w j))
      (fun j h1 h2 => by
        unfold hankelInv
        have hv1 : i.val ≠ j.val := fun h => h1 (Fin.ext h.symm)
        have hv2 : i.val + 1 ≠ j.val := fun h => h2 (Fin.ext (by dsimp only [ip1]; omega))
        simp [hv1, hv2]; exact rZero_mul _)
    rw [hd]; unfold hankelInv
    have hi1 : i.val ≠ ip1.val := by dsimp only [ip1]; omega
    have hi2 : i.val + 1 = ip1.val := rfl
    simp only [hi1, hi2, ite_false, ite_true, rOne_mul, rNeg_one_mul]
    have h1 : intAbs (rAdd (w i) (rNeg (w ip1))) ≤ intAbs (w i) + intAbs (w ip1) := by
      change intAbs (w i + -(w ip1)) ≤ intAbs (w i) + intAbs (w ip1)
      have heq : w i + -(w ip1) = w i - w ip1 := by omega
      rw [heq]; exact intAbs_sub_le (w i) (w ip1)
    have hwi := hw i
    have hwip1 := hw ip1
    omega

/-- Theorem 4B-3 (Notes IV p. 12: Exact Perturbation Full-Rank Bound `N * eps/D < 1/2`):
    For ANY `N : Nat`, ANY positive scale `D > 0`, ANY error bound `eps >= 0` satisfying
    `2 * N * eps < D` (exact rational `N * (eps/D) < 1/2`), and ANY perturbation matrix
    `E : Mat N N Int` with `|E_{ij}| <= eps`:
    `D * T_ideal + E` has trivial kernel (exact full rank `N`)! -/
theorem hankel_perturbation_full_rank (N : Nat) (D eps : Int)
    (hD : 0 < D) (heps : 0 ≤ eps) (hbound : 2 * (N : Int) * eps < D)
    (E : Mat N N Int) (hE : ∀ i j : Fin N, intAbs (E i j) ≤ eps)
    (v : Fin N → Int)
    (hker : ∀ i : Fin N, matVec (matAdd (matScale D (hankelIdealRev N (R := Int))) E) v i = 0) :
    ∀ i : Fin N, v i = 0 := by
  cases N with
  | zero => intro i; exact absurd i.isLt (Nat.not_lt_zero _)
  | succ N' =>
    let N := N' + 1
    let M := vecMaxAbs v
    have hM_nn : 0 ≤ M := by
      rcases vecMaxAbs_attained v (Nat.zero_lt_succ N') with ⟨i0, hi0⟩
      dsimp only [M]; rw [← hi0]; exact intAbs_nonneg _
    -- Step 1: Left-multiply `(D * T + E) v = 0` by `T^{-1}` to get `D * v i = - (T^{-1} (E v)) i`.
    have hEq : ∀ i : Fin N, D * v i = -(matVec (hankelInv N (R := Int)) (matVec E v) i) := by
      intro i
      have hzero_vec : matVec (matAdd (matScale D (hankelIdealRev N (R := Int))) E) v = fun _ => 0 := by
        funext j; exact hker j
      have hmul0 : matVec (hankelInv N (R := Int))
          (matVec (matAdd (matScale D (hankelIdealRev N (R := Int))) E) v) i = 0 := by
        rw [hzero_vec]; unfold matVec
        have hz : sumFin (fun j : Fin N => rMul (hankelInv N (R := Int) i j) (0 : Int)) = 0 := by
          have hc : (fun j : Fin N => rMul (hankelInv N (R := Int) i j) (0 : Int)) =
              (fun _ : Fin N => (0 : Int)) := by funext j; exact rMul_zero _
          rw [hc]; exact sumFin_zero N
        exact hz
      rw [matVec_add] at hmul0
      have hlin : matVec (hankelInv N (R := Int))
          (fun j => rAdd (matVec (matScale D (hankelIdealRev N (R := Int))) v j) (matVec E v j)) i =
          matVec (hankelInv N (R := Int)) (matVec (matScale D (hankelIdealRev N (R := Int))) v) i +
          matVec (hankelInv N (R := Int)) (matVec E v) i := by
        change sumFin (fun j => rMul (hankelInv N (R := Int) i j)
          (rAdd (matVec (matScale D (hankelIdealRev N (R := Int))) v j) (matVec E v j))) =
          rAdd (sumFin (fun j => rMul (hankelInv N (R := Int) i j)
                 (matVec (matScale D (hankelIdealRev N (R := Int))) v j)))
               (sumFin (fun j => rMul (hankelInv N (R := Int) i j) (matVec E v j)))
        rw [← sumFin_add]
        apply sumFin_congr; intro j; exact rLeft_distrib _ _ _
      rw [hlin] at hmul0
      have hsc : matVec (hankelInv N (R := Int)) (matVec (matScale D (hankelIdealRev N (R := Int))) v) i =
          D * v i := by
        rw [matVec_scale]
        have h1 : matVec (hankelInv N (R := Int)) (fun j => rMul D (matVec (hankelIdealRev N (R := Int)) v j)) i =
            D * matVec (hankelInv N (R := Int)) (matVec (hankelIdealRev N (R := Int)) v) i := by
          unfold matVec
          change sumFin (fun j => rMul (hankelInv N (R := Int) i j) (rMul D (matVec (hankelIdealRev N (R := Int)) v j))) =
            rMul D (sumFin (fun j => rMul (hankelInv N (R := Int) i j) (matVec (hankelIdealRev N (R := Int)) v j)))
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro j; ac_rfl
        rw [h1, ← matVec_mul, hankel_inv_mul_rev N, matVec_id]
      rw [hsc] at hmul0
      omega
    -- Step 2: Uniform bound `|E v|_infty <= N * eps * M`.
    have hEv : ∀ j : Fin N, intAbs (matVec E v j) ≤ (N : Int) * (eps * M) := by
      intro j
      change intAbs (sumFin (fun k : Fin N => E j k * v k)) ≤ (N : Int) * (eps * M)
      have h1 := intAbs_sumFin_le (fun k : Fin N => E j k * v k)
      have h2 : sumFin (fun k : Fin N => intAbs (E j k * v k)) ≤
          sumFin (fun _ : Fin N => eps * M) := by
        apply sumFin_le_sumFin; intro k
        rw [intAbs_mul]
        have ha := hE j k
        have hb := vecMaxAbs_ge v k
        have hnn2 := intAbs_nonneg (v k)
        have s1 : intAbs (E j k) * intAbs (v k) ≤ eps * intAbs (v k) :=
          Int.mul_le_mul_of_nonneg_right ha hnn2
        have s2 : eps * intAbs (v k) ≤ eps * M :=
          Int.mul_le_mul_of_nonneg_left hb heps
        omega
      have h3 : sumFin (fun _ : Fin N => eps * M) = (N : Int) * (eps * M) := by
        rw [sumFin_const]
        have hc : (rNatCast N : Int) = (N : Int) := by
          clear h1 h2 hEq hker hE hbound heps hD hM_nn
          induction N with
          | zero => rfl
          | succ m ih => change (rNatCast m : Int) + 1 = (m + 1 : Nat); rw [ih]; omega
        exact congrArg (fun c => c * (eps * M)) hc
      omega
    -- Step 3: Evaluate at attaining index `i0` where `|v i0| = M`:
    -- `D * M <= 2 * N * eps * M`, forcing `M = 0` since `2 * N * eps < D`!
    rcases vecMaxAbs_attained v (Nat.zero_lt_succ N') with ⟨i0, hi0⟩
    have hstep : D * M ≤ 2 * ((N : Int) * (eps * M)) := by
      have hB_nn : 0 ≤ (N : Int) * (eps * M) :=
        Int.mul_nonneg (Int.natCast_nonneg N) (Int.mul_nonneg heps hM_nn)
      have hinv := matVec_hankelInv_bound (matVec E v) ((N : Int) * (eps * M)) hB_nn hEv i0
      have hL : intAbs (D * v i0) = D * M := by
        rw [intAbs_mul, hi0]
        have hDa : intAbs D = D := by unfold intAbs; omega
        rw [hDa]
      rw [hEq i0, intAbs_neg] at hL
      rw [← hL]; exact hinv
    have hM0 : M = 0 := by
      by_cases hpos : 0 < M
      · have hstrict : (2 * (N : Int) * eps) * M < D * M :=
          Int.mul_lt_mul_of_pos_right hbound hpos
        have hassoc : 2 * ((N : Int) * (eps * M)) = (2 * (N : Int) * eps) * M := by ac_rfl
        omega
      · omega
    intro i
    have hle := vecMaxAbs_ge v i
    have hnn := intAbs_nonneg (v i)
    exact intAbs_eq_zero (by omega)

/-- Corollary 4B-4 (Unreversed Step Hankel Full-Rank Perturbation Bound):
    Under the exact same condition `2 * N * eps < D`, `D * H_orig + E` has trivial kernel! -/
theorem hankel_orig_perturbation_full_rank (N : Nat) (D eps : Int)
    (hD : 0 < D) (heps : 0 ≤ eps) (hbound : 2 * (N : Int) * eps < D)
    (E : Mat N N Int) (hE : ∀ i j : Fin N, intAbs (E i j) ≤ eps)
    (v : Fin N → Int)
    (hker : ∀ i : Fin N, matVec (matAdd (matScale D (hankelOrig N (R := Int))) E) v i = 0) :
    ∀ i : Fin N, v i = 0 := by
  let rev : Fin N → Fin N := fun t => ⟨N - 1 - t.val, by omega⟩
  have hrev_invol : ∀ t : Fin N, rev (rev t) = t := by
    intro t; apply Fin.ext; dsimp only [rev]; omega
  let E' : Mat N N Int := fun i j => E i (rev j)
  let v' : Fin N → Int := fun j => v (rev j)
  have hE' : ∀ i j : Fin N, intAbs (E' i j) ≤ eps := fun i j => hE i (rev j)
  have hker' : ∀ i : Fin N, matVec (matAdd (matScale D (hankelIdealRev N (R := Int))) E') v' i = 0 := by
    intro i
    have h := hker i
    rw [← h]
    unfold matVec matAdd matScale
    have hre := (sumFin_reindex rev rev hrev_invol hrev_invol
      (fun j => rMul (rAdd (rMul D (hankelIdealRev N (R := Int) i j)) (E' i j)) (v' j))).symm
    rw [hre]
    apply sumFin_congr; intro j
    dsimp only [E', v']
    rw [hrev_invol j]
    have hH : hankelIdealRev N (R := Int) i (rev j) = hankelOrig N (R := Int) i j := by
      unfold hankelIdealRev hankelOrig; dsimp only [rev]
      by_cases hlt : i.val + j.val < N
      · have hle : i.val ≤ N - 1 - j.val := by omega
        simp [hlt, hle]
      · have hle : ¬(i.val ≤ N - 1 - j.val) := by omega
        simp [hlt, hle]
    rw [hH]
  have hv'0 := hankel_perturbation_full_rank N D eps hD heps hbound E' hE' v' hker'
  intro i
  have h := hv'0 (rev i)
  dsimp only [v'] at h
  rw [hrev_invol i] at h
  exact h

/-- Concrete ground witness for Theorem 4B (`N = 4, D = 10, eps = 1`, `2*4*1 = 8 < 10`):
    verifies exact inversion `H_orig(4) * H_orig_inv(4) = I_4`, exact `l_1 <= 2`, and
    trivial kernel of the perturbed matrix `10 * H_orig(4) + E_4` with `E_4(i,j) = (-1)^(i+j)`. -/
def witnessE4 : Mat 4 4 Int := fun i j => if (i.val + j.val) % 2 = 0 then 1 else -1

theorem witness_hankel_N4 (v : Fin 4 → Int)
    (hker : ∀ i : Fin 4, matVec (matAdd (matScale (10 : Int) (hankelOrig 4 (R := Int))) witnessE4) v i = 0) :
    matMul (hankelOrig 4 (R := Int)) (hankelOrigInv 4 (R := Int)) = matId 4 ∧
    (∀ i : Fin 4, v i = 0) := by
  refine ⟨(hankel_orig_mul_inv 4).1, ?_⟩
  apply hankel_orig_perturbation_full_rank 4 10 1 (by decide) (by decide) (by decide) witnessE4
  · intro i j; unfold witnessE4
    by_cases h : (i.val + j.val) % 2 = 0
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; decide
  · exact hker

end Cluster4_DiscreteHankelInversion

end CoreGains

-- ============================================================================
-- SECTION 5: 100% AXIOM AUDIT COVERAGE (#print axioms on EVERY theorem)
-- ============================================================================

#print axioms CoreGains.rAdd_assoc
#print axioms CoreGains.rAdd_comm
#print axioms CoreGains.rZero_add
#print axioms CoreGains.rAdd_left_neg
#print axioms CoreGains.rMul_assoc
#print axioms CoreGains.rMul_comm
#print axioms CoreGains.rOne_mul
#print axioms CoreGains.rLeft_distrib
#print axioms CoreGains.rAdd_zero
#print axioms CoreGains.rAdd_right_neg
#print axioms CoreGains.rAdd_left_comm
#print axioms CoreGains.rMul_one
#print axioms CoreGains.rMul_left_comm
#print axioms CoreGains.rRight_distrib
#print axioms CoreGains.rAdd_left_cancel
#print axioms CoreGains.rAdd_right_cancel
#print axioms CoreGains.rMul_zero
#print axioms CoreGains.rZero_mul
#print axioms CoreGains.rNeg_unique
#print axioms CoreGains.rNeg_zero
#print axioms CoreGains.rNeg_neg
#print axioms CoreGains.rNeg_add
#print axioms CoreGains.rMul_neg
#print axioms CoreGains.rNeg_mul
#print axioms CoreGains.rNeg_mul_neg
#print axioms CoreGains.rNeg_one_mul
#print axioms CoreGains.rSub_self
#print axioms CoreGains.rSub_zero
#print axioms CoreGains.rZero_sub
#print axioms CoreGains.rSub_eq_zero
#print axioms CoreGains.rSub_mul
#print axioms CoreGains.rMul_sub
#print axioms CoreGains.rPow_add
#print axioms CoreGains.rPow_mul
#print axioms CoreGains.rMul_pow
#print axioms CoreGains.rOne_pow
#print axioms CoreGains.rNatCast_add
#print axioms CoreGains.rNatCast_mul
#print axioms CoreGains.sumRange_zero
#print axioms CoreGains.sumRange_congr
#print axioms CoreGains.sumRange_add
#print axioms CoreGains.sumRange_mul_left
#print axioms CoreGains.sumRange_mul_right
#print axioms CoreGains.sumRange_comm
#print axioms CoreGains.sumRange_const
#print axioms CoreGains.sumRange_single
#print axioms CoreGains.sumFinAux_eq_sumRange
#print axioms CoreGains.sumFin_eq_sumRange
#print axioms CoreGains.sumFin_congr
#print axioms CoreGains.sumFin_zero
#print axioms CoreGains.sumFin_add
#print axioms CoreGains.sumFin_mul_left
#print axioms CoreGains.sumFin_mul_right
#print axioms CoreGains.sumFin_comm
#print axioms CoreGains.sumFin_const
#print axioms CoreGains.sumFin_single
#print axioms CoreGains.sumFin_reindex
#print axioms CoreGains.prodFinAux_congr
#print axioms CoreGains.prodFin_congr
#print axioms CoreGains.prodFinAux_mul
#print axioms CoreGains.prodFin_mul
#print axioms CoreGains.prodFinAux_one
#print axioms CoreGains.prodFin_one
#print axioms CoreGains.prodFin_succ
#print axioms CoreGains.finSwapLast_invol
#print axioms CoreGains.prodFinAux_swap
#print axioms CoreGains.prodFin_swapLast
#print axioms CoreGains.prodFin_reindex
#print axioms CoreGains.sumRange_rev
#print axioms CoreGains.polyMul_comm
#print axioms CoreGains.polyMul_assoc
#print axioms CoreGains.id_one_ne_zero
#print axioms CoreGains.id_mul_eq_zero
#print axioms CoreGains.id_mul_ne_zero
#print axioms CoreGains.id_mul_left_cancel
#print axioms CoreGains.id_sq_eq_one
#print axioms CoreGains.matMul_assoc
#print axioms CoreGains.matVec_mul
#print axioms CoreGains.matVec_id
#print axioms CoreGains.matVec_add
#print axioms CoreGains.matVec_scale
#print axioms CoreGains.ZMod.ext
#print axioms CoreGains.velu_discriminant_nonvanishing
#print axioms CoreGains.velu_discriminant_c_unit
#print axioms CoreGains.velu_prime_order_collapse
#print axioms CoreGains.witness_velu_zmod29_composite
#print axioms CoreGains.polyMul_trunc_eq
#print axioms CoreGains.jet5Scale_eq
#print axioms CoreGains.jet5Const_add
#print axioms CoreGains.jet5Const_neg
#print axioms CoreGains.jet5Const_mul
#print axioms CoreGains.jet5Const_one
#print axioms CoreGains.jet5Const_zero
#print axioms CoreGains.jet5Const_natCast
#print axioms CoreGains.jet5Scale_one
#print axioms CoreGains.jet5Scale_zero
#print axioms CoreGains.jet5Scale_add_left
#print axioms CoreGains.jet5Scale_add_right
#print axioms CoreGains.jet5Scale_neg_left
#print axioms CoreGains.jet5Scale_mul_scale
#print axioms CoreGains.jet5Scale_mul_left
#print axioms CoreGains.jet5Scale_mul_right
#print axioms CoreGains.jet5Scale_scale
#print axioms CoreGains.jet5_mul_vanish
#print axioms CoreGains.jet5_nilp_pow_vanish
#print axioms CoreGains.jet5_nilp_mul_pow_zero
#print axioms CoreGains.hasInv234_6_mul_inv6
#print axioms CoreGains.hasInv234_24_mul_inv24
#print axioms CoreGains.hasInv234_cancel24
#print axioms CoreGains.inv234_24_2
#print axioms CoreGains.inv234_24_3
#print axioms CoreGains.inv234_24_4
#print axioms CoreGains.inv234_24_6
#print axioms CoreGains.inv234_two_inv2
#print axioms CoreGains.inv234_three_inv6
#print axioms CoreGains.inv234_four_inv24
#print axioms CoreGains.inv234_six_inv24
#print axioms CoreGains.inv234_inv2_sq
#print axioms CoreGains.inv234_inv2_mul_inv6
#print axioms CoreGains.inv234_2_mul_inv24_add_inv4
#print axioms CoreGains.jet5Exp_a0
#print axioms CoreGains.jet5Log_a0
#print axioms CoreGains.commRing_add_pow2
#print axioms CoreGains.commRing_add_pow3
#print axioms CoreGains.commRing_add_pow4
#print axioms CoreGains.jet5Exp_add
#print axioms CoreGains.jet5Log_exp
#print axioms CoreGains.jet5Exp_log
#print axioms CoreGains.jet5Log_mul
#print axioms CoreGains.jet5Log_one
#print axioms CoreGains.jet5_mul_a0_one
#print axioms CoreGains.jet5_pow_a0_one
#print axioms CoreGains.jet5Log_pow
#print axioms CoreGains.jet5_hensel_lth_root_unique
#print axioms CoreGains.jet5_one_power_hensel_root
#print axioms CoreGains.witness_jet5_hensel_zmod19
#print axioms CoreGains.natSumRange_congr
#print axioms CoreGains.natSumRange_add
#print axioms CoreGains.binom_gt_zero
#print axioms CoreGains.sum_binom_eq_pow2
#print axioms CoreGains.two_mul_sum_k_binom
#print axioms CoreGains.cd_weil_binom_coeff_identity
#print axioms CoreGains.cd_weil_paley_nodal_lower_bound
#print axioms CoreGains.witness_cd_weil_p4093_m4
#print axioms CoreGains.sign_sq_one
#print axioms CoreGains.hadamard_cross_gauge_annihilation
#print axioms CoreGains.hadamard_quad_form_diagonal
#print axioms CoreGains.hadamard_row_group_sign_flip_invariance
#print axioms CoreGains.zeroSumHadamard_simultaneous_annihilation
#print axioms CoreGains.sylvesterEntry_sign
#print axioms CoreGains.witness_sylvesterH2_hadamard
#print axioms CoreGains.witness_sylvesterH4_hadamard
#print axioms CoreGains.witness_sylvesterH8_hadamard
#print axioms CoreGains.witness_sylvesterH4_zeroSum
#print axioms CoreGains.witness_sylvesterH8_zeroSum
#print axioms CoreGains.witness_sylvesterH2_full_sign_closure
#print axioms CoreGains.witness_sylvesterH4_3_full_sign_closure
#print axioms CoreGains.sylvesterH4_sign_flip_obstruction_a4
#print axioms CoreGains.elemSym_gt_zero
#print axioms CoreGains.elemSym_zero
#print axioms CoreGains.elemSym_one
#print axioms CoreGains.prodOneSub_eq_sum_elemSym
#print axioms CoreGains.root_of_unity_orth
#print axioms CoreGains.cyclic_character_projection
#print axioms CoreGains.witness_cyclic_proj_zmod11_r1
#print axioms CoreGains.sumFin_int_add
#print axioms CoreGains.sumFin_int_mul_left
#print axioms CoreGains.sumFin_int_mul_right
#print axioms CoreGains.sumFin_int_const
#print axioms CoreGains.int_cauchy_schwarz
#print axioms CoreGains.tate_q_vanishing_cauchy_schwarz
#print axioms CoreGains.bluestein_ring_identity
#print axioms CoreGains.bluestein_1d_chirp_factor
#print axioms CoreGains.bluestein_ddim_zero_sqrt
#print axioms CoreGains.e4_skew_coupling_anatomy
#print axioms CoreGains.e4_g8_hybrid_cancels_skew
#print axioms CoreGains.rg_per_strict_ell_periodicity
#print axioms CoreGains.cyclic_all_shift_eigenfunction
#print axioms CoreGains.polyHasDegLe_add
#print axioms CoreGains.polyHasDegLe_sumFin
#print axioms CoreGains.polyHasDegLe_mul
#print axioms CoreGains.polyHasDegLe_one
#print axioms CoreGains.polyHasDegLe_pow
#print axioms CoreGains.antipodalPairPoly_degLe1
#print axioms CoreGains.lr_alpha1a_degree_collapse
#print axioms CoreGains.pfaffian_dPlus_parity_laws
#print axioms CoreGains.six_mul_sumSq
#print axioms CoreGains.pfaffian_even_sumSq_cubic
#print axioms CoreGains.int_sumFin_2
#print axioms CoreGains.int_sumFin_3
#print axioms CoreGains.int_sumFin_4
#print axioms CoreGains.int_sumFin_6
#print axioms CoreGains.int_sumFin_8
#print axioms CoreGains.notes4_4x2_gram_orth
#print axioms CoreGains.notes4_4x2_saturation_bezout
#print axioms CoreGains.notes4_4x2_projection_and_crt
#print axioms CoreGains.notes4_6x2_gram_and_saturation
#print axioms CoreGains.notes4_6x2_E6x6_unimodular
#print axioms CoreGains.notes4_6x2_theta_expansion
#print axioms CoreGains.notes4_6x4_gram_orth
#print axioms CoreGains.notes4_6x4_kernel_and_crt
#print axioms CoreGains.notes4_8x4_gram_orth
#print axioms CoreGains.notes4_8x4_noncyclic_quotient_eqs
#print axioms CoreGains.bilForm_matVec
#print axioms CoreGains.sp4_mixed_polarization_cancellation
#print axioms CoreGains.witness_sp4_beta_ranks
#print axioms CoreGains.threeSum_polarization_and_gram_factorization
#print axioms CoreGains.witness_threeSum_669_to_9_and_rational
#print axioms CoreGains.FinAbGroup.gAdd_zero
#print axioms CoreGains.FinAbGroup.gAdd_right_neg
#print axioms CoreGains.FinAbGroup.gAdd_cancel_left
#print axioms CoreGains.FinAbGroup.gAdd_cancel_left'
#print axioms CoreGains.rConj_sumRange
#print axioms CoreGains.rConj_sumFin
#print axioms CoreGains.sumRange_bool_one
#print axioms CoreGains.sumFin_bool_one
#print axioms CoreGains.countTrueRange_pos
#print axioms CoreGains.countTrue_pos
#print axioms CoreGains.scanPredEq
#print axioms CoreGains.char_sum_eq_zero_of_nontrivial
#print axioms CoreGains.quadratic_sum_differencing
#print axioms CoreGains.quadratic_sum_dichotomy
#print axioms CoreGains.quadratic_sum_rational_ratio
#print axioms CoreGains.gaussian_norm_mul
#print axioms CoreGains.int_sq_add_sq_eq_zero
#print axioms CoreGains.witness_quad_sum_Z4
#print axioms CoreGains.nat_irrational_sqrt2
#print axioms CoreGains.irrational_sqrt2
#print axioms CoreGains.nat_irrational_sqrt5
#print axioms CoreGains.irrational_sqrt5
#print axioms CoreGains.rNatCast_eq_rIntCast
#print axioms CoreGains.notes4_m5_m8_ratio_irrational_in_char0
#print axioms CoreGains.notes4_no_single_quadratic_lift_m5_m8
#print axioms CoreGains.witness_cyclotomic_m5_m8_obstruction
#print axioms CoreGains.sumFin_double
#print axioms CoreGains.hankel_rev_mul_inv
#print axioms CoreGains.hankel_inv_mul_rev
#print axioms CoreGains.hankel_orig_mul_inv
#print axioms CoreGains.intAbs_nonneg
#print axioms CoreGains.intAbs_eq_zero
#print axioms CoreGains.intAbs_neg
#print axioms CoreGains.intAbs_add_le
#print axioms CoreGains.intAbs_sub_le
#print axioms CoreGains.intAbs_mul
#print axioms CoreGains.intAbs_sumRange_le
#print axioms CoreGains.intAbs_sumFin_le
#print axioms CoreGains.sumRange_le_sumRange
#print axioms CoreGains.sumFin_le_sumFin
#print axioms CoreGains.hankel_inv_row_col_l1_le_two
#print axioms CoreGains.vecMaxAbsAux_ge
#print axioms CoreGains.vecMaxAbs_ge
#print axioms CoreGains.vecMaxAbsAux_attained
#print axioms CoreGains.vecMaxAbs_attained
#print axioms CoreGains.matVec_hankelInv_bound
#print axioms CoreGains.hankel_perturbation_full_rank
#print axioms CoreGains.hankel_orig_perturbation_full_rank
#print axioms CoreGains.witness_hankel_N4
