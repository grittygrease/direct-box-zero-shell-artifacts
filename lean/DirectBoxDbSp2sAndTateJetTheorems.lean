/-!
# Direct-Box `DB-Sp2s` and Formal Tate-Jet Theorems (Zero-Import Lean 4.36.0)

Standalone, zero-import Lean 4.36.0 formalization covering four algebraic and
exact discrete-analytic pillars supporting Direct-Box zero-shell ECDLP:

1. **Truncated formal uniformizer & Weierstrass-sigma ratio mod `t^5`.**
   Composition `σ(z(t))` in `R[t]/(t^6)` for `z(t) = t + (2/5) A t^5` and
   `σ(z) = z + (1/60) A z^5`, exact inverse `t / σ(z(t)) ≡ 1 - (5/12) A t^4 (mod t^5)`,
   division-free cleared-denominator identity over any `CommRing`, exact
   `±(5/12) A t^4` shift on `log(f(t)/f(0))`, agreement at characteristic `5`,
   4-variable `mod m^5` invariance on any series vanishing in degrees `0..3`
   (including `S_prod` quartic factor cancellation), and homogeneous degree-4
   uniformizer invariance.
2. **4D isotropic kernel `M M^T = ℓ I_4`, `∑ u_i v_i = 0`, parity sign, `x_sec`
   recovery, and prime-order collapse algebra.**
   Symbolic identities for arbitrary `(ℓ, a_0, b_0, τ_0, inv_2)` with
   `1 + a_0^2 + b_0^2 = τ_0 ℓ` and `2 inv_2 = ℓ + 1`, quadratic sigma exponent
   cancellation, quaternion and `τ_0 = 1` orthogonal matrices with
   `M M^T = ℓ I_4` and `det M = ℓ^2`, general `M M^T = ℓ I_4 ⇒ det M = ±ℓ^2`
   (via Leibniz `det4` multiplicativity over any `CommRing` / `IntDomain`),
   odd-`ℓ` parity sign invariance, exact `x_sec` recovery equations over
   `CommRing` / `ZMod ℓ` with guaranteed nonzero denominator, and
   `c_4^2 = ℓ^{-8} ⇒ c_4 = ±ℓ^{-4}` over any integral domain.
3. **General-`m_eff` `DB-Sp2s` envelope, tail split, coarse-alias decay, and
   symplectic congruence.**
   Total exact integer square root `isqrt` (zero imports); unbounded-`m_eff`
   `Env-1/8` nesting, monotonicity, and squared-radius bounds; rational
   `0.9 π > 2.800` tail splitting and coarse-alias slope positivity from
   `π > 3.14159` and `ln 2 < 0.69315`; exact `R_cut` inequality; parameterized
   geometric and arithmetico-geometric tail decay (plus all-`D ≥ 8` `(1/2)^k`
   polynomial-vs-exponential decay); and arbitrary-dimension symplectic congruence
   `G ↦ P^T G P` preserving symmetry, PSD, and PD, with `Sp_{2s}` closure
   (including `S_1` for all `s ≥ 1`), Siegel matrix `H(Ω_0)` factorization and
   strict positive-definiteness, and strict positive-definiteness of `Y_fin^{-1}`.
4. **Exact `L_q[2/3, 0]` scaling-balance inequality and `L_q[1/2, c]` separation.**
   Unconditional weighted AM-GM lower bound `Ω(n^{2/3})` for all `a > 0`,
   explicit balanced-schedule upper/lower constants `Θ(n^{2/3})`, `b^4 ≤ 2^b`
   for `b ≥ 16`, separation from `L_q[1/2, c]` for every `c > 0`, inclusion in
   `L_q[2/3, 0]`, and AM-GM factorization for `L_q[1/2, 2√(κ v)]`.

**External analytic boundary (outside zero-import Lean):**
Complex Tate uniformization and Jacobi triple product (`Δ = (2π)^{12} θ'(0)^8`),
the elliptic-curve formal logarithm expansion `z(t) = t + (2/5) A t^5 + O(t^7)`
and `σ(z) = z + (1/60) A z^5 + O(z^7)`, the rank-3 elliptic-net sigma identity
(Stange 2011, Thm. 3.7), modular-curve descent on `Y_1(ℓ)` and Frobenius collapse
`1 - π_p = ι ∘ φ_P` yielding `Δ(E'_Velu) = Δ(E)`, transcendental bounds on `π`,
`ln 2`, and `exp(x) ≥ 1 + x`, Gauss-Legendre / Bernstein-ellipse error bounds
(Trefethen 2019, Thm. 19.3), Weil character sums, Dusart's Chebyshev estimate
(Dusart 2018), complex `θ`-duplication, and the Hankel non-identity hypothesis
`H_K(λ_cd) ≢ 0`.
-/

namespace DirectBoxDbSp2sAndTateJet

universe u

-- ============================================================================
-- Section 0: Minimal Zero-Import Commutative Ring, Finite Sums & Exact Rationals
-- ============================================================================

class CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

class IntDomain (R : Type u) extends CommRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

section RingOps
variable {R : Type u} [CommRing R]

abbrev r0 : R := CommRing.zero
abbrev r1 : R := CommRing.one
abbrev rAdd (a b : R) : R := CommRing.add a b
abbrev rNeg (a : R) : R := CommRing.neg a
abbrev rSub (a b : R) : R := CommRing.add a (CommRing.neg b)
abbrev rMul (a b : R) : R := CommRing.mul a b

def rNatCast : Nat → R
  | 0 => r0
  | n + 1 => rAdd (rNatCast n) r1

def rIntCast : Int → R
  | Int.ofNat n => rNatCast n
  | Int.negSucc n => rNeg (rNatCast (n + 1))

def rPow (a : R) : Nat → R
  | 0 => r1
  | n + 1 => rMul (rPow a n) a

theorem rAdd_assoc (a b c : R) : rAdd (rAdd a b) c = rAdd a (rAdd b c) := CommRing.add_assoc a b c
theorem rAdd_comm (a b : R) : rAdd a b = rAdd b a := CommRing.add_comm a b
theorem rZero_add (a : R) : rAdd r0 a = a := CommRing.zero_add a
theorem rAdd_left_neg (a : R) : rAdd (rNeg a) a = r0 := CommRing.add_left_neg a
theorem rMul_assoc (a b c : R) : rMul (rMul a b) c = rMul a (rMul b c) := CommRing.mul_assoc a b c
theorem rMul_comm (a b : R) : rMul a b = rMul b a := CommRing.mul_comm a b
theorem rOne_mul (a : R) : rMul r1 a = a := CommRing.one_mul a
theorem rLeft_distrib (a b c : R) : rMul a (rAdd b c) = rAdd (rMul a b) (rMul a c) :=
  CommRing.left_distrib a b c

instance : Std.Associative (rAdd : R → R → R) := ⟨rAdd_assoc⟩
instance : Std.Commutative (rAdd : R → R → R) := ⟨rAdd_comm⟩
instance : Std.Associative (rMul : R → R → R) := ⟨rMul_assoc⟩
instance : Std.Commutative (rMul : R → R → R) := ⟨rMul_comm⟩

theorem rAdd_zero (a : R) : rAdd a r0 = a := by rw [rAdd_comm, rZero_add]
theorem rAdd_right_neg (a : R) : rAdd a (rNeg a) = r0 := by rw [rAdd_comm, rAdd_left_neg]
theorem rMul_one (a : R) : rMul a r1 = a := by rw [rMul_comm, rOne_mul]
theorem rRight_distrib (a b c : R) : rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by
  rw [rMul_comm, rLeft_distrib, rMul_comm c a, rMul_comm c b]

theorem rAdd_left_cancel {a b c : R} (h : rAdd a b = rAdd a c) : b = c := by
  have := congrArg (rAdd (rNeg a)) h
  simpa only [← rAdd_assoc, rAdd_left_neg, rZero_add] using this

theorem rMul_zero (a : R) : rMul a r0 = r0 := by
  have h : rAdd (rMul a r0) (rMul a r0) = rAdd (rMul a r0) r0 := by
    rw [← rLeft_distrib, rAdd_zero, rAdd_zero]
  exact rAdd_left_cancel h

theorem rZero_mul (a : R) : rMul r0 a = r0 := by rw [rMul_comm, rMul_zero]

theorem rNeg_unique {a b : R} (h : rAdd a b = r0) : b = rNeg a := by
  apply rAdd_left_cancel (a := a); rw [h, rAdd_right_neg]

theorem rNeg_zero : rNeg (r0 : R) = r0 := (rNeg_unique (rAdd_zero r0)).symm
theorem rNeg_neg (a : R) : rNeg (rNeg a) = a := (rNeg_unique (rAdd_left_neg a)).symm

theorem rNeg_add (a b : R) : rNeg (rAdd a b) = rAdd (rNeg a) (rNeg b) := by
  symm; apply rNeg_unique
  calc
    rAdd (rAdd a b) (rAdd (rNeg a) (rNeg b))
        = rAdd (rAdd a (rNeg a)) (rAdd b (rNeg b)) := by ac_rfl
    _ = rAdd r0 r0 := by rw [rAdd_right_neg, rAdd_right_neg]
    _ = r0 := rAdd_zero r0

theorem rMul_neg (a b : R) : rMul a (rNeg b) = rNeg (rMul a b) := by
  apply rNeg_unique; rw [← rLeft_distrib, rAdd_right_neg, rMul_zero]

theorem rNeg_mul (a b : R) : rMul (rNeg a) b = rNeg (rMul a b) := by
  rw [rMul_comm, rMul_neg, rMul_comm]

theorem rNeg_mul_neg (a b : R) : rMul (rNeg a) (rNeg b) = rMul a b := by
  rw [rNeg_mul, rMul_neg, rNeg_neg]

theorem rSub_self (a : R) : rSub a a = r0 := rAdd_right_neg a
theorem rSub_zero (a : R) : rSub a r0 = a := by
  change rAdd a (rNeg r0) = a
  rw [rNeg_zero, rAdd_zero]

theorem rSub_eq_zero {a b : R} (h : rSub a b = r0) : a = b := by
  have := congrArg rNeg (rNeg_unique h)
  rw [rNeg_neg, rNeg_neg] at this; exact this.symm

theorem rSub_mul (a b c : R) : rMul (rSub a b) c = rSub (rMul a c) (rMul b c) := by
  rw [rSub, rRight_distrib, rNeg_mul]

theorem rMul_sub (a b c : R) : rMul a (rSub b c) = rSub (rMul a b) (rMul a c) := by
  rw [rSub, rLeft_distrib, rMul_neg]

theorem rNatCast_add (m n : Nat) : rNatCast (m + n) = rAdd (rNatCast m : R) (rNatCast n) := by
  induction n with
  | zero => simp [rNatCast, rAdd_zero]
  | succ n ih => rw [Nat.add_succ, rNatCast, ih, rNatCast, rAdd_assoc]

theorem rNatCast_mul (m n : Nat) : rNatCast (m * n) = rMul (rNatCast m : R) (rNatCast n) := by
  induction n with
  | zero => simp [rNatCast, rMul_zero]
  | succ n ih => rw [Nat.mul_succ, rNatCast_add, ih, rNatCast, rLeft_distrib, rMul_one]

private theorem rIntCast_ofNat_negSucc (x y : Nat) :
    rIntCast (Int.ofNat x + Int.negSucc y) =
      rAdd (rNatCast x : R) (rNeg (rNatCast (y + 1))) := by
  show rIntCast (Int.subNatNat x (y + 1)) = rAdd (rNatCast x) (rNeg (rNatCast (y + 1)))
  unfold Int.subNatNat
  cases h : y + 1 - x with
  | zero =>
    have hx : x = (x - (y + 1)) + (y + 1) := by omega
    show rNatCast (x - (y + 1)) = rAdd (rNatCast x) (rNeg (rNatCast (y + 1)))
    conv => rhs; rw [hx, rNatCast_add, rAdd_assoc, rAdd_right_neg, rAdd_zero]
  | succ k =>
    have hy : y + 1 = (k + 1) + x := by omega
    show rNeg (rNatCast (k + 1)) = rAdd (rNatCast x) (rNeg (rNatCast (y + 1)))
    have hsum : rAdd (rNatCast (k + 1) : R) (rNatCast x) = rNatCast (y + 1) := by
      rw [← rNatCast_add, ← hy]
    have hz : rAdd (rNatCast (k + 1) : R) (rAdd (rNatCast x) (rNeg (rNatCast (y + 1)))) = r0 := by
      rw [← rAdd_assoc, hsum, rAdd_right_neg]
    exact (rNeg_unique hz).symm

theorem rIntCast_add (a b : Int) : rIntCast (a + b) = rAdd (rIntCast a : R) (rIntCast b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact rNatCast_add m n
    | negSucc n => exact rIntCast_ofNat_negSucc m n
  | negSucc m =>
    cases b with
    | ofNat n => rw [Int.add_comm, rAdd_comm]; exact rIntCast_ofNat_negSucc n m
    | negSucc n =>
      have : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [this]
      show rNeg (rNatCast (m + n + 2)) = rAdd (rNeg (rNatCast (m + 1))) (rNeg (rNatCast (n + 1)))
      have heq : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [heq, rNatCast_add, rNeg_add]

theorem rIntCast_neg (a : Int) : rIntCast (-a) = rNeg (rIntCast a : R) := by
  cases a with
  | ofNat m => cases m with
    | zero => exact rNeg_zero.symm
    | succ _ => rfl
  | negSucc m => exact (rNeg_neg (rNatCast (m + 1))).symm

theorem rIntCast_mul (a b : Int) : rIntCast (a * b) = rMul (rIntCast a : R) (rIntCast b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact rNatCast_mul m n
    | negSucc n =>
      have : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show (m : Int) * -((n + 1 : Nat) : Int) = -(((m * (n + 1) : Nat) : Int))
        rw [Int.mul_neg, ← Int.natCast_mul]
      rw [this, rIntCast_neg]
      show rNeg (rNatCast (m * (n + 1))) = rMul (rNatCast m) (rNeg (rNatCast (n + 1)))
      rw [rMul_neg, rNatCast_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show -((m + 1 : Nat) : Int) * (n : Int) = -((((m + 1) * n : Nat) : Int))
        rw [Int.neg_mul, ← Int.natCast_mul]
      rw [this, rIntCast_neg]
      show rNeg (rNatCast ((m + 1) * n)) = rMul (rNeg (rNatCast (m + 1))) (rNatCast n)
      rw [rNeg_mul, rNatCast_mul]
    | negSucc n =>
      have : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        show -((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, ← Int.natCast_mul]
      rw [this]
      show rNatCast ((m + 1) * (n + 1)) = rMul (rNeg (rNatCast (m + 1))) (rNeg (rNatCast (n + 1)))
      rw [rNeg_mul_neg, rNatCast_mul]

theorem rPow_add (a : R) (m n : Nat) : rPow a (m + n) = rMul (rPow a m) (rPow a n) := by
  induction n with
  | zero => simp [rPow, rMul_one]
  | succ n ih => rw [Nat.add_succ, rPow, ih, rPow, rMul_assoc]

theorem rIntDomain_sq_eq_sq {D : Type u} [IntDomain D] {a b : D}
    (h : rMul a a = rMul b b) : a = b ∨ a = rNeg b := by
  have hz : rMul (rSub a b) (rAdd a b) = r0 := by
    rw [rSub_mul, rLeft_distrib, rLeft_distrib, rMul_comm b a]
    calc
      rSub (rAdd (rMul a a) (rMul a b)) (rAdd (rMul a b) (rMul b b))
          = rSub (rAdd (rMul b b) (rMul a b)) (rAdd (rMul a b) (rMul b b)) := by rw [h]
      _ = r0 := by rw [rAdd_comm (rMul b b) (rMul a b), rSub_self]
  cases IntDomain.mul_eq_zero _ _ hz with
  | inl hl => exact Or.inl (rSub_eq_zero hl)
  | inr hr => exact Or.inr (by rw [rAdd_comm] at hr; exact rNeg_unique hr)

theorem rUnit_cancel_left {a b c u : R} (hu : rMul a u = r1) (h : rMul a b = rMul a c) : b = c := by
  have := congrArg (rMul u) h
  rw [← rMul_assoc, ← rMul_assoc, rMul_comm u a, hu, rOne_mul, rOne_mul] at this
  exact this

def sumRange : Nat → (Nat → R) → R
  | 0, _ => r0
  | n + 1, f => rAdd (sumRange n f) (f n)

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => (r0 : R)) = r0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih, rAdd_zero]

theorem sumRange_congr {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumRange_add (n : Nat) (f g : Nat → R) :
    sumRange n (fun k => rAdd (f k) (g k)) = rAdd (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => simp [sumRange, rAdd_zero]
  | succ n ih => simp only [sumRange, ih]; ac_rfl

theorem sumRange_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumRange n (fun k => rMul c (f k)) = rMul c (sumRange n f) := by
  induction n with
  | zero => simp [sumRange, rMul_zero]
  | succ n ih => simp only [sumRange, ih, rLeft_distrib]

theorem sumRange_mul_right (n : Nat) (f : Nat → R) (c : R) :
    sumRange n (fun k => rMul (f k) c) = rMul (sumRange n f) c := by
  induction n with
  | zero => simp [sumRange, rZero_mul]
  | succ n ih => simp only [sumRange, ih, rRight_distrib]

theorem sumRange_comm (m n : Nat) (f : Nat → Nat → R) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumRange, sumRange_zero]
  | succ m ih => simp only [sumRange, ih, sumRange_add]

theorem sumRange_neg (n : Nat) (f : Nat → R) :
    sumRange n (fun k => rNeg (f k)) = rNeg (sumRange n f) := by
  induction n with
  | zero => simp [sumRange, rNeg_zero]
  | succ n ih => simp only [sumRange, ih, rNeg_add]

theorem sumRange_single {n k0 : Nat} (hk0 : k0 < n) (f : Nat → R)
    (hzero : ∀ k, k < n → k ≠ k0 → f k = r0) :
    sumRange n f = f k0 := by
  induction n with
  | zero => exact absurd hk0 (Nat.not_lt_zero k0)
  | succ n ih =>
    simp only [sumRange]
    match Nat.decLt k0 n with
    | isTrue hlt =>
      rw [ih hlt (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne),
          hzero n (Nat.lt_succ_self n) (Nat.ne_of_gt hlt), rAdd_zero]
    | isFalse hnotlt =>
      have heq : k0 = n := Nat.le_antisymm (Nat.le_of_lt_succ hk0) (Nat.not_lt.mp hnotlt)
      subst heq
      have hz : sumRange k0 f = r0 := by
        rw [sumRange_congr (g := fun _ => r0)
              (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)), sumRange_zero]
      rw [hz, rZero_add]

def sumFinAux {n : Nat} : (k : Nat) → k ≤ n → (Fin n → R) → R
  | 0, _, _ => r0
  | k + 1, hk, f => rAdd (sumFinAux k (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)

def sumFin {n : Nat} (f : Fin n → R) : R := sumFinAux n (Nat.le_refl n) f

theorem sumFinAux_eq_sumRange {n k : Nat} (hk : k ≤ n) (f : Fin n → R) :
    sumFinAux k hk f = sumRange k (fun j => if hj : j < n then f ⟨j, hj⟩ else r0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < n := hk
    simp only [sumFinAux, sumRange, ih (Nat.le_of_succ_le hk), dite_eq_left hlt]

theorem sumFin_eq_sumRange {n : Nat} (f : Fin n → R) :
    sumFin f = sumRange n (fun j => if hj : j < n then f ⟨j, hj⟩ else r0) :=
  sumFinAux_eq_sumRange (Nat.le_refl n) f

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange]
  exact sumRange_congr (fun k hk => by simp [dite_eq_left hk, h])

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (r0 : R)) = r0 := by
  rw [sumFin_eq_sumRange,
      sumRange_congr (g := fun _ => r0) (fun k hk => by simp [dite_eq_left hk]),
      sumRange_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → R) :
    sumFin (fun i => rAdd (f i) (g i)) = rAdd (sumFin f) (sumFin g) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, sumFin_eq_sumRange, ← sumRange_add]
  exact sumRange_congr (fun k hk => by simp [dite_eq_left hk])

theorem sumFin_neg {n : Nat} (f : Fin n → R) :
    sumFin (fun i => rNeg (f i)) = rNeg (sumFin f) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, ← sumRange_neg]
  exact sumRange_congr (fun k hk => by simp [dite_eq_left hk])

theorem sumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    sumFin (fun i => rMul c (f i)) = rMul c (sumFin f) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, ← sumRange_mul_left]
  exact sumRange_congr (fun k hk => by simp [dite_eq_left hk])

theorem sumFin_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    sumFin (fun i => rMul (f i) c) = rMul (sumFin f) c := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, ← sumRange_mul_right]
  exact sumRange_congr (fun k hk => by simp [dite_eq_left hk])

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → R) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange]
  have hL :
      sumRange m (fun i => if hi : i < m then sumFin (fun j => f ⟨i, hi⟩ j) else r0) =
      sumRange m (fun i => sumRange n (fun j =>
        if hi : i < m then (if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else r0) else r0)) :=
    sumRange_congr (fun i hi => by simp only [dite_eq_left hi, sumFin_eq_sumRange])
  have hR :
      sumRange n (fun j => if hj : j < n then sumFin (fun i => f i ⟨j, hj⟩) else r0) =
      sumRange n (fun j => sumRange m (fun i =>
        if hi : i < m then (if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else r0) else r0)) :=
    sumRange_congr fun j hj => by
      simp only [dite_eq_left hj, sumFin_eq_sumRange]
  rw [hL, hR, sumRange_comm]

theorem sumFin_single {n : Nat} (k : Fin n) (f : Fin n → R)
    (hzero : ∀ i : Fin n, i ≠ k → f i = r0) :
    sumFin f = f k := by
  rw [sumFin_eq_sumRange]
  have hs := sumRange_single k.isLt (fun j => if hj : j < n then f ⟨j, hj⟩ else r0) (by
    intro j hj hne
    simp only [dite_eq_left hj]
    exact hzero ⟨j, hj⟩ (fun heq => hne (congrArg Fin.val heq)))
  simpa [dite_eq_left k.isLt] using hs

theorem sumFin_add_split {m n : Nat} (f : Fin (m + n) → R) :
    sumFin f =
    rAdd (sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩))
         (sumFin (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)) := by
  rw [sumFin_eq_sumRange, sumFin_eq_sumRange, sumFin_eq_sumRange]
  have hsplit : ∀ k, k ≤ n →
      sumRange (m + k) (fun t => if ht : t < m + n then f ⟨t, ht⟩ else r0) =
      rAdd (sumRange m (fun t => if ht : t < m then f ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_add_right m n)⟩ else r0))
           (sumRange k (fun j => if hj : j < n then f ⟨m + j, Nat.add_lt_add_left hj m⟩ else r0)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, sumRange, rAdd_zero]
      exact sumRange_congr (fun t ht => by
        rw [dite_eq_left (Nat.lt_of_lt_of_le ht (Nat.le_add_right m n)), dite_eq_left ht])
    | succ k ih =>
      have hklt : k < n := hk
      rw [Nat.add_succ, sumRange, ih (Nat.le_of_succ_le hk), sumRange, rAdd_assoc,
          dite_eq_left (Nat.add_lt_add_left hklt m), dite_eq_left hklt]
  exact hsplit n (Nat.le_refl n)

theorem sumFin_4_expand (f : Fin 4 → R) :
    sumFin f = rAdd (rAdd (rAdd (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩) := by
  simp [sumFin, sumFinAux, rZero_add]

end RingOps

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
  mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h

/-- Exact unnormalized rational numbers avoiding `gcd` and `Quotient` overhead. -/
structure QRat where
  num : Int
  den : Nat
  denPos : 0 < den

def q0 : QRat := ⟨0, 1, by omega⟩
def q1 : QRat := ⟨1, 1, by omega⟩
def qOfNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩
def qMk (num : Int) (den : Nat) (h : 0 < den := by omega) : QRat := ⟨num, den, h⟩

def qEq (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLe (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : QRat) : Decidable (qEq a b) := inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (qLe a b) := inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (qLt a b) := inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def qAdd (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def qNeg (a : QRat) : QRat := ⟨-a.num, a.den, a.denPos⟩
def qSub (a b : QRat) : QRat := qAdd a (qNeg b)

def qMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def qDivPos (a b : QRat) (hb : 0 < b.num) : QRat :=
  ⟨a.num * (b.den : Int), b.num.toNat * a.den, Nat.mul_pos (by omega) a.denPos⟩

def qPow (a : QRat) : Nat → QRat
  | 0 => q1
  | n + 1 => qMul (qPow a n) a

theorem qDenIntPos (a : QRat) : (0 : Int) < (a.den : Int) := by have := a.denPos; omega
theorem qEq_refl (a : QRat) : qEq a a := rfl
theorem qEq_symm {a b : QRat} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : QRat} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : (b.den : Int) ≠ 0 := by have := b.denPos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem qLe_refl (a : QRat) : qLe a a := Int.le_refl _
theorem qLe_of_eq {a b : QRat} (h : qEq a b) : qLe a b := by unfold qEq at h; unfold qLe; omega
theorem qLe_of_lt {a b : QRat} (h : qLt a b) : qLe a b := by unfold qLt at h; unfold qLe; omega

theorem qLe_trans {a b c : QRat} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at *
  have ha := qDenIntPos a; have hb := qDenIntPos b; have hc := qDenIntPos c
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (c.den : Int) * (a.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by ac_rfl
  have e3 : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right (by rw [e1, e3]; exact Int.le_trans m1 (by rwa [← e2])) hb

theorem qLt_of_le_of_lt {a b c : QRat} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  unfold qLe at h1; unfold qLt at h2 ⊢
  have ha := qDenIntPos a; have hb := qDenIntPos b; have hc := qDenIntPos c
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 := Int.mul_lt_mul_of_pos_right h2 ha
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (c.den : Int) * (a.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by ac_rfl
  have e3 : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right
    (by rw [e1, e3]; exact Int.lt_of_le_of_lt m1 (by rwa [← e2])) (Int.le_of_lt hb)

theorem qLt_of_lt_of_le {a b c : QRat} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  unfold qLt at h1 ⊢; unfold qLe at h2
  have ha := qDenIntPos a; have hb := qDenIntPos b; have hc := qDenIntPos c
  have m1 := Int.mul_lt_mul_of_pos_right h1 hc
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (c.den : Int) * (a.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by ac_rfl
  have e3 : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right
    (by rw [e1, e3]; exact Int.lt_of_lt_of_le m1 (by rwa [← e2])) (Int.le_of_lt hb)

theorem qNonneg_iff (a : QRat) : qLe q0 a ↔ 0 ≤ a.num := by unfold qLe q0; simp
theorem qPos_iff (a : QRat) : qLt q0 a ↔ 0 < a.num := by unfold qLt q0; simp
theorem qZero_iff (a : QRat) : qEq a q0 ↔ a.num = 0 := by unfold qEq q0; simp
theorem qAdd_comm (a b : QRat) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd; simp [Int.add_comm, Int.mul_comm]
theorem qAdd_assoc (a b c : QRat) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  unfold qEq qAdd; simp only [Int.natCast_mul, Int.add_mul]; ac_rfl
theorem qAdd_zero (a : QRat) : qEq (qAdd a q0) a := by unfold qEq qAdd q0; simp
theorem qMul_comm (a b : QRat) : qEq (qMul a b) (qMul b a) := by unfold qEq qMul; simp [Int.mul_comm]
theorem qMul_assoc (a b c : QRat) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl
theorem qMul_one (a : QRat) : qEq (qMul a q1) a := by unfold qEq qMul q1; simp
theorem qLeft_distrib (a b c : QRat) :
    qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  unfold qEq qMul qAdd; simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]; ac_rfl

theorem qAdd_eq_congr {a b c d : QRat} (h1 : qEq a b) (h2 : qEq c d) :
    qEq (qAdd a c) (qAdd b d) := by
  unfold qEq qAdd at *; simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4, h1, h2]

theorem qMul_eq_congr {a b c d : QRat} (h1 : qEq a b) (h2 : qEq c d) :
    qEq (qMul a c) (qMul b d) := by
  unfold qEq qMul at *; simp only [Int.natCast_mul]
  calc a.num * c.num * ((b.den : Int) * (d.den : Int))
        = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [h1, h2]
    _ = b.num * d.num * ((a.den : Int) * (c.den : Int)) := by ac_rfl

theorem qAdd_le_qAdd {a b c d : QRat} (h1 : qLe a b) (h2 : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  unfold qLe qAdd at *; simp only [Int.natCast_mul, Int.add_mul]
  have m1 := Int.mul_le_mul_of_nonneg_right h1
    (Int.mul_nonneg (Int.le_of_lt (qDenIntPos c)) (Int.le_of_lt (qDenIntPos d)))
  have m2 := Int.mul_le_mul_of_nonneg_right h2
    (Int.mul_nonneg (Int.le_of_lt (qDenIntPos a)) (Int.le_of_lt (qDenIntPos b)))
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; exact Int.add_le_add m1 m2

theorem qAdd_lt_qAdd_of_lt_of_le {a b c d : QRat} (h1 : qLt a b) (h2 : qLe c d) :
    qLt (qAdd a c) (qAdd b d) := by
  unfold qLt qLe qAdd at *; simp only [Int.natCast_mul, Int.add_mul]
  have m1 := Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos (qDenIntPos c) (qDenIntPos d))
  have m2 := Int.mul_le_mul_of_nonneg_right h2
    (Int.le_of_lt (Int.mul_pos (qDenIntPos a) (qDenIntPos b)))
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; exact Int.add_lt_add_of_lt_of_le m1 m2

theorem qMul_nonneg {a b : QRat} (ha : qLe q0 a) (hb : qLe q0 b) : qLe q0 (qMul a b) := by
  rw [qNonneg_iff] at *; exact Int.mul_nonneg ha hb
theorem qMul_pos {a b : QRat} (ha : qLt q0 a) (hb : qLt q0 b) : qLt q0 (qMul a b) := by
  rw [qPos_iff] at *; exact Int.mul_pos ha hb

theorem qMul_le_qMul_of_nonneg_left {c a b : QRat} (hc : qLe q0 c) (hab : qLe a b) :
    qLe (qMul c a) (qMul c b) := by
  rw [qNonneg_iff] at hc
  unfold qLe qMul at *; simp only [Int.natCast_mul]
  have h1 := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc (Int.le_of_lt (qDenIntPos c)))
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            c.num * (c.den : Int) * (a.num * (b.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            c.num * (c.den : Int) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]; exact h1

theorem qMul_le_qMul_of_nonneg_right {a b c : QRat} (hab : qLe a b) (hc : qLe q0 c) :
    qLe (qMul a c) (qMul b c) :=
  qLe_trans (qLe_of_eq (qMul_comm a c))
    (qLe_trans (qMul_le_qMul_of_nonneg_left hc hab) (qLe_of_eq (qMul_comm c b)))

theorem qMul_lt_qMul_of_pos_left {c a b : QRat} (hc : qLt q0 c) (hab : qLt a b) :
    qLt (qMul c a) (qMul c b) := by
  rw [qPos_iff] at hc
  unfold qLt qMul at *; simp only [Int.natCast_mul]
  have h1 := Int.mul_lt_mul_of_pos_left hab (Int.mul_pos hc (qDenIntPos c))
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            c.num * (c.den : Int) * (a.num * (b.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            c.num * (c.den : Int) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]; exact h1

theorem qMul_lt_qMul_of_pos_right {a b c : QRat} (hab : qLt a b) (hc : qLt q0 c) :
    qLt (qMul a c) (qMul b c) :=
  qLt_of_le_of_lt (qLe_of_eq (qMul_comm a c))
    (qLt_of_lt_of_le (qMul_lt_qMul_of_pos_left hc hab) (qLe_of_eq (qMul_comm c b)))

theorem qSub_pos_of_lt {a b : QRat} (h : qLt a b) : qLt q0 (qSub b a) := by
  unfold qLt qSub qAdd qNeg q0 at *; simp only [Int.neg_mul] at h ⊢; omega

theorem qDivPos_nonneg {a b : QRat} (ha : qLe q0 a) (hb : 0 < b.num) :
    qLe q0 (qDivPos a b hb) := by
  rw [qNonneg_iff] at ha ⊢; exact Int.mul_nonneg ha (Int.le_of_lt (qDenIntPos b))

theorem qMul_divPos_cancel (a b : QRat) (hb : 0 < b.num) :
    qEq (qMul (qDivPos a b hb) b) a := by
  unfold qEq qMul qDivPos; simp only [Int.natCast_mul]
  have hcast : ((b.num.toNat : Nat) : Int) = b.num := by omega
  change a.num * (b.den : Int) * b.num * (a.den : Int) =
         a.num * (((b.num.toNat : Nat) : Int) * (a.den : Int) * (b.den : Int))
  rw [hcast]; ac_rfl

theorem qDivPos_le_of_mul_le {a b c : QRat} (hb : 0 < b.num)
    (h : qLe a (qMul c b)) : qLe (qDivPos a b hb) c := by
  unfold qLe qDivPos qMul at *; simp only [Int.natCast_mul] at *
  have hcast : ((b.num.toNat : Nat) : Int) = b.num := by omega
  change a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (((b.num.toNat : Nat) : Int) * (a.den : Int))
  rw [hcast]
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by ac_rfl
  have e2 : c.num * (b.num * (a.den : Int)) = c.num * b.num * (a.den : Int) := by ac_rfl
  rw [e1, e2]; exact h

theorem qDivPos_le_divPos_of_le {a1 a2 b1 b2 : QRat}
    (ha1 : qLe q0 a1) (h12 : qLe a1 a2) (hb1 : 0 < b1.num) (hb2 : 0 < b2.num)
    (hb : qLe b1 b2) : qLe (qDivPos a1 b2 hb2) (qDivPos a2 b1 hb1) := by
  apply qDivPos_le_of_mul_le hb2
  have hc := qMul_le_qMul_of_nonneg_left (qDivPos_nonneg (qLe_trans ha1 h12) hb1) hb
  exact qLe_trans h12 (qLe_trans (qLe_of_eq (qEq_symm (qMul_divPos_cancel a2 b1 hb1))) hc)

theorem qPow_nonneg {a : QRat} (ha : qLe q0 a) (n : Nat) : qLe q0 (qPow a n) := by
  induction n with
  | zero => exact (qNonneg_iff q1).mpr (by decide)
  | succ n ih => exact qMul_nonneg ih ha

theorem qPow_pos {a : QRat} (ha : qLt q0 a) (n : Nat) : qLt q0 (qPow a n) := by
  induction n with
  | zero => exact (qPos_iff q1).mpr (by decide)
  | succ n ih => exact qMul_pos ih ha

theorem qPow_le_qPow {a b : QRat} (ha : qLe q0 a) (hab : qLe a b) (n : Nat) :
    qLe (qPow a n) (qPow b n) := by
  induction n with
  | zero => exact qLe_refl q1
  | succ n ih =>
    exact qLe_trans
      (qMul_le_qMul_of_nonneg_right ih ha)
      (qMul_le_qMul_of_nonneg_left (qPow_nonneg (qLe_trans ha hab) n) hab)

theorem qPow_add (a : QRat) (m n : Nat) : qEq (qPow a (m + n)) (qMul (qPow a m) (qPow a n)) := by
  induction n with
  | zero => simp only [Nat.add_zero, qPow]; exact qEq_symm (qMul_one (qPow a m))
  | succ n ih =>
    rw [Nat.add_succ, qPow, qPow]
    exact qEq_trans (qMul_eq_congr ih (qEq_refl a)) (qMul_assoc (qPow a m) (qPow a n) a)

theorem qPow_cube_lt_imp_lt {a b : QRat} (_ha : qLe q0 a) (hb : qLe q0 b)
    (h : qLt (qPow a 3) (qPow b 3)) : qLt a b := by
  unfold qLt at h ⊢
  simp only [qPow, qMul, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul] at h
  rw [qNonneg_iff] at hb
  have hd_a := qDenIntPos a
  by_cases hcmp : b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  · exfalso
    have hx : (0 : Int) ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt hd_a)
    have h2 : (b.num * (a.den : Int)) * (b.num * (a.den : Int)) ≤
              (a.num * (b.den : Int)) * (a.num * (b.den : Int)) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hcmp hx)
                   (Int.mul_le_mul_of_nonneg_right hcmp (Int.le_trans hx hcmp))
    have h3 : (b.num * (a.den : Int)) * ((b.num * (a.den : Int)) * (b.num * (a.den : Int))) ≤
              (a.num * (b.den : Int)) * ((a.num * (b.den : Int)) * (a.num * (b.den : Int))) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 hx)
                   (Int.mul_le_mul_of_nonneg_right hcmp
                     (Int.mul_nonneg (Int.le_trans hx hcmp) (Int.le_trans hx hcmp)))
    have eL : a.num * a.num * a.num * ((b.den : Int) * (b.den : Int) * (b.den : Int)) =
              (a.num * (b.den : Int)) * ((a.num * (b.den : Int)) * (a.num * (b.den : Int))) := by ac_rfl
    have eR : b.num * b.num * b.num * ((a.den : Int) * (a.den : Int) * (a.den : Int)) =
              (b.num * (a.den : Int)) * ((b.num * (a.den : Int)) * (b.num * (a.den : Int))) := by ac_rfl
    rw [eL, eR] at h; omega
  · omega

def qSumRange : Nat → (Nat → QRat) → QRat
  | 0, _ => q0
  | n + 1, f => qAdd (qSumRange n f) (f n)

theorem qSumRange_eq_congr {n : Nat} {f g : Nat → QRat}
    (h : ∀ k, k < n → qEq (f k) (g k)) : qEq (qSumRange n f) (qSumRange n g) := by
  induction n with
  | zero => exact qEq_refl q0
  | succ n ih => exact qAdd_eq_congr (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem qSumRange_le {n : Nat} {f g : Nat → QRat}
    (h : ∀ k, k < n → qLe (f k) (g k)) : qLe (qSumRange n f) (qSumRange n g) := by
  induction n with
  | zero => exact qLe_refl q0
  | succ n ih => exact qAdd_le_qAdd (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem qSumRange_add_dist (n : Nat) (f g : Nat → QRat) :
    qEq (qSumRange n (fun k => qAdd (f k) (g k))) (qAdd (qSumRange n f) (qSumRange n g)) := by
  induction n with
  | zero => exact qEq_symm (qAdd_zero q0)
  | succ n ih =>
    refine qEq_trans (qAdd_eq_congr ih (qEq_refl _)) ?_
    refine qEq_trans (qAdd_assoc _ _ _) ?_
    refine qEq_trans (qAdd_eq_congr (qEq_refl _) (qEq_trans (qEq_symm (qAdd_assoc _ _ _))
      (qEq_trans (qAdd_eq_congr (qAdd_comm _ _) (qEq_refl _)) (qAdd_assoc _ _ _)))) ?_
    exact qEq_symm (qAdd_assoc _ _ _)

theorem qSumRange_zero (n : Nat) : qEq (qSumRange n (fun _ => q0)) q0 := by
  induction n with
  | zero => exact qEq_refl q0
  | succ n ih => exact qEq_trans (qAdd_zero _) ih

theorem qSumRange_comm (m n : Nat) (f : Nat → Nat → QRat) :
    qEq (qSumRange m (fun i => qSumRange n (fun j => f i j)))
        (qSumRange n (fun j => qSumRange m (fun i => f i j))) := by
  induction m with
  | zero => exact qEq_symm (qSumRange_zero n)
  | succ m ih =>
    exact qEq_trans (qAdd_eq_congr ih (qEq_refl _)) (qEq_symm (qSumRange_add_dist n _ _))

theorem qSumRange_mul_left (n : Nat) (c : QRat) (f : Nat → QRat) :
    qEq (qSumRange n (fun k => qMul c (f k))) (qMul c (qSumRange n f)) := by
  induction n with
  | zero => unfold qSumRange qEq qMul q0; simp
  | succ n ih =>
    exact qEq_trans (qAdd_eq_congr ih (qEq_refl _)) (qEq_symm (qLeft_distrib c _ _))

theorem qSumRange_mul_right (n : Nat) (f : Nat → QRat) (c : QRat) :
    qEq (qSumRange n (fun k => qMul (f k) c)) (qMul (qSumRange n f) c) :=
  qEq_trans (qSumRange_eq_congr fun k _ => qMul_comm (f k) c)
    (qEq_trans (qSumRange_mul_left n c f) (qMul_comm c (qSumRange n f)))

-- Total zero-import exact integer square root (`isqrt n = ⌊√n⌋`)
theorem nat_pow4_gt_self (n : Nat) (hn : 0 < n) : n < 4 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have ihk := ih (by omega); rw [Nat.pow_succ]; omega

def isqrtAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    let s := isqrtAux fuel (n / 4)
    let r := 2 * s + 1
    if r * r ≤ n then r else 2 * s

def isqrt (n : Nat) : Nat := isqrtAux n n

theorem isqrtAux_spec (fuel n : Nat) (hcov : n < 4 ^ fuel) :
    isqrtAux fuel n * isqrtAux fuel n ≤ n ∧ n < (isqrtAux fuel n + 1) * (isqrtAux fuel n + 1) := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hcov
    subst hn; exact ⟨by decide, by decide⟩
  | succ f ih =>
    unfold isqrtAux
    have hdiv : n / 4 < 4 ^ f := by
      rw [Nat.pow_succ] at hcov
      have hdm := Nat.div_add_mod n 4
      omega
    obtain ⟨hs_le, hs_gt⟩ := ih (n / 4) hdiv
    let s := isqrtAux f (n / 4)
    have hs_le' : s * s ≤ n / 4 := hs_le
    have hs_gt' : n / 4 < (s + 1) * (s + 1) := hs_gt
    have hdm := Nat.div_add_mod n 4
    have hmod := Nat.mod_lt n (by omega : 0 < 4)
    have hhi : n < (2 * s + 2) * (2 * s + 2) := by
      have h1 : 4 * (n / 4) + 4 ≤ 4 * ((s + 1) * (s + 1)) := Nat.mul_le_mul_left 4 hs_gt'
      have h2 : 4 * ((s + 1) * (s + 1)) = (2 * s + 2) * (2 * s + 2) := by
        have h4 : (4 : Nat) = 2 * 2 := rfl
        calc 4 * ((s + 1) * (s + 1))
              = (2 * (s + 1)) * (2 * (s + 1)) := by rw [h4]; ac_rfl
          _ = (2 * s + 2) * (2 * s + 2) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    by_cases hr : (2 * s + 1) * (2 * s + 1) ≤ n
    · rw [ite_eq_left hr]
      exact ⟨hr, by simpa only [Nat.add_assoc] using hhi⟩
    · rw [ite_eq_right hr]
      have hlo : 2 * s * (2 * s) ≤ n := by
        have h1 : 4 * (s * s) ≤ 4 * (n / 4) := Nat.mul_le_mul_left 4 hs_le'
        have h2 : 2 * s * (2 * s) = 4 * (s * s) := by ac_rfl
        omega
      exact ⟨hlo, Nat.lt_of_not_ge hr⟩

theorem isqrt_spec (n : Nat) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨by decide, by decide⟩
  · exact isqrtAux_spec n n (nat_pow4_gt_self n (by omega))

theorem isqrt_mono {a b : Nat} (hab : a ≤ b) : isqrt a ≤ isqrt b := by
  by_cases h : isqrt b < isqrt a
  · exfalso
    have h1 : isqrt b + 1 ≤ isqrt a := h
    have h2 : (isqrt b + 1) * (isqrt b + 1) ≤ isqrt a * isqrt a := Nat.mul_le_mul h1 h1
    have ha := (isqrt_spec a).1
    have hb := (isqrt_spec b).2
    omega
  · omega

theorem isqrt_ge_of_sq_le {k n : Nat} (h : k * k ≤ n) : k ≤ isqrt n := by
  by_cases hlt : isqrt n < k
  · exfalso
    have h1 : isqrt n + 1 ≤ k := hlt
    have h2 := Nat.mul_le_mul h1 h1
    have hn := (isqrt_spec n).2
    omega
  · omega

-- ============================================================================
-- Section 1 (Pillar 1): Truncated Formal Uniformizer & Weierstrass-Sigma Ratio
-- ============================================================================

/-- Truncated univariate power series `R[t]/(t^5)`. -/
structure Series5 (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R

/-- Truncated univariate power series `R[t]/(t^6)`. -/
structure Series6 (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R

section SeriesOps
variable {R : Type u} [CommRing R]

def one5 : Series5 R := ⟨r1, r0, r0, r0, r0⟩
def add5 (f g : Series5 R) : Series5 R :=
  ⟨rAdd f.c0 g.c0, rAdd f.c1 g.c1, rAdd f.c2 g.c2, rAdd f.c3 g.c3, rAdd f.c4 g.c4⟩
def sub5 (f g : Series5 R) : Series5 R :=
  ⟨rSub f.c0 g.c0, rSub f.c1 g.c1, rSub f.c2 g.c2, rSub f.c3 g.c3, rSub f.c4 g.c4⟩
def scale5 (s : R) (f : Series5 R) : Series5 R :=
  ⟨rMul s f.c0, rMul s f.c1, rMul s f.c2, rMul s f.c3, rMul s f.c4⟩
def mul5 (f g : Series5 R) : Series5 R :=
  ⟨rMul f.c0 g.c0,
   rAdd (rMul f.c0 g.c1) (rMul f.c1 g.c0),
   rAdd (rAdd (rMul f.c0 g.c2) (rMul f.c1 g.c1)) (rMul f.c2 g.c0),
   rAdd (rAdd (rAdd (rMul f.c0 g.c3) (rMul f.c1 g.c2)) (rMul f.c2 g.c1)) (rMul f.c3 g.c0),
   rAdd (rAdd (rAdd (rAdd (rMul f.c0 g.c4) (rMul f.c1 g.c3)) (rMul f.c2 g.c2))
              (rMul f.c3 g.c1)) (rMul f.c4 g.c0)⟩

def add6 (f g : Series6 R) : Series6 R :=
  ⟨rAdd f.c0 g.c0, rAdd f.c1 g.c1, rAdd f.c2 g.c2,
   rAdd f.c3 g.c3, rAdd f.c4 g.c4, rAdd f.c5 g.c5⟩
def scale6 (s : R) (f : Series6 R) : Series6 R :=
  ⟨rMul s f.c0, rMul s f.c1, rMul s f.c2,
   rMul s f.c3, rMul s f.c4, rMul s f.c5⟩
def mul6 (f g : Series6 R) : Series6 R :=
  ⟨rMul f.c0 g.c0,
   rAdd (rMul f.c0 g.c1) (rMul f.c1 g.c0),
   rAdd (rAdd (rMul f.c0 g.c2) (rMul f.c1 g.c1)) (rMul f.c2 g.c0),
   rAdd (rAdd (rAdd (rMul f.c0 g.c3) (rMul f.c1 g.c2)) (rMul f.c2 g.c1)) (rMul f.c3 g.c0),
   rAdd (rAdd (rAdd (rAdd (rMul f.c0 g.c4) (rMul f.c1 g.c3)) (rMul f.c2 g.c2))
              (rMul f.c3 g.c1)) (rMul f.c4 g.c0),
   rAdd (rAdd (rAdd (rAdd (rAdd (rMul f.c0 g.c5) (rMul f.c1 g.c4)) (rMul f.c2 g.c3))
                    (rMul f.c3 g.c2)) (rMul f.c4 g.c1)) (rMul f.c5 g.c0)⟩

def comp6 (f g : Series6 R) : Series6 R :=
  let g2 := mul6 g g
  let g3 := mul6 g2 g
  let g4 := mul6 g3 g
  let g5 := mul6 g4 g
  add6 (add6 (add6 (add6 (add6 ⟨f.c0, r0, r0, r0, r0, r0⟩ (scale6 f.c1 g))
                         (scale6 f.c2 g2))
                   (scale6 f.c3 g3))
             (scale6 f.c4 g4))
       (scale6 f.c5 g5)

def divT (f : Series6 R) : Series5 R := ⟨f.c1, f.c2, f.c3, f.c4, f.c5⟩

def log5Unit (u2 u3 : R) (f : Series5 R) : Series5 R :=
  let w : Series5 R := ⟨r0, f.c1, f.c2, f.c3, f.c4⟩
  let w2 := mul5 w w
  let w3 := mul5 w2 w
  let w4 := mul5 w3 w
  sub5 (add5 (sub5 w (scale5 u2 w2)) (scale5 u3 w3)) (scale5 (rMul u2 u2) w4)

def zUniformizer (u5 A : R) : Series6 R :=
  ⟨r0, r1, r0, r0, r0, rMul (rMul (rNatCast 2) u5) A⟩

def sigmaWeier (u60 A : R) : Series6 R :=
  ⟨r0, r1, r0, r0, r0, rMul u60 A⟩

def sigmaOverT (u12 A : R) : Series5 R :=
  ⟨r1, r0, r0, r0, rMul (rMul (rNatCast 5) u12) A⟩

def tOverSigma (u12 A : R) : Series5 R :=
  ⟨r1, r0, r0, r0, rNeg (rMul (rMul (rNatCast 5) u12) A)⟩

/--
Exact composition `σ(z(t)) ≡ t + (5/12) A t^5 (mod t^6)` over any `CommRing`
with `5, 12, 60` invertible. External boundary: the elliptic-curve expansions
`z(t) = t + (2/5) A t^5 + O(t^7)` and `σ(z) = z + (1/60) A z^5 + O(z^7)`.
-/
theorem sigma_comp_z_mod_t6 (u5 u12 u60 A : R)
    (hu5 : rMul (rNatCast 5) u5 = r1)
    (hu12 : rMul (rNatCast 12) u12 = r1)
    (hu60 : rMul (rNatCast 60) u60 = r1) :
    comp6 (sigmaWeier u60 A) (zUniformizer u5 A) =
      ⟨r0, r1, r0, r0, r0, rMul (rMul (rNatCast 5) u12) A⟩ := by
  have hcoeff : rAdd (rMul (rNatCast 2) u5) u60 = rMul (rNatCast 5) u12 := by
    apply rUnit_cancel_left (a := (rNatCast 60 : R)) (u := u60) hu60
    have h60_2u5 : rMul (rNatCast 60 : R) (rMul (rNatCast 2) u5) = rNatCast 24 := by
      have h12 : (rNatCast 60 : R) = rMul (rNatCast 12) (rNatCast 5) := by rw [← rNatCast_mul]
      calc rMul (rNatCast 60 : R) (rMul (rNatCast 2) u5)
            = rMul (rNatCast 12) (rMul (rNatCast 2) (rMul (rNatCast 5) u5)) := by rw [h12]; ac_rfl
        _ = rMul (rNatCast 12) (rNatCast 2) := by rw [hu5, rMul_one]
        _ = rNatCast 24 := by rw [← rNatCast_mul]
    have h60_5u12 : rMul (rNatCast 60 : R) (rMul (rNatCast 5) u12) = rNatCast 25 := by
      have h5 : (rNatCast 60 : R) = rMul (rNatCast 5) (rNatCast 12) := by rw [← rNatCast_mul]
      calc rMul (rNatCast 60 : R) (rMul (rNatCast 5) u12)
            = rMul (rNatCast 5) (rMul (rNatCast 5) (rMul (rNatCast 12) u12)) := by rw [h5]; ac_rfl
        _ = rMul (rNatCast 5) (rNatCast 5) := by rw [hu12, rMul_one]
        _ = rNatCast 25 := by rw [← rNatCast_mul]
    rw [rLeft_distrib, h60_2u5, hu60, h60_5u12]
    rfl
  simp only [comp6, sigmaWeier, zUniformizer, mul6, scale6, add6,
    rMul_zero, rZero_mul, rAdd_zero, rZero_add, rOne_mul, rMul_one]
  congr 1; rw [← rRight_distrib, hcoeff]

/-- Exact formal inverse `t / σ(z(t)) ≡ 1 - (5/12) A t^4 (mod t^5)`. -/
theorem t_over_sigma_mul_sigma_over_t_mod_t5 (u5 u12 u60 A : R)
    (hu5 : rMul (rNatCast 5) u5 = r1)
    (hu12 : rMul (rNatCast 12) u12 = r1)
    (hu60 : rMul (rNatCast 60) u60 = r1) :
    mul5 (tOverSigma u12 A) (divT (comp6 (sigmaWeier u60 A) (zUniformizer u5 A))) = one5 := by
  rw [sigma_comp_z_mod_t6 u5 u12 u60 A hu5 hu12 hu60]
  simp only [tOverSigma, divT, mul5, one5,
    rMul_zero, rAdd_zero, rOne_mul, rMul_one, rAdd_right_neg]

/--
Division-free cleared-denominator composition over ANY `CommRing` (including `Int`
and `ZMod 5`): for `z_5 = 5 t + 2 A t^5`,
`60 · 5^4 · z_5 + A · z_5^5 ≡ 5^5 · (60 t + 25 A t^5) (mod t^6)`.
-/
theorem cleared_denom_60_sigma_comp_z (A : R) :
    let z5 : Series6 R := ⟨r0, rNatCast 5, r0, r0, r0, rMul (rNatCast 2) A⟩
    add6 (scale6 (rMul (rNatCast 60) (rPow (rNatCast 5) 4)) z5)
         (scale6 A (mul6 (mul6 (mul6 (mul6 z5 z5) z5) z5) z5)) =
      ⟨r0, rMul (rNatCast 60) (rPow (rNatCast 5) 5), r0, r0, r0,
       rMul (rMul (rNatCast 25) (rPow (rNatCast 5) 5)) A⟩ := by
  intro z5
  have hpow5 : rMul (rMul (rMul (rMul (rNatCast 5 : R) (rNatCast 5)) (rNatCast 5)) (rNatCast 5))
                    (rNatCast 5) = rPow (rNatCast 5) 5 := by simp only [rPow, rOne_mul]
  have h5_4_5 : rMul (rPow (rNatCast 5 : R) 4) (rNatCast 5) = rPow (rNatCast 5) 5 := rfl
  have hc1 : rMul (rMul (rNatCast 60 : R) (rPow (rNatCast 5) 4)) (rNatCast 5) =
             rMul (rNatCast 60) (rPow (rNatCast 5) 5) := by rw [rMul_assoc, h5_4_5]
  have hc5 : rAdd (rMul (rMul (rNatCast 60 : R) (rPow (rNatCast 5) 4)) (rMul (rNatCast 2) A))
                  (rMul A (rPow (rNatCast 5) 5)) =
             rMul (rMul (rNatCast 25) (rPow (rNatCast 5) 5)) A := by
    calc rAdd (rMul (rMul (rNatCast 60 : R) (rPow (rNatCast 5) 4)) (rMul (rNatCast 2) A))
              (rMul A (rPow (rNatCast 5) 5))
          = rMul (rAdd (rMul (rNatCast 60) (rNatCast 2)) (rNatCast 5))
                 (rMul (rPow (rNatCast 5) 4) A) := by
              rw [← h5_4_5, rRight_distrib]; ac_rfl
      _ = rMul (rNatCast 125) (rMul (rPow (rNatCast 5) 4) A) := by
              rw [← rNatCast_mul, ← rNatCast_add]
      _ = rMul (rMul (rNatCast 25) (rNatCast 5)) (rMul (rPow (rNatCast 5) 4) A) := by
              rw [← rNatCast_mul]
      _ = rMul (rMul (rNatCast 25) (rPow (rNatCast 5) 5)) A := by
              rw [← h5_4_5]; ac_rfl
  simp only [z5, mul6, scale6, add6, rMul_zero, rZero_mul, rAdd_zero, rZero_add, hpow5, hc1, hc5]

/-- Multiplying any unit series `f(0) = 1` by `1 + c t^4` shifts `log f` by `+c t^4` mod `t^5`. -/
theorem log_unit_mul_quartic_shift (u2 u3 c : R) (f : Series5 R) (hf0 : f.c0 = r1) :
    log5Unit u2 u3 (mul5 ⟨r1, r0, r0, r0, c⟩ f) =
      add5 (log5Unit u2 u3 f) ⟨r0, r0, r0, r0, c⟩ := by
  have hm : mul5 ⟨r1, r0, r0, r0, c⟩ f = ⟨r1, f.c1, f.c2, f.c3, rAdd f.c4 c⟩ := by
    simp [mul5, hf0, rOne_mul, rMul_one, rZero_mul, rAdd_zero]
  rw [hm]
  simp only [log5Unit, mul5, scale5, add5, sub5,
    rMul_zero, rZero_mul, rAdd_zero, rZero_add, rSub_zero]
  congr 1; simp only [rSub]; ac_rfl

/--
Exact `+(5/12) A t^4` shift between `log(f~^σ(t)/f~^σ(0))` and `log(f~(t)/f~(0))`,
together with `-(x_R^2/4 + A/12) - (5/12) A = -(x_R^2/4 + A/2)`.
-/
theorem log_net_vs_sigma_quartic_diff (u2 u3 u12 A xR : R)
    (hu2 : rMul (rNatCast 2) u2 = r1)
    (hu12 : rMul (rNatCast 12) u12 = r1)
    (f : Series5 R) (hf0 : f.c0 = r1) :
    log5Unit u2 u3 (mul5 (sigmaOverT u12 A) f) =
      add5 (log5Unit u2 u3 f) ⟨r0, r0, r0, r0, rMul (rMul (rNatCast 5) u12) A⟩ ∧
    rSub (rNeg (rAdd (rMul (rMul xR xR) (rMul u2 u2)) (rMul A u12)))
         (rMul (rMul (rNatCast 5) u12) A) =
      rNeg (rAdd (rMul (rMul xR xR) (rMul u2 u2)) (rMul A u2)) := by
  refine ⟨log_unit_mul_quartic_shift u2 u3 _ f hf0, ?_⟩
  have h6u12 : rMul (rNatCast 6) u12 = u2 := by
    apply rUnit_cancel_left (a := (rNatCast 2 : R)) (u := u2) hu2
    rw [← rMul_assoc, ← rNatCast_mul, hu12, hu2]
  have hsum : rAdd (rMul A u12) (rMul (rMul (rNatCast 5) u12) A) = rMul A u2 := by
    calc rAdd (rMul A u12) (rMul (rMul (rNatCast 5) u12) A)
          = rMul A (rAdd (rMul (rNatCast 1) u12) (rMul (rNatCast 5) u12)) := by
              rw [rLeft_distrib]; simp only [rNatCast, rZero_add, rOne_mul]; ac_rfl
      _ = rMul A (rMul (rNatCast 6) u12) := by rw [← rRight_distrib, ← rNatCast_add]
      _ = rMul A u2 := by rw [h6u12]
  change rAdd (rNeg (rAdd (rMul (rMul xR xR) (rMul u2 u2)) (rMul A u12)))
              (rNeg (rMul (rMul (rNatCast 5) u12) A)) = _
  rw [← rNeg_add, rAdd_assoc, hsum]

/--
In characteristic `5` (with `2, 3, 12` invertible; no `5^{-1}` required),
`σ(z(t))/t` and `t/σ(z(t))` equal `1 mod t^5`, `1/2 = 1/12`, and the two
logarithmic jets agree identically.
-/
theorem net_vs_sigma_agree_char5 (u2 u3 u12 A xR : R)
    (hu2 : rMul (rNatCast 2) u2 = r1)
    (hu12 : rMul (rNatCast 12) u12 = r1)
    (hchar5 : (rNatCast 5 : R) = r0)
    (f : Series5 R) :
    sigmaOverT u12 A = one5 ∧
    tOverSigma u12 A = one5 ∧
    log5Unit u2 u3 (mul5 (sigmaOverT u12 A) f) = log5Unit u2 u3 f ∧
    rNeg (rAdd (rMul (rMul xR xR) (rMul u2 u2)) (rMul A u12)) =
      rNeg (rAdd (rMul (rMul xR xR) (rMul u2 u2)) (rMul A u2)) := by
  have hzero : rMul (rMul (rNatCast 5) u12) A = r0 := by rw [hchar5, rZero_mul, rZero_mul]
  have hs : sigmaOverT u12 A = one5 := by simp [sigmaOverT, one5, hzero]
  have ht : tOverSigma u12 A = one5 := by simp [tOverSigma, one5, hzero, rNeg_zero]
  have hu : u12 = u2 := by
    apply rUnit_cancel_left (a := (rNatCast 2 : R)) (u := u2) hu2
    rw [hu2]
    have h12_eq : (rNatCast 12 : R) = rNatCast 2 := by
      have h10 : (rNatCast 10 : R) = r0 := by
        have : (rNatCast 10 : R) = rMul (rNatCast 2) (rNatCast 5) := by rw [← rNatCast_mul]
        rw [this, hchar5, rMul_zero]
      have : (rNatCast 12 : R) = rAdd (rNatCast 10) (rNatCast 2) := by rw [← rNatCast_add]
      rw [this, h10, rZero_add]
    rw [← h12_eq, hu12]
  have hm : mul5 one5 f = f := by
    cases f; simp [mul5, one5, rOne_mul, rZero_mul, rAdd_zero]
  exact ⟨hs, ht, by rw [hs, hm], by rw [hu]⟩

-- 4-variable formal series mod m^5 = (t_1, t_2, t_3, t_4)^5
abbrev Mv4 (R : Type u) := Nat → Nat → Nat → Nat → R

def EqMod5 (f g : Mv4 R) : Prop :=
  ∀ e1 e2 e3 e4, e1 + e2 + e3 + e4 ≤ 4 → f e1 e2 e3 e4 = g e1 e2 e3 e4

def add4 (f g : Mv4 R) : Mv4 R := fun e1 e2 e3 e4 => rAdd (f e1 e2 e3 e4) (g e1 e2 e3 e4)
def scale4 (s : R) (f : Mv4 R) : Mv4 R := fun e1 e2 e3 e4 => rMul s (f e1 e2 e3 e4)

def mul4 (f g : Mv4 R) : Mv4 R :=
  fun e1 e2 e3 e4 =>
    sumRange (e1 + 1) fun a1 =>
    sumRange (e2 + 1) fun a2 =>
    sumRange (e3 + 1) fun a3 =>
    sumRange (e4 + 1) fun a4 =>
      rMul (f a1 a2 a3 a4) (g (e1 - a1) (e2 - a2) (e3 - a3) (e4 - a4))

/-- Exact multiplication by `(1 + c · t_i^4)` on 4-variable formal power series. -/
def shiftQuartic4 (i : Fin 4) (c : R) (f : Mv4 R) : Mv4 R :=
  fun e1 e2 e3 e4 =>
    match i.val with
    | 0 => rAdd (f e1 e2 e3 e4) (if 4 ≤ e1 then rMul c (f (e1 - 4) e2 e3 e4) else r0)
    | 1 => rAdd (f e1 e2 e3 e4) (if 4 ≤ e2 then rMul c (f e1 (e2 - 4) e3 e4) else r0)
    | 2 => rAdd (f e1 e2 e3 e4) (if 4 ≤ e3 then rMul c (f e1 e2 (e3 - 4) e4) else r0)
    | _ => rAdd (f e1 e2 e3 e4) (if 4 ≤ e4 then rMul c (f e1 e2 e3 (e4 - 4)) else r0)

def prod4Shift (c : R) (f : Mv4 R) : Mv4 R :=
  shiftQuartic4 ⟨0, by omega⟩ c
    (shiftQuartic4 ⟨1, by omega⟩ c
      (shiftQuartic4 ⟨2, by omega⟩ c
        (shiftQuartic4 ⟨3, by omega⟩ c f)))

def one4 : Mv4 R :=
  fun e1 e2 e3 e4 => if e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0 then r1 else r0

def sum4Quartic (c : R) : Mv4 R :=
  fun e1 e2 e3 e4 =>
    if e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0 then r1
    else if (e1 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0) ∨
            (e1 = 0 ∧ e2 = 4 ∧ e3 = 0 ∧ e4 = 0) ∨
            (e1 = 0 ∧ e2 = 0 ∧ e3 = 4 ∧ e4 = 0) ∨
            (e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 4) then c
    else r0

/-- Any 4-variable unit series `U` (`U(0) = 1`) preserves every series `S` vanishing in degrees `0..3` mod `m^5`. -/
theorem unit_mul_vanishing_deg0123_mod_m5 (U S : Mv4 R)
    (hU0 : U 0 0 0 0 = r1)
    (hS : ∀ e1 e2 e3 e4, e1 + e2 + e3 + e4 < 4 → S e1 e2 e3 e4 = r0) :
    EqMod5 (mul4 U S) S := by
  intro e1 e2 e3 e4 hdeg
  unfold mul4
  rw [sumRange_single (k0 := 0) (by omega)]
  · rw [sumRange_single (k0 := 0) (by omega)]
    · rw [sumRange_single (k0 := 0) (by omega)]
      · rw [sumRange_single (k0 := 0) (by omega)]
        · simp [hU0, rOne_mul]
        · intro a4 _ _; rw [hS _ _ _ _ (by omega), rMul_zero]
      · intro a3 _ _
        rw [sumRange_congr (g := fun _ => r0) (fun a4 _ => by
              rw [hS _ _ _ _ (by omega), rMul_zero]), sumRange_zero]
    · intro a2 _ _
      rw [sumRange_congr (g := fun _ => r0) (fun a3 _ => by
            rw [sumRange_congr (g := fun _ => r0) (fun a4 _ => by
                  rw [hS _ _ _ _ (by omega), rMul_zero]), sumRange_zero]), sumRange_zero]
  · intro a1 _ _
    rw [sumRange_congr (g := fun _ => r0) (fun a2 _ => by
          rw [sumRange_congr (g := fun _ => r0) (fun a3 _ => by
                rw [sumRange_congr (g := fun _ => r0) (fun a4 _ => by
                      rw [hS _ _ _ _ (by omega), rMul_zero]), sumRange_zero]), sumRange_zero]),
        sumRange_zero]

/-- `∏_{i=1}^4 (1 + c t_i^4) ≡ 1 + c ∑_{i=1}^4 t_i^4 (mod m^5)`. -/
theorem prod4_quartic_shift_mod_m5 (c : R) :
    EqMod5 (prod4Shift c one4) (sum4Quartic c) := by
  intro e1 e2 e3 e4 hdeg
  simp only [prod4Shift, shiftQuartic4, one4, sum4Quartic]
  by_cases h0 : e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0; simp [rAdd_zero]
  · rw [ite_eq_right h0]
    by_cases h1 : e1 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; simp [rMul_one, rAdd_zero, rZero_add]
    · by_cases h2 : e1 = 0 ∧ e2 = 4 ∧ e3 = 0 ∧ e4 = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; simp [rMul_one, rAdd_zero, rZero_add]
      · by_cases h3 : e1 = 0 ∧ e2 = 0 ∧ e3 = 4 ∧ e4 = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h3; simp [rMul_one, rAdd_zero, rZero_add]
        · by_cases h4 : e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 4
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := h4; simp [rMul_one, rAdd_zero, rZero_add]
          · have hnor : ¬((e1 = 4 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0) ∨
                          (e1 = 0 ∧ e2 = 4 ∧ e3 = 0 ∧ e4 = 0) ∨
                          (e1 = 0 ∧ e2 = 0 ∧ e3 = 4 ∧ e4 = 0) ∨
                          (e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 4)) := fun h => by
              cases h with
              | inl h => exact h1 h
              | inr h => cases h with
                | inl h => exact h2 h
                | inr h => cases h with
                  | inl h => exact h3 h
                  | inr h => exact h4 h
            rw [ite_eq_right hnor]
            have h4pack : ∀ a b c d : Nat, a + b + c + d < 5 → 4 ≤ a → a = 4 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
              fun a b c d hsum ha =>
                ⟨Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (by omega) hsum)) ha,
                 by omega, by omega, by omega⟩
            have c1 : ¬(4 ≤ e1) := fun h =>
              let ⟨p1, p2, p3, p4⟩ := h4pack e1 e2 e3 e4 (Nat.lt_succ_of_le hdeg) h
              h1 ⟨p1, p2, p3, p4⟩
            have c2 : ¬(4 ≤ e2) := fun h =>
              let ⟨p2, p1, p3, p4⟩ := h4pack e2 e1 e3 e4 (by omega) h
              h2 ⟨p1, p2, p3, p4⟩
            have c3 : ¬(4 ≤ e3) := fun h =>
              let ⟨p3, p1, p2, p4⟩ := h4pack e3 e1 e2 e4 (by omega) h
              h3 ⟨p1, p2, p3, p4⟩
            have c4 : ¬(4 ≤ e4) := fun h =>
              let ⟨p4, p1, p2, p3⟩ := h4pack e4 e1 e2 e3 (by omega) h
              h4 ⟨p1, p2, p3, p4⟩
            simp [c1, c2, c3, c4, h0, rAdd_zero]

/-- `shiftQuartic4` acts identically on any 4-variable series vanishing in degrees `0..3` mod `m^5`. -/
theorem shiftQuartic4_eqMod5_of_vanish (i : Fin 4) (c : R) (S : Mv4 R)
    (hS : ∀ e1 e2 e3 e4, e1 + e2 + e3 + e4 < 4 → S e1 e2 e3 e4 = r0) :
    EqMod5 (shiftQuartic4 i c S) S := by
  intro e1 e2 e3 e4 hdeg
  match i with
  | ⟨0, _⟩ =>
    simp only [shiftQuartic4]
    by_cases h4 : 4 ≤ e1
    · rw [ite_eq_left h4, hS (e1 - 4) e2 e3 e4 (by omega), rMul_zero, rAdd_zero]
    · rw [ite_eq_right h4, rAdd_zero]
  | ⟨1, _⟩ =>
    simp only [shiftQuartic4]
    by_cases h4 : 4 ≤ e2
    · rw [ite_eq_left h4, hS e1 (e2 - 4) e3 e4 (by omega), rMul_zero, rAdd_zero]
    · rw [ite_eq_right h4, rAdd_zero]
  | ⟨2, _⟩ =>
    simp only [shiftQuartic4]
    by_cases h4 : 4 ≤ e3
    · rw [ite_eq_left h4, hS e1 e2 (e3 - 4) e4 (by omega), rMul_zero, rAdd_zero]
    · rw [ite_eq_right h4, rAdd_zero]
  | ⟨3, _⟩ =>
    simp only [shiftQuartic4]
    by_cases h4 : 4 ≤ e4
    · rw [ite_eq_left h4, hS e1 e2 e3 (e4 - 4) (by omega), rMul_zero, rAdd_zero]
    · rw [ite_eq_right h4, rAdd_zero]

theorem shiftQuartic4_add (i : Fin 4) (c : R) (f g : Mv4 R) :
    shiftQuartic4 i c (add4 f g) = add4 (shiftQuartic4 i c f) (shiftQuartic4 i c g) := by
  funext e1 e2 e3 e4
  match i with
  | ⟨0, _⟩ => dsimp only [shiftQuartic4, add4]; by_cases h : 4 ≤ e1 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rAdd_zero] <;> ac_rfl
  | ⟨1, _⟩ => dsimp only [shiftQuartic4, add4]; by_cases h : 4 ≤ e2 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rAdd_zero] <;> ac_rfl
  | ⟨2, _⟩ => dsimp only [shiftQuartic4, add4]; by_cases h : 4 ≤ e3 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rAdd_zero] <;> ac_rfl
  | ⟨3, _⟩ => dsimp only [shiftQuartic4, add4]; by_cases h : 4 ≤ e4 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rAdd_zero] <;> ac_rfl

theorem shiftQuartic4_scale (i : Fin 4) (c s : R) (f : Mv4 R) :
    shiftQuartic4 i c (scale4 s f) = scale4 s (shiftQuartic4 i c f) := by
  funext e1 e2 e3 e4
  match i with
  | ⟨0, _⟩ => dsimp only [shiftQuartic4, scale4]; by_cases h : 4 ≤ e1 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rMul_zero]; ac_rfl
  | ⟨1, _⟩ => dsimp only [shiftQuartic4, scale4]; by_cases h : 4 ≤ e2 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rMul_zero]; ac_rfl
  | ⟨2, _⟩ => dsimp only [shiftQuartic4, scale4]; by_cases h : 4 ≤ e3 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rMul_zero]; ac_rfl
  | ⟨3, _⟩ => dsimp only [shiftQuartic4, scale4]; by_cases h : 4 ≤ e4 <;> simp only [h, ite_true, ite_false, rLeft_distrib, rMul_zero]; ac_rfl

theorem shiftQuartic4_sumRange (i : Fin 4) (c : R) (N : Nat) (F : Nat → Mv4 R) :
    shiftQuartic4 i c (fun e1 e2 e3 e4 => sumRange N (fun k => F k e1 e2 e3 e4)) =
    fun e1 e2 e3 e4 => sumRange N (fun k => shiftQuartic4 i c (F k) e1 e2 e3 e4) := by
  induction N with
  | zero =>
    funext e1 e2 e3 e4
    match i with
    | ⟨0, _⟩ => dsimp only [shiftQuartic4, sumRange]; by_cases h : 4 ≤ e1 <;> simp only [h, ite_true, ite_false, rMul_zero, rAdd_zero]
    | ⟨1, _⟩ => dsimp only [shiftQuartic4, sumRange]; by_cases h : 4 ≤ e2 <;> simp only [h, ite_true, ite_false, rMul_zero, rAdd_zero]
    | ⟨2, _⟩ => dsimp only [shiftQuartic4, sumRange]; by_cases h : 4 ≤ e3 <;> simp only [h, ite_true, ite_false, rMul_zero, rAdd_zero]
    | ⟨3, _⟩ => dsimp only [shiftQuartic4, sumRange]; by_cases h : 4 ≤ e4 <;> simp only [h, ite_true, ite_false, rMul_zero, rAdd_zero]
  | succ N ih =>
    have hadd : (fun e1 e2 e3 e4 => sumRange (N + 1) (fun k => F k e1 e2 e3 e4)) =
                add4 (fun e1 e2 e3 e4 => sumRange N (fun k => F k e1 e2 e3 e4)) (F N) := rfl
    rw [hadd, shiftQuartic4_add, ih]; rfl

theorem prod4Shift_sum_pull (c : R) (N : Nat) (F : Nat → Mv4 R) :
    prod4Shift c (fun e1 e2 e3 e4 => sumRange N (fun k => F k e1 e2 e3 e4)) =
    fun e1 e2 e3 e4 => sumRange N (fun k => prod4Shift c (F k) e1 e2 e3 e4) := by
  unfold prod4Shift
  rw [shiftQuartic4_sumRange, shiftQuartic4_sumRange, shiftQuartic4_sumRange, shiftQuartic4_sumRange]

/--
`R`-independent quartic factor cancellation on `S_prod(t) mod m^5`:
replacing every factor product `F_k(t)` in `S_prod(t) = ∑_{k=0}^{N-1} w_k F_k(t)`
by `(∏_{i=1}^4 (1 + c t_i^4)) F_k(t)` (in particular `c = -(5/12) A`) leaves
`S_prod(t) mod m^5` identically unchanged whenever `S_prod` vanishes in degrees `0..3`.
-/
theorem sprod_quartic_shift_invariant_mod_m5 (c : R) (N : Nat) (w : Nat → R) (F : Nat → Mv4 R)
    (hvanish : ∀ e1 e2 e3 e4, e1 + e2 + e3 + e4 < 4 →
      sumRange N (fun k => rMul (w k) (F k e1 e2 e3 e4)) = r0) :
    EqMod5 (fun e1 e2 e3 e4 => sumRange N (fun k => rMul (w k) (prod4Shift c (F k) e1 e2 e3 e4)))
           (fun e1 e2 e3 e4 => sumRange N (fun k => rMul (w k) (F k e1 e2 e3 e4))) := by
  have hpull :
      (fun e1 e2 e3 e4 => sumRange N (fun k => rMul (w k) (prod4Shift c (F k) e1 e2 e3 e4))) =
      prod4Shift c (fun e1 e2 e3 e4 => sumRange N (fun k => rMul (w k) (F k e1 e2 e3 e4))) := by
    rw [prod4Shift_sum_pull]
    funext e1 e2 e3 e4
    apply sumRange_congr; intro k _
    unfold prod4Shift
    change rMul (w k) _ =
      shiftQuartic4 ⟨0, by omega⟩ c (shiftQuartic4 ⟨1, by omega⟩ c
        (shiftQuartic4 ⟨2, by omega⟩ c (shiftQuartic4 ⟨3, by omega⟩ c (scale4 (w k) (F k))))) e1 e2 e3 e4
    simp only [shiftQuartic4_scale, scale4]
  rw [hpull]
  intro e1 e2 e3 e4 hdeg
  have hdeg3 : ∀ a1 a2 a3 a4, a1 + a2 + a3 + a4 < 4 →
      shiftQuartic4 ⟨3, by omega⟩ c
        (fun x1 x2 x3 x4 => sumRange N (fun k => rMul (w k) (F k x1 x2 x3 x4))) a1 a2 a3 a4 = r0 :=
    fun a1 a2 a3 a4 ha => by
      rw [shiftQuartic4_eqMod5_of_vanish ⟨3, by omega⟩ c _ hvanish a1 a2 a3 a4 (by omega)]
      exact hvanish a1 a2 a3 a4 ha
  have hdeg2 : ∀ a1 a2 a3 a4, a1 + a2 + a3 + a4 < 4 →
      shiftQuartic4 ⟨2, by omega⟩ c
        (shiftQuartic4 ⟨3, by omega⟩ c
          (fun x1 x2 x3 x4 => sumRange N (fun k => rMul (w k) (F k x1 x2 x3 x4)))) a1 a2 a3 a4 = r0 :=
    fun a1 a2 a3 a4 ha => by
      rw [shiftQuartic4_eqMod5_of_vanish ⟨2, by omega⟩ c _ hdeg3 a1 a2 a3 a4 (by omega)]
      exact hdeg3 a1 a2 a3 a4 ha
  have hdeg1 : ∀ a1 a2 a3 a4, a1 + a2 + a3 + a4 < 4 →
      shiftQuartic4 ⟨1, by omega⟩ c
        (shiftQuartic4 ⟨2, by omega⟩ c
          (shiftQuartic4 ⟨3, by omega⟩ c
            (fun x1 x2 x3 x4 => sumRange N (fun k => rMul (w k) (F k x1 x2 x3 x4))))) a1 a2 a3 a4 = r0 :=
    fun a1 a2 a3 a4 ha => by
      rw [shiftQuartic4_eqMod5_of_vanish ⟨1, by omega⟩ c _ hdeg2 a1 a2 a3 a4 (by omega)]
      exact hdeg2 a1 a2 a3 a4 ha
  unfold prod4Shift
  rw [shiftQuartic4_eqMod5_of_vanish ⟨0, by omega⟩ c _ hdeg1 e1 e2 e3 e4 hdeg,
      shiftQuartic4_eqMod5_of_vanish ⟨1, by omega⟩ c _ hdeg2 e1 e2 e3 e4 hdeg,
      shiftQuartic4_eqMod5_of_vanish ⟨2, by omega⟩ c _ hdeg3 e1 e2 e3 e4 hdeg,
      shiftQuartic4_eqMod5_of_vanish ⟨3, by omega⟩ c _ hvanish e1 e2 e3 e4 hdeg]

/-- Every homogeneous degree-4 form `F_4` satisfies `prod4Shift α F_4 ≡ F_4 (mod m^5)` under `z_i = t_i (1 + α t_i^4)`. -/
theorem homog4_uniformizer_invariance (α : R) (F4 : Mv4 R)
    (hhom : ∀ e1 e2 e3 e4, e1 + e2 + e3 + e4 ≠ 4 → F4 e1 e2 e3 e4 = r0) :
    EqMod5 (prod4Shift α F4) F4 := by
  have hv : ∀ e1 e2 e3 e4, e1 + e2 + e3 + e4 < 4 → F4 e1 e2 e3 e4 = r0 :=
    fun e1 e2 e3 e4 h => hhom e1 e2 e3 e4 (by omega)
  intro e1 e2 e3 e4 hdeg
  have h3 : ∀ a1 a2 a3 a4, a1 + a2 + a3 + a4 < 4 → shiftQuartic4 ⟨3, by omega⟩ α F4 a1 a2 a3 a4 = r0 :=
    fun a1 a2 a3 a4 ha => by rw [shiftQuartic4_eqMod5_of_vanish _ α F4 hv _ _ _ _ (by omega)]; exact hv _ _ _ _ ha
  have h2 : ∀ a1 a2 a3 a4, a1 + a2 + a3 + a4 < 4 →
      shiftQuartic4 ⟨2, by omega⟩ α (shiftQuartic4 ⟨3, by omega⟩ α F4) a1 a2 a3 a4 = r0 :=
    fun a1 a2 a3 a4 ha => by rw [shiftQuartic4_eqMod5_of_vanish _ α _ h3 _ _ _ _ (by omega)]; exact h3 _ _ _ _ ha
  have h1 : ∀ a1 a2 a3 a4, a1 + a2 + a3 + a4 < 4 →
      shiftQuartic4 ⟨1, by omega⟩ α (shiftQuartic4 ⟨2, by omega⟩ α (shiftQuartic4 ⟨3, by omega⟩ α F4)) a1 a2 a3 a4 = r0 :=
    fun a1 a2 a3 a4 ha => by rw [shiftQuartic4_eqMod5_of_vanish _ α _ h2 _ _ _ _ (by omega)]; exact h2 _ _ _ _ ha
  unfold prod4Shift
  rw [shiftQuartic4_eqMod5_of_vanish _ α _ h1 e1 e2 e3 e4 hdeg,
      shiftQuartic4_eqMod5_of_vanish _ α _ h2 e1 e2 e3 e4 hdeg,
      shiftQuartic4_eqMod5_of_vanish _ α _ h3 e1 e2 e3 e4 hdeg,
      shiftQuartic4_eqMod5_of_vanish _ α _ hv e1 e2 e3 e4 hdeg]

end SeriesOps

-- ============================================================================
-- Section 2 (Pillar 2): 4D Isotropic Kernel, M M^T = ℓ I_4, x_sec & Collapse
-- ============================================================================

/-- Stange rank-3 quadratic exponent cancellation identity over any `CommRing`. -/
theorem stange_sigma_quadratic_exponent_zero {R : Type u} [CommRing R] (u v zP zQ z : R) :
    let t1 := rMul (rAdd (rAdd (rMul u zP) (rMul v zQ)) z)
                   (rAdd (rAdd (rMul u zP) (rMul v zQ)) z)
    let t2 := rMul (rSub (rSub (rMul u u) (rMul u v)) u) (rMul zP zP)
    let t3 := rMul (rSub (rSub (rMul v v) (rMul u v)) v) (rMul zQ zQ)
    let t4 := rMul (rMul u v) (rMul (rAdd zP zQ) (rAdd zP zQ))
    let t5 := rMul (rSub (rSub r1 u) v) (rMul z z)
    let t6 := rMul u (rMul (rAdd zP z) (rAdd zP z))
    let t7 := rMul v (rMul (rAdd zQ z) (rAdd zQ z))
    rSub (rSub (rSub (rSub (rSub (rSub t1 t2) t3) t4) t5) t6) t7 = r0 := by
  intro t1 t2 t3 t4 t5 t6 t7
  have hsum : rAdd (rAdd (rAdd (rAdd (rAdd t2 t3) t4) t5) t6) t7 = t1 := by
    simp only [t1, t2, t3, t4, t5, t6, t7, rSub,
      rLeft_distrib, rRight_distrib, rNeg_mul, rOne_mul]
    let A := rMul u (rMul v (rMul zP zP))
    let B := rMul u (rMul v (rMul zQ zQ))
    let C := rMul u (rMul zP zP)
    let D := rMul v (rMul zQ zQ)
    let E := rMul u (rMul z z)
    let F := rMul v (rMul z z)
    let G := rMul (rMul u u) (rMul zP zP)
    let H := rMul (rMul v v) (rMul zQ zQ)
    let I := rMul z z
    let P := rMul u (rMul v (rMul zP zQ))
    let Q := rMul u (rMul zP z)
    let S := rMul v (rMul zQ z)
    have hneg_all :
        rAdd (rAdd (rAdd (rAdd (rAdd (rAdd (rAdd G (rNeg A)) (rNeg C))
                                     (rAdd (rAdd H (rNeg B)) (rNeg D)))
                               (rAdd (rAdd (rAdd A P) P) B))
                         (rAdd (rAdd I (rNeg E)) (rNeg F)))
                   (rAdd (rAdd (rAdd C Q) Q) E))
             (rAdd (rAdd (rAdd D S) S) F) =
        rAdd (rAdd (rAdd G H) (rAdd I (rAdd (rAdd P P) (rAdd (rAdd Q Q) (rAdd S S)))))
             (rAdd (rAdd (rAdd A (rNeg A)) (rAdd B (rNeg B)))
                   (rAdd (rAdd (rAdd C (rNeg C)) (rAdd D (rNeg D)))
                         (rAdd (rAdd E (rNeg E)) (rAdd F (rNeg F))))) := by ac_rfl
    have hrhs :
        rAdd (rAdd (rAdd (rAdd (rAdd t2 t3) t4) t5) t6) t7 = _ := rfl
    have eA : rMul (rMul u v) (rMul zP zP) = A := by simp only [A]; ac_rfl
    have eB : rMul (rMul u v) (rMul zQ zQ) = B := by simp only [B]; ac_rfl
    have eP1 : rMul (rMul u v) (rMul zP zQ) = P := by simp only [P]; ac_rfl
    have eP2 : rMul (rMul u v) (rMul zQ zP) = P := by simp only [P]; ac_rfl
    have eQ1 : rMul u (rMul z zP) = Q := by simp only [Q]; ac_rfl
    have eS1 : rMul v (rMul z zQ) = S := by simp only [S]; ac_rfl
    have eG : rMul (rMul u zP) (rMul u zP) = G := by simp only [G]; ac_rfl
    have eH : rMul (rMul v zQ) (rMul v zQ) = H := by simp only [H]; ac_rfl
    have eP3 : rMul (rMul u zP) (rMul v zQ) = P := by simp only [P]; ac_rfl
    have eP4 : rMul (rMul v zQ) (rMul u zP) = P := by simp only [P]; ac_rfl
    have eQ2 : rMul (rMul u zP) z = Q := by simp only [Q]; ac_rfl
    have eQ3 : rMul z (rMul u zP) = Q := by simp only [Q]; ac_rfl
    have eS2 : rMul (rMul v zQ) z = S := by simp only [S]; ac_rfl
    have eS3 : rMul z (rMul v zQ) = S := by simp only [S]; ac_rfl
    have eC : rMul u (rMul zP zP) = C := rfl
    have eD : rMul v (rMul zQ zQ) = D := rfl
    have eE : rMul u (rMul z z) = E := rfl
    have eF : rMul v (rMul z z) = F := rfl
    have eI : rMul z z = I := rfl
    have eE' : rMul u I = E := rfl
    have eF' : rMul v I = F := rfl
    have eG' : rMul u (rMul u (rMul zP zP)) = G := (rMul_assoc u u (rMul zP zP)).symm
    have eH' : rMul v (rMul v (rMul zQ zQ)) = H := (rMul_assoc v v (rMul zQ zQ)).symm
    have eQ' : rMul u (rMul zP z) = Q := by simp only [Q]
    have eS' : rMul v (rMul zQ z) = S := by simp only [S]
    simp only [rMul_assoc]
    have hL :
        rAdd (rAdd (rAdd (rAdd (rAdd (rAdd (rAdd G (rNeg A)) (rNeg C))
                                     (rAdd (rAdd H (rNeg B)) (rNeg D)))
                               (rAdd (rAdd (rAdd A P) P) B))
                         (rAdd (rAdd I (rNeg E)) (rNeg F)))
                   (rAdd (rAdd (rAdd C Q) Q) E))
             (rAdd (rAdd (rAdd D S) S) F) =
        rAdd (rAdd (rAdd G H) (rAdd I (rAdd (rAdd P P) (rAdd (rAdd Q Q) (rAdd S S))))) r0 := by
      have h := hneg_all; simp only [rAdd_right_neg, rAdd_zero] at h; rw [h, rAdd_zero]
    dsimp only [A, B, C, D, E, F, G, H, I, P, Q, S] at hL
    simp only [rMul_assoc] at hL
    calc _ = rAdd (rAdd (rAdd (rAdd (rAdd (rAdd (rAdd (rMul u (rMul u (rMul zP zP))) (rNeg (rMul u (rMul v (rMul zP zP)))))
                                                (rNeg (rMul u (rMul zP zP))))
                                          (rAdd (rAdd (rMul v (rMul v (rMul zQ zQ))) (rNeg (rMul u (rMul v (rMul zQ zQ)))))
                                                (rNeg (rMul v (rMul zQ zQ)))))
                                    (rAdd (rAdd (rAdd (rMul u (rMul v (rMul zP zP))) (rMul u (rMul v (rMul zP zQ))))
                                                (rMul u (rMul v (rMul zP zQ))))
                                          (rMul u (rMul v (rMul zQ zQ)))))
                              (rAdd (rAdd (rMul z z) (rNeg (rMul u (rMul z z)))) (rNeg (rMul v (rMul z z)))))
                        (rAdd (rAdd (rAdd (rMul u (rMul zP zP)) (rMul u (rMul zP z))) (rMul u (rMul zP z)))
                              (rMul u (rMul z z))))
                  (rAdd (rAdd (rAdd (rMul v (rMul zQ zQ)) (rMul v (rMul zQ z))) (rMul v (rMul zQ z)))
                        (rMul v (rMul z z))) := by ac_rfl
      _ = rAdd (rAdd (rAdd (rMul u (rMul u (rMul zP zP))) (rMul v (rMul v (rMul zQ zQ))))
                     (rAdd (rMul z z) (rAdd (rAdd (rMul u (rMul v (rMul zP zQ))) (rMul u (rMul v (rMul zP zQ))))
                                            (rAdd (rAdd (rMul u (rMul zP z)) (rMul u (rMul zP z)))
                                                  (rAdd (rMul v (rMul zQ z)) (rMul v (rMul zQ z))))))) r0 := hL
      _ = _ := by rw [rAdd_zero]; ac_rfl
  change rAdd (rAdd (rAdd (rAdd (rAdd (rAdd t1 (rNeg t2)) (rNeg t3)) (rNeg t4)) (rNeg t5)) (rNeg t6)) (rNeg t7) = r0
  have hneg :
      rAdd (rAdd (rAdd (rAdd (rAdd (rAdd t1 (rNeg t2)) (rNeg t3)) (rNeg t4)) (rNeg t5)) (rNeg t6)) (rNeg t7) =
      rAdd t1 (rNeg (rAdd (rAdd (rAdd (rAdd (rAdd t2 t3) t4) t5) t6) t7)) := by
    simp only [rNeg_add]; ac_rfl
  rw [hneg, hsum, rAdd_right_neg]

/-- Integer index pair `(a_i(j,k), b_i(j,k))` for `i ∈ {0,1,2,3}` (paper indices `1..4`). -/
def idxA (a0 b0 j k : Int) : Fin 4 → Int
  | ⟨0, _⟩ => j
  | ⟨1, _⟩ => k
  | ⟨2, _⟩ => j * a0 - k * b0
  | ⟨3, _⟩ => k * a0 + j * b0

def idxB (a0 b0 inv2 j k : Int) : Fin 4 → Int
  | ⟨0, _⟩ => -k * inv2
  | ⟨1, _⟩ => j * inv2
  | ⟨2, _⟩ => (j * b0 + k * a0) * inv2
  | ⟨3, _⟩ => (k * b0 - j * a0) * inv2

/-- Exact orthogonality `∑_{i=1}^4 a_i b_i = 0` over `Int` for ALL `(a_0, b_0, inv_2, j, k)`. -/
theorem index_pair_dot_eq_zero (a0 b0 inv2 j k : Int) :
    sumFin (fun i : Fin 4 => idxA a0 b0 j k i * idxB a0 b0 inv2 j k i) = 0 := by
  rw [sumFin_4_expand]
  change (j * (-k * inv2) + k * (j * inv2)) +
         (j * a0 - k * b0) * ((j * b0 + k * a0) * inv2) +
         (k * a0 + j * b0) * ((k * b0 - j * a0) * inv2) = 0
  have h1 : j * (-k * inv2) + k * (j * inv2) = 0 := by
    have : j * (-k * inv2) = -(k * (j * inv2)) := by
      rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
    rw [this, Int.add_left_neg]
  have h2 : (j * a0 - k * b0) * ((j * b0 + k * a0) * inv2) +
            (k * a0 + j * b0) * ((k * b0 - j * a0) * inv2) = 0 := by
    have e1 : (j * a0 - k * b0) * (j * b0 + k * a0) +
              (k * a0 + j * b0) * (k * b0 - j * a0) = 0 := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have p1 : j * a0 * (j * b0) = j * b0 * (j * a0) := by ac_rfl
      have p2 : j * a0 * (k * a0) = k * a0 * (j * a0) := by ac_rfl
      have p3 : k * b0 * (j * b0) = j * b0 * (k * b0) := by ac_rfl
      have p4 : k * b0 * (k * a0) = k * a0 * (k * b0) := by ac_rfl
      rw [p1, p2, p3, p4]; omega
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, e1, Int.zero_mul]
  rw [h1, Int.zero_add, h2]

private theorem int_rot_sq_sum (p q a b : Int) :
    (p * a - q * b) * (p * a - q * b) + (q * a + p * b) * (q * a + p * b) =
    (p * p + q * q) * (a * a + b * b) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  have s1 : p * a * (p * a) = p * p * (a * a) := by ac_rfl
  have s2 : q * b * (q * b) = q * q * (b * b) := by ac_rfl
  have s3 : q * a * (q * a) = q * q * (a * a) := by ac_rfl
  have s4 : p * b * (p * b) = p * p * (b * b) := by ac_rfl
  have c1 : p * a * (q * b) = p * b * (q * a) := by ac_rfl
  have c2 : q * b * (p * a) = q * a * (p * b) := by ac_rfl
  rw [s1, s2, s3, s4, c1, c2]; omega

/-- Exact quadratic sum `∑_{i=1}^4 a_i^2 = (j^2 + k^2) τ_0 ℓ` when `1 + a_0^2 + b_0^2 = τ_0 ℓ`. -/
theorem index_pair_sum_a_sq (ell a0 b0 tau0 j k : Int)
    (htau : 1 + a0 * a0 + b0 * b0 = tau0 * ell) :
    sumFin (fun i : Fin 4 => idxA a0 b0 j k i * idxA a0 b0 j k i) =
      (j * j + k * k) * tau0 * ell := by
  rw [sumFin_4_expand]
  change ((j * j + k * k) + (j * a0 - k * b0) * (j * a0 - k * b0)) +
         (k * a0 + j * b0) * (k * a0 + j * b0) = (j * j + k * k) * tau0 * ell
  rw [Int.add_assoc, int_rot_sq_sum j k a0 b0]
  calc (j * j + k * k) + (j * j + k * k) * (a0 * a0 + b0 * b0)
        = (j * j + k * k) * 1 + (j * j + k * k) * (a0 * a0 + b0 * b0) := by rw [Int.mul_one]
    _ = (j * j + k * k) * (1 + a0 * a0 + b0 * b0) := by rw [← Int.mul_add, Int.add_assoc]
    _ = (j * j + k * k) * tau0 * ell := by rw [htau]; ac_rfl

/-- Exact quadratic sum `∑_{i=1}^4 b_i^2 = (j^2 + k^2) inv_2^2 τ_0 ℓ`. -/
theorem index_pair_sum_b_sq (ell a0 b0 tau0 inv2 j k : Int)
    (htau : 1 + a0 * a0 + b0 * b0 = tau0 * ell) :
    sumFin (fun i : Fin 4 => idxB a0 b0 inv2 j k i * idxB a0 b0 inv2 j k i) =
      (j * j + k * k) * (inv2 * inv2) * tau0 * ell := by
  rw [sumFin_4_expand]
  change ((-k * inv2) * (-k * inv2) + (j * inv2) * (j * inv2) +
          ((j * b0 + k * a0) * inv2) * ((j * b0 + k * a0) * inv2)) +
         ((k * b0 - j * a0) * inv2) * ((k * b0 - j * a0) * inv2) = _
  have h1 : (-k * inv2) * (-k * inv2) = (inv2 * inv2) * (k * k) := by
    rw [Int.neg_mul, Int.neg_mul_neg]; ac_rfl
  have h2 : (j * inv2) * (j * inv2) = (inv2 * inv2) * (j * j) := by ac_rfl
  have h3 : ((j * b0 + k * a0) * inv2) * ((j * b0 + k * a0) * inv2) =
            (inv2 * inv2) * ((j * b0 + k * a0) * (j * b0 + k * a0)) := by ac_rfl
  have h4 : ((k * b0 - j * a0) * inv2) * ((k * b0 - j * a0) * inv2) =
            (inv2 * inv2) * ((k * b0 - j * a0) * (k * b0 - j * a0)) := by ac_rfl
  rw [h1, h2, h3, h4, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
  have hrot : (j * b0 + k * a0) * (j * b0 + k * a0) +
              (k * b0 - j * a0) * (k * b0 - j * a0) =
              (j * j + k * k) * (a0 * a0 + b0 * b0) := by
    have h := int_rot_sq_sum j k (-b0) a0
    have e1 : j * (-b0) - k * a0 = -(j * b0 + k * a0) := by
      rw [Int.mul_neg, Int.sub_eq_add_neg, Int.neg_add]
    have e2 : k * (-b0) + j * a0 = -(k * b0 - j * a0) := by
      rw [Int.mul_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [e1, e2, Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg, Int.add_comm (b0 * b0)] at h
    exact h
  rw [Int.add_assoc, Int.add_assoc, hrot]
  calc (inv2 * inv2) * (k * k + (j * j + (j * j + k * k) * (a0 * a0 + b0 * b0)))
        = (inv2 * inv2) * ((j * j + k * k) + (j * j + k * k) * (a0 * a0 + b0 * b0)) := by ac_rfl
    _ = (inv2 * inv2) * ((j * j + k * k) * 1 + (j * j + k * k) * (a0 * a0 + b0 * b0)) := by
            rw [Int.mul_one]
    _ = (inv2 * inv2) * ((j * j + k * k) * (1 + a0 * a0 + b0 * b0)) := by
            rw [← Int.mul_add, Int.add_assoc]
    _ = (j * j + k * k) * (inv2 * inv2) * tau0 * ell := by rw [htau]; ac_rfl

private theorem int_mod2_sq (x : Int) : x % 2 = (x * x) % 2 := by
  rw [Int.mul_emod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem int_mod2_mul_odd (x r : Int) (hr : r % 2 = 1) : (x * r) % 2 = x % 2 := by
  rw [Int.mul_emod, hr, Int.mul_one, Int.emod_emod]

/-- Parity congruence `∑ a_i ≡ (j^2 + k^2) τ_0 (mod 2)` and `∑ b_i ≡ (j^2 + k^2) inv_2^2 τ_0 (mod 2)` for odd `ℓ`. -/
theorem index_pair_parities (ell a0 b0 tau0 inv2 j k : Int)
    (htau : 1 + a0 * a0 + b0 * b0 = tau0 * ell)
    (hodd : ell % 2 = 1) :
    sumFin (fun i : Fin 4 => idxA a0 b0 j k i) % 2 = ((j * j + k * k) * tau0) % 2 ∧
    sumFin (fun i : Fin 4 => idxB a0 b0 inv2 j k i) % 2 = ((j * j + k * k) * (inv2 * inv2) * tau0) % 2 := by
  have hsum4 : ∀ f : Fin 4 → Int, sumFin f % 2 = sumFin (fun i : Fin 4 => f i * f i) % 2 := by
    intro f
    rw [sumFin_4_expand, sumFin_4_expand]
    change (((f ⟨0, by omega⟩ + f ⟨1, by omega⟩) + f ⟨2, by omega⟩) + f ⟨3, by omega⟩) % 2 =
           (((f ⟨0, by omega⟩ * f ⟨0, by omega⟩ + f ⟨1, by omega⟩ * f ⟨1, by omega⟩) +
             f ⟨2, by omega⟩ * f ⟨2, by omega⟩) + f ⟨3, by omega⟩ * f ⟨3, by omega⟩) % 2
    have h0 := int_mod2_sq (f ⟨0, by omega⟩); have h1 := int_mod2_sq (f ⟨1, by omega⟩)
    have h2 := int_mod2_sq (f ⟨2, by omega⟩); have h3 := int_mod2_sq (f ⟨3, by omega⟩)
    omega
  constructor
  · rw [hsum4, index_pair_sum_a_sq ell a0 b0 tau0 j k htau, int_mod2_mul_odd _ _ hodd]
  · rw [hsum4, index_pair_sum_b_sq ell a0 b0 tau0 inv2 j k htau, int_mod2_mul_odd _ _ hodd]

/--
Total isotropy of the 2D kernel subspace `V ⊂ (Z/ℓZ)^4`:
for ALL `(ℓ, a_0, b_0, τ_0, inv_2, x_sec)` with `1 + a_0^2 + b_0^2 = τ_0 ℓ`
and ALL `(j_1, k_1), (j_2, k_2) ∈ Z^2`, `∑_{i=1}^4 u_i v_i ≡ 0 (mod ℓ)`.
-/
theorem kernel_vec_isotropic_uv (ell a0 b0 tau0 inv2 xsec j1 k1 j2 k2 : Int)
    (htau : 1 + a0 * a0 + b0 * b0 = tau0 * ell) :
    let u := fun i : Fin 4 => idxA a0 b0 j1 k1 i + idxB a0 b0 inv2 j1 k1 i * xsec
    let v := fun i : Fin 4 => idxA a0 b0 j2 k2 i + idxB a0 b0 inv2 j2 k2 i * xsec
    ∃ t : Int, sumFin (fun i : Fin 4 => u i * v i) = t * ell := by
  intro u v
  refine ⟨(j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * tau0, ?_⟩
  rw [sumFin_4_expand]
  have h1 :
      (j1 + -k1 * inv2 * xsec) * (j2 + -k2 * inv2 * xsec) +
      (k1 + j1 * inv2 * xsec) * (k2 + j2 * inv2 * xsec) =
      (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) := by
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_one]
    have s1 : k1 * inv2 * xsec * (k2 * inv2 * xsec) = k1 * k2 * (inv2 * inv2 * xsec * xsec) := by ac_rfl
    have s2 : j1 * inv2 * xsec * (j2 * inv2 * xsec) = j1 * j2 * (inv2 * inv2 * xsec * xsec) := by ac_rfl
    have c1 : j1 * (k2 * inv2 * xsec) = j1 * inv2 * xsec * k2 := by ac_rfl
    have c2 : k1 * inv2 * xsec * j2 = k1 * (j2 * inv2 * xsec) := by ac_rfl
    rw [s1, s2, c1, c2]; omega
  have h2 :
      (j1 * a0 - k1 * b0 + (j1 * b0 + k1 * a0) * inv2 * xsec) *
      (j2 * a0 - k2 * b0 + (j2 * b0 + k2 * a0) * inv2 * xsec) +
      (k1 * a0 + j1 * b0 + (k1 * b0 - j1 * a0) * inv2 * xsec) *
      (k2 * a0 + j2 * b0 + (k2 * b0 - j2 * a0) * inv2 * xsec) =
      (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * (a0 * a0 + b0 * b0) := by
    let p1 := j1 * a0 - k1 * b0; let p2 := k1 * a0 + j1 * b0
    let q1 := j2 * a0 - k2 * b0; let q2 := k2 * a0 + j2 * b0
    let r1' := j1 * b0 + k1 * a0; let r2' := k1 * b0 - j1 * a0
    let s1' := j2 * b0 + k2 * a0; let s2' := k2 * b0 - j2 * a0
    have hpp : p1 * q1 + p2 * q2 = (j1 * j2 + k1 * k2) * (a0 * a0 + b0 * b0) := by
      simp only [p1, p2, q1, q2, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have a1 : j1 * a0 * (j2 * a0) = j1 * j2 * (a0 * a0) := by ac_rfl
      have a2 : k1 * b0 * (k2 * b0) = k1 * k2 * (b0 * b0) := by ac_rfl
      have a3 : k1 * a0 * (k2 * a0) = k1 * k2 * (a0 * a0) := by ac_rfl
      have a4 : j1 * b0 * (j2 * b0) = j1 * j2 * (b0 * b0) := by ac_rfl
      have b1 : j1 * a0 * (k2 * b0) = j1 * b0 * (k2 * a0) := by ac_rfl
      have b2 : k1 * b0 * (j2 * a0) = k1 * a0 * (j2 * b0) := by ac_rfl
      rw [a1, a2, a3, a4, b1, b2]; omega
    have hrr : r1' * s1' + r2' * s2' = (j1 * j2 + k1 * k2) * (a0 * a0 + b0 * b0) := by
      simp only [r1', r2', s1', s2', Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have a1 : j1 * b0 * (j2 * b0) = j1 * j2 * (b0 * b0) := by ac_rfl
      have a2 : k1 * a0 * (k2 * a0) = k1 * k2 * (a0 * a0) := by ac_rfl
      have a3 : k1 * b0 * (k2 * b0) = k1 * k2 * (b0 * b0) := by ac_rfl
      have a4 : j1 * a0 * (j2 * a0) = j1 * j2 * (a0 * a0) := by ac_rfl
      have b1 : j1 * b0 * (k2 * a0) = j1 * a0 * (k2 * b0) := by ac_rfl
      have b2 : k1 * a0 * (j2 * b0) = k1 * b0 * (j2 * a0) := by ac_rfl
      rw [a1, a2, a3, a4, b1, b2]; omega
    have hcross : (p1 * s1' + p2 * s2') + (r1' * q1 + r2' * q2) = 0 := by
      simp only [p1, p2, q1, q2, r1', r2', s1', s2', Int.sub_eq_add_neg,
        Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have x1 : j1 * a0 * (j2 * b0) = j1 * b0 * (j2 * a0) := by ac_rfl
      have x2 : j1 * a0 * (k2 * a0) = k2 * a0 * (j1 * a0) := by ac_rfl
      have x3 : k1 * b0 * (j2 * b0) = j2 * b0 * (k1 * b0) := by ac_rfl
      have x4 : k1 * b0 * (k2 * a0) = k1 * a0 * (k2 * b0) := by ac_rfl
      have x6 : k1 * a0 * (j2 * a0) = j2 * a0 * (k1 * a0) := by ac_rfl
      have x7 : j1 * b0 * (k2 * b0) = k2 * b0 * (j1 * b0) := by ac_rfl
      rw [x1, x2, x3, x4, x6, x7]; omega
    have hexp :
        (p1 + r1' * inv2 * xsec) * (q1 + s1' * inv2 * xsec) +
        (p2 + r2' * inv2 * xsec) * (q2 + s2' * inv2 * xsec) =
        (p1 * q1 + p2 * q2) + ((p1 * s1' + p2 * s2') + (r1' * q1 + r2' * q2)) * (inv2 * xsec) +
        (r1' * s1' + r2' * s2') * (inv2 * inv2 * xsec * xsec) := by
      simp only [Int.add_mul, Int.mul_add]
      have z1 : p1 * (s1' * inv2 * xsec) = p1 * s1' * (inv2 * xsec) := by ac_rfl
      have z2 : p2 * (s2' * inv2 * xsec) = p2 * s2' * (inv2 * xsec) := by ac_rfl
      have z3 : r1' * inv2 * xsec * q1 = r1' * q1 * (inv2 * xsec) := by ac_rfl
      have z4 : r2' * inv2 * xsec * q2 = r2' * q2 * (inv2 * xsec) := by ac_rfl
      have z5 : r1' * inv2 * xsec * (s1' * inv2 * xsec) = r1' * s1' * (inv2 * inv2 * xsec * xsec) := by ac_rfl
      have z6 : r2' * inv2 * xsec * (s2' * inv2 * xsec) = r2' * s2' * (inv2 * inv2 * xsec * xsec) := by ac_rfl
      rw [z1, z2, z3, z4, z5, z6]; ac_rfl
    change (p1 + r1' * inv2 * xsec) * (q1 + s1' * inv2 * xsec) +
           (p2 + r2' * inv2 * xsec) * (q2 + s2' * inv2 * xsec) = _
    rw [hexp, hcross, Int.zero_mul, Int.add_zero, hpp, hrr]
    have hfac : (j1 * j2 + k1 * k2) * (a0 * a0 + b0 * b0) +
                (j1 * j2 + k1 * k2) * (a0 * a0 + b0 * b0) * (inv2 * inv2 * xsec * xsec) =
                (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * (a0 * a0 + b0 * b0) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]; ac_rfl
    rw [← hfac]
  have hsum_eq :
      ((u ⟨0, by omega⟩ * v ⟨0, by omega⟩ + u ⟨1, by omega⟩ * v ⟨1, by omega⟩) +
       (u ⟨2, by omega⟩ * v ⟨2, by omega⟩ + u ⟨3, by omega⟩ * v ⟨3, by omega⟩)) =
      (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * tau0 * ell := by
    have hs23 : u ⟨2, by omega⟩ * v ⟨2, by omega⟩ + u ⟨3, by omega⟩ * v ⟨3, by omega⟩ =
                (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * (a0 * a0 + b0 * b0) := by
      simpa only [u, v, idxA, idxB, Int.mul_assoc] using h2
    have hs01 : u ⟨0, by omega⟩ * v ⟨0, by omega⟩ + u ⟨1, by omega⟩ * v ⟨1, by omega⟩ =
                (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) := by
      simpa only [u, v, idxA, idxB, Int.mul_assoc] using h1
    rw [hs23, hs01]
    calc (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) +
         (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * (a0 * a0 + b0 * b0)
      _ = (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * (1 + (a0 * a0 + b0 * b0)) :=
              (by rw [Int.mul_add, Int.mul_one] :
                (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * (1 + (a0 * a0 + b0 * b0)) =
                (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) +
                (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * (a0 * a0 + b0 * b0)).symm
      _ = (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * tau0 * ell := by
              rw [← Int.add_assoc, htau]; ac_rfl
  calc rAdd (rAdd (rAdd (u ⟨0, by omega⟩ * v ⟨0, by omega⟩) (u ⟨1, by omega⟩ * v ⟨1, by omega⟩))
                  (u ⟨2, by omega⟩ * v ⟨2, by omega⟩)) (u ⟨3, by omega⟩ * v ⟨3, by omega⟩)
        = ((u ⟨0, by omega⟩ * v ⟨0, by omega⟩ + u ⟨1, by omega⟩ * v ⟨1, by omega⟩) +
           (u ⟨2, by omega⟩ * v ⟨2, by omega⟩ + u ⟨3, by omega⟩ * v ⟨3, by omega⟩)) := by
            change ((_ + _) + _) + _ = (_ + _) + (_ + _); rw [Int.add_assoc]
    _ = (j1 * j2 + k1 * k2) * (1 + inv2 * inv2 * xsec * xsec) * tau0 * ell := hsum_eq

-- 4×4 matrix algebra over arbitrary CommRing R, with Leibniz det4 and multiplicativity
abbrev Mat4 (R : Type u) := Fin 4 → Fin 4 → R

section Mat4Ops
variable {R : Type u} [CommRing R]

def mat4Scale (s : R) : Mat4 R := fun i j => if i = j then s else r0
def mat4Transpose (M : Mat4 R) : Mat4 R := fun i j => M j i
def mat4Mul (A B : Mat4 R) : Mat4 R := fun i j => sumFin (fun k : Fin 4 => rMul (A i k) (B k j))

def lc4 (i0 i1 i2 i3 : Fin 4) : Int :=
  let s := fun a b : Fin 4 => if a.val < b.val then (1 : Int) else if b.val < a.val then (-1 : Int) else 0
  s i0 i1 * s i0 i2 * s i0 i3 * s i1 i2 * s i1 i3 * s i2 i3

def det4 (M : Mat4 R) : R :=
  sumFin fun i0 : Fin 4 => sumFin fun i1 : Fin 4 =>
  sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
    rMul (rIntCast (lc4 i0 i1 i2 i3))
         (rMul (M i0 ⟨0, by omega⟩) (rMul (M i1 ⟨1, by omega⟩)
               (rMul (M i2 ⟨2, by omega⟩) (M i3 ⟨3, by omega⟩))))

def det4Explicit (M : Mat4 R) : R :=
  let e := fun (a b c d : Fin 4) =>
    rMul (M a ⟨0, by omega⟩) (rMul (M b ⟨1, by omega⟩) (rMul (M c ⟨2, by omega⟩) (M d ⟨3, by omega⟩)))
  let f0 := fun a b c d =>
    rSub (rSub (rAdd (rAdd (e a b c d) (e a c d b)) (e a d b c)) (e a b d c))
         (rAdd (e a c b d) (e a d c b))
  rAdd (rSub (f0 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)
             (f0 ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩))
       (rSub (f0 ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩)
             (f0 ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩))

private theorem rIntCast_zero_eq : (rIntCast 0 : R) = r0 := rfl
private theorem rIntCast_one_eq : (rIntCast 1 : R) = r1 := rZero_add r1
private theorem rIntCast_neg_one_eq : (rIntCast (-1) : R) = rNeg r1 := by
  change rNeg (rAdd (r0 : R) r1) = rNeg r1; rw [rZero_add]

private theorem det4_eq_explicit (M : Mat4 R) : det4 M = det4Explicit M := by
  unfold det4 det4Explicit
  simp only [sumFin_4_expand, lc4,
    Nat.reduceLT, ite_true, ite_false,
    Int.reduceMul, Int.reduceNeg,
    rIntCast_zero_eq, rIntCast_one_eq, rIntCast_neg_one_eq,
    rZero_mul, rOne_mul, rNeg_mul, rAdd_zero, rZero_add,
    rSub, rNeg_add, rNeg_neg]
  simp only [rNeg]; ac_rfl

def tau1BasisMat (a0 b0 : R) : Mat4 R
  | ⟨0, _⟩, ⟨0, _⟩ => r1       | ⟨0, _⟩, ⟨1, _⟩ => r0       | ⟨0, _⟩, ⟨2, _⟩ => a0       | ⟨0, _⟩, ⟨3, _⟩ => b0
  | ⟨1, _⟩, ⟨0, _⟩ => r0       | ⟨1, _⟩, ⟨1, _⟩ => r1       | ⟨1, _⟩, ⟨2, _⟩ => rNeg b0  | ⟨1, _⟩, ⟨3, _⟩ => a0
  | ⟨2, _⟩, ⟨0, _⟩ => rNeg a0  | ⟨2, _⟩, ⟨1, _⟩ => b0       | ⟨2, _⟩, ⟨2, _⟩ => r1       | ⟨2, _⟩, ⟨3, _⟩ => r0
  | ⟨3, _⟩, ⟨0, _⟩ => rNeg b0  | ⟨3, _⟩, ⟨1, _⟩ => rNeg a0  | ⟨3, _⟩, ⟨2, _⟩ => r0       | ⟨3, _⟩, ⟨3, _⟩ => r1

def quatMat (w x y z : R) : Mat4 R
  | ⟨0, _⟩, ⟨0, _⟩ => w  | ⟨0, _⟩, ⟨1, _⟩ => rNeg x | ⟨0, _⟩, ⟨2, _⟩ => rNeg y | ⟨0, _⟩, ⟨3, _⟩ => rNeg z
  | ⟨1, _⟩, ⟨0, _⟩ => x  | ⟨1, _⟩, ⟨1, _⟩ => w      | ⟨1, _⟩, ⟨2, _⟩ => rNeg z | ⟨1, _⟩, ⟨3, _⟩ => y
  | ⟨2, _⟩, ⟨0, _⟩ => y  | ⟨2, _⟩, ⟨1, _⟩ => z      | ⟨2, _⟩, ⟨2, _⟩ => w      | ⟨2, _⟩, ⟨3, _⟩ => rNeg x
  | ⟨3, _⟩, ⟨0, _⟩ => z  | ⟨3, _⟩, ⟨1, _⟩ => rNeg y | ⟨3, _⟩, ⟨2, _⟩ => x      | ⟨3, _⟩, ⟨3, _⟩ => w

/--
Symbolic `M M^T = (τ_0 ℓ) I_4` and `M^T M = (τ_0 ℓ) I_4` for `B(a_0, b_0)` whenever
`1 + a_0^2 + b_0^2 = τ_0 ℓ` (giving `M M^T = ℓ I_4` directly at `τ_0 = 1`).
-/
theorem tau1_basis_mat_orthogonal (ell a0 b0 tau0 : R)
    (htau : rAdd (rAdd r1 (rMul a0 a0)) (rMul b0 b0) = rMul tau0 ell) :
    mat4Mul (tau1BasisMat a0 b0) (mat4Transpose (tau1BasisMat a0 b0)) = mat4Scale (rMul tau0 ell) ∧
    mat4Mul (mat4Transpose (tau1BasisMat a0 b0)) (tau1BasisMat a0 b0) = mat4Scale (rMul tau0 ell) := by
  constructor <;> (
    funext i j
    simp only [mat4Mul, mat4Transpose, mat4Scale, sumFin_4_expand]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      simp only [tau1BasisMat, rOne_mul, rMul_one, rMul_zero, rZero_mul,
        rAdd_zero, rZero_add, rMul_neg, rNeg_mul, rNeg_zero, rNeg_neg,
        Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false]
      try (first
        | exact htau
        | (rw [← htau]; ac_rfl)
        | exact rAdd_right_neg _
        | exact rAdd_left_neg _
        | (rw [rMul_comm b0 a0]; first | exact rAdd_left_neg _ | exact rAdd_right_neg _)
        | (rw [rMul_comm a0 b0]; first | exact rAdd_left_neg _ | exact rAdd_right_neg _))
  )

/-- Symbolic `Q Q^T = ℓ I_4` and `Q^T Q = ℓ I_4` for any Lipschitz quaternion `(w,x,y,z)` of norm `ℓ`. -/
theorem quat_mat_orthogonal (ell w x y z : R)
    (hnorm : rAdd (rAdd (rAdd (rMul w w) (rMul x x)) (rMul y y)) (rMul z z) = ell) :
    mat4Mul (quatMat w x y z) (mat4Transpose (quatMat w x y z)) = mat4Scale ell ∧
    mat4Mul (mat4Transpose (quatMat w x y z)) (quatMat w x y z) = mat4Scale ell := by
  have c4 : ∀ a b : R, rAdd (rAdd a (rNeg a)) (rAdd b (rNeg b)) = r0 := fun a b => by
    rw [rAdd_right_neg, rAdd_right_neg, rAdd_zero]
  have c4' : ∀ a b : R, rAdd (rAdd a (rNeg a)) (rAdd (rNeg b) b) = r0 := fun a b => by
    rw [rAdd_right_neg, rAdd_left_neg, rAdd_zero]
  have c4'' : ∀ a b : R, rAdd (rAdd (rNeg a) a) (rAdd (rNeg b) b) = r0 := fun a b => by
    rw [rAdd_left_neg, rAdd_left_neg, rAdd_zero]
  constructor <;> (
    funext i j
    simp only [mat4Mul, mat4Transpose, mat4Scale, sumFin_4_expand]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      simp only [quatMat, rMul_neg, rNeg_mul, rNeg_neg,
        Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false]
      first
        | exact hnorm
        | (rw [← hnorm]; ac_rfl)
        | (calc _ = rAdd (rAdd (rMul w x) (rNeg (rMul w x))) (rAdd (rMul y z) (rNeg (rMul y z))) := by ac_rfl
                _ = r0 := c4 _ _)
        | (calc _ = rAdd (rAdd (rMul w y) (rNeg (rMul w y))) (rAdd (rMul x z) (rNeg (rMul x z))) := by ac_rfl
                _ = r0 := c4 _ _)
        | (calc _ = rAdd (rAdd (rMul w z) (rNeg (rMul w z))) (rAdd (rMul x y) (rNeg (rMul x y))) := by ac_rfl
                _ = r0 := c4 _ _)
  )

theorem det4_scale (s : R) : det4 (mat4Scale s) = rMul (rMul s s) (rMul s s) := by
  rw [det4_eq_explicit]
  unfold det4Explicit
  simp only [mat4Scale, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
    rMul_zero, rZero_mul, rSub, rNeg_zero, rAdd_zero]
  ac_rfl

/-- Explicit `det4` formula for `tau1BasisMat`: `det B(a_0, b_0) = (1 + a_0^2 + b_0^2)^2 = (τ_0 ℓ)^2`. -/
theorem tau1_basis_mat_det (ell a0 b0 tau0 : R)
    (htau : rAdd (rAdd r1 (rMul a0 a0)) (rMul b0 b0) = rMul tau0 ell) :
    det4 (tau1BasisMat a0 b0) = rMul (rMul tau0 ell) (rMul tau0 ell) := by
  rw [← htau, det4_eq_explicit]
  have hsq :
      rMul (rAdd (rAdd r1 (rMul a0 a0)) (rMul b0 b0))
           (rAdd (rAdd r1 (rMul a0 a0)) (rMul b0 b0)) =
      rAdd (rAdd (rAdd (rAdd (rAdd r1 (rAdd (rMul a0 a0) (rMul a0 a0)))
                             (rAdd (rMul b0 b0) (rMul b0 b0)))
                       (rMul (rMul a0 a0) (rMul a0 a0)))
                 (rMul (rMul b0 b0) (rMul b0 b0)))
           (rAdd (rMul (rMul a0 a0) (rMul b0 b0)) (rMul (rMul a0 a0) (rMul b0 b0))) := by
    simp only [rLeft_distrib, rRight_distrib, rOne_mul, rMul_one]; ac_rfl
  rw [hsq]
  unfold det4Explicit
  simp only [tau1BasisMat, rSub, rNeg_add, rNeg_neg, rNeg_zero,
    rMul_zero, rZero_mul, rAdd_zero, rZero_add, rOne_mul, rMul_one,
    rNeg_mul, rMul_neg]
  ac_rfl

/-- Exact alternating column-sum identity: `∑_{i0..i3} ε(i) ∏ M_{i_c, k_c} = ε(k) · det4 M`. -/
private theorem lc4_col_sum_eq_mul_det4 (M : Mat4 R) (k0 k1 k2 k3 : Fin 4) :
    sumFin (fun i0 : Fin 4 => sumFin fun i1 : Fin 4 =>
      sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
        rMul (rIntCast (lc4 i0 i1 i2 i3))
             (rMul (M i0 k0) (rMul (M i1 k1) (rMul (M i2 k2) (M i3 k3))))) =
    rMul (rIntCast (lc4 k0 k1 k2 k3)) (det4 M) := by
  have hanti01 : ∀ i0 i1 i2 i3 : Fin 4, lc4 i1 i0 i2 i3 = -lc4 i0 i1 i2 i3 := by decide
  have hanti12 : ∀ i0 i1 i2 i3 : Fin 4, lc4 i0 i2 i1 i3 = -lc4 i0 i1 i2 i3 := by decide
  have hanti23 : ∀ i0 i1 i2 i3 : Fin 4, lc4 i0 i1 i3 i2 = -lc4 i0 i1 i2 i3 := by decide
  have hskew2 : ∀ g : Fin 4 → Fin 4 → R,
      (∀ i j, g j i = rNeg (g i j)) → (∀ i, g i i = r0) →
      sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => g i j)) = r0 := by
    intro g hsw hdiag
    simp only [sumFin_4_expand, hdiag, rAdd_zero, rZero_add,
      hsw ⟨0, by omega⟩ ⟨1, by omega⟩, hsw ⟨0, by omega⟩ ⟨2, by omega⟩,
      hsw ⟨1, by omega⟩ ⟨2, by omega⟩, hsw ⟨0, by omega⟩ ⟨3, by omega⟩,
      hsw ⟨1, by omega⟩ ⟨3, by omega⟩, hsw ⟨2, by omega⟩ ⟨3, by omega⟩]
    let g01 := g ⟨0, by omega⟩ ⟨1, by omega⟩; let g02 := g ⟨0, by omega⟩ ⟨2, by omega⟩
    let g03 := g ⟨0, by omega⟩ ⟨3, by omega⟩; let g12 := g ⟨1, by omega⟩ ⟨2, by omega⟩
    let g13 := g ⟨1, by omega⟩ ⟨3, by omega⟩; let g23 := g ⟨2, by omega⟩ ⟨3, by omega⟩
    calc rAdd (rAdd (rAdd (rAdd (rAdd g01 g02) g03)
                          (rAdd (rAdd (rNeg g01) g12) g13))
                    (rAdd (rAdd (rNeg g02) (rNeg g12)) g23))
              (rAdd (rAdd (rNeg g03) (rNeg g13)) (rNeg g23))
          = rAdd (rAdd (rAdd (rAdd g01 (rNeg g01)) (rAdd g02 (rNeg g02)))
                       (rAdd (rAdd g03 (rNeg g03)) (rAdd g12 (rNeg g12))))
                 (rAdd (rAdd g13 (rNeg g13)) (rAdd g23 (rNeg g23))) := by ac_rfl
      _ = r0 := by simp only [rAdd_right_neg, rAdd_zero]
  let S (a b c d : Fin 4) : R :=
    sumFin fun i0 => sumFin fun i1 => sumFin fun i2 => sumFin fun i3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3)) (rMul (M i0 a) (rMul (M i1 b) (rMul (M i2 c) (M i3 d))))
  have hS01 : ∀ a b c d : Fin 4, S a b c d = rNeg (S b a c d) := by
    intro a b c d; dsimp only [S]
    rw [sumFin_comm (fun i0 i1 => sumFin fun i2 => sumFin fun i3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3)) (rMul (M i0 a) (rMul (M i1 b) (rMul (M i2 c) (M i3 d))))),
      ← sumFin_neg]
    apply sumFin_congr; intro i0; rw [← sumFin_neg]
    apply sumFin_congr; intro i1; rw [← sumFin_neg]
    apply sumFin_congr; intro i2; rw [← sumFin_neg]
    apply sumFin_congr; intro i3
    rw [hanti01 i0 i1 i2 i3, rIntCast_neg, rNeg_mul]; congr 1; ac_rfl
  have hS12 : ∀ a b c d : Fin 4, S a b c d = rNeg (S a c b d) := by
    intro a b c d; dsimp only [S]
    rw [← sumFin_neg]; apply sumFin_congr; intro i0
    rw [sumFin_comm (fun i1 i2 => sumFin fun i3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3)) (rMul (M i0 a) (rMul (M i1 b) (rMul (M i2 c) (M i3 d))))),
      ← sumFin_neg]
    apply sumFin_congr; intro i1; rw [← sumFin_neg]
    apply sumFin_congr; intro i2; rw [← sumFin_neg]
    apply sumFin_congr; intro i3
    rw [hanti12 i0 i1 i2 i3, rIntCast_neg, rNeg_mul]; congr 1; ac_rfl
  have hS23 : ∀ a b c d : Fin 4, S a b c d = rNeg (S a b d c) := by
    intro a b c d; dsimp only [S]
    rw [← sumFin_neg]; apply sumFin_congr; intro i0
    rw [← sumFin_neg]; apply sumFin_congr; intro i1
    rw [sumFin_comm (fun i2 i3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3)) (rMul (M i0 a) (rMul (M i1 b) (rMul (M i2 c) (M i3 d))))),
      ← sumFin_neg]
    apply sumFin_congr; intro i2; rw [← sumFin_neg]
    apply sumFin_congr; intro i3
    rw [hanti23 i0 i1 i2 i3, rIntCast_neg, rNeg_mul]; congr 1; ac_rfl
  have hZ01 : ∀ a c d : Fin 4, S a a c d = r0 := by
    intro a c d; dsimp only [S]
    apply hskew2 (fun i0 i1 => sumFin fun i2 => sumFin fun i3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3)) (rMul (M i0 a) (rMul (M i1 a) (rMul (M i2 c) (M i3 d)))))
    · intro i0 i1; rw [← sumFin_neg]; apply sumFin_congr; intro i2; rw [← sumFin_neg]
      apply sumFin_congr; intro i3
      rw [hanti01 i0 i1 i2 i3, rIntCast_neg, rNeg_mul]; congr 1; ac_rfl
    · intro i0
      rw [← sumFin_zero 4]; apply sumFin_congr; intro i2
      rw [← sumFin_zero 4]; apply sumFin_congr; intro i3
      have hz : lc4 i0 i0 i2 i3 = 0 := by unfold lc4; simp
      rw [hz]; exact rZero_mul _
  have hZ12 : ∀ a b d : Fin 4, S a b b d = r0 := by
    intro a b d; dsimp only [S]
    rw [← sumFin_zero 4]; apply sumFin_congr; intro i0
    apply hskew2 (fun i1 i2 => sumFin fun i3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3)) (rMul (M i0 a) (rMul (M i1 b) (rMul (M i2 b) (M i3 d)))))
    · intro i1 i2; rw [← sumFin_neg]; apply sumFin_congr; intro i3
      rw [hanti12 i0 i1 i2 i3, rIntCast_neg, rNeg_mul]; congr 1; ac_rfl
    · intro i1
      rw [← sumFin_zero 4]; apply sumFin_congr; intro i3
      have hz : lc4 i0 i1 i1 i3 = 0 := by unfold lc4; simp
      rw [hz]; exact rZero_mul _
  have hZ23 : ∀ a b c : Fin 4, S a b c c = r0 := by
    intro a b c; dsimp only [S]
    rw [← sumFin_zero 4]; apply sumFin_congr; intro i0
    rw [← sumFin_zero 4]; apply sumFin_congr; intro i1
    apply hskew2 (fun i2 i3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3)) (rMul (M i0 a) (rMul (M i1 b) (rMul (M i2 c) (M i3 c)))))
    · intro i2 i3; rw [hanti23 i0 i1 i2 i3, rIntCast_neg, rNeg_mul]; congr 1; ac_rfl
    · intro i2
      have hz : lc4 i0 i1 i2 i2 = 0 := by unfold lc4; simp
      rw [hz]; exact rZero_mul _
  change S k0 k1 k2 k3 = rMul (rIntCast (lc4 k0 k1 k2 k3)) (det4 M)
  have hdup_zero : ∀ a b c d : Fin 4,
      (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) → S a b c d = r0 := by
    intro a b c d h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hZ01 a c d
    · rw [hS12, hZ01, rNeg_zero]
    · rw [hS23, hS12, hZ01, rNeg_zero, rNeg_zero]
    · exact hZ12 a b d
    · rw [hS23, hZ12, rNeg_zero]
    · exact hZ23 a b c
  have hbase : ∀ a b c d : Fin 4,
      S a b c d = rMul (rIntCast (lc4 a b c d)) (det4 M) := by
    have h2_done : ∀ u v : Fin 4,
        u ≠ v → u.val < 2 → v.val < 2 →
        S u v ⟨2, by omega⟩ ⟨3, by omega⟩ =
        rMul (rIntCast (lc4 u v ⟨2, by omega⟩ ⟨3, by omega⟩)) (det4 M) := by
      intro u v huv hu hv
      have hcases : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) := by
        have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        have f2 : ∀ w : Nat, w < 2 → w = 0 ∨ w = 1 := fun w hw => match w with
          | 0 => Or.inl rfl
          | 1 => Or.inr rfl
          | m + 2 => absurd hw (Nat.not_lt_of_ge (Nat.le_add_left 2 m))
        rcases f2 u.val hu with hu0 | hu1 <;> rcases f2 v.val hv with hv0 | hv1
        · exact absurd (hu0.trans hv0.symm) hne
        · exact Or.inl ⟨hu0, hv1⟩
        · exact Or.inr ⟨hu1, hv0⟩
        · exact absurd (hu1.trans hv1.symm) hne
      rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [Fin.ext h0 (b := (⟨0, by omega⟩ : Fin 4)), Fin.ext h1 (b := (⟨1, by omega⟩ : Fin 4))]
        have hl : lc4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ = 1 := rfl
        rw [hl, rIntCast_one_eq]; exact (rOne_mul _).symm
      · rw [Fin.ext h1 (b := (⟨1, by omega⟩ : Fin 4)), Fin.ext h0 (b := (⟨0, by omega⟩ : Fin 4))]
        have hl : lc4 ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ = -1 := rfl
        rw [hl, rIntCast_neg_one_eq, hS01, rNeg_mul, rOne_mul]; rfl
    have h3_done : ∀ x y z : Fin 4,
        x ≠ y → x ≠ z → y ≠ z → x.val < 3 → y.val < 3 → z.val < 3 →
        S x y z ⟨3, by omega⟩ = rMul (rIntCast (lc4 x y z ⟨3, by omega⟩)) (det4 M) := by
      intro x y z hxy hxz hyz hx hy hz
      have h2 : x.val = 2 ∨ y.val = 2 ∨ z.val = 2 := by
        have n1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        have n2 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
        have n3 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
        have f3 : ∀ w : Nat, w < 3 → w = 0 ∨ w = 1 ∨ w = 2 := fun w hw => match w with
          | 0 => Or.inl rfl
          | 1 => Or.inr (Or.inl rfl)
          | 2 => Or.inr (Or.inr rfl)
          | m + 3 => absurd hw (Nat.not_lt_of_ge (Nat.le_add_left 3 m))
        rcases f3 x.val hx with hx0 | hx1 | hx2
        · rcases f3 y.val hy with hy0 | hy1 | hy2
          · exact absurd (hx0.trans hy0.symm) n1
          · rcases f3 z.val hz with hz0 | hz1 | hz2
            · exact absurd (hx0.trans hz0.symm) n2
            · exact absurd (hy1.trans hz1.symm) n3
            · exact Or.inr (Or.inr hz2)
          · exact Or.inr (Or.inl hy2)
        · rcases f3 y.val hy with hy0 | hy1 | hy2
          · rcases f3 z.val hz with hz0 | hz1 | hz2
            · exact absurd (hy0.trans hz0.symm) n3
            · exact absurd (hx1.trans hz1.symm) n2
            · exact Or.inr (Or.inr hz2)
          · exact absurd (hx1.trans hy1.symm) n1
          · exact Or.inr (Or.inl hy2)
        · exact Or.inl hx2
      rcases h2 with hx2 | hy2 | hz2
      · rw [Fin.ext hx2 (b := (⟨2, by omega⟩ : Fin 4))]
        have hy_lt : y.val < 2 := by have : y.val ≠ 2 := fun h => hxy (Fin.ext (by omega)); omega
        have hz_lt : z.val < 2 := by have : z.val ≠ 2 := fun h => hxz (Fin.ext (by omega)); omega
        rw [hS01, hS12, rNeg_neg, h2_done y z hyz hy_lt hz_lt]
        have hl : lc4 ⟨2, by omega⟩ y z ⟨3, by omega⟩ = lc4 y z ⟨2, by omega⟩ ⟨3, by omega⟩ := by
          rw [hanti01, hanti12, Int.neg_neg]
        rw [hl]
      · rw [Fin.ext hy2 (b := (⟨2, by omega⟩ : Fin 4))]
        have hx_lt : x.val < 2 := by have : x.val ≠ 2 := fun h => hxy (Fin.ext (by omega)); omega
        have hz_lt : z.val < 2 := by have : z.val ≠ 2 := fun h => hyz (Fin.ext (by omega)); omega
        rw [hS12, h2_done x z hxz hx_lt hz_lt]
        have hl : lc4 x ⟨2, by omega⟩ z ⟨3, by omega⟩ = -lc4 x z ⟨2, by omega⟩ ⟨3, by omega⟩ := by
          rw [hanti12]
        rw [hl, rIntCast_neg, rNeg_mul]
      · rw [Fin.ext hz2 (b := (⟨2, by omega⟩ : Fin 4))]
        have hx_lt : x.val < 2 := by have : x.val ≠ 2 := fun h => hxz (Fin.ext (by omega)); omega
        have hy_lt : y.val < 2 := by have : y.val ≠ 2 := fun h => hyz (Fin.ext (by omega)); omega
        exact h2_done x y hxy hx_lt hy_lt
    intro p q r s
    by_cases hda : p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s
    · have hz : lc4 p q r s = 0 := by rcases hda with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold lc4 <;> simp
      rw [hz, hdup_zero p q r s hda, rIntCast_zero_eq]; exact (rZero_mul _).symm
    · have hpq : p ≠ q := fun h => hda (Or.inl h)
      have hpr : p ≠ r := fun h => hda (Or.inr (Or.inl h))
      have hps : p ≠ s := fun h => hda (Or.inr (Or.inr (Or.inl h)))
      have hqr : q ≠ r := fun h => hda (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hqs : q ≠ s := fun h => hda (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have hrs : r ≠ s := fun h => hda (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have n_pq : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have n_pr : p.val ≠ r.val := fun h => hpr (Fin.ext h)
      have n_ps : p.val ≠ s.val := fun h => hps (Fin.ext h)
      have n_qr : q.val ≠ r.val := fun h => hqr (Fin.ext h)
      have n_qs : q.val ≠ s.val := fun h => hqs (Fin.ext h)
      have n_rs : r.val ≠ s.val := fun h => hrs (Fin.ext h)
      have h3 : p.val = 3 ∨ q.val = 3 ∨ r.val = 3 ∨ s.val = 3 :=
        if hp3 : p.val = 3 then Or.inl hp3
        else if hq3 : q.val = 3 then Or.inr (Or.inl hq3)
        else if hr3 : r.val = 3 then Or.inr (Or.inr (Or.inl hr3))
        else if hs3 : s.val = 3 then Or.inr (Or.inr (Or.inr hs3))
        else by
          have hp3l : p.val < 3 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp3
          have hq3l : q.val < 3 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) hq3
          have hr3l : r.val < 3 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) hr3
          have hs3l : s.val < 3 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) hs3
          have f3 : ∀ w : Nat, w < 3 → w = 0 ∨ w = 1 ∨ w = 2 := fun w hw => match w with
            | 0 => Or.inl rfl
            | 1 => Or.inr (Or.inl rfl)
            | 2 => Or.inr (Or.inr rfl)
            | m + 3 => absurd hw (Nat.not_lt_of_ge (Nat.le_add_left 3 m))
          have hpig : ∀ a b c d : Nat, a < 3 → b < 3 → c < 3 → d < 3 →
              a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
            intro a b c d ha hb hc hd hab hac had hbc hbd hcd
            rcases f3 a ha with rfl | rfl | rfl <;>
            rcases f3 b hb with rfl | rfl | rfl <;>
            rcases f3 c hc with rfl | rfl | rfl <;>
            rcases f3 d hd with rfl | rfl | rfl <;>
            first | exact hab rfl | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl | exact hcd rfl
          exact False.elim (hpig p.val q.val r.val s.val hp3l hq3l hr3l hs3l n_pq n_pr n_ps n_qr n_qs n_rs)
      rcases h3 with hp3 | hq3 | hr3 | hs3
      · rw [Fin.ext hp3 (b := (⟨3, by omega⟩ : Fin 4))]
        rw [hS01, hS12, hS23, rNeg_neg,
            h3_done q r s hqr hqs hrs (by omega) (by omega) (by omega)]
        have hl : lc4 ⟨3, by omega⟩ q r s = -lc4 q r s ⟨3, by omega⟩ := by
          rw [hanti01, hanti12, hanti23, Int.neg_neg]
        rw [hl, rIntCast_neg, rNeg_mul]
      · rw [Fin.ext hq3 (b := (⟨3, by omega⟩ : Fin 4))]
        rw [hS12, hS23, rNeg_neg,
            h3_done p r s hpr hps hrs (by omega) (by omega) (by omega)]
        have hl : lc4 p ⟨3, by omega⟩ r s = lc4 p r s ⟨3, by omega⟩ := by
          rw [hanti12, hanti23, Int.neg_neg]
        rw [hl]
      · rw [Fin.ext hr3 (b := (⟨3, by omega⟩ : Fin 4))]
        rw [hS23, h3_done p q s hpq hps hqs (by omega) (by omega) (by omega)]
        have hl : lc4 p q ⟨3, by omega⟩ s = -lc4 p q s ⟨3, by omega⟩ := by
          rw [hanti23]
        rw [hl, rIntCast_neg, rNeg_mul]
      · rw [Fin.ext hs3 (b := (⟨3, by omega⟩ : Fin 4))]
        exact h3_done p q r hpq hpr hqr (by omega) (by omega) (by omega)
  exact hbase k0 k1 k2 k3

/-- Pull four nested `Fin 4` sums past four outer `Fin 4` sums. -/
private theorem sumFin_pull4_4 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → R) :
    (sumFin fun i0 => sumFin fun i1 => sumFin fun i2 => sumFin fun i3 =>
     sumFin fun k0 => sumFin fun k1 => sumFin fun k2 => sumFin fun k3 => f i0 i1 i2 i3 k0 k1 k2 k3) =
    (sumFin fun k0 => sumFin fun k1 => sumFin fun k2 => sumFin fun k3 =>
     sumFin fun i0 => sumFin fun i1 => sumFin fun i2 => sumFin fun i3 => f i0 i1 i2 i3 k0 k1 k2 k3) := by
  have s1 : ∀ g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → R,
      (sumFin fun i0 => sumFin fun i1 => sumFin fun i2 => sumFin fun i3 => sumFin fun k => g i0 i1 i2 i3 k) =
      (sumFin fun k => sumFin fun i0 => sumFin fun i1 => sumFin fun i2 => sumFin fun i3 => g i0 i1 i2 i3 k) := by
    intro g
    have a := sumFin_congr fun i0 => sumFin_congr fun i1 => sumFin_congr fun i2 => sumFin_comm (g i0 i1 i2)
    have b := sumFin_congr fun i0 => sumFin_congr fun i1 => sumFin_comm (fun i2 k => sumFin fun i3 => g i0 i1 i2 i3 k)
    have c := sumFin_congr fun i0 => sumFin_comm (fun i1 k => sumFin fun i2 => sumFin fun i3 => g i0 i1 i2 i3 k)
    have d := sumFin_comm (fun i0 k => sumFin fun i1 => sumFin fun i2 => sumFin fun i3 => g i0 i1 i2 i3 k)
    exact Eq.trans a (Eq.trans b (Eq.trans c d))
  have p1 := s1 (fun i0 i1 i2 i3 k0 => sumFin fun k1 => sumFin fun k2 => sumFin fun k3 => f i0 i1 i2 i3 k0 k1 k2 k3)
  have p2 := sumFin_congr fun k0 => s1 (fun i0 i1 i2 i3 k1 => sumFin fun k2 => sumFin fun k3 => f i0 i1 i2 i3 k0 k1 k2 k3)
  have p3 := sumFin_congr fun k0 => sumFin_congr fun k1 => s1 (fun i0 i1 i2 i3 k2 => sumFin fun k3 => f i0 i1 i2 i3 k0 k1 k2 k3)
  have p4 := sumFin_congr fun k0 => sumFin_congr fun k1 => sumFin_congr fun k2 => s1 (fun i0 i1 i2 i3 k3 => f i0 i1 i2 i3 k0 k1 k2 k3)
  exact Eq.trans p1 (Eq.trans p2 (Eq.trans p3 p4))

/-- Multiplicativity `det4 (A B) = det4 A · det4 B` over any `CommRing`. -/
theorem det4_mul (A B : Mat4 R) : det4 (mat4Mul A B) = rMul (det4 A) (det4 B) := by
  have hfac :
      (sumFin fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
         sumFin fun i0 : Fin 4 => sumFin fun i1 : Fin 4 => sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
           rMul (rIntCast (lc4 i0 i1 i2 i3))
                (rMul (rMul (A i0 k0) (B k0 ⟨0, by omega⟩))
                      (rMul (rMul (A i1 k1) (B k1 ⟨1, by omega⟩))
                            (rMul (rMul (A i2 k2) (B k2 ⟨2, by omega⟩))
                                  (rMul (A i3 k3) (B k3 ⟨3, by omega⟩)))))) =
      (sumFin fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
         rMul (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩)
                    (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩))))
              (sumFin fun i0 : Fin 4 => sumFin fun i1 : Fin 4 => sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
                 rMul (rIntCast (lc4 i0 i1 i2 i3))
                      (rMul (A i0 k0) (rMul (A i1 k1) (rMul (A i2 k2) (A i3 k3)))))) := by
    apply sumFin_congr; intro _; apply sumFin_congr; intro _
    apply sumFin_congr; intro _; apply sumFin_congr; intro _
    simp only [← sumFin_mul_left]
    apply sumFin_congr; intro _; apply sumFin_congr; intro _
    apply sumFin_congr; intro _; apply sumFin_congr; intro _; ac_rfl
  have hcol :
      (sumFin fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
         rMul (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩)
                    (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩))))
              (sumFin fun i0 : Fin 4 => sumFin fun i1 : Fin 4 => sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
                 rMul (rIntCast (lc4 i0 i1 i2 i3))
                      (rMul (A i0 k0) (rMul (A i1 k1) (rMul (A i2 k2) (A i3 k3)))))) =
      (sumFin fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
         rMul (det4 A)
              (rMul (rIntCast (lc4 k0 k1 k2 k3))
                    (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩)
                          (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩)))))) := by
    apply sumFin_congr; intro k0; apply sumFin_congr; intro k1
    apply sumFin_congr; intro k2; apply sumFin_congr; intro k3
    have hrearr : ∀ b s d : R, rMul b (rMul s d) = rMul d (rMul s b) := fun b s d => by
      rw [← rMul_assoc, rMul_comm b s, rMul_assoc, rMul_comm b d, ← rMul_assoc, rMul_comm s d, rMul_assoc]
    exact (congrArg (rMul _) (lc4_col_sum_eq_mul_det4 A k0 k1 k2 k3)).trans (hrearr _ _ _)
  have hpullA :
      (sumFin fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
         rMul (det4 A)
              (rMul (rIntCast (lc4 k0 k1 k2 k3))
                    (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩)
                          (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩)))))) =
      rMul (det4 A) (det4 B) := by
    let d := det4 A
    have e0 := sumFin_mul_left d (fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
      rMul (rIntCast (lc4 k0 k1 k2 k3)) (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩) (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩)))))
    refine Eq.trans ?_ e0
    apply sumFin_congr; intro k0
    have e1 := sumFin_mul_left d (fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
      rMul (rIntCast (lc4 k0 k1 k2 k3)) (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩) (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩)))))
    refine Eq.trans ?_ e1
    apply sumFin_congr; intro k1
    have e2 := sumFin_mul_left d (fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
      rMul (rIntCast (lc4 k0 k1 k2 k3)) (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩) (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩)))))
    refine Eq.trans ?_ e2
    apply sumFin_congr; intro k2
    exact sumFin_mul_left d (fun k3 : Fin 4 =>
      rMul (rIntCast (lc4 k0 k1 k2 k3)) (rMul (B k0 ⟨0, by omega⟩) (rMul (B k1 ⟨1, by omega⟩) (rMul (B k2 ⟨2, by omega⟩) (B k3 ⟨3, by omega⟩)))))
  have h0 :
      det4 (mat4Mul A B) =
      sumFin fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
      sumFin fun i0 : Fin 4 => sumFin fun i1 : Fin 4 => sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
        rMul (rIntCast (lc4 i0 i1 i2 i3))
             (rMul (rMul (A i0 k0) (B k0 ⟨0, by omega⟩))
                   (rMul (rMul (A i1 k1) (B k1 ⟨1, by omega⟩))
                         (rMul (rMul (A i2 k2) (B k2 ⟨2, by omega⟩))
                               (rMul (A i3 k3) (B k3 ⟨3, by omega⟩))))) := by
    unfold det4 mat4Mul
    have hexp :
        (sumFin fun i0 : Fin 4 => sumFin fun i1 : Fin 4 => sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
          rMul (rIntCast (lc4 i0 i1 i2 i3))
            (rMul (sumFin fun k0 : Fin 4 => rMul (A i0 k0) (B k0 ⟨0, by omega⟩))
              (rMul (sumFin fun k1 : Fin 4 => rMul (A i1 k1) (B k1 ⟨1, by omega⟩))
                (rMul (sumFin fun k2 : Fin 4 => rMul (A i2 k2) (B k2 ⟨2, by omega⟩))
                  (sumFin fun k3 : Fin 4 => rMul (A i3 k3) (B k3 ⟨3, by omega⟩)))))) =
        (sumFin fun i0 : Fin 4 => sumFin fun i1 : Fin 4 => sumFin fun i2 : Fin 4 => sumFin fun i3 : Fin 4 =>
          sumFin fun k0 : Fin 4 => sumFin fun k1 : Fin 4 => sumFin fun k2 : Fin 4 => sumFin fun k3 : Fin 4 =>
            rMul (rIntCast (lc4 i0 i1 i2 i3))
              (rMul (rMul (A i0 k0) (B k0 ⟨0, by omega⟩))
                (rMul (rMul (A i1 k1) (B k1 ⟨1, by omega⟩))
                  (rMul (rMul (A i2 k2) (B k2 ⟨2, by omega⟩))
                    (rMul (A i3 k3) (B k3 ⟨3, by omega⟩)))))) := by
      apply sumFin_congr; intro i0; apply sumFin_congr; intro i1
      apply sumFin_congr; intro i2; apply sumFin_congr; intro i3
      rw [← sumFin_mul_right, ← sumFin_mul_left]
      apply sumFin_congr; intro k0
      rw [← sumFin_mul_right, ← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_congr; intro k1
      rw [← sumFin_mul_right, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_congr; intro k2
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
    exact Eq.trans hexp (sumFin_pull4_4 (fun i0 i1 i2 i3 k0 k1 k2 k3 =>
      rMul (rIntCast (lc4 i0 i1 i2 i3))
        (rMul (rMul (A i0 k0) (B k0 ⟨0, by omega⟩))
          (rMul (rMul (A i1 k1) (B k1 ⟨1, by omega⟩))
            (rMul (rMul (A i2 k2) (B k2 ⟨2, by omega⟩))
              (rMul (A i3 k3) (B k3 ⟨3, by omega⟩)))))))
  exact Eq.trans h0 (Eq.trans hfac (Eq.trans hcol hpullA))

private def det4Pos (M : Mat4 R) : R :=
  let e := fun (a b c d : Fin 4) =>
    rMul (M a ⟨0, by omega⟩) (rMul (M b ⟨1, by omega⟩) (rMul (M c ⟨2, by omega⟩) (M d ⟨3, by omega⟩)))
  rAdd (rAdd (rAdd (e ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)
                   (e ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩))
             (rAdd (e ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
                   (e ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩)))
       (rAdd (rAdd (rAdd (e ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩)
                         (e ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩))
                   (rAdd (e ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩)
                         (e ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩)))
             (rAdd (rAdd (e ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩)
                         (e ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩))
                   (rAdd (e ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩)
                         (e ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩))))

private def det4Neg (M : Mat4 R) : R :=
  let e := fun (a b c d : Fin 4) =>
    rMul (M a ⟨0, by omega⟩) (rMul (M b ⟨1, by omega⟩) (rMul (M c ⟨2, by omega⟩) (M d ⟨3, by omega⟩)))
  rAdd (rAdd (rAdd (e ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩)
                   (e ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩))
             (rAdd (e ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩)
                   (e ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)))
       (rAdd (rAdd (rAdd (e ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩)
                         (e ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩))
                   (rAdd (e ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩)
                         (e ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩)))
             (rAdd (rAdd (e ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩)
                         (e ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩))
                   (rAdd (e ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩)
                         (e ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩))))

private theorem det4_eq_pos_sub_neg (M : Mat4 R) : det4 M = rSub (det4Pos M) (det4Neg M) := by
  rw [det4_eq_explicit]; unfold det4Explicit det4Pos det4Neg
  dsimp only
  simp only [rSub, rNeg_add, rNeg_neg, rNeg]
  ac_rfl

/-- Transpose invariance `det4 (M^T) = det4 M` over any `CommRing`. -/
theorem det4_transpose (M : Mat4 R) : det4 (mat4Transpose M) = det4 M := by
  rw [det4_eq_pos_sub_neg, det4_eq_pos_sub_neg]
  have hpos : det4Pos (mat4Transpose M) = det4Pos M := by
    unfold det4Pos mat4Transpose; dsimp only; ac_rfl
  have hneg : det4Neg (mat4Transpose M) = det4Neg M := by
    unfold det4Neg mat4Transpose; dsimp only; ac_rfl
  rw [hpos, hneg]

/-- `M M^T = ℓ I_4 ⇒ (det M)^2 = ℓ^4` over any `CommRing`. -/
theorem orthogonal4_det_sq (M : Mat4 R) (ell : R)
    (horth : mat4Mul M (mat4Transpose M) = mat4Scale ell) :
    rMul (det4 M) (det4 M) = rMul (rMul ell ell) (rMul ell ell) := by
  have h := congrArg det4 horth
  rw [det4_mul, det4_transpose, det4_scale] at h; exact h

/-- `M M^T = ℓ I_4 ⇒ det M = ±ℓ^2` over any `IntDomain`. -/
theorem orthogonal4_det_pm_ell_sq {D : Type u} [IntDomain D] (M : Mat4 D) (ell : D)
    (horth : mat4Mul M (mat4Transpose M) = mat4Scale ell) :
    det4 M = rMul ell ell ∨ det4 M = rNeg (rMul ell ell) :=
  rIntDomain_sq_eq_sq (orthogonal4_det_sq M ell horth)

/-- `det Q(w, x, y, z) = (w^2 + x^2 + y^2 + z^2)^2 = ℓ^2` for any Lipschitz quaternion of norm `ℓ`. -/
theorem quat_mat_det (ell w x y z : R)
    (hnorm : rAdd (rAdd (rAdd (rMul w w) (rMul x x)) (rMul y y)) (rMul z z) = ell) :
    det4 (quatMat w x y z) = rMul ell ell := by
  rw [← hnorm, det4_eq_explicit]
  have hsq :
      rMul (rAdd (rAdd (rAdd (rMul w w) (rMul x x)) (rMul y y)) (rMul z z))
           (rAdd (rAdd (rAdd (rMul w w) (rMul x x)) (rMul y y)) (rMul z z)) =
      rAdd (rAdd (rAdd (rMul (rMul w w) (rMul w w)) (rMul (rMul x x) (rMul x x)))
                 (rAdd (rMul (rMul y y) (rMul y y)) (rMul (rMul z z) (rMul z z))))
           (rAdd (rAdd (rAdd (rMul (rMul w w) (rMul x x)) (rMul (rMul w w) (rMul x x)))
                             (rAdd (rMul (rMul w w) (rMul y y)) (rMul (rMul w w) (rMul y y))))
                 (rAdd (rAdd (rMul (rMul w w) (rMul z z)) (rMul (rMul w w) (rMul z z)))
                       (rAdd (rAdd (rMul (rMul x x) (rMul y y)) (rMul (rMul x x) (rMul y y)))
                             (rAdd (rAdd (rMul (rMul x x) (rMul z z)) (rMul (rMul x x) (rMul z z)))
                                   (rAdd (rMul (rMul y y) (rMul z z)) (rMul (rMul y y) (rMul z z))))))) := by
    simp only [rLeft_distrib, rRight_distrib]; ac_rfl
  rw [hsq]
  unfold det4Explicit
  simp only [quatMat, rSub, rNeg_add, rNeg_neg, rNeg_mul, rMul_neg]
  let q := rMul (rMul w x) (rMul y z)
  have h4 : rAdd (rAdd (rAdd q q) (rAdd q q)) (rAdd (rAdd (rNeg q) (rNeg q)) (rAdd (rNeg q) (rNeg q))) = r0 := by
    calc _ = rAdd (rAdd (rAdd q (rNeg q)) (rAdd q (rNeg q))) (rAdd (rAdd q (rNeg q)) (rAdd q (rNeg q))) := by ac_rfl
      _ = r0 := by simp only [rAdd_right_neg, rAdd_zero]
  rw [← rAdd_zero (rAdd (rAdd (rAdd (rMul (rMul w w) (rMul w w)) (rMul (rMul x x) (rMul x x))) _) _), ← h4]
  simp only [q]; ac_rfl

/-- Odd-`ℓ` parity sign invariance for any `M ∈ M_4(Z)` with `M M^T = M^T M = ℓ I_4`. -/
theorem orthogonal4_parity_sign_invariance (M : Mat4 Int) (ell : Int)
    (hodd : ell % 2 = 1)
    (hMMT : mat4Mul M (mat4Transpose M) = mat4Scale ell)
    (hMTM : mat4Mul (mat4Transpose M) M = mat4Scale ell)
    (m : Fin 4 → Int) :
    (∀ j : Fin 4, sumFin (fun i : Fin 4 => M j i) % 2 = 1) ∧
    (∀ i : Fin 4, sumFin (fun j : Fin 4 => M j i) % 2 = 1) ∧
    (sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => M j i)) - 4) % 2 = 0 ∧
    (sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => M j i * m j)) +
      (sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => M j i)) - 4) / 2) % 2 =
    (sumFin m + (sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => M j i)) - 4) / 2) % 2 := by
  have hrow : ∀ j : Fin 4, sumFin (fun i : Fin 4 => M j i) % 2 = 1 := by
    intro j
    have hdiag := congrFun (congrFun hMMT j) j
    simp only [mat4Mul, mat4Transpose, mat4Scale, ite_true] at hdiag
    rw [sumFin_4_expand] at hdiag ⊢
    change (((M j ⟨0, by omega⟩ * M j ⟨0, by omega⟩ + M j ⟨1, by omega⟩ * M j ⟨1, by omega⟩) +
             M j ⟨2, by omega⟩ * M j ⟨2, by omega⟩) + M j ⟨3, by omega⟩ * M j ⟨3, by omega⟩) = ell at hdiag
    change (((M j ⟨0, by omega⟩ + M j ⟨1, by omega⟩) + M j ⟨2, by omega⟩) + M j ⟨3, by omega⟩) % 2 = 1
    have h0 := int_mod2_sq (M j ⟨0, by omega⟩); have h1 := int_mod2_sq (M j ⟨1, by omega⟩)
    have h2 := int_mod2_sq (M j ⟨2, by omega⟩); have h3 := int_mod2_sq (M j ⟨3, by omega⟩)
    omega
  have hcol : ∀ i : Fin 4, sumFin (fun j : Fin 4 => M j i) % 2 = 1 := by
    intro i
    have hdiag := congrFun (congrFun hMTM i) i
    simp only [mat4Mul, mat4Transpose, mat4Scale, ite_true] at hdiag
    rw [sumFin_4_expand] at hdiag ⊢
    change (((M ⟨0, by omega⟩ i * M ⟨0, by omega⟩ i + M ⟨1, by omega⟩ i * M ⟨1, by omega⟩ i) +
             M ⟨2, by omega⟩ i * M ⟨2, by omega⟩ i) + M ⟨3, by omega⟩ i * M ⟨3, by omega⟩ i) = ell at hdiag
    change (((M ⟨0, by omega⟩ i + M ⟨1, by omega⟩ i) + M ⟨2, by omega⟩ i) + M ⟨3, by omega⟩ i) % 2 = 1
    have h0 := int_mod2_sq (M ⟨0, by omega⟩ i); have h1 := int_mod2_sq (M ⟨1, by omega⟩ i)
    have h2 := int_mod2_sq (M ⟨2, by omega⟩ i); have h3 := int_mod2_sq (M ⟨3, by omega⟩ i)
    omega
  have heven : (sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => M j i)) - 4) % 2 = 0 := by
    rw [sumFin_4_expand]
    change (((sumFin (fun j => M j ⟨0, by omega⟩) + sumFin (fun j => M j ⟨1, by omega⟩)) +
             sumFin (fun j => M j ⟨2, by omega⟩)) + sumFin (fun j => M j ⟨3, by omega⟩) - 4) % 2 = 0
    have c0 := hcol ⟨0, by omega⟩; have c1 := hcol ⟨1, by omega⟩
    have c2 := hcol ⟨2, by omega⟩; have c3 := hcol ⟨3, by omega⟩
    omega
  have hswap : sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => M j i * m j)) =
               sumFin (fun j : Fin 4 => sumFin (fun i : Fin 4 => M j i) * m j) := by
    rw [sumFin_comm]
    exact sumFin_congr fun j => sumFin_mul_right (fun i => M j i) (m j)
  refine ⟨hrow, hcol, heven, ?_⟩
  rw [hswap, sumFin_4_expand, sumFin_4_expand]
  have hm : ∀ r x : Int, r % 2 = 1 → (r * x) % 2 = x % 2 := fun r x hr => by
    rw [Int.mul_comm, int_mod2_mul_odd x r hr]
  generalize hs0 : sumFin (fun i : Fin 4 => M ⟨0, by omega⟩ i) = s0
  generalize hs1 : sumFin (fun i : Fin 4 => M ⟨1, by omega⟩ i) = s1
  generalize hs2 : sumFin (fun i : Fin 4 => M ⟨2, by omega⟩ i) = s2
  generalize hs3 : sumFin (fun i : Fin 4 => M ⟨3, by omega⟩ i) = s3
  have r0 := hrow ⟨0, by omega⟩; rw [hs0] at r0
  have r1 := hrow ⟨1, by omega⟩; rw [hs1] at r1
  have r2 := hrow ⟨2, by omega⟩; rw [hs2] at r2
  have r3 := hrow ⟨3, by omega⟩; rw [hs3] at r3
  generalize hk : (sumFin (fun i : Fin 4 => sumFin (fun j : Fin 4 => M j i)) - 4) / 2 = kval
  generalize hm0v : m ⟨0, by omega⟩ = mv0
  generalize hm1v : m ⟨1, by omega⟩ = mv1
  generalize hm2v : m ⟨2, by omega⟩ = mv2
  generalize hm3v : m ⟨3, by omega⟩ = mv3
  have p0 := hm s0 mv0 r0; have p1 := hm s1 mv1 r1
  have p2 := hm s2 mv2 r2; have p3 := hm s3 mv3 r3
  have hmod_add : ∀ a b c d e f : Int,
      a % 2 = e % 2 → b % 2 = f % 2 → (a + b) % 2 = (e + f) % 2 := by
    intro a b _ _ e f h1 h2; rw [Int.add_emod, Int.add_emod e, h1, h2]
  have hsum4 : (((s0 * mv0 + s1 * mv1) + s2 * mv2) + s3 * mv3) % 2 =
               (((mv0 + mv1) + mv2) + mv3) % 2 := by
    have h01 := hmod_add _ _ 0 0 _ _ p0 p1
    have h012 := hmod_add _ _ 0 0 _ _ h01 p2
    exact hmod_add _ _ 0 0 _ _ h012 p3
  have e0 : rAdd (rAdd (rAdd (M ⟨0, by omega⟩ ⟨0, by omega⟩) (M ⟨0, by omega⟩ ⟨1, by omega⟩))
                       (M ⟨0, by omega⟩ ⟨2, by omega⟩)) (M ⟨0, by omega⟩ ⟨3, by omega⟩) = s0 := by
    rw [← hs0, sumFin_4_expand]
  rw [e0, sumFin_4_expand m, hm0v, hm1v, hm2v, hm3v]
  change ((((s0 * mv0 + s1 * mv1) + s2 * mv2) + s3 * mv3) + kval) % 2 =
         ((((mv0 + mv1) + mv2) + mv3) + kval) % 2
  exact hmod_add _ _ 0 0 _ _ hsum4 rfl

/-- Exact `x_sec` recovery algebra over any `CommRing` with `2 · inv_2 = 1` and `1 + a_0^2 + b_0^2 = 0`. -/
theorem xsec_recovery_from_kernel_row (a0 b0 inv2 xsec m1 m2 m3 m4 : R)
    (h2 : rMul (rNatCast 2) inv2 = r1)
    (horth1 : rAdd (rAdd (rAdd m1 (rMul m2 (rMul inv2 xsec)))
                         (rMul m3 (rAdd a0 (rMul b0 (rMul inv2 xsec)))))
                   (rMul m4 (rSub b0 (rMul a0 (rMul inv2 xsec)))) = r0)
    (horth2 : rAdd (rAdd (rAdd (rMul m1 (rNeg (rMul inv2 xsec))) m2)
                         (rMul m3 (rAdd (rNeg b0) (rMul a0 (rMul inv2 xsec)))))
                   (rMul m4 (rAdd a0 (rMul b0 (rMul inv2 xsec)))) = r0) :
    let alpha := rSub m1 (rAdd (rMul a0 m3) (rMul b0 m4))
    let beta  := rAdd m2 (rSub (rMul b0 m3) (rMul a0 m4))
    let gamma := rSub m2 (rSub (rMul b0 m3) (rMul a0 m4))
    let delta := rNeg (rAdd m1 (rAdd (rMul a0 m3) (rMul b0 m4)))
    rMul alpha xsec = rMul (rNatCast 2) gamma ∧
    rMul beta xsec = rMul (rNatCast 2) delta ∧
    rMul alpha delta = rMul beta gamma ∧
    (∀ aInv, rMul alpha aInv = r1 → xsec = rMul (rMul (rNatCast 2) gamma) aInv) ∧
    (∀ bInv, rMul beta bInv = r1 → xsec = rMul (rMul (rNatCast 2) delta) bInv) := by
  intro alpha beta gamma delta
  have hαeq : rMul alpha (rMul inv2 xsec) = gamma := by
    have hrewrite : rSub gamma (rMul alpha (rMul inv2 xsec)) =
        rAdd (rAdd (rAdd (rMul m1 (rNeg (rMul inv2 xsec))) m2)
                   (rMul m3 (rAdd (rNeg b0) (rMul a0 (rMul inv2 xsec)))))
             (rMul m4 (rAdd a0 (rMul b0 (rMul inv2 xsec)))) := by
      simp only [alpha, gamma, rSub, rLeft_distrib, rRight_distrib, rNeg_add, rNeg_neg, rNeg_mul, rMul_neg]
      ac_rfl
    exact (rSub_eq_zero (hrewrite.trans horth2)).symm
  have hβeq : rMul beta (rMul inv2 xsec) = delta := by
    have hrewrite : rSub (rMul beta (rMul inv2 xsec)) delta =
        rAdd (rAdd (rAdd m1 (rMul m2 (rMul inv2 xsec)))
                   (rMul m3 (rAdd a0 (rMul b0 (rMul inv2 xsec)))))
             (rMul m4 (rSub b0 (rMul a0 (rMul inv2 xsec)))) := by
      simp only [beta, delta, rSub, rLeft_distrib, rRight_distrib, rNeg_add, rNeg_neg, rNeg_mul, rMul_neg]
      ac_rfl
    exact rSub_eq_zero (hrewrite.trans horth1)
  have h2α : rMul alpha xsec = rMul (rNatCast 2) gamma := by
    rw [← hαeq]
    calc rMul alpha xsec = rMul r1 (rMul alpha xsec) := (rOne_mul _).symm
      _ = rMul (rMul (rNatCast 2) inv2) (rMul alpha xsec) := by rw [h2]
      _ = rMul (rNatCast 2) (rMul alpha (rMul inv2 xsec)) := by ac_rfl
  have h2β : rMul beta xsec = rMul (rNatCast 2) delta := by
    rw [← hβeq]
    calc rMul beta xsec = rMul r1 (rMul beta xsec) := (rOne_mul _).symm
      _ = rMul (rMul (rNatCast 2) inv2) (rMul beta xsec) := by rw [h2]
      _ = rMul (rNatCast 2) (rMul beta (rMul inv2 xsec)) := by ac_rfl
  have hdet : rMul alpha delta = rMul beta gamma := by rw [← hβeq, ← hαeq]; ac_rfl
  refine ⟨h2α, h2β, hdet, ?_, ?_⟩
  · intro aInv haInv
    have hmul := congrArg (fun t => rMul t aInv) h2α
    have hL : rMul (rMul alpha xsec) aInv = xsec := by
      calc rMul (rMul alpha xsec) aInv = rMul (rMul alpha aInv) xsec := by ac_rfl
        _ = xsec := by rw [haInv, rOne_mul]
    rw [hL] at hmul; exact hmul
  · intro bInv hbInv
    have hmul := congrArg (fun t => rMul t bInv) h2β
    have hL : rMul (rMul beta xsec) bInv = xsec := by
      calc rMul (rMul beta xsec) bInv = rMul (rMul beta bInv) xsec := by ac_rfl
        _ = xsec := by rw [hbInv, rOne_mul]
    rw [hL] at hmul; exact hmul

/-- Over any `IntDomain` with `2 ≠ 0` and `1 + a_0^2 + b_0^2 = 0`, any nonzero vector `m = j r_1 + k r_2` has `α ≠ 0 ∨ β ≠ 0`. -/
theorem xsec_recovery_nonzero_denom {D : Type u} [IntDomain D]
    (a0 b0 xi j k : D)
    (h2ne : (rNatCast 2 : D) ≠ r0)
    (hiso : rAdd (rAdd r1 (rMul a0 a0)) (rMul b0 b0) = r0)
    (hjk : j ≠ r0 ∨ k ≠ r0) :
    let m1 := rSub j (rMul k xi)
    let m2 := rAdd k (rMul j xi)
    let m3 := rAdd (rMul j (rAdd a0 (rMul b0 xi))) (rMul k (rAdd (rNeg b0) (rMul a0 xi)))
    let m4 := rAdd (rMul j (rSub b0 (rMul a0 xi))) (rMul k (rAdd a0 (rMul b0 xi)))
    rSub m1 (rAdd (rMul a0 m3) (rMul b0 m4)) ≠ r0 ∨
    rAdd m2 (rSub (rMul b0 m3) (rMul a0 m4)) ≠ r0 := by
  intro m1 m2 m3 m4
  have hab : rAdd (rMul a0 a0) (rMul b0 b0) = rNeg r1 := by
    apply rNeg_unique
    calc rAdd r1 (rAdd (rMul a0 a0) (rMul b0 b0))
          = rAdd (rAdd r1 (rMul a0 a0)) (rMul b0 b0) := by ac_rfl
      _ = r0 := hiso
  have hα : rSub m1 (rAdd (rMul a0 m3) (rMul b0 m4)) = rMul (rNatCast 2) j := by
    have hs : rAdd (rMul a0 m3) (rMul b0 m4) =
        rMul (rAdd (rMul a0 a0) (rMul b0 b0)) (rAdd j (rMul k xi)) := by
      simp only [m3, m4, rSub, rLeft_distrib, rRight_distrib, rMul_neg]
      have hpair : ∀ x y : D, rAdd (rAdd x (rNeg x)) (rAdd y (rNeg y)) = r0 := fun _ _ => by
        rw [rAdd_right_neg, rAdd_right_neg, rAdd_zero]
      calc _ = rAdd (rAdd (rAdd (rMul (rMul a0 a0) j) (rMul (rMul a0 a0) (rMul k xi)))
                          (rAdd (rMul (rMul b0 b0) j) (rMul (rMul b0 b0) (rMul k xi))))
                    (rAdd (rAdd (rMul a0 (rMul b0 (rMul j xi))) (rNeg (rMul a0 (rMul b0 (rMul j xi)))))
                          (rAdd (rMul a0 (rMul b0 k)) (rNeg (rMul a0 (rMul b0 k))))) := by ac_rfl
        _ = _ := by rw [hpair, rAdd_zero]; ac_rfl
    rw [hs, hab, rNeg_mul, rOne_mul]
    simp only [m1, rSub, rNeg_neg, rNeg_add, rNatCast, rZero_add, rRight_distrib, rOne_mul]
    calc rAdd (rAdd j (rNeg (rMul k xi))) (rAdd j (rMul k xi))
          = rAdd (rAdd j j) (rAdd (rMul k xi) (rNeg (rMul k xi))) := by ac_rfl
      _ = rAdd j j := by rw [rAdd_right_neg, rAdd_zero]
  have hβ : rAdd m2 (rSub (rMul b0 m3) (rMul a0 m4)) = rMul (rNatCast 2) k := by
    have hs : rSub (rMul b0 m3) (rMul a0 m4) =
        rMul (rAdd (rMul a0 a0) (rMul b0 b0)) (rSub (rMul j xi) k) := by
      simp only [m3, m4, rSub, rLeft_distrib, rRight_distrib, rNeg_add, rMul_neg, rNeg_neg]
      calc _ = rAdd (rAdd (rAdd (rMul (rMul a0 a0) (rMul j xi)) (rNeg (rMul (rMul a0 a0) k)))
                          (rAdd (rMul (rMul b0 b0) (rMul j xi)) (rNeg (rMul (rMul b0 b0) k))))
                    (rAdd (rAdd (rMul a0 (rMul b0 j)) (rNeg (rMul a0 (rMul b0 j))))
                          (rAdd (rMul a0 (rMul b0 (rMul k xi))) (rNeg (rMul a0 (rMul b0 (rMul k xi)))))) := by ac_rfl
        _ = _ := by simp only [rAdd_right_neg, rAdd_zero]; ac_rfl
    rw [hs, hab, rNeg_mul, rOne_mul]
    simp only [m2, rSub, rNeg_add, rNeg_neg, rNatCast, rZero_add, rRight_distrib, rOne_mul]
    calc rAdd (rAdd k (rMul j xi)) (rAdd (rNeg (rMul j xi)) k)
          = rAdd (rAdd k k) (rAdd (rMul j xi) (rNeg (rMul j xi))) := by ac_rfl
      _ = rAdd k k := by rw [rAdd_right_neg, rAdd_zero]
  rw [hα, hβ]
  cases hjk with
  | inl hj =>
    left; intro h; cases IntDomain.mul_eq_zero _ _ h with
    | inl h2 => exact h2ne h2
    | inr hj0 => exact hj hj0
  | inr hk =>
    right; intro h; cases IntDomain.mul_eq_zero _ _ h with
    | inl h2 => exact h2ne h2
    | inr hk0 => exact hk hk0

/--
Prime-order Vélu collapse algebra over any `IntDomain`:
given `ℓ · inv_ℓ = 1`, `Δ(E'_Velu) = Δ(E) ≠ 0`, and `ℓ^8 c_4^2 Δ(E) = Δ(E'_Velu)`,
we get `c_4 = ±inv_ℓ^4` and `c_4 ≠ 0`.
External boundary: `Δ(E'_Velu) = Δ(E)` comes from `1 - π_p = ι ∘ φ_P` over `F_p`.
-/
theorem cor_velu_prime_c4_pm_inv_ell4 {D : Type u} [IntDomain D]
    (ell invEll c4 discE discE' : D)
    (hinv : rMul ell invEll = r1)
    (hdiscNe : discE ≠ r0)
    (hcollapse : discE' = discE)
    (hvelu : rMul (rMul (rPow ell 8) (rMul c4 c4)) discE = discE') :
    (c4 = rPow invEll 4 ∨ c4 = rNeg (rPow invEll 4)) ∧ c4 ≠ r0 := by
  have h1 : rMul (rPow ell 8) (rMul c4 c4) = r1 := by
    have hz : rMul (rSub (rMul (rPow ell 8) (rMul c4 c4)) r1) discE = r0 := by
      rw [rSub_mul, rOne_mul, hvelu, hcollapse, rSub_self]
    cases IntDomain.mul_eq_zero _ _ hz with
    | inl hl => exact rSub_eq_zero hl
    | inr hr => exact absurd hr hdiscNe
  have hpow8 : rMul (rPow invEll 8) (rPow ell 8) = r1 := by
    have : ∀ n : Nat, rMul (rPow invEll n) (rPow ell n) = r1 := by
      intro n; induction n with
      | zero => exact rOne_mul r1
      | succ n ih =>
        calc rMul (rPow invEll (n + 1)) (rPow ell (n + 1))
              = rMul (rMul (rPow invEll n) (rPow ell n)) (rMul ell invEll) := by
                  simp only [rPow]; ac_rfl
          _ = r1 := by rw [ih, hinv, rOne_mul]
    exact this 8
  have hsq : rMul c4 c4 = rMul (rPow invEll 4) (rPow invEll 4) := by
    have hc4sq : rMul c4 c4 = rPow invEll 8 := by
      have := congrArg (rMul (rPow invEll 8)) h1
      rw [← rMul_assoc, hpow8, rOne_mul, rMul_one] at this; exact this
    rw [hc4sq]; exact rPow_add invEll 4 4
  have hne : c4 ≠ r0 := by
    intro hc0; rw [hc0, rMul_zero, rMul_zero] at h1
    exact IntDomain.one_ne_zero h1.symm
  exact ⟨rIntDomain_sq_eq_sq hsq, hne⟩

end Mat4Ops

-- ============================================================================
-- Section 3 (Pillar 3): General-m_eff DB-Sp2s Envelope, Tail & Symplectic Cong.
-- ============================================================================

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
def isPow2 (x : Nat) : Prop := ∃ k : Nat, x = 2 ^ k

def nextPow2Fuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc => if x ≤ acc then acc else nextPow2Fuel fuel x (2 * acc)

def nextPow2 (x : Nat) : Nat := nextPow2Fuel x x 1

theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega

theorem nextPow2Fuel_spec (fuel x acc : Nat) (hacc : isPow2 acc) (hcov : x ≤ acc * 2 ^ fuel) :
    isPow2 (nextPow2Fuel fuel x acc) ∧ x ≤ nextPow2Fuel fuel x acc ∧
    (x ≤ acc → nextPow2Fuel fuel x acc = acc) ∧
    (acc < x → nextPow2Fuel fuel x acc < 2 * x) := by
  induction fuel generalizing acc with
  | zero =>
    have hx : x ≤ acc := by simpa using hcov
    exact ⟨hacc, hx, fun _ => rfl, fun h => by omega⟩
  | succ f ih =>
    unfold nextPow2Fuel
    by_cases hle : x ≤ acc
    · rw [ite_eq_left hle]; exact ⟨hacc, hle, fun _ => rfl, fun h => by omega⟩
    · rw [ite_eq_right hle]
      have hacc2 : isPow2 (2 * acc) := by
        obtain ⟨k, hk⟩ := hacc; exact ⟨k + 1, by rw [hk, Nat.pow_succ]; omega⟩
      have hcov2 : x ≤ 2 * acc * 2 ^ f := by
        rw [Nat.pow_succ] at hcov
        have : acc * (2 ^ f * 2) = 2 * acc * 2 ^ f := by ac_rfl
        omega
      obtain ⟨hp, hge, heq, hlt⟩ := ih (2 * acc) hacc2 hcov2
      refine ⟨hp, hge, fun h => absurd h hle, fun _ => ?_⟩
      by_cases hle2 : x ≤ 2 * acc
      · rw [heq hle2]; omega
      · exact hlt (by omega)

theorem nextPow2_spec (x : Nat) :
    isPow2 (nextPow2 x) ∧ x ≤ nextPow2 x ∧ (0 < x → nextPow2 x < 2 * x) := by
  have h := nextPow2Fuel_spec x x 1 ⟨0, rfl⟩ (by simpa using le_two_pow x)
  exact ⟨h.1, h.2.1, fun hx => by
    by_cases h1 : x ≤ 1
    · have : nextPow2 x = 1 := h.2.2.1 h1; omega
    · exact h.2.2.2 (by omega)⟩

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have : ∀ d, 2 ^ a ≤ 2 ^ (a + d) := by
    intro d; induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => rw [Nat.add_succ, Nat.pow_succ]; omega
  have heq : a + (b - a) = b := by omega
  rw [← heq]; exact this (b - a)

theorem pow2_dvd_of_le {a b : Nat} (ha : isPow2 a) (hb : isPow2 b) (hle : a ≤ b) : a ∣ b := by
  obtain ⟨ka, rfl⟩ := ha; obtain ⟨kb, rfl⟩ := hb
  have hk : ka ≤ kb := by
    by_cases h : kb < ka
    · exfalso
      have hstep : 2 ^ (kb + 1) ≤ 2 ^ ka := pow2_mono h
      rw [Nat.pow_succ] at hstep
      have hpos : 0 < 2 ^ kb := Nat.pow_pos (by omega : 0 < 2)
      omega
    · omega
  exact ⟨2 ^ (kb - ka), by rw [← Nat.pow_add]; congr 1; omega⟩

theorem nextPow2_mono {x y : Nat} (hxy : x ≤ y) : nextPow2 x ≤ nextPow2 y := by
  obtain ⟨⟨ky, hky⟩, hyle, _⟩ := nextPow2_spec y
  have hmin : ∀ fuel z acc p, isPow2 acc → z ≤ acc * 2 ^ fuel →
      isPow2 p → z ≤ p → acc ≤ p → nextPow2Fuel fuel z acc ≤ p := by
    intro fuel z acc p ha hcov hp hzp hap
    induction fuel generalizing acc with
    | zero => exact hap
    | succ f ih =>
      unfold nextPow2Fuel
      by_cases hz : z ≤ acc
      · rw [ite_eq_left hz]; exact hap
      · rw [ite_eq_right hz]
        have h2a : isPow2 (2 * acc) := by
          obtain ⟨k, hk⟩ := ha; exact ⟨k + 1, by rw [hk, Nat.pow_succ]; omega⟩
        have h2p : 2 * acc ≤ p := by
          obtain ⟨ka, hka⟩ := ha; obtain ⟨kp, hkp⟩ := hp
          have hklt : ka < kp := by
            by_cases hc : kp ≤ ka
            · exfalso; have := pow2_mono hc; omega
            · omega
          have hstep : 2 ^ (ka + 1) ≤ 2 ^ kp := pow2_mono hklt
          rw [hka, hkp, Nat.pow_succ] at *; omega
        have hcov2 : z ≤ 2 * acc * 2 ^ f := by
          rw [Nat.pow_succ] at hcov
          have : acc * (2 ^ f * 2) = 2 * acc * 2 ^ f := by ac_rfl
          omega
        exact ih (2 * acc) h2a hcov2 h2p
  exact hmin x x 1 (nextPow2 y) ⟨0, rfl⟩ (by simpa using le_two_pow x)
    ⟨ky, hky⟩ (Nat.le_trans hxy hyle)
    (by rw [hky]; exact Nat.pow_pos (by omega : 0 < 2))

theorem nextPow2_dvd_mono {x y : Nat} (hxy : x ≤ y) : nextPow2 x ∣ nextPow2 y :=
  pow2_dvd_of_le (nextPow2_spec x).1 (nextPow2_spec y).1 (nextPow2_mono hxy)

-- General-m_eff Env-1/8 discrete schedule (zero m_eff ceiling!)
def d0Ceil (mEff : Nat) : Nat := isqrt (ceilDiv (707 * mEff) 100 + 41) + 3
def dcCeil (mEff : Nat) : Nat := isqrt (ceilDiv (354 * mEff) 100 + 31) + 3
def d0P2 (mEff : Nat) : Nat := nextPow2 (d0Ceil mEff)
def dcP2 (mEff : Nat) : Nat := nextPow2 (dcCeil mEff)
def xi1000 (mEff : Nat) : Nat := isqrt (194000 * mEff + 4000000) + 1000
def env18Band (mEff : Nat) : Nat := 2 * ceilDiv (xi1000 mEff * d0P2 mEff) 1000
def env18Coarse (mEff : Nat) : Nat := 2 * ceilDiv (xi1000 mEff * dcP2 mEff) 1000 + 1
def env18CurN (mEff twoJs : Nat) : Nat := env18Coarse mEff + twoJs * env18Band mEff

theorem ceilDiv_mono {a b d : Nat} (hab : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
  Nat.div_le_div_right (by omega)

/-- Universal lower bounds `D_0(m_eff) ≥ 8` and `D_c(m_eff) ≥ 8` for ALL `m_eff : Nat`. -/
theorem env18_periods_ge_8 (mEff : Nat) : 8 ≤ d0P2 mEff ∧ 8 ≤ dcP2 mEff := by
  constructor
  · have h6 : 6 ≤ isqrt (ceilDiv (707 * mEff) 100 + 41) :=
      isqrt_ge_of_sq_le (show 6 * 6 ≤ ceilDiv (707 * mEff) 100 + 41 by omega)
    exact Nat.le_trans (show 8 ≤ d0Ceil mEff by unfold d0Ceil; omega) (nextPow2_spec _).2.1
  · have h5 : 5 ≤ isqrt (ceilDiv (354 * mEff) 100 + 31) :=
      isqrt_ge_of_sq_le (show 5 * 5 ≤ ceilDiv (354 * mEff) 100 + 31 by omega)
    exact Nat.le_trans (show 8 ≤ dcCeil mEff by unfold dcCeil; omega) (nextPow2_spec _).2.1

/-- Universal exact nesting `D_0(m_1) ∣ D_0(m_2)` and `D_c(m_1) ∣ D_c(m_2)` for ALL `m_1 ≤ m_2`. -/
theorem env18_nesting_all_mEff {m1 m2 : Nat} (h : m1 ≤ m2) :
    d0P2 m1 ∣ d0P2 m2 ∧ dcP2 m1 ∣ dcP2 m2 := by
  constructor
  · apply nextPow2_dvd_mono; unfold d0Ceil
    have := isqrt_mono (Nat.add_le_add_right (ceilDiv_mono (d := 100) (Nat.mul_le_mul_left 707 h)) 41)
    omega
  · apply nextPow2_dvd_mono; unfold dcCeil
    have := isqrt_mono (Nat.add_le_add_right (ceilDiv_mono (d := 100) (Nat.mul_le_mul_left 354 h)) 31)
    omega

/-- Universal positivity and monotonicity of `env18CurN` for ALL `m_eff : Nat`. -/
theorem env18_curN_pos_and_mono {m1 m2 : Nat} (h : m1 ≤ m2) (twoJs : Nat) :
    49 ≤ env18CurN m1 twoJs ∧ env18CurN m1 twoJs ≤ env18CurN m2 twoJs := by
  constructor
  · have hxi : 3000 ≤ xi1000 m1 := by
      unfold xi1000
      have := isqrt_ge_of_sq_le (show 2000 * 2000 ≤ 194000 * m1 + 4000000 by omega); omega
    have hprod : 24000 ≤ xi1000 m1 * dcP2 m1 := Nat.mul_le_mul hxi (env18_periods_ge_8 m1).2
    have hc : 24 ≤ ceilDiv (xi1000 m1 * dcP2 m1) 1000 := by unfold ceilDiv; omega
    unfold env18CurN env18Coarse; omega
  · have hxi : xi1000 m1 ≤ xi1000 m2 := by
      unfold xi1000; have := isqrt_mono (show 194000 * m1 + 4000000 ≤ 194000 * m2 + 4000000 by omega); omega
    have hd0 : d0P2 m1 ≤ d0P2 m2 := by
      apply nextPow2_mono; unfold d0Ceil
      have := isqrt_mono (Nat.add_le_add_right (ceilDiv_mono (d := 100) (Nat.mul_le_mul_left 707 h)) 41); omega
    have hdc : dcP2 m1 ≤ dcP2 m2 := by
      apply nextPow2_mono; unfold dcCeil
      have := isqrt_mono (Nat.add_le_add_right (ceilDiv_mono (d := 100) (Nat.mul_le_mul_left 354 h)) 31); omega
    have hb : env18Band m1 ≤ env18Band m2 := by
      unfold env18Band; have := ceilDiv_mono (d := 1000) (Nat.mul_le_mul hxi hd0); omega
    have hc : env18Coarse m1 ≤ env18Coarse m2 := by
      unfold env18Coarse; have := ceilDiv_mono (d := 1000) (Nat.mul_le_mul hxi hdc); omega
    unfold env18CurN; exact Nat.add_le_add hc (Nat.mul_le_mul_left twoJs hb)

/-- Universal squared-radius bounds `354 m_eff < 100 (D_c - 2)^2` and `707 m_eff < 100 (D_0 - 2)^2` for ALL `m_eff`. -/
theorem env18_period_sq_lower (mEff : Nat) :
    354 * mEff < 100 * (dcP2 mEff - 2) * (dcP2 mEff - 2) ∧
    707 * mEff < 100 * (d0P2 mEff - 2) * (d0P2 mEff - 2) := by
  have helper : ∀ (k pad : Nat),
      k < 100 * (nextPow2 (isqrt (ceilDiv k 100 + pad) + 3) - 2) *
                (nextPow2 (isqrt (ceilDiv k 100 + pad) + 3) - 2) := by
    intro k pad
    let s := isqrt (ceilDiv k 100 + pad)
    have hgt : ceilDiv k 100 + pad < (s + 1) * (s + 1) := (isqrt_spec _).2
    have hceil : k ≤ 100 * ceilDiv k 100 := by
      unfold ceilDiv
      have hdm := Nat.div_add_mod (k + 99) 100
      have hmod := Nat.mod_lt (k + 99) (by omega : 0 < 100)
      omega
    have hle : s + 1 ≤ nextPow2 (s + 3) - 2 := by
      have := (nextPow2_spec (s + 3)).2.1; omega
    have h100 : 100 * (s + 1) * (s + 1) ≤
        100 * (nextPow2 (s + 3) - 2) * (nextPow2 (s + 3) - 2) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul hle hle)
    have hmid : 100 * ceilDiv k 100 < 100 * (s + 1) * (s + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega : ceilDiv k 100 < (s + 1) * (s + 1)) (by decide)
    exact Nat.lt_of_le_of_lt hceil (Nat.lt_of_lt_of_le hmid h100)
  exact ⟨helper (354 * mEff) 31, helper (707 * mEff) 41⟩

/-- Exact rational tail split `e^{-π q} = e^{-0.9π q} e^{-0.1π q}` with `0.9 π > 2.800` and `0.1 π > 0.314`. -/
theorem tail_split_09pi_gt_2800 (pi : QRat) (hpi : qLt (qMk 314159 100000) pi) :
    qLt (qMk 2800 1000) (qMul (qMk 9 10) pi) ∧
    qLt (qMk 314 1000) (qMul (qMk 1 10) pi) ∧
    qEq (qAdd (qMul (qMk 9 10) pi) (qMul (qMk 1 10) pi)) pi := by
  refine ⟨?_, ?_, ?_⟩
  · exact qLt_of_lt_of_le (show qLt (qMk 2800 1000) (qMul (qMk 9 10) (qMk 314159 100000)) by decide)
      (qLe_of_lt (qMul_lt_qMul_of_pos_left (by decide) hpi))
  · exact qLt_of_lt_of_le (show qLt (qMk 314 1000) (qMul (qMk 1 10) (qMk 314159 100000)) by decide)
      (qLe_of_lt (qMul_lt_qMul_of_pos_left (by decide) hpi))
  · unfold qEq qAdd qMul qMk; simp only [Int.natCast_mul]
    have h9 : (9 * pi.num * (10 * (pi.den : Int)) + 1 * pi.num * (10 * (pi.den : Int))) =
              100 * pi.num * (pi.den : Int) := by
      have e1 : 9 * pi.num * (10 * (pi.den : Int)) = 90 * (pi.num * (pi.den : Int)) := by
        have : (9 : Int) * 10 = 90 := by decide
        rw [← this]; ac_rfl
      have e2 : 1 * pi.num * (10 * (pi.den : Int)) = 10 * (pi.num * (pi.den : Int)) := by
        rw [Int.one_mul]; ac_rfl
      rw [e1, e2, ← Int.add_mul]
      have : (90 : Int) + 10 = 100 := by decide
      rw [this]; ac_rfl
    calc (9 * pi.num * (10 * pi.den : Int) + 1 * pi.num * (10 * pi.den : Int)) * (pi.den : Int)
          = 100 * pi.num * (pi.den : Int) * (pi.den : Int) := by rw [h9]
      _ = pi.num * (10 * (pi.den : Int) * (10 * (pi.den : Int))) := by
          have : (10 : Int) * 10 = 100 := by decide
          calc 100 * pi.num * (pi.den : Int) * (pi.den : Int)
                = ((10 : Int) * 10) * pi.num * (pi.den : Int) * (pi.den : Int) := by rw [this]
            _ = pi.num * (10 * (pi.den : Int) * (10 * (pi.den : Int))) := by ac_rfl

/-- Coarse-alias exponent slope positivity: `3.54 π / 16 - ln 2 > 0.0019` from `π > 3.14159`, `ln 2 < 0.69315`. -/
theorem env18_coarse_exp_slope_gt_00019 (pi ln2 : QRat)
    (hpi : qLt (qMk 314159 100000) pi)
    (hln2 : qLt ln2 (qMk 69315 100000)) :
    qLt (qMk 19 10000) (qSub (qMul (qMk 354 1600) pi) ln2) := by
  have h1 : qLt (qMk 19 10000) (qSub (qMul (qMk 354 1600) (qMk 314159 100000)) (qMk 69315 100000)) := by
    decide
  have hm := qLe_of_lt (qMul_lt_qMul_of_pos_left (show qLt q0 (qMk 354 1600) by decide) hpi)
  have hneg : qLe (qNeg (qMk 69315 100000)) (qNeg ln2) := by
    unfold qLe qNeg qMk; unfold qLt qMk at hln2; simp only [Int.neg_mul] at *; omega
  exact qLt_of_lt_of_le h1 (qAdd_le_qAdd hm hneg)

/-- Exact `R_cut` squared-radius inequality matching `isqrt (ceilDiv r_num 2800) + 2`. -/
theorem rcut_ceil_sq_lower (Psum s lamMinInv : Nat) :
    let rNum := (Psum + s * (lamMinInv + 16)) * 694 + 4000 * s
    let Rcut := isqrt (ceilDiv rNum 2800) + 2
    rNum < 2800 * Rcut * Rcut := by
  intro rNum Rcut
  have hlt := (isqrt_spec (ceilDiv rNum 2800)).2
  have hle : isqrt (ceilDiv rNum 2800) + 1 ≤ Rcut := by unfold Rcut; omega
  have hsq := Nat.mul_le_mul hle hle
  have hceil : rNum ≤ 2800 * ceilDiv rNum 2800 := by
    unfold ceilDiv
    have hdm := Nat.div_add_mod (rNum + 2799) 2800
    have hmod := Nat.mod_lt (rNum + 2799) (by omega : 0 < 2800)
    omega
  rw [Nat.mul_assoc]; omega

/-- Exact finite geometric sum identity `(1 - ρ) ∑_{k=0}^{n-1} ρ^k = 1 - ρ^n` over `QRat`. -/
theorem qGeom_sum_mul_one_sub (rho : QRat) (n : Nat) :
    qEq (qMul (qSub q1 rho) (qSumRange n (fun k => qPow rho k))) (qSub q1 (qPow rho n)) := by
  induction n with
  | zero => unfold qSumRange qPow qEq qMul qSub qAdd qNeg q0 q1; simp
  | succ n ih =>
    refine qEq_trans (qLeft_distrib (qSub q1 rho) _ _) ?_
    have hterm : qEq (qMul (qSub q1 rho) (qPow rho n)) (qSub (qPow rho n) (qPow rho (n + 1))) := by
      rw [qPow]
      unfold qEq qMul qSub qAdd qNeg q1
      simp only [Int.natCast_mul, Int.one_mul, Nat.one_mul, Int.add_mul, Int.neg_mul]
      ac_rfl
    refine qEq_trans (qAdd_eq_congr ih hterm) ?_
    let a := qPow rho n
    let b := qPow rho (n + 1)
    change qEq (qAdd (qSub q1 a) (qSub a b)) (qSub q1 b)
    have qNeg_add_cancel : ∀ x : QRat, qEq (qAdd (qNeg x) x) q0 := fun x => by
      unfold qEq qAdd qNeg q0
      simp only [Int.natCast_mul, Int.neg_mul, Int.zero_mul, Int.add_left_neg]
    have h1 := qAdd_assoc (qAdd q1 (qNeg a)) a (qNeg b)
    have h2 := qAdd_eq_congr (qAdd_assoc q1 (qNeg a) a) (qEq_refl (qNeg b))
    have h3 := qAdd_eq_congr (qAdd_eq_congr (qEq_refl q1) (qNeg_add_cancel a)) (qEq_refl (qNeg b))
    have h4 := qAdd_eq_congr (qAdd_zero q1) (qEq_refl (qNeg b))
    exact qEq_trans (qEq_symm h1) (qEq_trans h2 (qEq_trans h3 h4))

/-- Parameterized geometric-series coarse-alias tail bound (zero `m_eff` ceiling). -/
theorem coarse_alias_geom_decay_ub (Mc rho : QRat) (m n : Nat)
    (hMc : qLe q0 Mc) (hrho0 : qLe q0 rho) (hrho1 : qLt rho q1) :
    qLe (qSumRange n (fun k => qMul Mc (qPow rho (m + k))))
        (qDivPos (qMul Mc (qPow rho m)) (qSub q1 rho) ((qPos_iff _).mp (qSub_pos_of_lt hrho1))) := by
  have h1m : 0 < (qSub q1 rho).num := (qPos_iff _).mp (qSub_pos_of_lt hrho1)
  have hEq : qEq (qSumRange n (fun k => qMul Mc (qPow rho (m + k))))
                 (qMul (qMul Mc (qPow rho m)) (qSumRange n (fun k => qPow rho k))) :=
    qEq_trans (qSumRange_eq_congr fun k _ =>
        qEq_trans (qMul_eq_congr (qEq_refl Mc) (qPow_add rho m k))
          (qEq_symm (qMul_assoc Mc (qPow rho m) (qPow rho k))))
      (qSumRange_mul_left n (qMul Mc (qPow rho m)) (fun k => qPow rho k))
  have hgeom : qLe (qSumRange n (fun k => qPow rho k)) (qDivPos q1 (qSub q1 rho) h1m) := by
    have hprod := qLe_of_eq (qGeom_sum_mul_one_sub rho n)
    have hle1 : qLe (qSub q1 (qPow rho n)) q1 := by
      have hnn := (qNonneg_iff _).mp (qPow_nonneg hrho0 n)
      unfold qLe qSub qAdd qNeg q1; simp only [Int.one_mul, Int.neg_mul]
      have : -((qPow rho n).num) ≤ 0 := Int.neg_nonpos_of_nonneg hnn
      omega
    have hmul := qLe_trans hprod hle1
    unfold qLe qMul q1 at hmul
    unfold qLe qDivPos q1
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Nat.mul_one, Int.mul_one] at hmul ⊢
    let w := qSub q1 rho
    change (qSumRange n (fun k => qPow rho k)).num * ((w.num.toNat : Nat) : Int) ≤ (w.den : Int) * (qSumRange n (fun k => qPow rho k)).den
    rw [Int.toNat_of_nonneg (Int.le_of_lt h1m)]
    have eL : (qSumRange n (fun k => qPow rho k)).num * w.num = w.num * (qSumRange n (fun k => qPow rho k)).num := by ac_rfl
    rw [eL]; exact hmul
  refine qLe_trans (qLe_of_eq hEq) ?_
  refine qLe_trans (qMul_le_qMul_of_nonneg_left (qMul_nonneg hMc (qPow_nonneg hrho0 m)) hgeom) ?_
  apply qLe_of_eq
  unfold qEq qMul qDivPos q1; simp only [Int.natCast_mul, Int.one_mul, Nat.mul_one]; ac_rfl

/-- Arithmetico-geometric tail bound `∑_{k=0}^{n-1} (k + 1) ρ^k ≤ 1 / (1 - ρ)^2` for `0 ≤ ρ < 1`. -/
theorem qArith_geom_tail_ub (rho : QRat) (n : Nat)
    (hrho0 : qLe q0 rho) (hrho1 : qLt rho q1) :
    qLe (qSumRange n (fun k => qMul (qOfNat (k + 1)) (qPow rho k)))
        (qDivPos q1 (qMul (qSub q1 rho) (qSub q1 rho))
          ((qPos_iff _).mp (qMul_pos (qSub_pos_of_lt hrho1) (qSub_pos_of_lt hrho1)))) := by
  have h1m : 0 < (qSub q1 rho).num := (qPos_iff _).mp (qSub_pos_of_lt hrho1)
  have hident :
      qEq (qMul (qSub q1 rho) (qSumRange n (fun k => qMul (qOfNat (k + 1)) (qPow rho k))))
          (qSub (qSumRange n (fun k => qPow rho k)) (qMul (qOfNat n) (qPow rho n))) := by
    induction n with
    | zero => unfold qSumRange qEq qMul qSub qAdd qNeg qOfNat q0 q1; simp
    | succ n ih =>
      refine qEq_trans (qLeft_distrib (qSub q1 rho) _ _) ?_
      have hterm :
          qEq (qMul (qSub q1 rho) (qMul (qOfNat (n + 1)) (qPow rho n)))
              (qSub (qMul (qOfNat (n + 1)) (qPow rho n)) (qMul (qOfNat (n + 1)) (qPow rho (n + 1)))) := by
        rw [qPow]
        unfold qEq qMul qSub qAdd qNeg qOfNat q1
        simp only [Int.natCast_mul, Int.one_mul, Nat.one_mul, Int.add_mul, Int.neg_mul]
        ac_rfl
      refine qEq_trans (qAdd_eq_congr ih hterm) ?_
      let s := qSumRange n (fun k => qPow rho k)
      let a := qPow rho n
      let b := qPow rho (n + 1)
      let nn : Int := (n : Int)
      have hcore :
          qEq (qAdd (qSub s (qMul (qOfNat n) a)) (qSub (qMul (qOfNat (n + 1)) a) (qMul (qOfNat (n + 1)) b)))
              (qSub (qAdd s a) (qMul (qOfNat (n + 1)) b)) := by
        have hstep_a : qEq (qMul (qOfNat (n + 1)) a) (qAdd (qMul (qOfNat n) a) a) := by
          unfold qEq qMul qAdd qOfNat
          simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul, Int.add_mul, Int.one_mul, Nat.one_mul]
          ac_rfl
        let t := qMul (qOfNat n) a
        let u := qMul (qOfNat (n + 1)) b
        have qNeg_add_r : ∀ x : QRat, qEq (qAdd (qNeg x) x) q0 := fun x => by
          unfold qEq qAdd qNeg q0
          simp only [Int.natCast_mul, Int.neg_mul, Int.zero_mul, Int.add_left_neg]
        have s1 : qEq (qSub (qMul (qOfNat (n + 1)) a) u) (qAdd (qAdd t a) (qNeg u)) :=
          qAdd_eq_congr hstep_a (qEq_refl (qNeg u))
        have s2 : qEq (qAdd (qAdd s (qNeg t)) (qAdd (qAdd t a) (qNeg u)))
                      (qAdd (qAdd (qAdd s (qNeg t)) (qAdd t a)) (qNeg u)) :=
          qEq_symm (qAdd_assoc _ _ _)
        have s3 : qEq (qAdd (qAdd s (qNeg t)) (qAdd t a))
                      (qAdd s (qAdd (qAdd (qNeg t) t) a)) :=
          qEq_trans (qAdd_assoc s (qNeg t) (qAdd t a)) (qAdd_eq_congr (qEq_refl s) (qEq_symm (qAdd_assoc (qNeg t) t a)))
        have s4 : qEq (qAdd s (qAdd (qAdd (qNeg t) t) a)) (qAdd s a) :=
          qAdd_eq_congr (qEq_refl s) (qEq_trans (qAdd_eq_congr (qNeg_add_r t) (qEq_refl a)) (qEq_trans (qAdd_comm q0 a) (qAdd_zero a)))
        exact qEq_trans (qAdd_eq_congr (qEq_refl _) s1)
          (qEq_trans s2 (qAdd_eq_congr (qEq_trans s3 s4) (qEq_refl _)))
      exact hcore
  have hsub_le : qLe (qSub (qSumRange n (fun k => qPow rho k)) (qMul (qOfNat n) (qPow rho n)))
                     (qSumRange n (fun k => qPow rho k)) := by
    have hn_nn : qLe q0 (qOfNat n) := by simp [qLe, q0, qOfNat]
    have hnn := (qNonneg_iff _).mp (qMul_nonneg hn_nn (qPow_nonneg hrho0 n))
    let s := qSumRange n (fun k => qPow rho k)
    let t := qMul (qOfNat n) (qPow rho n)
    change qLe (qSub s t) s
    unfold qLe qSub qAdd qNeg; simp only [Int.natCast_mul, Int.neg_mul]
    have hneg : -(t.num * (s.den : Int)) * (s.den : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (Int.neg_nonpos_of_nonneg (Int.mul_nonneg hnn (Int.le_of_lt (qDenIntPos s))))
        (Int.le_of_lt (qDenIntPos s))
    have eL : (s.num * (t.den : Int) + -(t.num * (s.den : Int))) * (s.den : Int) =
              s.num * ((s.den : Int) * (t.den : Int)) + -(t.num * (s.den : Int)) * (s.den : Int) := by
      rw [Int.add_mul]; ac_rfl
    rw [eL]; omega
  have hgeom : qLe (qSumRange n (fun k => qPow rho k)) (qDivPos q1 (qSub q1 rho) h1m) := by
    have h0 := coarse_alias_geom_decay_ub q1 rho 0 n (by decide) hrho0 hrho1
    have hstep : qLe (qSumRange n (fun k => qPow rho k)) (qSumRange n (fun k => qMul q1 (qPow rho (0 + k)))) :=
      qSumRange_le fun k _ => qLe_of_eq (by
        have hk0 : 0 + k = k := Nat.zero_add k
        rw [hk0]; exact qEq_symm (qEq_trans (qMul_comm q1 _) (qMul_one _)))
    exact qLe_trans hstep (qLe_trans h0 (qLe_of_eq (by unfold qEq qMul qPow qDivPos q1; simp)))
  have h1 := qLe_trans (qLe_of_eq hident) (qLe_trans hsub_le hgeom)
  let S := qSumRange n (fun k => qMul (qOfNat (k + 1)) (qPow rho k))
  let w := qSub q1 rho
  have h1m2 : 0 < (qMul w w).num := (qPos_iff _).mp (qMul_pos (qSub_pos_of_lt hrho1) (qSub_pos_of_lt hrho1))
  have hw_nn : qLe q0 w := qLe_of_lt (qSub_pos_of_lt hrho1)
  have h2 := qMul_le_qMul_of_nonneg_left hw_nn h1
  have h3 : qLe (qMul S (qMul w w)) q1 :=
    qLe_trans (qLe_of_eq (qEq_trans (qMul_comm S (qMul w w)) (qMul_assoc w w S)))
      (qLe_trans h2 (qLe_of_eq (qEq_trans (qMul_comm w _) (qMul_divPos_cancel q1 w h1m))))
  have hinv_nn : qLe q0 (qDivPos q1 (qMul w w) h1m2) := qDivPos_nonneg (by decide) h1m2
  have h4 := qMul_le_qMul_of_nonneg_right h3 hinv_nn
  have hL : qEq S (qMul (qMul S (qMul w w)) (qDivPos q1 (qMul w w) h1m2)) :=
    qEq_symm (qEq_trans (qMul_assoc S (qMul w w) _)
      (qEq_trans (qMul_eq_congr (qEq_refl S) (qEq_trans (qMul_comm _ _) (qMul_divPos_cancel q1 _ h1m2))) (qMul_one S)))
  have hR : qEq (qMul q1 (qDivPos q1 (qMul w w) h1m2)) (qDivPos q1 (qMul w w) h1m2) :=
    qEq_trans (qMul_comm q1 _) (qMul_one _)
  exact qLe_trans (qLe_of_eq hL) (qLe_trans h4 (qLe_of_eq hR))

private theorem nat_add1_pow4 (t : Nat) :
    (t + 1) ^ 4 = t ^ 4 + 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  have a2 : t * t = t ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have a3 : t * t * t = t ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have a4 : t * t * t * t = t ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have m1 : t * t * t * 1 = t ^ 3 := by rw [Nat.mul_one, a3]
  have m2 : t * t * 1 * t = t ^ 3 := by rw [Nat.mul_one, a3]
  have m3 : t * 1 * t * t = t ^ 3 := by rw [Nat.mul_one, a3]
  have m4 : 1 * t * t * t = t ^ 3 := by rw [Nat.one_mul, a3]
  simp only [Nat.mul_one, a2]; omega

/-- Polynomial-vs-exponential step inequality for ALL `D ≥ 8`: `32 (D + 2)^4 ≤ (19 + 6D) (D + 1)^4`. -/
theorem env18_coarse_poly_ratio_le_half (D : Nat) (hD : 8 ≤ D) :
    32 * (D + 2) ^ 4 ≤ (19 + 6 * D) * (D + 1) ^ 4 := by
  let t := D + 1
  have ht : 9 ≤ t := by omega
  have h1 : t * t * t ≤ t * t * t * t := by
    have : t ^ 3 * 1 ≤ t ^ 3 * t := Nat.mul_le_mul_left (t ^ 3) (by omega)
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one] using this
  have h3 : 9 * t ^ 3 ≤ t ^ 4 := by
    have := Nat.mul_le_mul_right (t ^ 3) ht
    have heq : t * t ^ 3 = t ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    omega
  have h2 : 81 * t ^ 2 ≤ t ^ 4 := by
    have := Nat.mul_le_mul_right (t ^ 2) (Nat.mul_le_mul ht ht)
    have heq : (t * t) * t ^ 2 = t ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    omega
  have hlin : 729 * t ≤ t ^ 4 := by
    have := Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul ht ht) ht)
    have heq : ((t * t) * t) * t = t ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega
  have hc : 1 ≤ t ^ 4 := Nat.pow_pos (by omega)
  have h52 : 32 * (t + 1) ^ 4 ≤ 67 * t ^ 4 := by
    rw [nat_add1_pow4 t]
    have e : 32 * (t ^ 4 + 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1) =
             32 * t ^ 4 + 128 * t ^ 3 + 192 * t ^ 2 + 128 * t + 32 := by omega
    rw [e]
    have b3 : 128 * t ^ 3 ≤ 15 * t ^ 4 := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 128 ≤ 15 * 9))
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 15 h3)
    have b2 : 192 * t ^ 2 ≤ 3 * t ^ 4 := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 192 ≤ 3 * 81))
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h2)
    have b1 : 128 * t ≤ t ^ 4 := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 128 ≤ 729)) hlin
    have b0 : 32 ≤ t ^ 4 := by
      have : 729 * 9 ≤ t ^ 4 := Nat.le_trans (Nat.mul_le_mul_left 729 ht) hlin
      omega
    omega
  have hcoeff : 67 ≤ 19 + 6 * D := by omega
  have hstep : D + 2 = t + 1 := by omega
  rw [hstep]
  exact Nat.le_trans h52 (Nat.mul_le_mul_right (t ^ 4) hcoeff)

/--
Unbounded inductive `(1/2)^k` coarse-alias decay starting at ANY `D_0 ≥ 8`
(instantiated at `D_0 = dcP2 m_eff` for ALL `m_eff : Nat` without ceiling):
assuming `E(D + 1) · (1 + 3 (2D + 1)/16) ≤ E(D)` (from `exp(x) ≥ 1 + x` and `π > 3`).
-/
theorem env18_coarse_alias_inductive_decay (D0 : Nat) (hD0 : 8 ≤ D0) (E : Nat → QRat)
    (hE_nn : ∀ D, qLe q0 (E D))
    (hE_step : ∀ D, D0 ≤ D → qLe (qMul (E (D + 1)) (qMk (19 + 6 * (D : Int)) 16)) (E D))
    (k : Nat) :
    qLe (qMul (qPow (qOfNat (D0 + k + 1)) 4) (E (D0 + k)))
        (qMul (qPow (qMk 1 2) k) (qMul (qPow (qOfNat (D0 + 1)) 4) (E D0))) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, qPow]
    exact qLe_of_eq (qEq_symm (qEq_trans (qMul_comm q1 _) (qMul_one _)))
  | succ k ih =>
    let D := D0 + k
    have hpoly := env18_coarse_poly_ratio_le_half D (by omega)
    have hstep_poly :
        qLe (qMul (qOfNat 2) (qPow (qOfNat (D + 2)) 4))
            (qMul (qPow (qOfNat (D + 1)) 4) (qMk (19 + 6 * (D : Int)) 16)) := by
      simp only [qLe, qMul, qPow, qOfNat, qMk, q1,
        Int.one_mul, Nat.one_mul, Nat.mul_one]
      have hcast : ((32 * (D + 2) ^ 4 : Nat) : Int) ≤ (((19 + 6 * D) * (D + 1) ^ 4 : Nat) : Int) :=
        Int.ofNat_le.mpr hpoly
      simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.natCast_one, Int.mul_one] at hcast ⊢
      have h32 : (2 : Int) * 16 = 32 := by decide
      calc ((2 : Int) * (((D : Int) + 2) * ((D : Int) + 2) * ((D : Int) + 2) * ((D : Int) + 2))) * 16
            = 32 * (((D : Int) + 2) * ((D : Int) + 2) * ((D : Int) + 2) * ((D : Int) + 2)) := by
                rw [← h32]; ac_rfl
        _ ≤ (19 + 6 * (D : Int)) * (((D : Int) + 1) * ((D : Int) + 1) * ((D : Int) + 1) * ((D : Int) + 1)) := by
                exact hcast
        _ = (((D : Int) + 1) * ((D : Int) + 1) * ((D : Int) + 1) * ((D : Int) + 1)) * (19 + 6 * (D : Int)) := by ac_rfl
    have hD1_nn : qLe q0 (qOfNat (D + 1)) := by
      simp [qLe, q0, qOfNat]; exact Int.natCast_nonneg D |> fun h => by omega
    have hhalf_nn : qLe q0 (qMk 1 2 (by decide)) := by decide
    have hstepD : qLe (qMul (qMk (19 + 6 * (D : Int)) 16 (by omega)) (E (D + 1))) (E D) :=
      qLe_trans (qLe_of_eq (qMul_comm _ _)) (hE_step D (by show D0 ≤ D0 + k; omega))
    have hmul_E :
        qLe (qMul (qOfNat 2) (qMul (qPow (qOfNat (D + 2)) 4) (E (D + 1))))
            (qMul (qPow (qOfNat (D + 1)) 4) (E D)) :=
      qLe_trans (qLe_of_eq (qEq_symm (qMul_assoc _ _ _)))
        (qLe_trans (qMul_le_qMul_of_nonneg_right hstep_poly (hE_nn (D + 1)))
          (qLe_trans (qLe_of_eq (qMul_assoc _ _ _))
            (qMul_le_qMul_of_nonneg_left (qPow_nonneg hD1_nn 4) hstepD)))
    have hhalf :
        qLe (qMul (qPow (qOfNat (D + 2)) 4) (E (D + 1)))
            (qMul (qMk 1 2 (by decide)) (qMul (qPow (qOfNat (D + 1)) 4) (E D))) :=
      qLe_trans (qLe_of_eq (by unfold qEq qMul qOfNat qMk; simp only [Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl))
        (qMul_le_qMul_of_nonneg_left hhalf_nn hmul_E)
    have heq_idx : D0 + (k + 1) = D + 1 := by omega
    rw [heq_idx]
    exact qLe_trans (qLe_trans hhalf (qMul_le_qMul_of_nonneg_left hhalf_nn ih))
      (qLe_of_eq (by
        have hp : qPow (qMk 1 2) (k + 1) = qMul (qPow (qMk 1 2) k) (qMk 1 2) := rfl
        rw [hp]; unfold qEq qMul qMk; simp only [Int.natCast_mul, Int.one_mul]; ac_rfl))

-- Arbitrary-dimension matrix algebra & symplectic congruence G ↦ P^T G P
abbrev Vec (n : Nat) (R : Type u) := Fin n → R
abbrev Mat (m n : Nat) (R : Type u) := Fin m → Fin n → R

section GenMat
variable {R : Type u} [CommRing R]

def gId (n : Nat) : Mat n n R := fun i j => if i = j then r1 else r0
def gTrans {m n : Nat} (A : Mat m n R) : Mat n m R := fun i j => A j i
def gMul {m n p : Nat} (A : Mat m n R) (B : Mat n p R) : Mat m p R :=
  fun i j => sumFin fun k : Fin n => rMul (A i k) (B k j)
def gMatVec {m n : Nat} (A : Mat m n R) (v : Vec n R) : Vec m R :=
  fun i => sumFin fun j : Fin n => rMul (A i j) (v j)
def gQuadForm {n : Nat} (G : Mat n n R) (v : Vec n R) : R :=
  sumFin fun i : Fin n => sumFin fun j : Fin n => rMul (v i) (rMul (G i j) (v j))
def gNeg {m n : Nat} (A : Mat m n R) : Mat m n R := fun i j => rNeg (A i j)
def gAdd {m n : Nat} (A B : Mat m n R) : Mat m n R := fun i j => rAdd (A i j) (B i j)
def gZero (m n : Nat) : Mat m n R := fun _ _ => r0

def gBlock {s : Nat} (A B C D : Mat s s R) : Mat (s + s) (s + s) R :=
  fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - s, by omega⟩
    else
      if hj : j.val < s then C ⟨i.val - s, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - s, by omega⟩ ⟨j.val - s, by omega⟩

def gSympJ (s : Nat) : Mat (s + s) (s + s) R :=
  gBlock (gZero s s) (gId s) (gNeg (gId s)) (gZero s s)

def IsSymplectic {s : Nat} (M : Mat (s + s) (s + s) R) : Prop :=
  gMul (gTrans M) (gMul (gSympJ s) M) = gSympJ s

theorem gTrans_mul {m n p : Nat} (A : Mat m n R) (B : Mat n p R) :
    gTrans (gMul A B) = gMul (gTrans B) (gTrans A) := by
  funext i j; unfold gTrans gMul; exact sumFin_congr fun k => rMul_comm (A j k) (B k i)

theorem gMul_assoc {m n p q : Nat} (A : Mat m n R) (B : Mat n p R) (C : Mat p q R) :
    gMul (gMul A B) C = gMul A (gMul B C) := by
  funext i j; unfold gMul
  have h1 : sumFin (fun k : Fin p => rMul (sumFin fun l : Fin n => rMul (A i l) (B l k)) (C k j)) =
            sumFin (fun k : Fin p => sumFin fun l : Fin n => rMul (rMul (A i l) (B l k)) (C k j)) :=
    sumFin_congr fun k => (sumFin_mul_right _ (C k j)).symm
  have h2 : sumFin (fun l : Fin n => rMul (A i l) (sumFin fun k : Fin p => rMul (B l k) (C k j))) =
            sumFin (fun l : Fin n => sumFin fun k : Fin p => rMul (A i l) (rMul (B l k) (C k j))) :=
    sumFin_congr fun l => (sumFin_mul_left (A i l) _).symm
  rw [h1, h2, sumFin_comm]
  apply sumFin_congr; intro _; apply sumFin_congr; intro _; ac_rfl

theorem gId_mul {m n : Nat} (A : Mat m n R) : gMul (gId m) A = A := by
  funext i j; unfold gMul gId
  rw [sumFin_single i _ (fun k hne => by rw [ite_eq_right hne.symm, rZero_mul])]; simp [rOne_mul]

theorem gMul_id {m n : Nat} (A : Mat m n R) : gMul A (gId n) = A := by
  funext i j; unfold gMul gId
  rw [sumFin_single j _ (fun k hne => by rw [ite_eq_right hne, rMul_zero])]; simp [rMul_one]

theorem gMul_zero_l {s : Nat} (A : Mat s s R) : gMul (gZero s s) A = gZero s s := by
  funext i j; simp [gMul, gZero, rZero_mul, sumFin_zero]
theorem gMul_zero_r {s : Nat} (A : Mat s s R) : gMul A (gZero s s) = gZero s s := by
  funext i j; simp [gMul, gZero, rMul_zero, sumFin_zero]
theorem gAdd_zero_l {s : Nat} (A : Mat s s R) : gAdd (gZero s s) A = A := by
  funext i j; simp [gAdd, gZero, rZero_add]
theorem gAdd_zero_r {s : Nat} (A : Mat s s R) : gAdd A (gZero s s) = A := by
  funext i j; simp [gAdd, gZero, rAdd_zero]

private theorem gMul_neg_l {m n p : Nat} (A : Mat m n R) (B : Mat n p R) :
    gMul (gNeg A) B = gNeg (gMul A B) := by
  funext i j; unfold gMul gNeg; rw [← sumFin_neg]; exact sumFin_congr fun k => rNeg_mul _ _
private theorem gMul_neg_r {m n p : Nat} (A : Mat m n R) (B : Mat n p R) :
    gMul A (gNeg B) = gNeg (gMul A B) := by
  funext i j; unfold gMul gNeg; rw [← sumFin_neg]; exact sumFin_congr fun k => rMul_neg _ _
private theorem gNeg_neg {m n : Nat} (A : Mat m n R) : gNeg (gNeg A) = A := by
  funext i j; exact rNeg_neg _
private theorem gTrans_id (s : Nat) : gTrans (gId s : Mat s s R) = gId s := by
  funext i j; unfold gTrans gId; by_cases h : i = j <;> simp [h, eq_comm]

theorem gBlock_mul {s : Nat} (A1 B1 C1 D1 A2 B2 C2 D2 : Mat s s R) :
    gMul (gBlock A1 B1 C1 D1) (gBlock A2 B2 C2 D2) =
    gBlock (gAdd (gMul A1 A2) (gMul B1 C2)) (gAdd (gMul A1 B2) (gMul B1 D2))
           (gAdd (gMul C1 A2) (gMul D1 C2)) (gAdd (gMul C1 B2) (gMul D1 D2)) := by
  funext i j; unfold gMul; rw [sumFin_add_split]
  by_cases hi : i.val < s <;> by_cases hj : j.val < s <;>
    simp only [gBlock, gAdd, hi, hj, dite_true, dite_false]
  all_goals (
    congr 1
    · exact sumFin_congr fun k => by simp [k.isLt]
    · exact sumFin_congr fun k => by
        have hk : ¬(s + k.val < s) := by omega
        have hs : s + k.val - s = k.val := by omega
        simp [hk, hs])

omit [CommRing R] in
theorem gBlock_trans {s : Nat} (A B C D : Mat s s R) :
    gTrans (gBlock A B C D) = gBlock (gTrans A) (gTrans C) (gTrans B) (gTrans D) := by
  funext i j; unfold gTrans
  by_cases hi : i.val < s <;> by_cases hj : j.val < s <;> simp [gBlock, hi, hj]

omit [CommRing R] in
private theorem gTrans_trans {m n : Nat} (A : Mat m n R) : gTrans (gTrans A) = A := rfl
private theorem gNeg_zero_mat {m n : Nat} : gNeg (gZero m n : Mat m n R) = gZero m n := by
  funext i j; exact rNeg_zero

/-- Exact congruence identity `v^T (P^T G P) v = (P v)^T G (P v)` for all dimensions `m, n`. -/
theorem quadForm_congruence {m n : Nat} (G : Mat n n R) (P : Mat n m R) (v : Vec m R) :
    gQuadForm (gMul (gTrans P) (gMul G P)) v = gQuadForm G (gMatVec P v) := by
  unfold gQuadForm gMul gTrans gMatVec
  have hL :
      (sumFin fun i : Fin m => sumFin fun j : Fin m =>
        rMul (v i) (rMul (sumFin fun a : Fin n => rMul (P a i) (sumFin fun b : Fin n => rMul (G a b) (P b j))) (v j))) =
      (sumFin fun i : Fin m => sumFin fun j : Fin m => sumFin fun a : Fin n => sumFin fun b : Fin n =>
        rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) := by
    apply sumFin_congr; intro i; apply sumFin_congr; intro j
    rw [← sumFin_mul_right _ (v j), ← sumFin_mul_left (v i)]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_left (P a i), ← sumFin_mul_right _ (v j), ← sumFin_mul_left (v i)]
    apply sumFin_congr; intro b; ac_rfl
  have hR :
      (sumFin fun a : Fin n => sumFin fun b : Fin n =>
        rMul (sumFin fun i : Fin m => rMul (P a i) (v i))
             (rMul (G a b) (sumFin fun j : Fin m => rMul (P b j) (v j)))) =
      (sumFin fun a : Fin n => sumFin fun b : Fin n => sumFin fun i : Fin m => sumFin fun j : Fin m =>
        rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) := by
    apply sumFin_congr; intro a; apply sumFin_congr; intro b
    rw [← sumFin_mul_right]; apply sumFin_congr; intro i
    rw [← sumFin_mul_left (G a b), ← sumFin_mul_left]
  rw [hL, hR]
  have s1 : (sumFin fun i : Fin m => sumFin fun j : Fin m => sumFin fun a : Fin n => sumFin fun b : Fin n =>
              rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) =
            (sumFin fun i : Fin m => sumFin fun a : Fin n => sumFin fun j : Fin m => sumFin fun b : Fin n =>
              rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) :=
    sumFin_congr fun _ => sumFin_comm _
  have s2 := sumFin_comm (fun i : Fin m => fun a : Fin n => sumFin fun j : Fin m => sumFin fun b : Fin n =>
    rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j))))
  have s3 : (sumFin fun a : Fin n => sumFin fun i : Fin m => sumFin fun j : Fin m => sumFin fun b : Fin n =>
              rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) =
            (sumFin fun a : Fin n => sumFin fun i : Fin m => sumFin fun b : Fin n => sumFin fun j : Fin m =>
              rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) :=
    sumFin_congr fun _ => sumFin_congr fun _ => sumFin_comm _
  have s4 : (sumFin fun a : Fin n => sumFin fun i : Fin m => sumFin fun b : Fin n => sumFin fun j : Fin m =>
              rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) =
            (sumFin fun a : Fin n => sumFin fun b : Fin n => sumFin fun i : Fin m => sumFin fun j : Fin m =>
              rMul (rMul (P a i) (v i)) (rMul (G a b) (rMul (P b j) (v j)))) :=
    sumFin_congr fun _ => sumFin_comm _
  exact Eq.trans s1 (Eq.trans s2 (Eq.trans s3 s4))

/-- Symmetry preservation `G^T = G ⇒ (P^T G P)^T = P^T G P`. -/
theorem isSym_congruence {m n : Nat} (G : Mat n n R) (P : Mat n m R) (hG : gTrans G = G) :
    gTrans (gMul (gTrans P) (gMul G P)) = gMul (gTrans P) (gMul G P) := by
  rw [gTrans_mul, gTrans_mul, hG, gTrans_trans, gMul_assoc]

theorem sp_id (s : Nat) : IsSymplectic (gId (s + s) : Mat (s + s) (s + s) R) := by
  unfold IsSymplectic; rw [gTrans_id, gId_mul, gMul_id]

theorem sp_mul {s : Nat} {M1 M2 : Mat (s + s) (s + s) R}
    (h1 : IsSymplectic M1) (h2 : IsSymplectic M2) : IsSymplectic (gMul M1 M2) := by
  unfold IsSymplectic at *
  rw [gTrans_mul]
  calc gMul (gMul (gTrans M2) (gTrans M1)) (gMul (gSympJ s) (gMul M1 M2))
        = gMul (gTrans M2) (gMul (gMul (gTrans M1) (gMul (gSympJ s) M1)) M2) := by
            simp only [gMul_assoc]
    _ = gMul (gTrans M2) (gMul (gSympJ s) M2) := by rw [h1]
    _ = gSympJ s := h2

/-- Symmetric shear `T_S = [[I, S], [0, I]] ∈ Sp_{2s}(R)` for every symmetric `S`. -/
theorem sp_shear {s : Nat} (S : Mat s s R) (hS : gTrans S = S) :
    IsSymplectic (gBlock (gId s) S (gZero s s) (gId s)) := by
  unfold IsSymplectic gSympJ
  rw [gBlock_trans, gBlock_mul, gBlock_mul]
  have hTZ : gTrans (gZero s s : Mat s s R) = gZero s s := rfl
  simp only [gTrans_id, hTZ, hS, gMul_zero_l, gMul_zero_r, gAdd_zero_l, gAdd_zero_r,
    gId_mul, gMul_id, gMul_neg_l, gMul_neg_r, gNeg_zero_mat]
  have hbr : gAdd S (gNeg S) = gZero s s := by funext i j; exact rAdd_right_neg _
  rw [hbr]

/-- Basis change `diag(U^T, U^{-1}) ∈ Sp_{2s}(R)` for every invertible `U ∈ GL_s(R)`. -/
theorem sp_basis_change {s : Nat} (U Uinv : Mat s s R) (hU : gMul U Uinv = gId s) :
    IsSymplectic (gBlock (gTrans U) (gZero s s) (gZero s s) Uinv) := by
  unfold IsSymplectic gSympJ
  rw [gBlock_trans, gBlock_mul, gBlock_mul]
  have hTZ : gTrans (gZero s s : Mat s s R) = gZero s s := rfl
  have hUT : gMul (gTrans Uinv) (gTrans U) = gId s := by rw [← gTrans_mul, hU, gTrans_id]
  simp only [hTZ, gTrans_trans, gMul_zero_l, gMul_zero_r, gAdd_zero_l, gAdd_zero_r,
    gId_mul, hU, gMul_neg_l, gMul_neg_r, hUT, gNeg_zero_mat]

/-- Coordinate-1 Poisson inversion `S_1 ∈ Sp_{2s}(R)` for every `s ≥ 1`. -/
theorem sp_S1 (s : Nat) (hs : 0 < s) :
    let e00 : Mat s s R := fun i j => if i.val = 0 ∧ j.val = 0 then r1 else r0
    let eRest : Mat s s R := fun i j => if i = j ∧ i.val ≠ 0 then r1 else r0
    IsSymplectic (gBlock eRest (gNeg e00) e00 eRest) := by
  intro e00 eRest
  unfold IsSymplectic gSympJ
  rw [gBlock_trans, gBlock_mul, gBlock_mul]
  have hTe00 : gTrans e00 = e00 := by
    funext i j; unfold gTrans; simp only [e00, and_comm]
  have hTeR : gTrans eRest = eRest := by
    funext i j; unfold gTrans; simp only [eRest]
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := fun heq => h heq.symm; simp [h, h']
  have h00_00 : gMul e00 e00 = e00 := by
    funext i j; unfold gMul
    rw [sumFin_single ⟨0, hs⟩ _ (fun k hne => by
      have : k.val ≠ 0 := fun hz => hne (Fin.ext hz); simp [e00, this, rZero_mul])]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [e00, hi, hj, rOne_mul, rZero_mul]
  have hR_R : gMul eRest eRest = eRest := by
    funext i j; unfold gMul
    rw [sumFin_single i _ (fun k hne => by simp [eRest, hne.symm, rZero_mul])]
    by_cases hi : i.val = 0
    · simp [eRest, hi, rZero_mul]
    · by_cases hij : i = j
      · subst hij; simp [eRest, hi, rOne_mul]
      · simp [eRest, hi, hij, rMul_zero]
  have h00_R : gMul e00 eRest = gZero s s := by
    funext i j; unfold gMul gZero
    rw [sumFin_single ⟨0, hs⟩ _ (fun k hne => by
      have : k.val ≠ 0 := fun hz => hne (Fin.ext hz); simp [e00, this, rZero_mul])]
    by_cases h0j : (⟨0, hs⟩ : Fin s) = j
    · subst h0j; simp [eRest, rMul_zero]
    · simp [eRest, h0j, rMul_zero]
  have hR_00 : gMul eRest e00 = gZero s s := by
    funext i j; unfold gMul gZero
    rw [sumFin_single ⟨0, hs⟩ _ (fun k hne => by
      have : k.val ≠ 0 := fun hz => hne (Fin.ext hz); simp [e00, this, rMul_zero])]
    by_cases hi0 : i = ⟨0, hs⟩
    · subst hi0; simp [eRest, rZero_mul]
    · simp [eRest, hi0, rZero_mul]
  have hsum : gAdd e00 eRest = gId s := by
    funext i j; unfold gAdd gId
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val = 0
      · simp [e00, eRest, hi, rAdd_zero]
      · simp [e00, eRest, hi, rZero_add]
    · have hne : ¬(i.val = 0 ∧ j.val = 0) := fun ⟨h1, h2⟩ => hij (Fin.ext (by omega))
      simp [e00, eRest, hij, hne, rAdd_zero]
  have hTneg : gTrans (gNeg e00) = gNeg e00 := by
    funext i j; exact congrArg rNeg (congrFun (congrFun hTe00 i) j)
  have hneg_sum : gAdd (gNeg e00) (gNeg eRest) = gNeg (gId s) := by
    rw [← hsum]; funext i j; unfold gAdd gNeg; exact (rNeg_add _ _).symm
  simp only [hTe00, hTeR, hTneg, gMul_zero_l, gAdd_zero_l, gAdd_zero_r,
    gMul_neg_l, gMul_neg_r, gNeg_neg]
  have hbr : gAdd (gNeg e00) (gNeg eRest) = gNeg (gId s) := hneg_sum
  have htl : gAdd (gNeg eRest) eRest = gZero s s := by funext i j; exact rAdd_left_neg _
  have hbl : gAdd eRest (gNeg eRest) = gZero s s := by funext i j; exact rAdd_right_neg _
  have hneg0 : gNeg (gZero s s : Mat s s R) = gZero s s := by funext i j; exact rNeg_zero
  simp only [gId_mul, h00_00, hR_R, h00_R, hR_00, hneg0, gAdd_zero_l, gAdd_zero_r]
  have htr : gAdd eRest e00 = gId s := by funext i j; rw [← hsum]; exact rAdd_comm _ _
  have hbl' : gAdd (gNeg e00) (gNeg eRest) = gNeg (gId s) := hneg_sum
  rw [htr, hbl']

/-- Exact Siegel matrix factorization `H(X_0, Y_0, Y_0^{-1}) = L^T diag(Y_0, Y_0^{-1}) L`. -/
theorem siegelH_factorization {s : Nat} (X0 Y0 Y0inv : Mat s s R) (hX : gTrans X0 = X0) :
    let L := gBlock (gId s) (gZero s s) (gNeg X0) (gId s)
    let D := gBlock Y0 (gZero s s) (gZero s s) Y0inv
    let H := gBlock (gAdd Y0 (gMul X0 (gMul Y0inv X0))) (gNeg (gMul X0 Y0inv))
                    (gNeg (gMul Y0inv X0)) Y0inv
    gMul (gTrans L) (gMul D L) = H := by
  intro L D H
  have hTZ : gTrans (gZero s s : Mat s s R) = gZero s s := rfl
  have hTNegX : gTrans (gNeg X0) = gNeg X0 := by
    funext i j; exact congrArg rNeg (congrFun (congrFun hX i) j)
  dsimp only [L, D, H]
  rw [gBlock_trans, gBlock_mul, gBlock_mul]
  simp only [gTrans_id, hTZ, hTNegX, gMul_zero_l, gMul_zero_r, gAdd_zero_l, gAdd_zero_r,
    gId_mul, gMul_id, gMul_neg_l, gMul_neg_r, gNeg_neg, gNeg_zero_mat]

end GenMat

-- Positive-definiteness preservation over QRat (no Classical.choice!)
def qIsSym {n : Nat} (G : Mat n n QRat) : Prop := ∀ i j : Fin n, qEq (G i j) (G j i)
def qQuadForm {n : Nat} (G : Mat n n QRat) (v : Vec n QRat) : QRat :=
  qSumRange n fun i => qSumRange n fun j =>
    if hi : i < n then if hj : j < n then qMul (v ⟨i, hi⟩) (qMul (G ⟨i, hi⟩ ⟨j, hj⟩) (v ⟨j, hj⟩)) else q0 else q0
def qMatVec {m n : Nat} (A : Mat m n QRat) (v : Vec n QRat) : Vec m QRat :=
  fun i => qSumRange n fun j => if hj : j < n then qMul (A i ⟨j, hj⟩) (v ⟨j, hj⟩) else q0
def qMatMul {m n p : Nat} (A : Mat m n QRat) (B : Mat n p QRat) : Mat m p QRat :=
  fun i j => qSumRange n fun k => if hk : k < n then qMul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ j) else q0
def qMatTrans {m n : Nat} (A : Mat m n QRat) : Mat n m QRat := fun i j => A j i
def qMatId (n : Nat) : Mat n n QRat := fun i j => if i = j then q1 else q0
def qMatEq {m n : Nat} (A B : Mat m n QRat) : Prop := ∀ i j, qEq (A i j) (B i j)
def qIsPSD {n : Nat} (G : Mat n n QRat) : Prop := ∀ v : Vec n QRat, qLe q0 (qQuadForm G v)
def qIsPD {n : Nat} (G : Mat n n QRat) : Prop :=
  ∀ v : Vec n QRat, (∃ i : Fin n, ¬qEq (v i) q0) → qLt q0 (qQuadForm G v)

theorem qSumRange_pull4 (m n : Nat) (f : Nat → Nat → Nat → Nat → QRat) :
    qEq (qSumRange m fun i => qSumRange m fun j => qSumRange n fun a => qSumRange n fun b => f i j a b)
        (qSumRange n fun a => qSumRange n fun b => qSumRange m fun i => qSumRange m fun j => f i j a b) := by
  refine qEq_trans (qSumRange_eq_congr fun i _ => qSumRange_comm m n fun j a => qSumRange n fun b => f i j a b) ?_
  refine qEq_trans (qSumRange_comm m n fun i a => qSumRange m fun j => qSumRange n fun b => f i j a b) ?_
  apply qSumRange_eq_congr; intro a _
  refine qEq_trans (qSumRange_eq_congr fun i _ => qSumRange_comm m n fun j b => f i j a b) ?_
  exact qSumRange_comm m n fun i b => qSumRange m fun j => f i j a b

/-- Exact congruence identity over `QRat`: `v^T (P^T G P) v = (P v)^T G (P v)` for all `m, n`. -/
theorem qQuadForm_congruence {m n : Nat} (G : Mat n n QRat) (P : Mat n m QRat) (v : Vec m QRat) :
    qEq (qQuadForm (qMatMul (qMatTrans P) (qMatMul G P)) v) (qQuadForm G (qMatVec P v)) := by
  unfold qQuadForm qMatMul qMatTrans qMatVec
  have hL :
      qEq (qSumRange m fun i => qSumRange m fun j =>
            if hi : i < m then if hj : j < m then
              qMul (v ⟨i, hi⟩) (qMul (qSumRange n fun a =>
                if ha : a < n then qMul (P ⟨a, ha⟩ ⟨i, hi⟩)
                  (qSumRange n fun b => if hb : b < n then qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (P ⟨b, hb⟩ ⟨j, hj⟩) else q0)
                else q0) (v ⟨j, hj⟩)) else q0 else q0)
          (qSumRange m fun i => qSumRange m fun j => qSumRange n fun a => qSumRange n fun b =>
            if hi : i < m then if hj : j < m then if ha : a < n then if hb : b < n then
              qMul (qMul (P ⟨a, ha⟩ ⟨i, hi⟩) (v ⟨i, hi⟩))
                   (qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (qMul (P ⟨b, hb⟩ ⟨j, hj⟩) (v ⟨j, hj⟩)))
            else q0 else q0 else q0 else q0) := by
    apply qSumRange_eq_congr; intro i hi
    apply qSumRange_eq_congr; intro j hj
    simp only [dite_eq_left hi, dite_eq_left hj]
    have h1a := qMul_eq_congr (qEq_refl (v ⟨i, hi⟩))
      (qEq_symm (qSumRange_mul_right n (fun a => if ha : a < n then qMul (P ⟨a, ha⟩ ⟨i, hi⟩)
        (qSumRange n fun b => if hb : b < n then qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (P ⟨b, hb⟩ ⟨j, hj⟩) else q0) else q0) (v ⟨j, hj⟩)))
    have h1b := qEq_symm (qSumRange_mul_left n (v ⟨i, hi⟩) (fun a => qMul
      (if ha : a < n then qMul (P ⟨a, ha⟩ ⟨i, hi⟩)
        (qSumRange n fun b => if hb : b < n then qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (P ⟨b, hb⟩ ⟨j, hj⟩) else q0) else q0)
      (v ⟨j, hj⟩)))
    refine qEq_trans (qEq_trans h1a h1b) (qSumRange_eq_congr fun a ha => ?_)
    simp only [dite_eq_left ha]
    have h2a := qMul_eq_congr (qEq_refl (v ⟨i, hi⟩))
      (qMul_eq_congr (qEq_symm (qSumRange_mul_left n (P ⟨a, ha⟩ ⟨i, hi⟩)
        (fun b => if hb : b < n then qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (P ⟨b, hb⟩ ⟨j, hj⟩) else q0))) (qEq_refl (v ⟨j, hj⟩)))
    have h2b := qMul_eq_congr (qEq_refl (v ⟨i, hi⟩))
      (qEq_symm (qSumRange_mul_right n (fun b => qMul (P ⟨a, ha⟩ ⟨i, hi⟩)
        (if hb : b < n then qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (P ⟨b, hb⟩ ⟨j, hj⟩) else q0)) (v ⟨j, hj⟩)))
    have h2c := qEq_symm (qSumRange_mul_left n (v ⟨i, hi⟩)
      (fun b => qMul (qMul (P ⟨a, ha⟩ ⟨i, hi⟩)
        (if hb : b < n then qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (P ⟨b, hb⟩ ⟨j, hj⟩) else q0)) (v ⟨j, hj⟩)))
    refine qEq_trans (qEq_trans h2a (qEq_trans h2b h2c)) (qSumRange_eq_congr fun b hb => ?_)
    simp only [dite_eq_left hb]; unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl
  have hR :
      qEq (qSumRange n fun a => qSumRange n fun b =>
            if ha : a < n then if hb : b < n then
              qMul (qSumRange m fun i => if hi : i < m then qMul (P ⟨a, ha⟩ ⟨i, hi⟩) (v ⟨i, hi⟩) else q0)
                   (qMul (G ⟨a, ha⟩ ⟨b, hb⟩)
                         (qSumRange m fun j => if hj : j < m then qMul (P ⟨b, hb⟩ ⟨j, hj⟩) (v ⟨j, hj⟩) else q0))
            else q0 else q0)
          (qSumRange n fun a => qSumRange n fun b => qSumRange m fun i => qSumRange m fun j =>
            if hi : i < m then if hj : j < m then if ha : a < n then if hb : b < n then
              qMul (qMul (P ⟨a, ha⟩ ⟨i, hi⟩) (v ⟨i, hi⟩))
                   (qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (qMul (P ⟨b, hb⟩ ⟨j, hj⟩) (v ⟨j, hj⟩)))
            else q0 else q0 else q0 else q0) := by
    apply qSumRange_eq_congr; intro a ha
    apply qSumRange_eq_congr; intro b hb
    simp only [dite_eq_left ha, dite_eq_left hb]
    have h1 := qEq_symm (qSumRange_mul_right m (fun i => if hi : i < m then qMul (P ⟨a, ha⟩ ⟨i, hi⟩) (v ⟨i, hi⟩) else q0)
      (qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (qSumRange m fun j => if hj : j < m then qMul (P ⟨b, hb⟩ ⟨j, hj⟩) (v ⟨j, hj⟩) else q0)))
    refine qEq_trans h1 (qSumRange_eq_congr fun i hi => ?_)
    simp only [dite_eq_left hi]
    have h2 := qEq_trans
      (qMul_eq_congr (qEq_refl (qMul (P ⟨a, ha⟩ ⟨i, hi⟩) (v ⟨i, hi⟩)))
        (qEq_symm (qSumRange_mul_left m (G ⟨a, ha⟩ ⟨b, hb⟩)
          (fun j => if hj : j < m then qMul (P ⟨b, hb⟩ ⟨j, hj⟩) (v ⟨j, hj⟩) else q0))))
      (qEq_symm (qSumRange_mul_left m (qMul (P ⟨a, ha⟩ ⟨i, hi⟩) (v ⟨i, hi⟩))
        (fun j => qMul (G ⟨a, ha⟩ ⟨b, hb⟩) (if hj : j < m then qMul (P ⟨b, hb⟩ ⟨j, hj⟩) (v ⟨j, hj⟩) else q0))))
    refine qEq_trans h2 (qSumRange_eq_congr fun j hj => ?_)
    simp only [dite_eq_left hj]; exact qEq_refl _
  exact qEq_trans hL (qEq_trans (qSumRange_pull4 m n _) (qEq_symm hR))

/-- Exact PSD preservation `G ⪰ 0 ⇒ P^T G P ⪰ 0` over `QRat`. -/
theorem qPSD_congruence {m n : Nat} (G : Mat n n QRat) (P : Mat n m QRat) (hG : qIsPSD G) :
    qIsPSD (qMatMul (qMatTrans P) (qMatMul G P)) :=
  fun v => qLe_trans (hG (qMatVec P v)) (qLe_of_eq (qEq_symm (qQuadForm_congruence G P v)))

/-- Exact PD preservation `G ≻ 0 ∧ ker(P) = {0} ⇒ P^T G P ≻ 0` over `QRat` (constructive, zero `Classical.choice`). -/
theorem qPD_congruence_of_inj {m n : Nat} (G : Mat n n QRat) (P : Mat n m QRat)
    (hG : qIsPD G)
    (hinj : ∀ v : Vec m QRat, (∀ i : Fin n, qEq (qMatVec P v i) q0) → ∀ j : Fin m, qEq (v j) q0) :
    qIsPD (qMatMul (qMatTrans P) (qMatMul G P)) := by
  intro v ⟨j0, hj0⟩
  have scan : ∀ k, k ≤ n →
      (∀ i : Fin n, i.val < k → qEq (qMatVec P v i) q0) ∨
      (∃ i : Fin n, ¬qEq (qMatVec P v i) q0) := by
    intro k hk
    induction k with
    | zero => left; intro i hi; omega
    | succ k ih =>
      cases ih (Nat.le_of_succ_le hk) with
      | inr ex => exact Or.inr ex
      | inl hall =>
        by_cases hk0 : (qMatVec P v ⟨k, hk⟩).num = 0
        · left; intro i hi
          by_cases hilt : i.val < k
          · exact hall i hilt
          · rw [show i = ⟨k, hk⟩ from Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hilt))]; exact (qZero_iff _).mpr hk0
        · right; exact ⟨⟨k, hk⟩, fun hz => hk0 ((qZero_iff _).mp hz)⟩
  cases scan n (Nat.le_refl n) with
  | inl all0 => exact absurd (hinj v (fun i => all0 i i.isLt) j0) hj0
  | inr ex => exact qLt_of_lt_of_le (hG (qMatVec P v) ex) (qLe_of_eq (qEq_symm (qQuadForm_congruence G P v)))

theorem qMatVec_mul {m n p : Nat} (A : Mat m n QRat) (B : Mat n p QRat) (v : Vec p QRat) (i : Fin m) :
    qEq (qMatVec (qMatMul A B) v i) (qMatVec A (qMatVec B v) i) := by
  unfold qMatVec qMatMul
  have hL :
      qEq (qSumRange p fun j => if hj : j < p then
            qMul (qSumRange n fun k => if hk : k < n then qMul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ ⟨j, hj⟩) else q0) (v ⟨j, hj⟩) else q0)
          (qSumRange p fun j => qSumRange n fun k =>
            if hj : j < p then if hk : k < n then qMul (A i ⟨k, hk⟩) (qMul (B ⟨k, hk⟩ ⟨j, hj⟩) (v ⟨j, hj⟩)) else q0 else q0) := by
    apply qSumRange_eq_congr; intro j hj; simp only [dite_eq_left hj]
    refine qEq_trans (qEq_symm (qSumRange_mul_right n _ _)) (qSumRange_eq_congr fun k hk => ?_)
    simp only [dite_eq_left hk]; exact qMul_assoc _ _ _
  have hR :
      qEq (qSumRange n fun k => if hk : k < n then
            qMul (A i ⟨k, hk⟩) (qSumRange p fun j => if hj : j < p then qMul (B ⟨k, hk⟩ ⟨j, hj⟩) (v ⟨j, hj⟩) else q0) else q0)
          (qSumRange n fun k => qSumRange p fun j =>
            if hj : j < p then if hk : k < n then qMul (A i ⟨k, hk⟩) (qMul (B ⟨k, hk⟩ ⟨j, hj⟩) (v ⟨j, hj⟩)) else q0 else q0) := by
    apply qSumRange_eq_congr; intro k hk; simp only [dite_eq_left hk]
    refine qEq_trans (qEq_symm (qSumRange_mul_left p _ _)) (qSumRange_eq_congr fun j hj => ?_)
    simp only [dite_eq_left hj]; exact qEq_refl _
  exact qEq_trans hL (qEq_trans (qSumRange_comm p n _) (qEq_symm hR))

private theorem qNeg_q0 : qEq (qNeg q0) q0 := by unfold qEq qNeg q0; simp
private theorem qMul_q0_l (a : QRat) : qEq (qMul q0 a) q0 := by simp [qEq, qMul, q0, Int.zero_mul]
private theorem qMul_q0_r (a : QRat) : qEq (qMul a q0) q0 := by simp [qEq, qMul, q0, Int.zero_mul, Int.mul_zero]
private theorem qAdd_q0_l (a : QRat) : qEq (qAdd q0 a) a := qEq_trans (qAdd_comm q0 a) (qAdd_zero a)

theorem qMatVec_id {n : Nat} (v : Vec n QRat) (i : Fin n) :
    qEq (qMatVec (qMatId n) v i) (v i) := by
  unfold qMatVec qMatId
  have hsingle : ∀ m, m ≤ n →
      qEq (qSumRange m fun j => if hj : j < n then qMul (if i = ⟨j, hj⟩ then q1 else q0) (v ⟨j, hj⟩) else q0)
          (if i.val < m then v i else q0) := by
    intro m hm; induction m with
    | zero => exact qEq_refl q0
    | succ m ih =>
      conv => lhs; unfold qSumRange
      have hlt : m < n := hm
      simp only [dite_eq_left hlt]
      have ih' := ih (Nat.le_of_succ_le hm)
      by_cases him : i.val < m
      · have hne : i ≠ ⟨m, hlt⟩ := fun h => by have hv : i.val = m := congrArg Fin.val h; omega
        rw [ite_eq_left him] at ih'
        simp only [ite_eq_left (Nat.lt_succ_of_lt him), ite_eq_right hne]
        exact qEq_trans (qAdd_eq_congr ih' (qMul_q0_l _)) (qAdd_zero _)
      · rw [ite_eq_right him] at ih'
        by_cases heq : i.val = m
        · have hf : i = ⟨m, hlt⟩ := Fin.ext heq
          simp only [ite_eq_left (show i.val < m + 1 by omega), ite_eq_left hf]
          refine qEq_trans (qAdd_eq_congr ih' (qEq_refl _)) ?_
          rw [← hf]
          exact qEq_trans (qAdd_q0_l _) (qEq_trans (qMul_comm q1 _) (qMul_one _))
        · have hne : i ≠ ⟨m, hlt⟩ := fun h => by have hv : i.val = m := congrArg Fin.val h; omega
          simp only [ite_eq_right (show ¬(i.val < m + 1) by omega), ite_eq_right hne]
          exact qEq_trans (qAdd_eq_congr ih' (qMul_q0_l _)) (qAdd_zero _)
  have := hsingle n (Nat.le_refl n)
  rwa [ite_eq_left i.isLt] at this

/-- Left-invertible `P` (`K P = I`) preserves strict positive-definiteness: `G ≻ 0 ⇒ P^T G P ≻ 0`. -/
theorem qPD_congruence_of_leftInv {m n : Nat} (G : Mat n n QRat) (P : Mat n m QRat) (K : Mat m n QRat)
    (hG : qIsPD G) (hKP : qMatEq (qMatMul K P) (qMatId m)) :
    qIsPD (qMatMul (qMatTrans P) (qMatMul G P)) := by
  apply qPD_congruence_of_inj G P hG
  intro v hPv j
  have h2 : qEq (qMatVec (qMatId m) v j) (qMatVec (qMatMul K P) v j) :=
    qSumRange_eq_congr fun k hk => by
      simp only [dite_eq_left hk]; exact qMul_eq_congr (qEq_symm (hKP j ⟨k, hk⟩)) (qEq_refl _)
  have h3 : qEq (qMatVec K (qMatVec P v) j) q0 := by
    unfold qMatVec
    exact qEq_trans (qSumRange_eq_congr fun k hk => by
      simp only [dite_eq_left hk]
      exact qEq_trans (qMul_eq_congr (qEq_refl _) (hPv ⟨k, hk⟩)) (by unfold qEq qMul q0; simp))
      (qSumRange_zero n)
  exact qEq_trans (qEq_symm (qMatVec_id v j)) (qEq_trans h2 (qEq_trans (qMatVec_mul K P v j) h3))

private theorem qMatEq_refl {m n : Nat} (A : Mat m n QRat) : qMatEq A A := fun _ _ => qEq_refl _
private theorem qMatEq_symm {m n : Nat} {A B : Mat m n QRat} (h : qMatEq A B) : qMatEq B A :=
  fun i j => qEq_symm (h i j)
private theorem qMatEq_trans {m n : Nat} {A B C : Mat m n QRat}
    (h1 : qMatEq A B) (h2 : qMatEq B C) : qMatEq A C :=
  fun i j => qEq_trans (h1 i j) (h2 i j)
private theorem qMatMul_congr {m n p : Nat} {A1 A2 : Mat m n QRat} {B1 B2 : Mat n p QRat}
    (hA : qMatEq A1 A2) (hB : qMatEq B1 B2) : qMatEq (qMatMul A1 B1) (qMatMul A2 B2) :=
  fun i j => qSumRange_eq_congr fun k hk => by
    simp only [dite_eq_left hk]; exact qMul_eq_congr (hA i ⟨k, hk⟩) (hB ⟨k, hk⟩ j)
private theorem qMatTrans_congr {m n : Nat} {A B : Mat m n QRat} (h : qMatEq A B) :
    qMatEq (qMatTrans A) (qMatTrans B) := fun i j => h j i
private theorem qMatTrans_mul {m n p : Nat} (A : Mat m n QRat) (B : Mat n p QRat) :
    qMatEq (qMatTrans (qMatMul A B)) (qMatMul (qMatTrans B) (qMatTrans A)) :=
  fun i j => qSumRange_eq_congr fun k hk => by simp only [dite_eq_left hk]; exact qMul_comm _ _
private theorem qMatTrans_id (n : Nat) : qMatEq (qMatTrans (qMatId n)) (qMatId n) := by
  intro i j; unfold qMatTrans qMatId
  by_cases h : i = j
  · subst h; simp only [ite_true]; exact qEq_refl _
  · have h' : j ≠ i := fun heq => h heq.symm; simp only [ite_eq_right h, ite_eq_right h']; exact qEq_refl _
private theorem qMatMul_assoc {m n p q : Nat} (A : Mat m n QRat) (B : Mat n p QRat) (C : Mat p q QRat) :
    qMatEq (qMatMul (qMatMul A B) C) (qMatMul A (qMatMul B C)) := by
  intro i j; unfold qMatMul
  have hL : qEq (qSumRange p fun k => if hk : k < p then
      qMul (qSumRange n fun l => if hl : l < n then qMul (A i ⟨l, hl⟩) (B ⟨l, hl⟩ ⟨k, hk⟩) else q0) (C ⟨k, hk⟩ j) else q0)
      (qSumRange p fun k => qSumRange n fun l =>
        if hk : k < p then if hl : l < n then qMul (A i ⟨l, hl⟩) (qMul (B ⟨l, hl⟩ ⟨k, hk⟩) (C ⟨k, hk⟩ j)) else q0 else q0) :=
    qSumRange_eq_congr fun k hk => by
      simp only [dite_eq_left hk]
      refine qEq_trans (qEq_symm (qSumRange_mul_right n _ _)) (qSumRange_eq_congr fun l hl => ?_)
      simp only [dite_eq_left hl]; exact qMul_assoc _ _ _
  have hR : qEq (qSumRange n fun l => if hl : l < n then
      qMul (A i ⟨l, hl⟩) (qSumRange p fun k => if hk : k < p then qMul (B ⟨l, hl⟩ ⟨k, hk⟩) (C ⟨k, hk⟩ j) else q0) else q0)
      (qSumRange n fun l => qSumRange p fun k =>
        if hk : k < p then if hl : l < n then qMul (A i ⟨l, hl⟩) (qMul (B ⟨l, hl⟩ ⟨k, hk⟩) (C ⟨k, hk⟩ j)) else q0 else q0) :=
    qSumRange_eq_congr fun l hl => by
      simp only [dite_eq_left hl]
      refine qEq_trans (qEq_symm (qSumRange_mul_left p _ _)) (qSumRange_eq_congr fun k hk => ?_)
      simp only [dite_eq_left hk]; exact qEq_refl _
  exact qEq_trans hL (qEq_trans (qSumRange_comm p n _) (qEq_symm hR))
private theorem qMatMul_id_r {m n : Nat} (A : Mat m n QRat) : qMatEq (qMatMul A (qMatId n)) A := by
  intro i j
  have hs : ∀ k, k ≤ n → qEq (qSumRange k fun l =>
      if hl : l < n then qMul (A i ⟨l, hl⟩) (qMatId n ⟨l, hl⟩ j) else q0)
      (if j.val < k then A i j else q0) := by
    intro k hk; induction k with
    | zero => exact qEq_refl q0
    | succ k ih =>
      conv => lhs; unfold qSumRange
      have hlt : k < n := hk; simp only [dite_eq_left hlt]
      unfold qMatId
      have ih' := ih (Nat.le_of_succ_le hk)
      by_cases hjk : j.val < k
      · have hne : (⟨k, hlt⟩ : Fin n) ≠ j := fun h => by have hv : k = j.val := congrArg Fin.val h; omega
        rw [ite_eq_left hjk] at ih'
        simp only [ite_eq_left (Nat.lt_succ_of_lt hjk), ite_eq_right hne]
        exact qEq_trans (qAdd_eq_congr ih' (qMul_q0_r _)) (qAdd_zero _)
      · rw [ite_eq_right hjk] at ih'
        by_cases heq : j.val = k
        · have hf : (⟨k, hlt⟩ : Fin n) = j := Fin.ext heq.symm
          simp only [ite_eq_left (show j.val < k + 1 by omega), ite_eq_left hf]
          exact qEq_trans (qAdd_eq_congr ih' (qMul_one _))
            (by rw [hf]; exact qAdd_q0_l _)
        · have hne : (⟨k, hlt⟩ : Fin n) ≠ j := fun h => by have hv : k = j.val := congrArg Fin.val h; omega
          simp only [ite_eq_right (show ¬(j.val < k + 1) by omega), ite_eq_right hne]
          exact qEq_trans (qAdd_eq_congr ih' (qMul_q0_r _)) (qAdd_zero _)
  have := hs n (Nat.le_refl n); rwa [ite_eq_left j.isLt] at this
private theorem qMatMul_id_l {m n : Nat} (A : Mat m n QRat) : qMatEq (qMatMul (qMatId m) A) A := by
  intro i j; exact qMatVec_id (fun k => A k j) i
private theorem qQuadForm_congr {n : Nat} {A B : Mat n n QRat} (h : qMatEq A B) (v : Vec n QRat) :
    qEq (qQuadForm A v) (qQuadForm B v) :=
  qSumRange_eq_congr fun i hi => qSumRange_eq_congr fun j hj => by
    simp only [dite_eq_left hi, dite_eq_left hj]
    exact qMul_eq_congr (qEq_refl _) (qMul_eq_congr (h ⟨i, hi⟩ ⟨j, hj⟩) (qEq_refl _))
private theorem qPD_of_eq {n : Nat} {A B : Mat n n QRat} (hA : qIsPD A) (hAB : qMatEq A B) :
    qIsPD B := fun v hv => qLt_of_lt_of_le (hA v hv) (qLe_of_eq (qQuadForm_congr hAB v))

/-- Symmetric PD inverse: if `Y` is symmetric PD and `Y_inv Y = Y Y_inv = I`, then `Y_inv` is symmetric and strictly PD. -/
theorem qPD_inverse {n : Nat} (Y Yinv : Mat n n QRat)
    (hSym : qIsSym Y) (hPD : qIsPD Y)
    (hinvL : qMatEq (qMatMul Yinv Y) (qMatId n))
    (hinvR : qMatEq (qMatMul Y Yinv) (qMatId n)) :
    qIsSym Yinv ∧ qIsPD Yinv := by
  have hTY : qMatEq (qMatTrans Y) Y := fun i j => hSym j i
  have hsymT : qMatEq (qMatTrans Yinv) Yinv := by
    have h1 := qMatMul_congr (qMatEq_refl (qMatTrans Yinv)) (qMatEq_symm hinvR)
    have h2 := qMatMul_assoc (qMatTrans Yinv) Y Yinv
    have h3 : qMatEq (qMatMul (qMatTrans Yinv) Y) (qMatId n) :=
      qMatEq_trans (qMatMul_congr (qMatEq_refl _) (qMatEq_symm hTY))
        (qMatEq_trans (qMatEq_symm (qMatTrans_mul Y Yinv))
          (qMatEq_trans (qMatTrans_congr hinvR) (qMatTrans_id n)))
    exact qMatEq_trans (qMatEq_symm (qMatMul_id_r (qMatTrans Yinv)))
      (qMatEq_trans h1 (qMatEq_trans (qMatEq_symm h2)
        (qMatEq_trans (qMatMul_congr h3 (qMatEq_refl Yinv)) (qMatMul_id_l Yinv))))
  have hsym_inv : qIsSym Yinv := fun i j => qEq_symm (hsymT i j)
  have hcong_eq : qMatEq (qMatMul (qMatTrans Yinv) (qMatMul Y Yinv)) Yinv :=
    qMatEq_trans (qMatMul_congr hsymT hinvR) (qMatMul_id_r Yinv)
  have _ := hinvL
  exact ⟨hsym_inv, qPD_of_eq (qPD_congruence_of_leftInv Y Yinv Y hPD hinvR) hcong_eq⟩

def qMatZero (m n : Nat) : Mat m n QRat := fun _ _ => q0
def qMatNeg {m n : Nat} (A : Mat m n QRat) : Mat m n QRat := fun i j => qNeg (A i j)
def qMatAdd {m n : Nat} (A B : Mat m n QRat) : Mat m n QRat := fun i j => qAdd (A i j) (B i j)
def qBlock {s : Nat} (A B C D : Mat s s QRat) : Mat (s + s) (s + s) QRat :=
  fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - s, by omega⟩
    else
      if hj : j.val < s then C ⟨i.val - s, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - s, by omega⟩ ⟨j.val - s, by omega⟩

private theorem qSumRange_add_split (m n : Nat) (f : Nat → QRat) :
    qEq (qSumRange (m + n) f) (qAdd (qSumRange m f) (qSumRange n (fun k => f (m + k)))) := by
  induction n with
  | zero => exact qEq_symm (qAdd_zero _)
  | succ n ih =>
    have hL : qSumRange (m + (n + 1)) f = qAdd (qSumRange (m + n) f) (f (m + n)) := rfl
    have hR : qSumRange (n + 1) (fun k => f (m + k)) = qAdd (qSumRange n (fun k => f (m + k))) (f (m + n)) := rfl
    rw [hL, hR]
    exact qEq_trans (qAdd_eq_congr ih (qEq_refl _)) (qAdd_assoc _ _ _)

private theorem qNeg_qEq {a b : QRat} (h : qEq a b) : qEq (qNeg a) (qNeg b) := by
  unfold qNeg; unfold qEq at h ⊢; simp only [Int.neg_mul]; exact congrArg Neg.neg h
private theorem qMul_qNeg_l (a b : QRat) : qEq (qMul (qNeg a) b) (qNeg (qMul a b)) := by
  unfold qEq qMul qNeg; simp only [Int.neg_mul]
private theorem qMul_qNeg_r (a b : QRat) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  unfold qEq qMul qNeg; simp only [Int.mul_neg]
private theorem qNeg_qNeg (a : QRat) : qEq (qNeg (qNeg a)) a := by
  unfold qEq qNeg; simp only [Int.neg_neg]
private theorem qAdd_qNeg_r (a : QRat) : qEq (qAdd a (qNeg a)) q0 := by
  unfold qEq qAdd qNeg q0; simp only [Int.natCast_mul, Int.neg_mul, Int.zero_mul, Int.add_right_neg]
private theorem qMatMul_zero_l {s : Nat} (A : Mat s s QRat) : qMatEq (qMatMul (qMatZero s s) A) (qMatZero s s) :=
  fun _ _ => qEq_trans (qSumRange_eq_congr fun k hk => by simp only [dite_eq_left hk]; exact qMul_q0_l _) (qSumRange_zero s)
private theorem qMatMul_zero_r {s : Nat} (A : Mat s s QRat) : qMatEq (qMatMul A (qMatZero s s)) (qMatZero s s) :=
  fun _ _ => qEq_trans (qSumRange_eq_congr fun k hk => by simp only [dite_eq_left hk]; exact qMul_q0_r _) (qSumRange_zero s)
private theorem qMatAdd_zero_l {s : Nat} (A : Mat s s QRat) : qMatEq (qMatAdd (qMatZero s s) A) A :=
  fun _ _ => qAdd_q0_l _
private theorem qMatAdd_zero_r {s : Nat} (A : Mat s s QRat) : qMatEq (qMatAdd A (qMatZero s s)) A :=
  fun _ _ => qAdd_zero _
private theorem qMatMul_neg_l {s : Nat} (A B : Mat s s QRat) :
    qMatEq (qMatMul (qMatNeg A) B) (qMatNeg (qMatMul A B)) := by
  intro i j; unfold qMatMul qMatNeg
  have hneg : ∀ k, qEq (qNeg (qSumRange k (fun l => if hl : l < s then qMul (A i ⟨l, hl⟩) (B ⟨l, hl⟩ j) else q0)))
                       (qSumRange k (fun l => qNeg (if hl : l < s then qMul (A i ⟨l, hl⟩) (B ⟨l, hl⟩ j) else q0))) := by
    intro k; induction k with
    | zero => exact qNeg_q0
    | succ k ih =>
      unfold qSumRange
      have hd : ∀ x y : QRat, qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := fun x y => by
        unfold qEq qNeg qAdd; simp only [Int.natCast_mul, Int.neg_add, Int.neg_mul]
      exact qEq_trans (hd _ _) (qAdd_eq_congr ih (qEq_refl _))
  exact qEq_trans (qSumRange_eq_congr fun l hl => by
    simp only [dite_eq_left hl]; exact qMul_qNeg_l _ _) (qEq_symm (hneg s))
private theorem qMatMul_neg_r {s : Nat} (A B : Mat s s QRat) :
    qMatEq (qMatMul A (qMatNeg B)) (qMatNeg (qMatMul A B)) := by
  intro i j; unfold qMatMul qMatNeg
  have hneg : ∀ k, qEq (qNeg (qSumRange k (fun l => if hl : l < s then qMul (A i ⟨l, hl⟩) (B ⟨l, hl⟩ j) else q0)))
                       (qSumRange k (fun l => qNeg (if hl : l < s then qMul (A i ⟨l, hl⟩) (B ⟨l, hl⟩ j) else q0))) := by
    intro k; induction k with
    | zero => exact qNeg_q0
    | succ k ih =>
      unfold qSumRange
      have hd : ∀ x y : QRat, qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := fun x y => by
        unfold qEq qNeg qAdd; simp only [Int.natCast_mul, Int.neg_add, Int.neg_mul]
      exact qEq_trans (hd _ _) (qAdd_eq_congr ih (qEq_refl _))
  exact qEq_trans (qSumRange_eq_congr fun l hl => by
    simp only [dite_eq_left hl]; exact qMul_qNeg_r _ _) (qEq_symm (hneg s))
private theorem qMatBlock_mul {s : Nat} (A1 B1 C1 D1 A2 B2 C2 D2 : Mat s s QRat) :
    qMatEq (qMatMul (qBlock A1 B1 C1 D1) (qBlock A2 B2 C2 D2))
           (qBlock (qMatAdd (qMatMul A1 A2) (qMatMul B1 C2))
                   (qMatAdd (qMatMul A1 B2) (qMatMul B1 D2))
                   (qMatAdd (qMatMul C1 A2) (qMatMul D1 C2))
                   (qMatAdd (qMatMul C1 B2) (qMatMul D1 D2))) := by
  intro i j; unfold qMatMul qMatAdd
  refine qEq_trans (qSumRange_add_split s s _) ?_
  have h1 : qEq (qSumRange s fun k => if hk : k < s + s then
      qMul (qBlock A1 B1 C1 D1 i ⟨k, hk⟩) (qBlock A2 B2 C2 D2 ⟨k, hk⟩ j) else q0)
      (qSumRange s fun k => if hk : k < s then
        qMul (if hi : i.val < s then A1 ⟨i.val, hi⟩ ⟨k, hk⟩ else C1 ⟨i.val - s, by omega⟩ ⟨k, hk⟩)
             (if hj : j.val < s then A2 ⟨k, hk⟩ ⟨j.val, hj⟩ else B2 ⟨k, hk⟩ ⟨j.val - s, by omega⟩) else q0) :=
    qSumRange_eq_congr fun k hk => by
      have hk2 : k < s + s := by omega
      simp only [dite_eq_left hk2, dite_eq_left hk, qBlock]
      exact qEq_refl _
  have h2 : qEq (qSumRange s fun k => if hk : s + k < s + s then
      qMul (qBlock A1 B1 C1 D1 i ⟨s + k, hk⟩) (qBlock A2 B2 C2 D2 ⟨s + k, hk⟩ j) else q0)
      (qSumRange s fun k => if hk : k < s then
        qMul (if hi : i.val < s then B1 ⟨i.val, hi⟩ ⟨k, hk⟩ else D1 ⟨i.val - s, by omega⟩ ⟨k, hk⟩)
             (if hj : j.val < s then C2 ⟨k, hk⟩ ⟨j.val, hj⟩ else D2 ⟨k, hk⟩ ⟨j.val - s, by omega⟩) else q0) :=
    qSumRange_eq_congr fun k hk => by
      have hk2 : s + k < s + s := by omega
      have hnot : ¬(s + k < s) := by omega
      have hsub : s + k - s = k := by omega
      simp only [dite_eq_left hk2, dite_eq_left hk, qBlock, dite_eq_right hnot, hsub]
      exact qEq_refl _
  refine qEq_trans (qAdd_eq_congr h1 h2) ?_
  by_cases hi : i.val < s
  · by_cases hj : j.val < s
    · simp only [qBlock, dite_eq_left hi, dite_eq_left hj]; exact qEq_refl _
    · simp only [qBlock, dite_eq_left hi, dite_eq_right hj]; exact qEq_refl _
  · by_cases hj : j.val < s
    · simp only [qBlock, dite_eq_right hi, dite_eq_left hj]; exact qEq_refl _
    · simp only [qBlock, dite_eq_right hi, dite_eq_right hj]; exact qEq_refl _
private theorem qMatBlock_trans {s : Nat} (A B C D : Mat s s QRat) :
    qMatEq (qMatTrans (qBlock A B C D))
           (qBlock (qMatTrans A) (qMatTrans C) (qMatTrans B) (qMatTrans D)) := by
  intro i j; unfold qMatTrans qBlock
  by_cases hi : i.val < s
  · by_cases hj : j.val < s
    · simp only [dite_eq_left hi, dite_eq_left hj]; exact qEq_refl _
    · simp only [dite_eq_left hi, dite_eq_right hj]; exact qEq_refl _
  · by_cases hj : j.val < s
    · simp only [dite_eq_right hi, dite_eq_left hj]; exact qEq_refl _
    · simp only [dite_eq_right hi, dite_eq_right hj]; exact qEq_refl _
private theorem qMatBlock_eq_id (s : Nat) :
    qMatEq (qBlock (qMatId s) (qMatZero s s) (qMatZero s s) (qMatId s)) (qMatId (s + s)) := by
  intro i j; unfold qBlock qMatId qMatZero
  by_cases hi : i.val < s
  · by_cases hj : j.val < s
    · simp only [dite_eq_left hi, dite_eq_left hj]
      by_cases h : i = j
      · subst h; simp only [ite_true]; exact qEq_refl _
      · have h' : (⟨i.val, hi⟩ : Fin s) ≠ ⟨j.val, hj⟩ := fun heq =>
          h (Fin.ext (congrArg (Fin.val : Fin s → Nat) heq))
        simp only [ite_eq_right h, ite_eq_right h']; exact qEq_refl _
    · simp only [dite_eq_left hi, dite_eq_right hj]
      have h : i ≠ j := fun heq => hj (by rw [← heq]; exact hi)
      simp only [ite_eq_right h]; exact qEq_refl _
  · by_cases hj : j.val < s
    · simp only [dite_eq_right hi, dite_eq_left hj]
      have h : i ≠ j := fun heq => hi (by rw [heq]; exact hj)
      simp only [ite_eq_right h]; exact qEq_refl _
    · simp only [dite_eq_right hi, dite_eq_right hj]
      by_cases h : i = j
      · subst h; simp only [ite_true]; exact qEq_refl _
      · have h' : (⟨i.val - s, by omega⟩ : Fin s) ≠ ⟨j.val - s, by omega⟩ := fun heq =>
          h (Fin.ext (by have hv : i.val - s = j.val - s := congrArg Fin.val heq; omega))
        simp only [ite_eq_right h, ite_eq_right h']; exact qEq_refl _
private theorem qPSD_of_PD {n : Nat} {G : Mat n n QRat} (hG : qIsPD G) : qIsPSD G := by
  intro v
  have scan : ∀ k, k ≤ n → (∀ i : Fin n, i.val < k → qEq (v i) q0) ∨ (∃ i : Fin n, ¬qEq (v i) q0) := by
    intro k hk; induction k with
    | zero => left; intro i hi; omega
    | succ k ih =>
      cases ih (Nat.le_of_succ_le hk) with
      | inr ex => exact Or.inr ex
      | inl hall =>
        by_cases hk0 : (v ⟨k, hk⟩).num = 0
        · left; intro i hi
          by_cases hilt : i.val < k
          · exact hall i hilt
          · rw [show i = ⟨k, hk⟩ from Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hilt))]; exact (qZero_iff _).mpr hk0
        · right; exact ⟨⟨k, hk⟩, fun hz => hk0 ((qZero_iff _).mp hz)⟩
  cases scan n (Nat.le_refl n) with
  | inr ex => exact qLe_of_lt (hG v ex)
  | inl all0 =>
    have hz : qEq (qQuadForm G v) q0 := by
      unfold qQuadForm
      refine qEq_trans (qSumRange_eq_congr fun i hi => qEq_trans (qSumRange_eq_congr fun j hj => by
        simp only [dite_eq_left hi, dite_eq_left hj]
        exact qEq_trans (qMul_eq_congr (all0 ⟨i, hi⟩ hi) (qEq_refl _)) (qMul_q0_l _))
        (qSumRange_zero n)) (qSumRange_zero n)
    exact qLe_of_eq (qEq_symm hz)
private theorem qBlock_diag_isPD {s : Nat} (A B : Mat s s QRat) (hA : qIsPD A) (hB : qIsPD B) :
    qIsPD (qBlock A (qMatZero s s) (qMatZero s s) B) := by
  intro v ⟨j0, hj0⟩
  let v1 : Vec s QRat := fun i => v ⟨i.val, by omega⟩
  let v2 : Vec s QRat := fun i => v ⟨s + i.val, by omega⟩
  have hsplit : qEq (qQuadForm (qBlock A (qMatZero s s) (qMatZero s s) B) v)
                    (qAdd (qQuadForm A v1) (qQuadForm B v2)) := by
    unfold qQuadForm
    refine qEq_trans (qSumRange_add_split s s _) ?_
    have htop : qEq (qSumRange s fun i => qSumRange (s + s) fun j =>
        if hi : i < s + s then if hj : j < s + s then
          qMul (v ⟨i, hi⟩) (qMul (qBlock A (qMatZero s s) (qMatZero s s) B ⟨i, hi⟩ ⟨j, hj⟩) (v ⟨j, hj⟩)) else q0 else q0)
        (qSumRange s fun i => qSumRange s fun j =>
          if hi : i < s then if hj : j < s then qMul (v1 ⟨i, hi⟩) (qMul (A ⟨i, hi⟩ ⟨j, hj⟩) (v1 ⟨j, hj⟩)) else q0 else q0) :=
      qSumRange_eq_congr fun i hi => by
        have hi2 : i < s + s := by omega
        refine qEq_trans (qSumRange_add_split s s _) (qEq_trans (qAdd_eq_congr
          (qSumRange_eq_congr fun j hj => by
            have hj2 : j < s + s := by omega
            simp only [dite_eq_left hi2, dite_eq_left hj2, dite_eq_left hi, dite_eq_left hj, qBlock, v1]; exact qEq_refl _)
          (qEq_trans (qSumRange_eq_congr fun j hj => by
            have hj2 : s + j < s + s := by omega
            have hnot : ¬(s + j < s) := by omega
            simp only [dite_eq_left hi2, dite_eq_left hj2, dite_eq_left hi, dite_eq_right hnot, qBlock, qMatZero]
            exact qEq_trans (qMul_eq_congr (qEq_refl _) (qMul_q0_l _)) (qMul_q0_r _)) (qSumRange_zero s)))
          (qAdd_zero _))
    have hbot : qEq (qSumRange s fun i => qSumRange (s + s) fun j =>
        if hi : s + i < s + s then if hj : j < s + s then
          qMul (v ⟨s + i, hi⟩) (qMul (qBlock A (qMatZero s s) (qMatZero s s) B ⟨s + i, hi⟩ ⟨j, hj⟩) (v ⟨j, hj⟩)) else q0 else q0)
        (qSumRange s fun i => qSumRange s fun j =>
          if hi : i < s then if hj : j < s then qMul (v2 ⟨i, hi⟩) (qMul (B ⟨i, hi⟩ ⟨j, hj⟩) (v2 ⟨j, hj⟩)) else q0 else q0) :=
      qSumRange_eq_congr fun i hi => by
        have hi2 : s + i < s + s := by omega
        have hnoti : ¬(s + i < s) := by omega
        have hsubi : s + i - s = i := by omega
        refine qEq_trans (qSumRange_add_split s s _) (qEq_trans (qAdd_eq_congr
          (qEq_trans (qSumRange_eq_congr fun j hj => by
            have hj2 : j < s + s := by omega
            simp only [dite_eq_left hi2, dite_eq_left hj2, dite_eq_right hnoti, dite_eq_left hj, qBlock, qMatZero]
            exact qEq_trans (qMul_eq_congr (qEq_refl _) (qMul_q0_l _)) (qMul_q0_r _)) (qSumRange_zero s))
          (qSumRange_eq_congr fun j hj => by
            have hj2 : s + j < s + s := by omega
            have hnotj : ¬(s + j < s) := by omega
            have hsubj : s + j - s = j := by omega
            simp only [dite_eq_left hi2, dite_eq_left hj2, dite_eq_right hnoti, dite_eq_right hnotj, dite_eq_left hi, dite_eq_left hj,
              qBlock, hsubi, hsubj, v2]; exact qEq_refl _))
          (qAdd_q0_l _))
    exact qAdd_eq_congr htop hbot
  have hnn1 := qPSD_of_PD hA v1
  have hnn2 := qPSD_of_PD hB v2
  by_cases hj : j0.val < s
  · have hp1 := hA v1 ⟨⟨j0.val, hj⟩, hj0⟩
    exact qLt_of_lt_of_le (qAdd_lt_qAdd_of_lt_of_le hp1 hnn2) (qLe_of_eq (qEq_symm hsplit))
  · have hpos2 : qLt q0 (qQuadForm B v2) := hB v2 ⟨⟨j0.val - s, by omega⟩, by
      dsimp only [v2]; have : s + (j0.val - s) = j0.val := by omega
      simpa only [this] using hj0⟩
    exact qLt_of_lt_of_le (qLt_of_lt_of_le (qAdd_lt_qAdd_of_lt_of_le hpos2 hnn1)
      (qLe_of_eq (qAdd_comm _ _))) (qLe_of_eq (qEq_symm hsplit))

/--
Strict positive-definiteness of the Siegel matrix `H(X_0, Y_0, Y_0^{-1}) ∈ M_{2s}(Q)`
for arbitrary dimension `s`, symmetric `X_0`, and symmetric strictly PD `Y_0`.
-/
theorem qSiegelH_isPD {s : Nat} (X0 Y0 Y0inv : Mat s s QRat)
    (hX : qIsSym X0) (hY_sym : qIsSym Y0) (hY_pd : qIsPD Y0)
    (hinvL : qMatEq (qMatMul Y0inv Y0) (qMatId s))
    (hinvR : qMatEq (qMatMul Y0 Y0inv) (qMatId s)) :
    let H := qBlock (qMatAdd Y0 (qMatMul X0 (qMatMul Y0inv X0)))
                    (qMatNeg (qMatMul X0 Y0inv))
                    (qMatNeg (qMatMul Y0inv X0)) Y0inv
    qIsPD H := by
  intro H
  have hYinv_pd : qIsPD Y0inv := (qPD_inverse Y0 Y0inv hY_sym hY_pd hinvL hinvR).2
  let L := qBlock (qMatId s) (qMatZero s s) (qMatNeg X0) (qMatId s)
  let Linv := qBlock (qMatId s) (qMatZero s s) X0 (qMatId s)
  let D := qBlock Y0 (qMatZero s s) (qMatZero s s) Y0inv
  have hD_pd : qIsPD D := qBlock_diag_isPD Y0 Y0inv hY_pd hYinv_pd
  have hLL : qMatEq (qMatMul Linv L) (qMatId (s + s)) := by
    refine qMatEq_trans (qMatBlock_mul _ _ _ _ _ _ _ _) ?_
    have hbl : qMatEq (qMatAdd (qMatMul X0 (qMatId s)) (qMatMul (qMatId s) (qMatNeg X0))) (qMatZero s s) := by
      intro i j
      exact qEq_trans (qAdd_eq_congr (qMatMul_id_r X0 i j) (qMatMul_id_l (qMatNeg X0) i j)) (qAdd_qNeg_r _)
    refine qMatEq_trans ?_ (qMatBlock_eq_id s)
    intro i j; unfold qBlock
    by_cases hi : i.val < s
    · by_cases hj : j.val < s
      · simp only [dite_eq_left hi, dite_eq_left hj]
        exact qEq_trans (qAdd_eq_congr (qMatMul_id_l _ _ _) (qMatMul_zero_l _ _ _)) (qAdd_zero _)
      · simp only [dite_eq_left hi, dite_eq_right hj]
        exact qEq_trans (qAdd_eq_congr (qMatMul_zero_r _ _ _) (qMatMul_zero_l _ _ _)) (qAdd_zero _)
    · by_cases hj : j.val < s
      · simp only [dite_eq_right hi, dite_eq_left hj]
        exact hbl ⟨i.val - s, by omega⟩ ⟨j.val, hj⟩
      · simp only [dite_eq_right hi, dite_eq_right hj]
        exact qEq_trans (qAdd_eq_congr (qMatMul_zero_r _ _ _) (qMatMul_id_l _ _ _)) (qAdd_q0_l _)
  have hTX : qMatEq (qMatTrans (qMatNeg X0)) (qMatNeg X0) := fun i j => by
    unfold qMatTrans qMatNeg qEq qNeg; have := hX j i; unfold qEq at this; simp only [Int.neg_mul]; exact congrArg Neg.neg this
  have hfac : qMatEq (qMatMul (qMatTrans L) (qMatMul D L)) H := by
    have h1 := qMatMul_congr (qMatBlock_trans (qMatId s) (qMatZero s s) (qMatNeg X0) (qMatId s))
                             (qMatBlock_mul Y0 (qMatZero s s) (qMatZero s s) Y0inv
                                            (qMatId s) (qMatZero s s) (qMatNeg X0) (qMatId s))
    have h2 := qMatBlock_mul (qMatTrans (qMatId s)) (qMatTrans (qMatNeg X0))
                             (qMatTrans (qMatZero s s)) (qMatTrans (qMatId s))
                             (qMatAdd (qMatMul Y0 (qMatId s)) (qMatMul (qMatZero s s) (qMatNeg X0)))
                             (qMatAdd (qMatMul Y0 (qMatZero s s)) (qMatMul (qMatZero s s) (qMatId s)))
                             (qMatAdd (qMatMul (qMatZero s s) (qMatId s)) (qMatMul Y0inv (qMatNeg X0)))
                             (qMatAdd (qMatMul (qMatZero s s) (qMatZero s s)) (qMatMul Y0inv (qMatId s)))
    refine qMatEq_trans h1 (qMatEq_trans h2 ?_)
    have hDL_tl : qMatEq (qMatAdd (qMatMul Y0 (qMatId s)) (qMatMul (qMatZero s s) (qMatNeg X0))) Y0 :=
      qMatEq_trans (fun i j => qAdd_eq_congr (qMatMul_id_r Y0 i j) (qMatMul_zero_l _ i j)) (qMatAdd_zero_r Y0)
    have hDL_tr : qMatEq (qMatAdd (qMatMul Y0 (qMatZero s s)) (qMatMul (qMatZero s s) (qMatId s))) (qMatZero s s) :=
      qMatEq_trans (fun i j => qAdd_eq_congr (qMatMul_zero_r Y0 i j) (qMatMul_zero_l _ i j)) (qMatAdd_zero_r _)
    have hDL_bl : qMatEq (qMatAdd (qMatMul (qMatZero s s) (qMatId s)) (qMatMul Y0inv (qMatNeg X0))) (qMatNeg (qMatMul Y0inv X0)) :=
      qMatEq_trans (fun i j => qAdd_eq_congr (qMatMul_zero_l _ i j) (qMatMul_neg_r Y0inv X0 i j)) (qMatAdd_zero_l _)
    have hDL_br : qMatEq (qMatAdd (qMatMul (qMatZero s s) (qMatZero s s)) (qMatMul Y0inv (qMatId s))) Y0inv :=
      qMatEq_trans (fun i j => qAdd_eq_congr (qMatMul_zero_l _ i j) (qMatMul_id_r Y0inv i j)) (qMatAdd_zero_l Y0inv)
    have hneg_mul_neg : ∀ (M1 M2 : Mat s s QRat), qMatEq (qMatMul (qMatNeg M1) (qMatNeg M2)) (qMatMul M1 M2) :=
      fun M1 M2 a b =>
        qEq_trans (qMatMul_neg_l M1 (qMatNeg M2) a b)
          (qEq_trans (qNeg_qEq (qMatMul_neg_r M1 M2 a b)) (qNeg_qNeg _))
    intro i j; dsimp only [H]
    by_cases hi : i.val < s
    · by_cases hj : j.val < s
      · simp only [qBlock, dite_eq_left hi, dite_eq_left hj, qMatAdd]
        have ht1 := qMatEq_trans (qMatMul_congr (qMatTrans_id s) hDL_tl) (qMatMul_id_l Y0)
        have ht2 := qMatEq_trans (qMatMul_congr hTX hDL_bl) (hneg_mul_neg X0 (qMatMul Y0inv X0))
        exact qAdd_eq_congr (ht1 ⟨i.val, hi⟩ ⟨j.val, hj⟩) (ht2 ⟨i.val, hi⟩ ⟨j.val, hj⟩)
      · simp only [qBlock, dite_eq_left hi, dite_eq_right hj, qMatAdd]
        have ht1 := qMatEq_trans (qMatMul_congr (qMatTrans_id s) hDL_tr) (qMatMul_id_l _)
        have ht2 := qMatEq_trans (qMatMul_congr hTX hDL_br) (qMatMul_neg_l X0 Y0inv)
        exact qEq_trans (qAdd_eq_congr (ht1 ⟨i.val, hi⟩ ⟨j.val - s, by omega⟩) (ht2 ⟨i.val, hi⟩ ⟨j.val - s, by omega⟩)) (qAdd_q0_l _)
    · by_cases hj : j.val < s
      · simp only [qBlock, dite_eq_right hi, dite_eq_left hj, qMatAdd]
        have ht1 := qMatEq_trans (qMatMul_congr (qMatEq_refl (qMatZero s s)) hDL_tl) (qMatMul_zero_l Y0)
        have ht2 := qMatEq_trans (qMatMul_congr (qMatTrans_id s) hDL_bl) (qMatMul_id_l _)
        exact qEq_trans (qAdd_eq_congr (ht1 ⟨i.val - s, by omega⟩ ⟨j.val, hj⟩) (ht2 ⟨i.val - s, by omega⟩ ⟨j.val, hj⟩)) (qAdd_q0_l _)
      · simp only [qBlock, dite_eq_right hi, dite_eq_right hj, qMatAdd]
        have ht1 := qMatEq_trans (qMatMul_congr (qMatEq_refl (qMatZero s s)) hDL_tr) (qMatMul_zero_l _)
        have ht2 := qMatEq_trans (qMatMul_congr (qMatTrans_id s) hDL_br) (qMatMul_id_l Y0inv)
        exact qEq_trans (qAdd_eq_congr (ht1 ⟨i.val - s, by omega⟩ ⟨j.val - s, by omega⟩) (ht2 ⟨i.val - s, by omega⟩ ⟨j.val - s, by omega⟩)) (qAdd_q0_l _)
  exact qPD_of_eq (qPD_congruence_of_leftInv D L Linv hD_pd hLL) hfac

/--
Strict positive-definiteness of `Y_fin^{-1} = V H(Ω_0) V^T` for ANY `M = [[A, B], [C, D]] ∈ Sp_{2s}(Q)`
(specifically using `A D^T - B C^T = I_s`, the top-right block of `M J M^T = J`) and ANY strictly PD `H`.
-/
theorem qYfin_inv_isPD_of_symplectic {s : Nat} (H : Mat (s + s) (s + s) QRat)
    (A B C D : Mat s s QRat)
    (hH : qIsPD H)
    (hSp : qMatEq (qMatAdd (qMatMul A (qMatTrans D)) (qMatNeg (qMatMul B (qMatTrans C)))) (qMatId s)) :
    let V : Mat s (s + s) QRat := fun i j =>
      if hj : j.val < s then C i ⟨j.val, hj⟩ else qNeg (D i ⟨j.val - s, by omega⟩)
    qIsPD (qMatMul V (qMatMul H (qMatTrans V))) := by
  intro V
  let P : Mat (s + s) s QRat := qMatTrans V
  let K : Mat s (s + s) QRat := fun i j =>
    if hj : j.val < s then qNeg (B i ⟨j.val, hj⟩) else qNeg (A i ⟨j.val - s, by omega⟩)
  have hKP : qMatEq (qMatMul K P) (qMatId s) := by
    intro i j; unfold qMatMul K P qMatTrans V
    refine qEq_trans (qSumRange_add_split s s _) ?_
    have h1 : qEq (qSumRange s fun k => if hk : k < s + s then
        qMul (if h : k < s then qNeg (B i ⟨k, h⟩) else qNeg (A i ⟨k - s, by omega⟩))
             (if h : k < s then C j ⟨k, h⟩ else qNeg (D j ⟨k - s, by omega⟩)) else q0)
        (qMatNeg (qMatMul B (qMatTrans C)) i j) := by
      refine qEq_trans (qSumRange_eq_congr fun k hk => ?_) (qMatMul_neg_l B (qMatTrans C) i j)
      have hk2 : k < s + s := by omega
      simp only [dite_eq_left hk2, dite_eq_left hk, qMatTrans]; exact qEq_refl _
    have h2 : qEq (qSumRange s fun k => if hk : s + k < s + s then
        qMul (if h : s + k < s then qNeg (B i ⟨s + k, h⟩) else qNeg (A i ⟨s + k - s, by omega⟩))
             (if h : s + k < s then C j ⟨s + k, h⟩ else qNeg (D j ⟨s + k - s, by omega⟩)) else q0)
        (qMatMul A (qMatTrans D) i j) :=
      qSumRange_eq_congr fun k hk => by
        have hk2 : s + k < s + s := by omega
        have hnot : ¬(s + k < s) := by omega
        have hsub : s + k - s = k := by omega
        simp only [dite_eq_left hk2, dite_eq_right hnot, dite_eq_left hk, hsub, qMatTrans]
        exact qEq_trans (qMul_qNeg_l _ _)
          (qEq_trans (qNeg_qEq (qMul_qNeg_r (A i ⟨k, hk⟩) (D j ⟨k, hk⟩))) (qNeg_qNeg _))
    exact qEq_trans (qAdd_eq_congr h1 h2) (qEq_trans (qAdd_comm _ _) (hSp i j))
  exact qPD_of_eq (qPD_congruence_of_leftInv H P K hH hKP)
    (qMatEq_refl (qMatMul (qMatTrans P) (qMatMul H P)))

-- ============================================================================
-- Section 4 (Pillar 4): Exact L_q[2/3, 0] Scaling Balance & L_q[1/2, c] Sep.
-- ============================================================================

/--
Exact weighted 3-term AM-GM identity over `QRat`:
`(2 x + z)^3 - 27 x^2 z = (z - x)^2 (z + 8 x) ≥ 0` for all `x, z ≥ 0`.
-/
private theorem qSub_eq_congr {a b c d : QRat} (h1 : qEq a b) (h2 : qEq c d) :
    qEq (qSub a c) (qSub b d) :=
  qAdd_eq_congr h1 (qNeg_qEq h2)

private theorem qCommonDen (x z : QRat) :
    let d := x.den * z.den
    have hd : 0 < d := Nat.mul_pos x.denPos z.denPos
    qEq x (qMk (x.num * (z.den : Int)) d hd) ∧
    qEq z (qMk (z.num * (x.den : Int)) d hd) := by
  intro d hd; constructor <;> (unfold qEq qMk; simp only [d, Int.natCast_mul]; ac_rfl)

theorem qAMGM_2x_z (x z : QRat) (hx : qLe q0 x) (hz : qLe q0 z) :
    qLe (qMul (qMul (qOfNat 27) (qMul x x)) z)
        (qPow (qAdd (qMul (qOfNat 2) x) z) 3) := by
  let d := x.den * z.den
  have hd : 0 < d := Nat.mul_pos x.denPos z.denPos
  let u := x.num * (z.den : Int)
  let v := z.num * (x.den : Int)
  let x' : QRat := qMk u d hd
  let z' : QRat := qMk v d hd
  have ⟨hx', hz'⟩ := qCommonDen x z
  have hL_eq :
      qEq (qSub (qPow (qAdd (qMul (qOfNat 2) x) z) 3) (qMul (qMul (qOfNat 27) (qMul x x)) z))
          (qSub (qPow (qAdd (qMul (qOfNat 2) x') z') 3) (qMul (qMul (qOfNat 27) (qMul x' x')) z')) :=
    qSub_eq_congr
      (qMul_eq_congr (qMul_eq_congr (qMul_eq_congr (qEq_refl q1) (qAdd_eq_congr (qMul_eq_congr (qEq_refl _) hx') hz'))
                                    (qAdd_eq_congr (qMul_eq_congr (qEq_refl _) hx') hz'))
                     (qAdd_eq_congr (qMul_eq_congr (qEq_refl _) hx') hz'))
      (qMul_eq_congr (qMul_eq_congr (qEq_refl _) (qMul_eq_congr hx' hx')) hz')
  have hR_eq :
      qEq (qMul (qMul (qSub z x) (qSub z x)) (qAdd z (qMul (qOfNat 8) x)))
          (qMul (qMul (qSub z' x') (qSub z' x')) (qAdd z' (qMul (qOfNat 8) x'))) :=
    qMul_eq_congr
      (qMul_eq_congr (qSub_eq_congr hz' hx') (qSub_eq_congr hz' hx'))
      (qAdd_eq_congr hz' (qMul_eq_congr (qEq_refl _) hx'))
  have hpoly : (2 * u + v) * (2 * u + v) * (2 * u + v) + -(27 * u * u * v) =
               (v + -u) * (v + -u) * (v + 8 * u) := by
    have L1 : (2 * u + v) * (2 * u + v) * (2 * u + v) + -(27 * u * u * v) =
              8 * (u * u * u) + 12 * (u * u * v) + 6 * (u * v * v) + v * v * v + -(27 * (u * u * v)) := by
      simp only [Int.add_mul, Int.mul_add]
      have s1 : 2 * u * (2 * u) * (2 * u) = 8 * (u * u * u) := by ac_rfl
      have s2 : 2 * u * (2 * u) * v = 4 * (u * u * v) := by ac_rfl
      have s3 : 2 * u * v * (2 * u) = 4 * (u * u * v) := by ac_rfl
      have s4 : v * (2 * u) * (2 * u) = 4 * (u * u * v) := by ac_rfl
      have s5 : 2 * u * v * v = 2 * (u * v * v) := by ac_rfl
      have s6 : v * (2 * u) * v = 2 * (u * v * v) := by ac_rfl
      have s7 : v * v * (2 * u) = 2 * (u * v * v) := by ac_rfl
      have s8 : 27 * u * u * v = 27 * (u * u * v) := by ac_rfl
      rw [s1, s2, s3, s4, s5, s6, s7, s8]; omega
    have R1 : (v + -u) * (v + -u) * (v + 8 * u) =
              8 * (u * u * u) + -(15 * (u * u * v)) + 6 * (u * v * v) + v * v * v := by
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have t1 : v * v * (8 * u) = 8 * (u * v * v) := by ac_rfl
      have t2 : v * u * v = u * v * v := by ac_rfl
      have t3 : v * u * (8 * u) = 8 * (u * u * v) := by ac_rfl
      have t4 : u * v * (8 * u) = 8 * (u * u * v) := by ac_rfl
      have t5 : u * u * (8 * u) = 8 * (u * u * u) := by ac_rfl
      have t6 : u * v * v = u * v * v := rfl
      have t7 : u * u * v = u * u * v := rfl
      rw [t1, t2, t3, t4, t5]; omega
    rw [L1, R1]; omega
  have hmid :
      qEq (qSub (qPow (qAdd (qMul (qOfNat 2) x') z') 3) (qMul (qMul (qOfNat 27) (qMul x' x')) z'))
          (qMul (qMul (qSub z' x') (qSub z' x')) (qAdd z' (qMul (qOfNat 8) x'))) := by
    have hL' : qEq (qSub (qPow (qAdd (qMul (qOfNat 2) x') z') 3) (qMul (qMul (qOfNat 27) (qMul x' x')) z'))
                   (qMk ((2 * u + v) * (2 * u + v) * (2 * u + v) + -(27 * u * u * v)) (d * d * d) (Nat.mul_pos (Nat.mul_pos hd hd) hd)) := by
      simp only [qEq, qSub, qAdd, qNeg, qPow, qMul, qOfNat, q1, qMk, x', z',
        Int.natCast_mul, Int.one_mul, Nat.one_mul, Int.neg_mul]
      have hfac : ∀ a b : Int, (a * (d : Int) + b) * (d : Int) = a * (d : Int) * (d : Int) + b * (d : Int) := fun _ _ => Int.add_mul _ _ _
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul]
      ac_rfl
    have hR' : qEq (qMul (qMul (qSub z' x') (qSub z' x')) (qAdd z' (qMul (qOfNat 8) x')))
                   (qMk ((v + -u) * (v + -u) * (v + 8 * u)) (d * d * d) (Nat.mul_pos (Nat.mul_pos hd hd) hd)) := by
      simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNat, qMk, x', z',
        Int.natCast_mul, Nat.one_mul, Int.neg_mul]
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      ac_rfl
    refine qEq_trans hL' (qEq_trans ?_ (qEq_symm hR'))
    unfold qEq qMk; rw [hpoly]
  have hdiff :
      qEq (qSub (qPow (qAdd (qMul (qOfNat 2) x) z) 3) (qMul (qMul (qOfNat 27) (qMul x x)) z))
          (qMul (qMul (qSub z x) (qSub z x)) (qAdd z (qMul (qOfNat 8) x))) :=
    qEq_trans hL_eq (qEq_trans hmid (qEq_symm hR_eq))
  rw [qNonneg_iff] at hx hz
  have hsq : qLe q0 (qMul (qSub z x) (qSub z x)) := by
    rw [qNonneg_iff]; unfold qMul
    by_cases h : 0 ≤ (qSub z x).num
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hpos8 : qLe q0 (qAdd z (qMul (qOfNat 8) x)) := by
    rw [qNonneg_iff]; unfold qAdd qMul qOfNat
    have h1 : (0 : Int) ≤ z.num * (1 * (x.den : Int)) := Int.mul_nonneg hz (by have := qDenIntPos x; omega)
    have h2 : (0 : Int) ≤ (8 * x.num) * (z.den : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) hx) (Int.le_of_lt (qDenIntPos z))
    simpa only [Int.natCast_mul, Int.natCast_one, Int.one_mul, show ((8 : Nat) : Int) = 8 from rfl] using Int.add_nonneg h1 h2
  have hnn' := qLe_trans (qMul_nonneg hsq hpos8) (qLe_of_eq (qEq_symm hdiff))
  simp only [qLe, qSub, qAdd, qNeg, q0, Int.neg_mul] at hnn' ⊢; omega

/-- Scaling exponent `c_1 · (n / a) + c_2 · (c_s · a)^2 + c_3 · (c_s · a) · log_n`. -/
def dbSp2sExp (c1 c2 c3 cs n a logn : QRat) (ha : 0 < a.num) : QRat :=
  let s := qMul cs a
  qAdd (qAdd (qMul c1 (qDivPos n a ha)) (qMul c2 (qMul s s)))
       (qMul c3 (qMul s logn))

/--
Global unconditional `Ω(n^{2/3})` lower bound (cubed form):
for ALL `c_1, c_2, c_s > 0`, `c_3 ≥ 0`, `n > 0`, `log_n ≥ 0`, and EVERY `a > 0`,
`(27/4) · c_1^2 · c_2 · c_s^2 · n^2 ≤ (c_1 n / a + c_2 (c_s a)^2 + c_3 (c_s a) log_n)^3`.
-/
theorem l23_global_lower_bound_cubed (c1 c2 c3 cs n a logn : QRat)
    (hc1 : qLt q0 c1) (hc2 : qLt q0 c2) (hc3 : qLe q0 c3) (hcs : qLt q0 cs)
    (hn : qLt q0 n) (ha : qLt q0 a) (hlog : qLe q0 logn) :
    let hap := (qPos_iff a).mp ha
    qLe (qMul (qMk 27 4) (qMul (qMul c1 c1) (qMul c2 (qMul (qMul cs cs) (qMul n n)))))
        (qPow (dbSp2sExp c1 c2 c3 cs n a logn hap) 3) := by
  intro hap
  let x := qDivPos (qMul c1 n) (qMul (qOfNat 2) a)
    ((qPos_iff _).mp (qMul_pos (by decide : qLt q0 (qOfNat 2)) ha))
  let z := qMul c2 (qMul (qMul cs a) (qMul cs a))
  have hx0 : qLe q0 x := qDivPos_nonneg (qLe_of_lt (qMul_pos hc1 hn)) _
  have hz0 : qLe q0 z := qMul_nonneg (qLe_of_lt hc2)
    (qMul_nonneg (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha))
                 (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha)))
  have hamgm := qAMGM_2x_z x z hx0 hz0
  have hlhs : qEq (qMul (qMk 27 4) (qMul (qMul c1 c1) (qMul c2 (qMul (qMul cs cs) (qMul n n)))))
                  (qMul (qMul (qOfNat 27) (qMul x x)) z) := by
    unfold qEq x z qMul qDivPos qOfNat qMk
    simp only [Int.natCast_mul, Nat.one_mul]
    rw [show (((2 : Nat) : Int) * a.num).toNat = (2 * a.num).toNat from rfl]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 2 * a.num)]
    calc 27 * (c1.num * c1.num * (c2.num * (cs.num * cs.num * (n.num * n.num)))) *
         (2 * a.num * (c1.den * n.den) * (2 * a.num * (c1.den * n.den)) *
          (c2.den * (cs.den * a.den * (cs.den * a.den))))
          = 27 * (c1.num * n.num * a.den * (c1.num * n.num * a.den)) *
            (c2.num * (cs.num * a.num * (cs.num * a.num))) *
            (4 * (c1.den * c1.den * (c2.den * (cs.den * cs.den * (n.den * n.den))))) := by ac_rfl
      _ = _ := by ac_rfl
  have h2x : qEq (qMul (qOfNat 2) x) (qMul c1 (qDivPos n a hap)) := by
    unfold qEq x qMul qDivPos qOfNat
    simp only [Int.natCast_mul, Nat.one_mul]
    rw [show (((2 : Nat) : Int) * a.num).toNat = (2 * a.num).toNat from rfl]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 2 * a.num)]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ a.num)]; ac_rfl
  have hterm3 : qLe q0 (qMul c3 (qMul (qMul cs a) logn)) :=
    qMul_nonneg hc3 (qMul_nonneg (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha)) hlog)
  have hle_base : qLe (qAdd (qMul (qOfNat 2) x) z) (dbSp2sExp c1 c2 c3 cs n a logn hap) :=
    qLe_trans (qAdd_le_qAdd (qLe_of_eq h2x) (qLe_refl z))
      (qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero _))) (qAdd_le_qAdd (qLe_refl _) hterm3))
  have hbase_nn : qLe q0 (qAdd (qMul (qOfNat 2) x) z) :=
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero q0)))
      (qAdd_le_qAdd (qMul_nonneg (by decide : qLe q0 (qOfNat 2)) hx0) hz0)
  exact qLe_trans (qLe_of_eq hlhs) (qLe_trans hamgm (qPow_le_qPow hbase_nn hle_base 3))

/-- Explicit two-sided `Θ(n^{2/3})` constants at balanced `a = Θ(n^{1/3})`. -/
theorem l23_balanced_bounds (c1 c2 c3 cs kn alo ahi Clog m n a logn : QRat)
    (hc1 : qLt q0 c1) (hc2 : qLt q0 c2) (hc3 : qLe q0 c3) (hcs : qLt q0 cs)
    (hm : qLt q0 m) (halo : qLt q0 alo) (hahi : qLt q0 ahi) (_hClog : qLe q0 Clog)
    (hn_lo : qLe (qPow m 3) n) (hn_hi : qLe n (qMul kn (qPow m 3)))
    (ha_lo : qLe (qMul alo m) a) (ha_hi : qLe a (qMul ahi m))
    (hlog_nn : qLe q0 logn) (hlog_hi : qLe logn (qMul Clog m)) :
    let hap := (qPos_iff a).mp (qLt_of_lt_of_le (qMul_pos halo hm) ha_lo)
    let hlo_p := (qPos_iff alo).mp halo
    let hhi_p := (qPos_iff ahi).mp hahi
    let Clo := qAdd (qDivPos c1 ahi hhi_p) (qMul c2 (qMul (qMul cs cs) (qMul alo alo)))
    let Chi := qAdd (qAdd (qDivPos (qMul c1 kn) alo hlo_p) (qMul c2 (qMul (qMul cs cs) (qMul ahi ahi))))
                    (qMul c3 (qMul cs (qMul ahi Clog)))
    qLe (qMul Clo (qMul m m)) (dbSp2sExp c1 c2 c3 cs n a logn hap) ∧
    qLe (dbSp2sExp c1 c2 c3 cs n a logn hap) (qMul Chi (qMul m m)) := by
  intro hap hlo_p hhi_p Clo Chi
  have hm0 := qLe_of_lt hm
  have ha0 := qLe_of_lt (qLt_of_lt_of_le (qMul_pos halo hm) ha_lo)
  have ht1_lo : qLe (qMul (qDivPos c1 ahi hhi_p) (qMul m m)) (qMul c1 (qDivPos n a hap)) := by
    have hp := (qPos_iff (qMul ahi m)).mp (qMul_pos hahi hm)
    have hdiv := qDivPos_le_divPos_of_le (qPow_nonneg hm0 3) hn_lo hap hp ha_hi
    refine qLe_trans (qLe_of_eq ?_) (qMul_le_qMul_of_nonneg_left (qLe_of_lt hc1) hdiv)
    simp only [qEq, qMul, qDivPos, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]
    rw [Int.toNat_of_nonneg (Int.le_of_lt hhi_p)]
    rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos hhi_p ((qPos_iff m).mp hm)))]; ac_rfl
  have ht2_lo : qLe (qMul (qMul c2 (qMul (qMul cs cs) (qMul alo alo))) (qMul m m))
                    (qMul c2 (qMul (qMul cs a) (qMul cs a))) := by
    have h1 := qMul_le_qMul_of_nonneg_left (qLe_of_lt hcs) ha_lo
    have hnn := qMul_nonneg (qLe_of_lt hcs) (qMul_nonneg (qLe_of_lt halo) hm0)
    have hsq := qLe_trans (qMul_le_qMul_of_nonneg_right h1 hnn)
                          (qMul_le_qMul_of_nonneg_left (qLe_trans hnn h1) h1)
    exact qLe_trans (qLe_of_eq (by unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl))
      (qMul_le_qMul_of_nonneg_left (qLe_of_lt hc2) hsq)
  have ht3_nn : qLe q0 (qMul c3 (qMul (qMul cs a) logn)) :=
    qMul_nonneg hc3 (qMul_nonneg (qMul_nonneg (qLe_of_lt hcs) ha0) hlog_nn)
  have hlo : qLe (qMul Clo (qMul m m)) (dbSp2sExp c1 c2 c3 cs n a logn hap) :=
    qLe_trans (qLe_of_eq (by
      exact qEq_trans (qMul_comm Clo (qMul m m)) (qEq_trans (qLeft_distrib (qMul m m) _ _)
        (by unfold qEq qAdd qMul; simp only [Int.natCast_mul]; ac_rfl))))
      (qLe_trans (qAdd_le_qAdd ht1_lo ht2_lo)
        (qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero _))) (qAdd_le_qAdd (qLe_refl _) ht3_nn)))
  have ht1_hi : qLe (qMul c1 (qDivPos n a hap)) (qMul (qDivPos (qMul c1 kn) alo hlo_p) (qMul m m)) := by
    have hp := (qPos_iff (qMul alo m)).mp (qMul_pos halo hm)
    have hdiv := qDivPos_le_divPos_of_le (qLe_trans (qPow_nonneg hm0 3) hn_lo) hn_hi hp hap ha_lo
    refine qLe_trans (qMul_le_qMul_of_nonneg_left (qLe_of_lt hc1) hdiv) (qLe_of_eq ?_)
    simp only [qEq, qMul, qDivPos, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]
    rw [Int.toNat_of_nonneg (Int.le_of_lt hlo_p)]
    rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos hlo_p ((qPos_iff m).mp hm)))]; ac_rfl
  have ht2_hi : qLe (qMul c2 (qMul (qMul cs a) (qMul cs a)))
                    (qMul (qMul c2 (qMul (qMul cs cs) (qMul ahi ahi))) (qMul m m)) := by
    have h1 := qMul_le_qMul_of_nonneg_left (qLe_of_lt hcs) ha_hi
    have hnn := qMul_nonneg (qLe_of_lt hcs) ha0
    have hsq := qLe_trans (qMul_le_qMul_of_nonneg_right h1 hnn)
                          (qMul_le_qMul_of_nonneg_left (qLe_trans hnn h1) h1)
    exact qLe_trans (qMul_le_qMul_of_nonneg_left (qLe_of_lt hc2) hsq)
      (qLe_of_eq (by unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl))
  have ht3_hi : qLe (qMul c3 (qMul (qMul cs a) logn))
                    (qMul (qMul c3 (qMul cs (qMul ahi Clog))) (qMul m m)) := by
    have hcsa := qMul_le_qMul_of_nonneg_left (qLe_of_lt hcs) ha_hi
    have hprod := qLe_trans (qMul_le_qMul_of_nonneg_right hcsa hlog_nn)
      (qMul_le_qMul_of_nonneg_left (qMul_nonneg (qLe_of_lt hcs) (qMul_nonneg (qLe_of_lt hahi) hm0)) hlog_hi)
    exact qLe_trans (qMul_le_qMul_of_nonneg_left hc3 hprod)
      (qLe_of_eq (by unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl))
  have hhi : qLe (dbSp2sExp c1 c2 c3 cs n a logn hap) (qMul Chi (qMul m m)) := by
    let t1 := qDivPos (qMul c1 kn) alo hlo_p
    let t2 := qMul c2 (qMul (qMul cs cs) (qMul ahi ahi))
    let t3 := qMul c3 (qMul cs (qMul ahi Clog))
    let mm := qMul m m
    have hd : qEq (qAdd (qAdd (qMul t1 mm) (qMul t2 mm)) (qMul t3 mm)) (qMul (qAdd (qAdd t1 t2) t3) mm) :=
      qEq_trans (qAdd_eq_congr
        (qEq_trans (qAdd_eq_congr (qMul_comm t1 mm) (qMul_comm t2 mm)) (qEq_symm (qLeft_distrib mm t1 t2)))
        (qMul_comm t3 mm))
        (qEq_trans (qEq_symm (qLeft_distrib mm (qAdd t1 t2) t3)) (qMul_comm mm (qAdd (qAdd t1 t2) t3)))
    exact qLe_trans (qAdd_le_qAdd (qAdd_le_qAdd ht1_hi ht2_hi) ht3_hi) (qLe_of_eq hd)
  exact ⟨hlo, hhi⟩

/-- Elementary exponential dominance `b^4 ≤ 2^b` for ALL `b ≥ 16`. -/
theorem nat_pow4_le_two_pow (b : Nat) (hb : 16 ≤ b) : b ^ 4 ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 15
    · subst hk; decide
    · have hk16 : 16 ≤ k := by omega
      have ihk := ih hk16
      have h3 : 16 * k ^ 3 ≤ k ^ 4 := by
        have := Nat.mul_le_mul_right (k ^ 3) hk16
        have heq : k * k ^ 3 = k ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        omega
      have h2 : 256 * k ^ 2 ≤ k ^ 4 := by
        have := Nat.mul_le_mul_right (k ^ 2) (Nat.mul_le_mul hk16 hk16)
        have heq : (k * k) * k ^ 2 = k ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        omega
      have h1 : 4096 * k ≤ k ^ 4 := by
        have := Nat.mul_le_mul_right k (Nat.mul_le_mul (Nat.mul_le_mul hk16 hk16) hk16)
        have heq : ((k * k) * k) * k = k ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        omega
      have hstep16 : 16 * (k + 1) ^ 4 ≤ 32 * k ^ 4 := by
        rw [nat_add1_pow4 k]
        have e : 16 * (k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) =
                 16 * k ^ 4 + 64 * k ^ 3 + 96 * k ^ 2 + 64 * k + 16 := by omega
        rw [e]
        have b3 : 64 * k ^ 3 ≤ 4 * k ^ 4 := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 64 ≤ 4 * 16))
          (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 h3)
        have b2 : 96 * k ^ 2 ≤ k ^ 4 := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 96 ≤ 256)) h2
        have b1 : 64 * k ≤ k ^ 4 := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 64 ≤ 4096)) h1
        have b0 : 16 ≤ k ^ 4 := Nat.le_trans (by decide : 16 ≤ 4096 * 16) (Nat.le_trans (Nat.mul_le_mul_left 4096 hk16) h1)
        omega
      have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by omega
      rw [Nat.pow_succ 2 k, Nat.mul_comm (2 ^ k) 2]
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 ihk)

theorem nat_two_pow_log2_le {n : Nat} (hn : 0 < n) : 2 ^ Nat.log2 n ≤ n :=
  Nat.log2_self_le (Nat.ne_of_gt hn)

theorem nat_le_log2_of_pow_le {n b : Nat} (h : 2 ^ b ≤ n) : b ≤ Nat.log2 n :=
  (Nat.le_log2 (by have := Nat.pow_pos (a := 2) (n := b) (by omega); omega)).mpr h

/--
Unconditional separation `DB-Sp2s` vs `L_q[1/2, c]` for EVERY `c > 0` and EVERY `a > 0`:
there exists `b_0` such that for all `n ≥ 2^{b_0}` and all `a > 0`,
`c^2 · n · log_2 n < (c_1 n / a + c_2 (c_s a)^2 + c_3 (c_s a) log_2 n)^2`.
-/
theorem l23_strictly_slower_than_lhalf (c1 c2 c3 cs c : QRat)
    (hc1 : qLt q0 c1) (hc2 : qLt q0 c2) (hc3 : qLe q0 c3) (hcs : qLt q0 cs) (hc : qLt q0 c) :
    ∃ b0 : Nat, ∀ (n : Nat), 2 ^ b0 ≤ n → ∀ (a : QRat) (ha : qLt q0 a),
      qLt (qMul (qMul c c) (qMul (qOfNat n) (qOfNat (Nat.log2 n))))
          (qPow (dbSp2sExp c1 c2 c3 cs (qOfNat n) a (qOfNat (Nat.log2 n)) ((qPos_iff a).mp ha)) 2) := by
  let K3 := qMul (qMk 27 4) (qMul (qMul c1 c1) (qMul c2 (qMul cs cs)))
  have hK3 : qLt q0 K3 := qMul_pos (by decide) (qMul_pos (qMul_pos hc1 hc1) (qMul_pos hc2 (qMul_pos hcs hcs)))
  let K6 := qMul K3 K3
  have hK6 : qLt q0 K6 := qMul_pos hK3 hK3
  let c6 := qPow c 6
  have hc6 : qLt q0 c6 := qPow_pos hc 6
  let b0 := max 16 ((c6.num * (K6.den : Int) / (K6.num * (c6.den : Int))).toNat + 1)
  refine ⟨b0, fun n hn a ha => ?_⟩
  have hlog_ge : b0 ≤ Nat.log2 n := nat_le_log2_of_pow_le hn
  have hlog16 : 16 ≤ Nat.log2 n := Nat.le_trans (Nat.le_max_left _ _) hlog_ge
  have hlog_gt : qLt c6 (qMul K6 (qOfNat (Nat.log2 n))) := by
    have hK6p := (qPos_iff K6).mp hK6
    have hc6p := (qPos_iff c6).mp hc6
    have hden_p := Int.mul_pos hK6p (qDenIntPos c6)
    have hge1 := Nat.le_trans (Nat.le_max_right _ _) hlog_ge
    have hq_nn := Int.ediv_nonneg (Int.mul_nonneg (Int.le_of_lt hc6p) (Int.le_of_lt (qDenIntPos K6))) (Int.le_of_lt hden_p)
    have hdm := Int.mul_ediv_add_emod (c6.num * (K6.den : Int)) (K6.num * (c6.den : Int))
    have hmod := Int.emod_lt_of_pos (c6.num * (K6.den : Int)) hden_p
    have hm := Int.mul_le_mul_of_nonneg_left
      (show c6.num * (K6.den : Int) / (K6.num * (c6.den : Int)) + 1 ≤ (Nat.log2 n : Int) by omega)
      (Int.le_of_lt hden_p)
    rw [Int.mul_add, Int.mul_one] at hm
    unfold qLt qMul qOfNat; simp only [Nat.mul_one]
    have eR : K6.num * (Nat.log2 n : Int) * (c6.den : Int) = (K6.num * (c6.den : Int)) * (Nat.log2 n : Int) := by ac_rfl
    rw [eR]; omega
  have hlog4 : (Nat.log2 n) ^ 4 ≤ n :=
    Nat.le_trans (nat_pow4_le_two_pow (Nat.log2 n) hlog16)
      (nat_two_pow_log2_le (Nat.lt_of_lt_of_le (Nat.pow_pos (a := 2) (n := b0) (by omega)) hn))
  have hlog4_q : qLe (qPow (qOfNat (Nat.log2 n)) 4) (qOfNat n) := by
    simp only [qLe, qPow, qOfNat, q1, qMul, Int.natCast_one, Int.one_mul, Nat.mul_one, Int.mul_one]
    have hcast : (((Nat.log2 n) ^ 4 : Nat) : Int) ≤ (n : Int) := Int.ofNat_le.mpr hlog4
    rw [Int.natCast_pow] at hcast
    have heq : (Nat.log2 n : Int) * (Nat.log2 n : Int) * (Nat.log2 n : Int) * (Nat.log2 n : Int) =
               (Nat.log2 n : Int) ^ 4 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [heq]; exact hcast
  have hlog_pos_q : qLt q0 (qOfNat (Nat.log2 n)) := by
    simp only [qLt, q0, qOfNat, Int.mul_one, Int.ofNat_one]
    exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 16) hlog16)
  have hlog_nn_q : qLe q0 (qOfNat (Nat.log2 n)) := qLe_of_lt hlog_pos_q
  have hmain_lt : qLt (qMul c6 (qPow (qOfNat (Nat.log2 n)) 3)) (qMul K6 (qOfNat n)) :=
    qLt_of_lt_of_le
      (qMul_lt_qMul_of_pos_right hlog_gt (qPow_pos hlog_pos_q 3))
      (qLe_trans (qLe_of_eq (by simp only [qEq, qMul, qPow, qOfNat, q1, Int.one_mul, Nat.mul_one]; ac_rfl))
        (qMul_le_qMul_of_nonneg_left (qLe_of_lt hK6) hlog4_q))
  have hn_pos : qLt q0 (qOfNat n) := by
    simp only [qLt, q0, qOfNat, Int.mul_one, Int.ofNat_one]
    exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (Nat.pow_pos (a := 2) (n := b0) (by decide)) hn)
  have hl3 := l23_global_lower_bound_cubed c1 c2 c3 cs (qOfNat n) a (qOfNat (Nat.log2 n))
    hc1 hc2 hc3 hcs hn_pos ha hlog_nn_q
  have hsq_l3 : qLe (qMul K6 (qPow (qOfNat n) 4))
                    (qPow (qPow (dbSp2sExp c1 c2 c3 cs (qOfNat n) a (qOfNat (Nat.log2 n)) ((qPos_iff a).mp ha)) 2) 3) := by
    have hl3' := qLe_trans (qLe_of_eq (by change qEq (qMul K3 (qMul (qOfNat n) (qOfNat n))) _; dsimp only [K3]; simp only [qEq, qMul, qMk, qOfNat, Int.natCast_mul]; ac_rfl)) hl3
    have hnn_L := qMul_nonneg (qLe_of_lt hK3) (qMul_nonneg (qLe_of_lt hn_pos) (qLe_of_lt hn_pos))
    have hsq := qLe_trans (qMul_le_qMul_of_nonneg_right hl3' hnn_L)
                          (qMul_le_qMul_of_nonneg_left (qLe_trans hnn_L hl3') hl3')
    exact qLe_trans (qLe_of_eq (by dsimp only [K6]; simp only [qEq, qMul, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl))
      (qLe_trans hsq (qLe_of_eq (by simp only [qEq, qMul, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl)))
  have hexp_nn : qLe q0 (dbSp2sExp c1 c2 c3 cs (qOfNat n) a (qOfNat (Nat.log2 n)) ((qPos_iff a).mp ha)) :=
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero q0)))
      (qAdd_le_qAdd
        (qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero q0)))
          (qAdd_le_qAdd (qMul_nonneg (qLe_of_lt hc1) (qDivPos_nonneg (qLe_of_lt hn_pos) _))
            (qMul_nonneg (qLe_of_lt hc2) (qMul_nonneg (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha))
                                                      (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha))))))
        (qMul_nonneg hc3 (qMul_nonneg (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha)) hlog_nn_q)))
  apply qPow_cube_lt_imp_lt
    (qMul_nonneg (qMul_nonneg (qLe_of_lt hc) (qLe_of_lt hc)) (qMul_nonneg (qLe_of_lt hn_pos) hlog_nn_q))
    (qPow_nonneg hexp_nn 2)
  exact qLt_of_le_of_lt
    (qLe_of_eq (by dsimp only [c6]; simp only [qEq, qMul, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl))
    (qLt_of_lt_of_le (qMul_lt_qMul_of_pos_right hmain_lt (qPow_pos hn_pos 3))
      (qLe_trans (qLe_of_eq (by simp only [qEq, qMul, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl)) hsq_l3))

/-- Exact membership in `L_q[2/3, 0]`: for ANY balanced `a = Θ(n^{1/3})` and EVERY `c > 0`, `f(a)^3 < c^3 n^2 log_2 n` eventually. -/
theorem l23_inside_l23_zero (c1 c2 c3 cs kn alo ahi Clog c : QRat)
    (hc1 : qLt q0 c1) (hc2 : qLt q0 c2) (hc3 : qLe q0 c3) (hcs : qLt q0 cs)
    (halo : qLt q0 alo) (hahi : qLt q0 ahi) (hClog : qLe q0 Clog) (hc : qLt q0 c) :
    ∃ b0 : Nat, ∀ (n : Nat), 2 ^ b0 ≤ n → ∀ (m a : QRat)
      (hm : qLt q0 m),
      qLe (qPow m 3) (qOfNat n) →
      qLe (qOfNat n) (qMul kn (qPow m 3)) →
      ∀ (ha_lo : qLe (qMul alo m) a),
      qLe a (qMul ahi m) →
      qLe (qOfNat (Nat.log2 n)) (qMul Clog m) →
      qLt (qPow (dbSp2sExp c1 c2 c3 cs (qOfNat n) a (qOfNat (Nat.log2 n))
                    ((qPos_iff a).mp (qLt_of_lt_of_le (qMul_pos halo hm) ha_lo))) 3)
          (qMul (qPow c 3) (qMul (qMul (qOfNat n) (qOfNat n)) (qOfNat (Nat.log2 n)))) := by
  let hlo_p := (qPos_iff alo).mp halo
  let Chi := qAdd (qAdd (qDivPos (qMul c1 kn) alo hlo_p) (qMul c2 (qMul (qMul cs cs) (qMul ahi ahi))))
                  (qMul c3 (qMul cs (qMul ahi Clog)))
  let Chi3 := qPow Chi 3
  let c3q := qPow c 3
  have hc3p := (qPos_iff c3q).mp (qPow_pos hc 3)
  let b0 := max 1 ((max 0 Chi3.num * (c3q.den : Int) / (c3q.num * (Chi3.den : Int))).toNat + 1)
  refine ⟨b0, fun n hn m a hm hn_lo hn_hi ha_lo ha_hi hlog_hi => ?_⟩
  have hlog_ge : b0 ≤ Nat.log2 n := nat_le_log2_of_pow_le hn
  have hlog_nn : qLe q0 (qOfNat (Nat.log2 n)) := by
    simp only [qLe, q0, qOfNat, Int.zero_mul]; exact Int.natCast_nonneg _
  have hbal := (l23_balanced_bounds c1 c2 c3 cs kn alo ahi Clog m (qOfNat n) a (qOfNat (Nat.log2 n))
    hc1 hc2 hc3 hcs hm halo hahi hClog hn_lo hn_hi ha_lo ha_hi hlog_nn hlog_hi).2
  have ha := qLt_of_lt_of_le (qMul_pos halo hm) ha_lo
  have hn_pos := qLt_of_lt_of_le (qPow_pos hm 3) hn_lo
  have hexp_nn : qLe q0 (dbSp2sExp c1 c2 c3 cs (qOfNat n) a (qOfNat (Nat.log2 n)) ((qPos_iff a).mp ha)) :=
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero q0)))
      (qAdd_le_qAdd
        (qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero q0)))
          (qAdd_le_qAdd (qMul_nonneg (qLe_of_lt hc1) (qDivPos_nonneg (qLe_of_lt hn_pos) _))
            (qMul_nonneg (qLe_of_lt hc2) (qMul_nonneg (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha))
                                                      (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha))))))
        (qMul_nonneg hc3 (qMul_nonneg (qMul_nonneg (qLe_of_lt hcs) (qLe_of_lt ha)) hlog_nn)))
  have hChi3_nn : qLe q0 Chi3 := qPow_nonneg (by
    have h0 := qLe_trans hexp_nn hbal
    rw [qNonneg_iff] at h0 ⊢
    exact Int.nonneg_of_mul_nonneg_left h0 ((qPos_iff (qMul m m)).mp (qMul_pos hm hm))) 3
  have hm6_le_n2 : qLe (qPow (qMul m m) 3) (qMul (qOfNat n) (qOfNat n)) := by
    have heq : qEq (qPow (qMul m m) 3) (qMul (qPow m 3) (qPow m 3)) := by
      simp only [qEq, qMul, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl
    exact qLe_trans (qLe_of_eq heq)
      (qLe_trans (qMul_le_qMul_of_nonneg_right hn_lo (qPow_nonneg (qLe_of_lt hm) 3))
                 (qMul_le_qMul_of_nonneg_left (qLe_trans (qPow_nonneg (qLe_of_lt hm) 3) hn_lo) hn_lo))
  have hconst_lt : qLt Chi3 (qMul c3q (qOfNat (Nat.log2 n))) := by
    have hden_p := Int.mul_pos hc3p (qDenIntPos Chi3)
    have hge1 := Nat.le_trans (Nat.le_max_right _ _) hlog_ge
    have hq_nn := Int.ediv_nonneg (Int.mul_nonneg (Int.le_max_left 0 Chi3.num) (Int.le_of_lt (qDenIntPos c3q))) (Int.le_of_lt hden_p)
    have hdm := Int.mul_ediv_add_emod (max 0 Chi3.num * (c3q.den : Int)) (c3q.num * (Chi3.den : Int))
    have hmod := Int.emod_lt_of_pos (max 0 Chi3.num * (c3q.den : Int)) hden_p
    have hm' := Int.mul_le_mul_of_nonneg_left
      (show max 0 Chi3.num * (c3q.den : Int) / (c3q.num * (Chi3.den : Int)) + 1 ≤ (Nat.log2 n : Int) by omega)
      (Int.le_of_lt hden_p)
    rw [Int.mul_add, Int.mul_one] at hm'
    have hle_max := Int.mul_le_mul_of_nonneg_right (show Chi3.num ≤ max 0 Chi3.num by omega) (Int.le_of_lt (qDenIntPos c3q))
    unfold qLt qMul qOfNat; simp only [Nat.mul_one]
    have eR : c3q.num * (Nat.log2 n : Int) * (Chi3.den : Int) = (c3q.num * (Chi3.den : Int)) * (Nat.log2 n : Int) := by ac_rfl
    rw [eR]; omega
  exact qLt_of_le_of_lt
    (qLe_trans (qPow_le_qPow hexp_nn hbal 3)
      (qLe_trans (qLe_of_eq (by
        have h : qEq (qPow (qMul Chi (qMul m m)) 3) (qMul Chi3 (qPow (qMul m m) 3)) := by
          dsimp only [Chi3]; simp only [qEq, qMul, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl
        exact h))
        (qMul_le_qMul_of_nonneg_left hChi3_nn hm6_le_n2)))
    (qLt_of_lt_of_le (qMul_lt_qMul_of_pos_right hconst_lt (qMul_pos hn_pos hn_pos))
      (qLe_of_eq (by dsimp only [c3q]; simp only [qEq, qMul, qPow, q1, Int.natCast_mul, Int.one_mul, Nat.one_mul]; ac_rfl)))

/-- Contrast with `L_q[1/2, 2√(κ v)]`: `(κ n / d + v d log_n)^2 ≥ 4 κ v n log_n`. -/
theorem lhalf_amgm_balance (kappa v n d logn : QRat) (hd : 0 < d.num) :
    qLe (qMul (qOfNat 4) (qMul (qMul kappa v) (qMul n logn)))
        (qPow (qAdd (qMul kappa (qDivPos n d hd)) (qMul v (qMul d logn))) 2) := by
  let x := qMul kappa (qDivPos n d hd)
  let y := qMul v (qMul d logn)
  have hdiff : qEq (qSub (qPow (qAdd x y) 2) (qMul (qOfNat 4) (qMul x y)))
                   (qMul (qSub x y) (qSub x y)) := by
    let d := x.den * y.den
    have hd : 0 < d := Nat.mul_pos x.denPos y.denPos
    let u := x.num * (y.den : Int)
    let w := y.num * (x.den : Int)
    let x' : QRat := qMk u d hd
    let y' : QRat := qMk w d hd
    have ⟨hx', hy'⟩ := qCommonDen x y
    have hL_eq : qEq (qSub (qPow (qAdd x y) 2) (qMul (qOfNat 4) (qMul x y)))
                     (qSub (qPow (qAdd x' y') 2) (qMul (qOfNat 4) (qMul x' y'))) :=
      qSub_eq_congr
        (qMul_eq_congr (qMul_eq_congr (qEq_refl q1) (qAdd_eq_congr hx' hy')) (qAdd_eq_congr hx' hy'))
        (qMul_eq_congr (qEq_refl _) (qMul_eq_congr hx' hy'))
    have hR_eq : qEq (qMul (qSub x y) (qSub x y)) (qMul (qSub x' y') (qSub x' y')) :=
      qMul_eq_congr (qSub_eq_congr hx' hy') (qSub_eq_congr hx' hy')
    have hpoly : (u + w) * (u + w) + -(4 * u * w) = (u + -w) * (u + -w) := by
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have p1 : w * u = u * w := Int.mul_comm w u
      have p2 : 4 * u * w = 4 * (u * w) := by ac_rfl
      rw [p1, p2]; omega
    have hL' : qEq (qSub (qPow (qAdd x' y') 2) (qMul (qOfNat 4) (qMul x' y')))
                   (qMk ((u + w) * (u + w) + -(4 * u * w)) (d * d) (Nat.mul_pos hd hd)) := by
      simp only [qEq, qSub, qAdd, qNeg, qPow, qMul, qOfNat, q1, qMk, x', y',
        Int.natCast_mul, Int.one_mul, Nat.one_mul, Int.neg_mul]
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul]; ac_rfl
    have hR' : qEq (qMul (qSub x' y') (qSub x' y'))
                   (qMk ((u + -w) * (u + -w)) (d * d) (Nat.mul_pos hd hd)) := by
      simp only [qEq, qSub, qAdd, qNeg, qMul, qMk, x', y',
        Int.natCast_mul, Int.neg_mul]
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]; ac_rfl
    refine qEq_trans hL_eq (qEq_trans hL' (qEq_trans ?_ (qEq_symm (qEq_trans hR_eq hR'))))
    unfold qEq qMk; rw [hpoly]
  have hxy : qEq (qMul x y) (qMul (qMul kappa v) (qMul n logn)) := by
    unfold x y qEq qMul qDivPos; simp only [Int.natCast_mul]
    have hcast : (d.num.toNat : Int) = d.num := by omega
    rw [hcast]; ac_rfl
  have hsq_nn : qLe q0 (qMul (qSub x y) (qSub x y)) := by
    rw [qNonneg_iff]; unfold qMul
    by_cases h : 0 ≤ (qSub x y).num
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hnn' := qLe_trans hsq_nn (qLe_of_eq (qEq_symm hdiff))
  have h4xy : qLe (qMul (qOfNat 4) (qMul x y)) (qPow (qAdd x y) 2) := by
    simp only [qLe, qSub, qAdd, qNeg, q0, Int.neg_mul] at hnn' ⊢; omega
  exact qLe_trans (qLe_of_eq (qMul_eq_congr (qEq_refl _) (qEq_symm hxy))) h4xy

-- Axiom coverage for internal helper lemmas
#print axioms rIntCast_ofNat_negSucc
#print axioms int_rot_sq_sum
#print axioms int_mod2_sq
#print axioms int_mod2_mul_odd
#print axioms rIntCast_zero_eq
#print axioms rIntCast_one_eq
#print axioms rIntCast_neg_one_eq
#print axioms det4_eq_explicit
#print axioms lc4_col_sum_eq_mul_det4
#print axioms sumFin_pull4_4
#print axioms det4_eq_pos_sub_neg
#print axioms pow2_mono
#print axioms nat_add1_pow4
#print axioms gMul_neg_l
#print axioms gMul_neg_r
#print axioms gNeg_neg
#print axioms gTrans_id
#print axioms gTrans_trans
#print axioms gNeg_zero_mat
#print axioms qNeg_q0
#print axioms qMul_q0_l
#print axioms qMul_q0_r
#print axioms qAdd_q0_l
#print axioms qMatEq_refl
#print axioms qMatEq_symm
#print axioms qMatEq_trans
#print axioms qMatMul_congr
#print axioms qMatTrans_congr
#print axioms qMatTrans_mul
#print axioms qMatTrans_id
#print axioms qMatMul_assoc
#print axioms qMatMul_id_r
#print axioms qMatMul_id_l
#print axioms qQuadForm_congr
#print axioms qPD_of_eq
#print axioms qSumRange_add_split
#print axioms qNeg_qEq
#print axioms qMul_qNeg_l
#print axioms qMul_qNeg_r
#print axioms qNeg_qNeg
#print axioms qAdd_qNeg_r
#print axioms qMatMul_zero_l
#print axioms qMatMul_zero_r
#print axioms qMatAdd_zero_l
#print axioms qMatAdd_zero_r
#print axioms qMatMul_neg_l
#print axioms qMatMul_neg_r
#print axioms qMatBlock_mul
#print axioms qMatBlock_trans
#print axioms qMatBlock_eq_id
#print axioms qPSD_of_PD
#print axioms qBlock_diag_isPD
#print axioms qSub_eq_congr
#print axioms qCommonDen

end DirectBoxDbSp2sAndTateJet

-- ============================================================================
-- Axiom Coverage Verification (100% of theorems inside {none, propext, Quot.sound})
-- ============================================================================

#print axioms DirectBoxDbSp2sAndTateJet.rAdd_assoc
#print axioms DirectBoxDbSp2sAndTateJet.rAdd_comm
#print axioms DirectBoxDbSp2sAndTateJet.rZero_add
#print axioms DirectBoxDbSp2sAndTateJet.rAdd_left_neg
#print axioms DirectBoxDbSp2sAndTateJet.rMul_assoc
#print axioms DirectBoxDbSp2sAndTateJet.rMul_comm
#print axioms DirectBoxDbSp2sAndTateJet.rOne_mul
#print axioms DirectBoxDbSp2sAndTateJet.rLeft_distrib
#print axioms DirectBoxDbSp2sAndTateJet.rAdd_zero
#print axioms DirectBoxDbSp2sAndTateJet.rAdd_right_neg
#print axioms DirectBoxDbSp2sAndTateJet.rMul_one
#print axioms DirectBoxDbSp2sAndTateJet.rRight_distrib
#print axioms DirectBoxDbSp2sAndTateJet.rAdd_left_cancel
#print axioms DirectBoxDbSp2sAndTateJet.rMul_zero
#print axioms DirectBoxDbSp2sAndTateJet.rZero_mul
#print axioms DirectBoxDbSp2sAndTateJet.rNeg_unique
#print axioms DirectBoxDbSp2sAndTateJet.rNeg_zero
#print axioms DirectBoxDbSp2sAndTateJet.rNeg_neg
#print axioms DirectBoxDbSp2sAndTateJet.rNeg_add
#print axioms DirectBoxDbSp2sAndTateJet.rMul_neg
#print axioms DirectBoxDbSp2sAndTateJet.rNeg_mul
#print axioms DirectBoxDbSp2sAndTateJet.rNeg_mul_neg
#print axioms DirectBoxDbSp2sAndTateJet.rSub_self
#print axioms DirectBoxDbSp2sAndTateJet.rSub_zero
#print axioms DirectBoxDbSp2sAndTateJet.rSub_eq_zero
#print axioms DirectBoxDbSp2sAndTateJet.rSub_mul
#print axioms DirectBoxDbSp2sAndTateJet.rMul_sub
#print axioms DirectBoxDbSp2sAndTateJet.rNatCast_add
#print axioms DirectBoxDbSp2sAndTateJet.rNatCast_mul
#print axioms DirectBoxDbSp2sAndTateJet.rIntCast_add
#print axioms DirectBoxDbSp2sAndTateJet.rIntCast_neg
#print axioms DirectBoxDbSp2sAndTateJet.rIntCast_mul
#print axioms DirectBoxDbSp2sAndTateJet.rPow_add
#print axioms DirectBoxDbSp2sAndTateJet.rIntDomain_sq_eq_sq
#print axioms DirectBoxDbSp2sAndTateJet.rUnit_cancel_left
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_zero
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_congr
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_add
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_mul_left
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_mul_right
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_comm
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_neg
#print axioms DirectBoxDbSp2sAndTateJet.sumRange_single
#print axioms DirectBoxDbSp2sAndTateJet.sumFinAux_eq_sumRange
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_eq_sumRange
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_congr
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_zero
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_add
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_neg
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_mul_left
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_mul_right
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_comm
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_single
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_add_split
#print axioms DirectBoxDbSp2sAndTateJet.sumFin_4_expand
#print axioms DirectBoxDbSp2sAndTateJet.qDenIntPos
#print axioms DirectBoxDbSp2sAndTateJet.qEq_refl
#print axioms DirectBoxDbSp2sAndTateJet.qEq_symm
#print axioms DirectBoxDbSp2sAndTateJet.qEq_trans
#print axioms DirectBoxDbSp2sAndTateJet.qLe_refl
#print axioms DirectBoxDbSp2sAndTateJet.qLe_of_eq
#print axioms DirectBoxDbSp2sAndTateJet.qLe_of_lt
#print axioms DirectBoxDbSp2sAndTateJet.qLe_trans
#print axioms DirectBoxDbSp2sAndTateJet.qLt_of_le_of_lt
#print axioms DirectBoxDbSp2sAndTateJet.qLt_of_lt_of_le
#print axioms DirectBoxDbSp2sAndTateJet.qNonneg_iff
#print axioms DirectBoxDbSp2sAndTateJet.qPos_iff
#print axioms DirectBoxDbSp2sAndTateJet.qZero_iff
#print axioms DirectBoxDbSp2sAndTateJet.qAdd_comm
#print axioms DirectBoxDbSp2sAndTateJet.qAdd_assoc
#print axioms DirectBoxDbSp2sAndTateJet.qAdd_zero
#print axioms DirectBoxDbSp2sAndTateJet.qMul_comm
#print axioms DirectBoxDbSp2sAndTateJet.qMul_assoc
#print axioms DirectBoxDbSp2sAndTateJet.qMul_one
#print axioms DirectBoxDbSp2sAndTateJet.qLeft_distrib
#print axioms DirectBoxDbSp2sAndTateJet.qAdd_eq_congr
#print axioms DirectBoxDbSp2sAndTateJet.qMul_eq_congr
#print axioms DirectBoxDbSp2sAndTateJet.qAdd_le_qAdd
#print axioms DirectBoxDbSp2sAndTateJet.qAdd_lt_qAdd_of_lt_of_le
#print axioms DirectBoxDbSp2sAndTateJet.qMul_nonneg
#print axioms DirectBoxDbSp2sAndTateJet.qMul_pos
#print axioms DirectBoxDbSp2sAndTateJet.qMul_le_qMul_of_nonneg_left
#print axioms DirectBoxDbSp2sAndTateJet.qMul_le_qMul_of_nonneg_right
#print axioms DirectBoxDbSp2sAndTateJet.qMul_lt_qMul_of_pos_left
#print axioms DirectBoxDbSp2sAndTateJet.qMul_lt_qMul_of_pos_right
#print axioms DirectBoxDbSp2sAndTateJet.qSub_pos_of_lt
#print axioms DirectBoxDbSp2sAndTateJet.qDivPos_nonneg
#print axioms DirectBoxDbSp2sAndTateJet.qMul_divPos_cancel
#print axioms DirectBoxDbSp2sAndTateJet.qDivPos_le_of_mul_le
#print axioms DirectBoxDbSp2sAndTateJet.qDivPos_le_divPos_of_le
#print axioms DirectBoxDbSp2sAndTateJet.qPow_nonneg
#print axioms DirectBoxDbSp2sAndTateJet.qPow_pos
#print axioms DirectBoxDbSp2sAndTateJet.qPow_le_qPow
#print axioms DirectBoxDbSp2sAndTateJet.qPow_add
#print axioms DirectBoxDbSp2sAndTateJet.qPow_cube_lt_imp_lt
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_eq_congr
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_le
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_add_dist
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_zero
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_comm
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_mul_left
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_mul_right
#print axioms DirectBoxDbSp2sAndTateJet.nat_pow4_gt_self
#print axioms DirectBoxDbSp2sAndTateJet.isqrtAux_spec
#print axioms DirectBoxDbSp2sAndTateJet.isqrt_spec
#print axioms DirectBoxDbSp2sAndTateJet.isqrt_mono
#print axioms DirectBoxDbSp2sAndTateJet.isqrt_ge_of_sq_le
#print axioms DirectBoxDbSp2sAndTateJet.sigma_comp_z_mod_t6
#print axioms DirectBoxDbSp2sAndTateJet.t_over_sigma_mul_sigma_over_t_mod_t5
#print axioms DirectBoxDbSp2sAndTateJet.cleared_denom_60_sigma_comp_z
#print axioms DirectBoxDbSp2sAndTateJet.log_unit_mul_quartic_shift
#print axioms DirectBoxDbSp2sAndTateJet.log_net_vs_sigma_quartic_diff
#print axioms DirectBoxDbSp2sAndTateJet.net_vs_sigma_agree_char5
#print axioms DirectBoxDbSp2sAndTateJet.unit_mul_vanishing_deg0123_mod_m5
#print axioms DirectBoxDbSp2sAndTateJet.prod4_quartic_shift_mod_m5
#print axioms DirectBoxDbSp2sAndTateJet.shiftQuartic4_eqMod5_of_vanish
#print axioms DirectBoxDbSp2sAndTateJet.shiftQuartic4_add
#print axioms DirectBoxDbSp2sAndTateJet.shiftQuartic4_scale
#print axioms DirectBoxDbSp2sAndTateJet.shiftQuartic4_sumRange
#print axioms DirectBoxDbSp2sAndTateJet.prod4Shift_sum_pull
#print axioms DirectBoxDbSp2sAndTateJet.sprod_quartic_shift_invariant_mod_m5
#print axioms DirectBoxDbSp2sAndTateJet.homog4_uniformizer_invariance
#print axioms DirectBoxDbSp2sAndTateJet.stange_sigma_quadratic_exponent_zero
#print axioms DirectBoxDbSp2sAndTateJet.index_pair_dot_eq_zero
#print axioms DirectBoxDbSp2sAndTateJet.index_pair_sum_a_sq
#print axioms DirectBoxDbSp2sAndTateJet.index_pair_sum_b_sq
#print axioms DirectBoxDbSp2sAndTateJet.index_pair_parities
#print axioms DirectBoxDbSp2sAndTateJet.kernel_vec_isotropic_uv
#print axioms DirectBoxDbSp2sAndTateJet.tau1_basis_mat_orthogonal
#print axioms DirectBoxDbSp2sAndTateJet.quat_mat_orthogonal
#print axioms DirectBoxDbSp2sAndTateJet.det4_scale
#print axioms DirectBoxDbSp2sAndTateJet.tau1_basis_mat_det
#print axioms DirectBoxDbSp2sAndTateJet.det4_mul
#print axioms DirectBoxDbSp2sAndTateJet.det4_transpose
#print axioms DirectBoxDbSp2sAndTateJet.orthogonal4_det_sq
#print axioms DirectBoxDbSp2sAndTateJet.orthogonal4_det_pm_ell_sq
#print axioms DirectBoxDbSp2sAndTateJet.quat_mat_det
#print axioms DirectBoxDbSp2sAndTateJet.orthogonal4_parity_sign_invariance
#print axioms DirectBoxDbSp2sAndTateJet.xsec_recovery_from_kernel_row
#print axioms DirectBoxDbSp2sAndTateJet.xsec_recovery_nonzero_denom
#print axioms DirectBoxDbSp2sAndTateJet.cor_velu_prime_c4_pm_inv_ell4
#print axioms DirectBoxDbSp2sAndTateJet.le_two_pow
#print axioms DirectBoxDbSp2sAndTateJet.nextPow2Fuel_spec
#print axioms DirectBoxDbSp2sAndTateJet.nextPow2_spec
#print axioms DirectBoxDbSp2sAndTateJet.pow2_dvd_of_le
#print axioms DirectBoxDbSp2sAndTateJet.nextPow2_mono
#print axioms DirectBoxDbSp2sAndTateJet.nextPow2_dvd_mono
#print axioms DirectBoxDbSp2sAndTateJet.ceilDiv_mono
#print axioms DirectBoxDbSp2sAndTateJet.env18_periods_ge_8
#print axioms DirectBoxDbSp2sAndTateJet.env18_nesting_all_mEff
#print axioms DirectBoxDbSp2sAndTateJet.env18_curN_pos_and_mono
#print axioms DirectBoxDbSp2sAndTateJet.env18_period_sq_lower
#print axioms DirectBoxDbSp2sAndTateJet.tail_split_09pi_gt_2800
#print axioms DirectBoxDbSp2sAndTateJet.env18_coarse_exp_slope_gt_00019
#print axioms DirectBoxDbSp2sAndTateJet.rcut_ceil_sq_lower
#print axioms DirectBoxDbSp2sAndTateJet.qGeom_sum_mul_one_sub
#print axioms DirectBoxDbSp2sAndTateJet.coarse_alias_geom_decay_ub
#print axioms DirectBoxDbSp2sAndTateJet.qArith_geom_tail_ub
#print axioms DirectBoxDbSp2sAndTateJet.env18_coarse_poly_ratio_le_half
#print axioms DirectBoxDbSp2sAndTateJet.env18_coarse_alias_inductive_decay
#print axioms DirectBoxDbSp2sAndTateJet.gTrans_mul
#print axioms DirectBoxDbSp2sAndTateJet.gMul_assoc
#print axioms DirectBoxDbSp2sAndTateJet.gId_mul
#print axioms DirectBoxDbSp2sAndTateJet.gMul_id
#print axioms DirectBoxDbSp2sAndTateJet.gMul_zero_l
#print axioms DirectBoxDbSp2sAndTateJet.gMul_zero_r
#print axioms DirectBoxDbSp2sAndTateJet.gAdd_zero_l
#print axioms DirectBoxDbSp2sAndTateJet.gAdd_zero_r
#print axioms DirectBoxDbSp2sAndTateJet.gBlock_mul
#print axioms DirectBoxDbSp2sAndTateJet.gBlock_trans
#print axioms DirectBoxDbSp2sAndTateJet.quadForm_congruence
#print axioms DirectBoxDbSp2sAndTateJet.isSym_congruence
#print axioms DirectBoxDbSp2sAndTateJet.sp_id
#print axioms DirectBoxDbSp2sAndTateJet.sp_mul
#print axioms DirectBoxDbSp2sAndTateJet.sp_shear
#print axioms DirectBoxDbSp2sAndTateJet.sp_basis_change
#print axioms DirectBoxDbSp2sAndTateJet.sp_S1
#print axioms DirectBoxDbSp2sAndTateJet.siegelH_factorization
#print axioms DirectBoxDbSp2sAndTateJet.qSumRange_pull4
#print axioms DirectBoxDbSp2sAndTateJet.qQuadForm_congruence
#print axioms DirectBoxDbSp2sAndTateJet.qPSD_congruence
#print axioms DirectBoxDbSp2sAndTateJet.qPD_congruence_of_inj
#print axioms DirectBoxDbSp2sAndTateJet.qMatVec_mul
#print axioms DirectBoxDbSp2sAndTateJet.qMatVec_id
#print axioms DirectBoxDbSp2sAndTateJet.qPD_congruence_of_leftInv
#print axioms DirectBoxDbSp2sAndTateJet.qPD_inverse
#print axioms DirectBoxDbSp2sAndTateJet.qSiegelH_isPD
#print axioms DirectBoxDbSp2sAndTateJet.qYfin_inv_isPD_of_symplectic
#print axioms DirectBoxDbSp2sAndTateJet.qAMGM_2x_z
#print axioms DirectBoxDbSp2sAndTateJet.l23_global_lower_bound_cubed
#print axioms DirectBoxDbSp2sAndTateJet.l23_balanced_bounds
#print axioms DirectBoxDbSp2sAndTateJet.nat_pow4_le_two_pow
#print axioms DirectBoxDbSp2sAndTateJet.nat_two_pow_log2_le
#print axioms DirectBoxDbSp2sAndTateJet.nat_le_log2_of_pow_le
#print axioms DirectBoxDbSp2sAndTateJet.l23_strictly_slower_than_lhalf
#print axioms DirectBoxDbSp2sAndTateJet.l23_inside_l23_zero
#print axioms DirectBoxDbSp2sAndTateJet.lhalf_amgm_balance
