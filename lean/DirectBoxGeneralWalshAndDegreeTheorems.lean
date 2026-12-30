/-
  DirectBoxGeneralWalshAndDegreeTheorems.lean
  Standalone zero-import Lean 4.36.0 formalization covering:

    Section 1: General-`a` Sylvester Walsh-Hadamard radical-branch index
               (orthogonality, cross-gauge cancellation, injectivity of
               restriction to the first `a` columns for all `2^(r-1) < a <= 2^r`,
               `-I_a not in G_H`, exact stabilizer bijection `Bool x Fin m_H`,
               coset index `2^{a-1} / m_H` for arbitrary dyadic `m_H | 2^{a-1}`,
               `index = 1 <-> a in {2, 3}`, `a >= 4 -> index >= 2`, and the
               `a = 31, m_H = 32 -> 2^25` witness).
    Section 2: Deck-transformation cocycle rigidity (`R_theta >= binom(r+1, 2)`
               for arbitrary `r` via explicit rank-1 symmetric spanning set,
               quadratic-form vanishing lemma, and constructive Steinitz
               exchange dimension bound over any `Field`), plus target
               independence of `Q_Ward` on CM `E^2` vs target dependence on
               general `E^4` across `u-u`, `v-v`, and off-diagonal `u-v` blocks.
    Section 3: Valuation invariance of Pade obstruction (`rem:mobius-pade`)
               over any `CommRing` and all `K >= 2` (and Mobius specialization
               `w / (1 - alpha * w) mod w^{K+1}`).
    Section 4: Sharp-box discrete Fourier support bound `(M - B + 1)^D` over
               any `IntDomain` (with DFT polynomial evaluation equivalence,
               sharpness attainment, and `(3, 2, 2)` comparison witness) and
               cleared `Nat`/`Int` discrete `l_1`-mass obstruction (separable
               product factorization, Lagrange-identity Cauchy-Schwarz, and
               reverse triangle inequality).
    Section 5: General binomial/polynomial degree counts (`binom(2a+4, 4) - 1`,
               `a = 10 -> 10,625`, `binom(2a+8, 4)`, `binom(a+4, 2)`) and
               general-`a` cuspidal `S`-degree bounds `(7a^2 - 2a) M_inf^2 + 12a + 8`
               (general `E^4`), `(2a^2 + a) M_inf^2 + 3a + 4` (CM `E^2`), and
               the constant-difference `[CD]` degree bound.

  Scope boundary:
    - Kummer-theory Galois descent (`Gal = {+-1}^a` from `F_2`-independence of
      cubics `f_i(S)`), complex Tate uniformization, Stange's analytic identity,
      and Parseval's analytic proof over `C` lie outside this module. Parseval
      is taken as an explicit cleared integer equality hypothesis in Section 4.

  Zero imports, zero sorry, zero admit, zero custom axioms, zero native_decide,
  zero Classical.choice, and complete #print axioms coverage.
-/

namespace DirectBoxGeneralWalshAndDegree

-- ============================================================================
-- Section 0: Minimal Zero-Import Algebraic Structures (CommRing, IntDomain, Field)
-- ============================================================================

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

structure IntDomain (R : Type u) extends CommRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

structure Field (K : Type u) extends CommRing K where
  inv : K → K
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace CommRing

variable {R : Type u} (CR : CommRing R)

def sub (a b : R) : R := CR.add a (CR.neg b)
def two : R := CR.add CR.one CR.one

def pow (CR : CommRing R) (a : R) : Nat → R
  | 0 => CR.one
  | n + 1 => CR.mul (pow CR a n) a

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
  have h : CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) = CR.add (CR.mul a CR.zero) CR.zero := by
    rw [← CR.left_distrib, CR.zero_add, CR.add_zero]
  exact CR.add_left_cancel h

theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by rw [CR.mul_comm, CR.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CR.add a b = CR.zero) : b = CR.neg a :=
  CR.add_left_cancel (a := a) (by rw [h, CR.add_neg_cancel])

theorem neg_mul (a b : R) : CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  apply CR.neg_eq_of_add_eq_zero
  rw [← CR.right_distrib, CR.add_neg_cancel, CR.zero_mul]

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

theorem sub_eq_zero_iff (a b : R) : CR.sub a b = CR.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => CR.add z b) h
    dsimp only [sub] at h1
    rw [CR.add_assoc, CR.neg_add_cancel, CR.add_zero, CR.zero_add] at h1
    exact h1
  · intro h; subst h; exact CR.add_neg_cancel a

theorem two_mul_eq (a : R) : CR.mul CR.two a = CR.add a a := by
  unfold two; rw [CR.right_distrib, CR.one_mul]

def finSum (CR : CommRing R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => CR.zero
  | _ + 1, f => CR.add (f 0) (finSum CR (fun i => f i.succ))

theorem finSum_zero {n : Nat} : CR.finSum (fun _ : Fin n => CR.zero) = CR.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih, CR.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    CR.finSum (fun i => CR.add (f i) (g i)) = CR.add (CR.finSum f) (CR.finSum g) := by
  induction n with
  | zero => simp [finSum, CR.zero_add]
  | succ k ih =>
    simp only [finSum, ih]
    calc CR.add (CR.add (f 0) (g 0)) (CR.add (CR.finSum (fun i => f i.succ)) (CR.finSum (fun i => g i.succ)))
        = CR.add (f 0) (CR.add (g 0) (CR.add (CR.finSum (fun i => f i.succ)) (CR.finSum (fun i => g i.succ)))) :=
          CR.add_assoc _ _ _
      _ = CR.add (f 0) (CR.add (CR.finSum (fun i => f i.succ)) (CR.add (g 0) (CR.finSum (fun i => g i.succ)))) := by
          congr 1; rw [← CR.add_assoc (g 0), CR.add_comm (g 0), CR.add_assoc]
      _ = CR.add (CR.add (f 0) (CR.finSum (fun i => f i.succ))) (CR.add (g 0) (CR.finSum (fun i => g i.succ))) :=
          (CR.add_assoc _ _ _).symm

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    CR.mul c (CR.finSum f) = CR.finSum (fun i => CR.mul c (f i)) := by
  induction n with
  | zero => simp [finSum, CR.mul_zero]
  | succ k ih => simp only [finSum, CR.left_distrib, ih]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    CR.finSum (fun i => CR.neg (f i)) = CR.neg (CR.finSum f) := by
  induction n with
  | zero => simp [finSum, CR.neg_zero]
  | succ k ih => simp [finSum, ih, CR.neg_add]

theorem finSum_single {n : Nat} (j : Fin n) (f : Fin n → R)
    (h : ∀ i, i ≠ j → f i = CR.zero) :
    CR.finSum f = f j := by
  induction n with
  | zero => exact j.elim0
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [finSum]
      have hz : CR.finSum (fun i : Fin k => f i.succ) = CR.zero := by
        have heq : (fun i : Fin k => f i.succ) = (fun _ => CR.zero) := by
          funext i; exact h i.succ (Fin.succ_ne_zero i)
        rw [heq, CR.finSum_zero]
      rw [hz, CR.add_zero]
    | succ j' =>
      simp only [finSum]
      have h0 : f 0 = CR.zero := h 0 (Fin.succ_ne_zero j').symm
      rw [h0, CR.zero_add]
      exact ih j' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

theorem finSum_ext {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    CR.finSum f = CR.finSum g := by
  congr 1; funext i; exact h i

end CommRing

namespace IntDomain

variable {R : Type u} (ID : IntDomain R)

theorem mul_ne_zero {a b : R} (ha : a ≠ ID.zero) (hb : b ≠ ID.zero) :
    ID.mul a b ≠ ID.zero := by
  intro h
  cases ID.mul_eq_zero a b h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

end IntDomain

-- ============================================================================
-- Section 1: General-a Sylvester Walsh-Hadamard Radical-Branch Index
-- ============================================================================

/-- Sign bit of entry `(t, j)` of the Sylvester Hadamard matrix `H_{2^r}`:
    `false` represents `+1`, `true` represents `-1`. -/
theorem pow2_pos_helper (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; omega

def walshBit : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | r + 1, t, j => xor (walshBit r (t / 2) (j / 2)) (decide (t % 2 = 1 ∧ j % 2 = 1))

def walshSign (r t j : Nat) : Int :=
  if walshBit r t j then -1 else 1

theorem walshBit_comm (r t j : Nat) : walshBit r t j = walshBit r j t := by
  induction r generalizing t j with
  | zero => rfl
  | succ r ih =>
    simp only [walshBit, ih]
    have hdec : decide (t % 2 = 1 ∧ j % 2 = 1) = decide (j % 2 = 1 ∧ t % 2 = 1) := by
      congr 1; exact propext ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    rw [hdec]

theorem walshBit_zero_right (r t : Nat) : walshBit r t 0 = false := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simp [walshBit, ih]

theorem walshBit_zero_left (r j : Nat) : walshBit r 0 j = false := by
  rw [walshBit_comm]; exact walshBit_zero_right r j

/-- Exact power-of-two probe: `walshBit r t (2^b)` reads bit `b` of `t` for every `b < r`. -/
theorem walshBit_pow2 (r t b : Nat) (hb : b < r) :
    walshBit r t (2 ^ b) = decide ((t / 2 ^ b) % 2 = 1) := by
  induction r generalizing t b with
  | zero => omega
  | succ r ih =>
    cases b with
    | zero =>
      simp only [walshBit, Nat.pow_zero, Nat.div_one]
      have hdiv : (1 : Nat) / 2 = 0 := by omega
      rw [hdiv, walshBit_zero_right]
      simp
    | succ b' =>
      simp only [walshBit]
      have hpow : 2 ^ (b' + 1) = 2 * 2 ^ b' := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmod0 : (2 ^ (b' + 1)) % 2 = 0 := by rw [hpow]; omega
      have hdiv : (2 ^ (b' + 1)) / 2 = 2 ^ b' := by rw [hpow]; omega
      rw [hmod0, hdiv]
      have hfalse : decide (t % 2 = 1 ∧ (0 : Nat) = 1) = false := by simp
      rw [hfalse, Bool.xor_false, ih (t / 2) b' (by omega)]
      rw [Nat.div_div_eq_div_mul, ← hpow]

/-- Injectivity of restricting rows of `H_{2^r}` to the first `a` columns for ALL
    `a` with `2^{r-1} < a <= 2^r` (`m_H = 2^r = 2^{ceil(log2 a)}`). -/
theorem walsh_restriction_injective (r a t1 t2 : Nat)
    (hr : 1 ≤ r) (ha : 2 ^ (r - 1) < a)
    (ht1 : t1 < 2 ^ r) (ht2 : t2 < 2 ^ r)
    (heq : ∀ j, j < a → walshBit r t1 j = walshBit r t2 j) :
    t1 = t2 := by
  suffices hbits : ∀ b, b < r → (t1 / 2 ^ b) % 2 = (t2 / 2 ^ b) % 2 by
    have hrec : ∀ k x y, x < 2 ^ k → y < 2 ^ k →
        (∀ b, b < k → (x / 2 ^ b) % 2 = (y / 2 ^ b) % 2) → x = y := by
      intro k
      induction k with
      | zero => intro x y hx hy _; omega
      | succ k ih =>
        intro x y hx hy hb
        have h0 : x % 2 = y % 2 := by simpa using hb 0 (by omega)
        have hp_k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv : x / 2 = y / 2 := by
          apply ih (x / 2) (y / 2) (by omega) (by omega)
          intro b hbk
          have h1 := hb (b + 1) (by omega)
          have hp : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
          have hx' : (x / 2) / 2 ^ b = x / 2 ^ (b + 1) := by
            rw [Nat.div_div_eq_div_mul, ← hp]
          have hy' : (y / 2) / 2 ^ b = y / 2 ^ (b + 1) := by
            rw [Nat.div_div_eq_div_mul, ← hp]
          rw [hx', hy']; exact h1
        omega
    exact hrec r t1 t2 ht1 ht2 hbits
  intro b hb
  have hlt_a : 2 ^ b < a := by
    have hle : 2 ^ b ≤ 2 ^ (r - 1) := by
      have hk : r - 1 = b + (r - 1 - b) := by omega
      rw [hk, Nat.pow_add]
      have hp : 1 ≤ 2 ^ (r - 1 - b) := pow2_pos_helper (r - 1 - b)
      calc 2 ^ b = 2 ^ b * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ b * 2 ^ (r - 1 - b) := Nat.mul_le_mul_left _ hp
    omega
  have hp := heq (2 ^ b) hlt_a
  rw [walshBit_pow2 r t1 b hb, walshBit_pow2 r t2 b hb] at hp
  have h1 : (t1 / 2 ^ b) % 2 = 0 ∨ (t1 / 2 ^ b) % 2 = 1 := by omega
  have h2 : (t2 / 2 ^ b) % 2 = 0 ∨ (t2 / 2 ^ b) % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hp ⊢

def natSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => natSum f m + f m

theorem natSum_mul_const (c : Int) (f : Nat → Int) (m : Nat) :
    natSum (fun t => f t * c) m = natSum f m * c := by
  induction m with
  | zero => simp [natSum]
  | succ m ih => simp [natSum, ih, Int.add_mul]

theorem natSum_split_even_odd (f : Nat → Int) (k : Nat) :
    natSum f (2 * k) = natSum (fun q => f (2 * q) + f (2 * q + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, natSum, natSum, ih, natSum]
    omega

theorem walshSign_xor_mul (r t i j : Nat) :
    walshSign r t i * walshSign r t j =
    if xor (walshBit r t i) (walshBit r t j) then -1 else 1 := by
  unfold walshSign
  cases walshBit r t i <;> cases walshBit r t j <;> simp

theorem walshSign_succ_even (r q i j : Nat) :
    walshSign (r + 1) (2 * q) i * walshSign (r + 1) (2 * q) j =
    walshSign r q (i / 2) * walshSign r q (j / 2) := by
  rw [walshSign_xor_mul, walshSign_xor_mul]
  simp only [walshBit]
  have hdiv : (2 * q) / 2 = q := by omega
  have hmod : (2 * q) % 2 = 0 := by omega
  simp [hdiv, hmod]

theorem walshSign_succ_odd (r q i j : Nat) :
    walshSign (r + 1) (2 * q + 1) i * walshSign (r + 1) (2 * q + 1) j =
    (if xor (decide (i % 2 = 1)) (decide (j % 2 = 1)) then -1 else 1) *
      (walshSign r q (i / 2) * walshSign r q (j / 2)) := by
  rw [walshSign_xor_mul, walshSign_xor_mul]
  simp only [walshBit]
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]
  by_cases hi1 : i % 2 = 1 <;> by_cases hj1 : j % 2 = 1 <;>
    cases walshBit r q (i / 2) <;> cases walshBit r q (j / 2) <;> simp [hi1, hj1]

/-- General Sylvester Hadamard orthogonality for ALL `r : Nat` and `i, j < 2^r`. -/
theorem walsh_orthogonality (r i j : Nat) (hi : i < 2 ^ r) (hj : j < 2 ^ r) :
    natSum (fun t => walshSign r t i * walshSign r t j) (2 ^ r) =
    if i = j then (2 ^ r : Int) else 0 := by
  induction r generalizing i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp [natSum, walshSign, walshBit]
  | succ r ih =>
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, natSum_split_even_odd]
    have hhi : i / 2 < 2 ^ r := by omega
    have hhj : j / 2 < 2 ^ r := by omega
    by_cases hpar : i % 2 = j % 2
    · have hfx : xor (decide (i % 2 = 1)) (decide (j % 2 = 1)) = false := by
        have h1 : i % 2 = 0 ∨ i % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> simp [h1, ← hpar]
      have hterm : ∀ q,
          walshSign (r + 1) (2 * q) i * walshSign (r + 1) (2 * q) j +
          walshSign (r + 1) (2 * q + 1) i * walshSign (r + 1) (2 * q + 1) j =
          (walshSign r q (i / 2) * walshSign r q (j / 2)) * 2 := by
        intro q; rw [walshSign_succ_even, walshSign_succ_odd, hfx]; simp; omega
      have hsum : natSum (fun q =>
            walshSign (r + 1) (2 * q) i * walshSign (r + 1) (2 * q) j +
            walshSign (r + 1) (2 * q + 1) i * walshSign (r + 1) (2 * q + 1) j) (2 ^ r) =
          natSum (fun q => walshSign r q (i / 2) * walshSign r q (j / 2)) (2 ^ r) * 2 := by
        rw [← natSum_mul_const]; congr 1; funext q; exact hterm q
      rw [hsum, ih (i / 2) (j / 2) hhi hhj]
      by_cases hq : i / 2 = j / 2
      · have hij : i = j := by omega
        simp [hij]; omega
      · have hij : i ≠ j := by omega
        simp [hq, hij]
    · have htx : xor (decide (i % 2 = 1)) (decide (j % 2 = 1)) = true := by
        have h1 : i % 2 = 0 ∨ i % 2 = 1 := by omega
        have h2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hpar ⊢
      have hterm : ∀ q,
          walshSign (r + 1) (2 * q) i * walshSign (r + 1) (2 * q) j +
          walshSign (r + 1) (2 * q + 1) i * walshSign (r + 1) (2 * q + 1) j = 0 := by
        intro q; rw [walshSign_succ_even, walshSign_succ_odd, htx]
        simp [Int.add_right_neg]
      have hzero : ∀ m, natSum (fun _ => (0 : Int)) m = 0 := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [natSum, ihm]
      have hsum : natSum (fun q =>
            walshSign (r + 1) (2 * q) i * walshSign (r + 1) (2 * q) j +
            walshSign (r + 1) (2 * q + 1) i * walshSign (r + 1) (2 * q + 1) j) (2 ^ r) = 0 := by
        have heq : (fun q =>
            walshSign (r + 1) (2 * q) i * walshSign (r + 1) (2 * q) j +
            walshSign (r + 1) (2 * q + 1) i * walshSign (r + 1) (2 * q + 1) j) = (fun _ => 0) := by
          funext q; exact hterm q
        rw [heq, hzero]
      have hij : i ≠ j := by omega
      simp [hsum, hij]

/-- General cross-gauge cancellation for ANY `a <= 2^r` and ANY `a x a` matrix `C`. -/
theorem walsh_cross_gauge_cancel (r a : Nat) (ha : a ≤ 2 ^ r)
    (C : Fin a → Fin a → Int) (i j : Fin a) :
    natSum (fun t => walshSign r t i.val * C i j * walshSign r t j.val) (2 ^ r) =
    if i = j then (2 ^ r : Int) * C i j else 0 := by
  have heq : (fun t => walshSign r t i.val * C i j * walshSign r t j.val) =
      (fun t => (walshSign r t i.val * walshSign r t j.val) * C i j) := by
    funext t; ac_rfl
  rw [heq, natSum_mul_const, walsh_orthogonality r i.val j.val (by omega) (by omega)]
  by_cases hij : i = j
  · subst hij; simp
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hv]

def walshRow (r a : Nat) (t : Nat) : Fin a → Bool := fun j => walshBit r t j.val
def signedWalshRow (r a : Nat) (neg : Bool) (t : Nat) : Fin a → Bool :=
  fun j => xor neg (walshBit r t j.val)

/-- `-I_a` is never in `G_H` because column `0` of every Walsh row is `+1`. -/
theorem walsh_neg_one_not_in_GH (r a : Nat) (ha : 1 ≤ a) :
    ∀ t, walshRow r a t ≠ (fun _ : Fin a => true) := by
  intro t h
  have h0 := congrFun h ⟨0, ha⟩
  simp only [walshRow, walshBit_zero_right] at h0
  cases h0

/-- Exact injectivity of `(neg, t) in Bool x Fin (2^r) |-> signedWalshRow r a neg t`,
    proving `|<G_H, -I_a>| = 2 * m_H` constructively for all `2^{r-1} < a <= 2^r`. -/
theorem walsh_stabilizer_param_injective (r a : Nat)
    (hr : 1 ≤ r) (ha : 2 ^ (r - 1) < a)
    (neg1 neg2 : Bool) (t1 t2 : Fin (2 ^ r))
    (h : signedWalshRow r a neg1 t1.val = signedWalshRow r a neg2 t2.val) :
    neg1 = neg2 ∧ t1 = t2 := by
  have ha1 : 1 ≤ a := by
    have hp : 1 ≤ 2 ^ (r - 1) := pow2_pos_helper (r - 1)
    omega
  have h0 := congrFun h ⟨0, ha1⟩
  simp only [signedWalshRow, walshBit_zero_right, Bool.xor_false] at h0
  refine ⟨h0, Fin.ext ?_⟩
  apply walsh_restriction_injective r a t1.val t2.val hr ha t1.isLt t2.isLt
  intro j hj
  have hj_eq := congrFun h ⟨j, hj⟩
  simp only [signedWalshRow, h0] at hj_eq
  cases neg2 <;> simp_all

def isWalshStabilizer (r a : Nat) (sigma : Fin a → Bool) : Prop :=
  ∀ t, t < 2 ^ r → ∃ neg t', t' < 2 ^ r ∧
    (fun j => xor (sigma j) (walshBit r t j.val)) = signedWalshRow r a neg t'

theorem walshBit_row_xor_closed (r t1 t2 : Nat) (h1 : t1 < 2 ^ r) (h2 : t2 < 2 ^ r) :
    ∃ t3, t3 < 2 ^ r ∧ ∀ j, xor (walshBit r t1 j) (walshBit r t2 j) = walshBit r t3 j := by
  induction r generalizing t1 t2 with
  | zero => refine ⟨0, by omega, fun j => by simp [walshBit]⟩
  | succ r ih =>
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases ih (t1 / 2) (t2 / 2) (by omega) (by omega) with ⟨q3, hq3, hq_eq⟩
    let b3 := if xor (decide (t1 % 2 = 1)) (decide (t2 % 2 = 1)) then 1 else 0
    refine ⟨2 * q3 + b3, by dsimp [b3]; split <;> omega, fun j => ?_⟩
    simp only [walshBit]
    have hdiv : (2 * q3 + b3) / 2 = q3 := by dsimp [b3]; split <;> omega
    have hmod : (2 * q3 + b3) % 2 = b3 := by dsimp [b3]; split <;> omega
    rw [hdiv, hmod, ← hq_eq (j / 2)]
    dsimp [b3]
    have ht1p : t1 % 2 = 0 ∨ t1 % 2 = 1 := by omega
    have ht2p : t2 % 2 = 0 ∨ t2 % 2 = 1 := by omega
    have hjp : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases ht1p with ht1p | ht1p <;> rcases ht2p with ht2p | ht2p <;> rcases hjp with hjp | hjp <;>
      cases walshBit r (t1 / 2) (j / 2) <;> cases walshBit r (t2 / 2) (j / 2) <;>
      simp [ht1p, ht2p, hjp]

/-- Exact stabilizer characterization: `sigma` stabilizes `{{+-row_t : t < 2^r}}`
    iff `sigma in <G_H, -I_a>`. (Kummer-theory Galois descent over `F_p(S)` lies
    outside this module.) -/
theorem walsh_stabilizer_iff_mem_subgroup (r a : Nat) (_hr : 1 ≤ r) (sigma : Fin a → Bool) :
    isWalshStabilizer r a sigma ↔
    ∃ neg t, t < 2 ^ r ∧ sigma = signedWalshRow r a neg t := by
  constructor
  · intro hstab
    have h0pos : 0 < 2 ^ r := pow2_pos_helper r
    rcases hstab 0 h0pos with ⟨neg, t', ht', heq⟩
    refine ⟨neg, t', ht', ?_⟩
    funext j
    have hj := congrFun heq j
    simp only [walshBit_zero_left, Bool.xor_false] at hj
    exact hj
  · rintro ⟨neg, t0, ht0, rfl⟩ t ht
    rcases walshBit_row_xor_closed r t0 t ht0 ht with ⟨t3, ht3, hxor⟩
    refine ⟨neg, t3, ht3, ?_⟩
    funext j
    simp only [signedWalshRow]
    rw [Bool.xor_assoc, hxor j.val]

/-- Exact coset-index arithmetic for arbitrary `a >= 1` and dyadic `m_H | 2^{a-1}`. -/
theorem walsh_coset_index_exact (a mH : Nat) (ha : 1 ≤ a) (hdvd : mH ∣ 2 ^ (a - 1)) :
    (2 * mH) * (2 ^ (a - 1) / mH) = 2 ^ a := by
  rcases hdvd with ⟨q, hq⟩
  by_cases hm : mH = 0
  · subst hm
    exact absurd hq (by rw [Nat.zero_mul]; exact Nat.ne_of_gt (pow2_pos_helper (a - 1)))
  · have hdiv : 2 ^ (a - 1) / mH = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
    rw [hdiv]
    calc (2 * mH) * q = 2 * (mH * q) := Nat.mul_assoc 2 mH q
      _ = 2 * 2 ^ (a - 1) := by rw [← hq]
      _ = 2 ^ a := by
          have heq : a = (a - 1) + 1 := by omega
          conv => rhs; rw [heq]
          rw [Nat.pow_succ, Nat.mul_comm]

theorem two_mul_le_pow2_pred (a : Nat) (ha : 4 ≤ a) : 2 * a ≤ 2 ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => omega
        | succ m =>
          cases m with
          | zero => decide
          | succ m' =>
            have ihk := ih (by omega)
            change 2 * (m' + 5) ≤ 2 ^ (m' + 4)
            have h1 : 2 ^ (m' + 4) = 2 * 2 ^ (m' + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
            change 2 * (m' + 4) ≤ 2 ^ (m' + 3) at ihk
            rw [h1]; omega

/-- Full general-`a` dichotomy of the Sylvester Walsh-Hadamard radical-branch index
    for ALL `a >= 2` and `r >= 1` with `2^{r-1} < a <= 2^r`. -/
theorem walsh_branch_index_dichotomy (a r : Nat)
    (ha : 2 ≤ a) (hr : 1 ≤ r) (hlo : 2 ^ (r - 1) < a) (hhi : a ≤ 2 ^ r) :
    (2 ^ r ∣ 2 ^ (a - 1)) ∧
    (2 ^ (a - 1) / 2 ^ r = 1 ↔ a = 2 ∨ a = 3) ∧
    (4 ≤ a → 2 ≤ 2 ^ (a - 1) / 2 ^ r) := by
  have hpow_le : ∀ x y, x ≤ y → 2 ^ x ≤ 2 ^ y := by
    intro x y hxy
    have hk : y = x + (y - x) := by omega
    rw [hk, Nat.pow_add]
    have hp : 1 ≤ 2 ^ (y - x) := pow2_pos_helper (y - x)
    calc 2 ^ x = 2 ^ x * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ x * 2 ^ (y - x) := Nat.mul_le_mul_left _ hp
  have hpow_lt_imp : ∀ x y, 2 ^ x < 2 ^ y → x < y := by
    intro x y hlt
    by_cases hxy : x < y
    · exact hxy
    · have := hpow_le y x (by omega); omega
  have hge4_r : 4 ≤ a → r + 1 ≤ a - 1 := by
    intro h4
    have h1 : 2 ^ r < 2 * a := by
      have hp : 2 ^ r = 2 * 2 ^ (r - 1) := by
        have heq : r = (r - 1) + 1 := by omega
        conv => lhs; rw [heq]
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]; omega
    have hlt := hpow_lt_imp r (a - 1) (Nat.lt_of_lt_of_le h1 (two_mul_le_pow2_pred a h4))
    omega
  have hr_eq_2 : a = 2 → r = 1 := by
    intro h2; subst h2
    by_cases h : r ≤ 1
    · omega
    · have := hpow_le 1 (r - 1) (by omega); omega
  have hr_eq_3 : a = 3 → r = 2 := by
    intro h3; subst h3
    by_cases h1 : r ≤ 1
    · have hr1 : r = 1 := by omega
      subst hr1; omega
    · by_cases h2' : r = 2
      · exact h2'
      · have := hpow_le 2 (r - 1) (by omega); omega
  have hdvd : 2 ^ r ∣ 2 ^ (a - 1) := by
    by_cases h2 : a = 2
    · have := hr_eq_2 h2; subst h2; subst this; exact ⟨1, by simp⟩
    · by_cases h3 : a = 3
      · have := hr_eq_3 h3; subst h3; subst this; exact ⟨1, by simp⟩
      · have hre := hge4_r (by omega)
        refine ⟨2 ^ (a - 1 - r), ?_⟩
        rw [← Nat.pow_add]; congr 1; omega
  have hge4_idx : 4 ≤ a → 2 ≤ 2 ^ (a - 1) / 2 ^ r := by
    intro h4
    have hre := hge4_r h4
    have heq : 2 ^ (a - 1) = 2 ^ r * 2 ^ (a - 1 - r) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ r := pow2_pos_helper r
    rw [heq, Nat.mul_div_cancel_left _ hpos]
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (a - 1 - r) := hpow_le 1 (a - 1 - r) (by omega)
  refine ⟨hdvd, ?_, hge4_idx⟩
  constructor
  · intro hidx
    by_cases h23 : a = 2 ∨ a = 3
    · exact h23
    · have := hge4_idx (by omega); omega
  · intro h23
    rcases h23 with h2 | h3
    · have := hr_eq_2 h2; subst h2; subst this; simp
    · have := hr_eq_3 h3; subst h3; subst this; simp

/-- Exact dyadic branch-index exponent formula for all `r <= a - 1`
    (instantiating `a = 31, r = 5` gives `m_H = 32` and `2^30 / 2^5 = 2^25`). -/
theorem walsh_branch_exact_pow2 (a r : Nat) (h : r ≤ a - 1) :
    2 ^ (a - 1) / 2 ^ r = 2 ^ (a - 1 - r) := by
  have heq : a - 1 = r + (a - 1 - r) := by omega
  conv => lhs; arg 1; rw [heq]
  rw [Nat.pow_add, Nat.mul_div_cancel_left _ (pow2_pos_helper r)]

-- ============================================================================
-- Section 2: Cocycle Rigidity (prop:rank-vs-degree) & Target Independence (prop:q-indep)
-- ============================================================================

def sym2Count : Nat → Nat
  | 0 => 0
  | r + 1 => sym2Count r + (r + 1)

theorem two_mul_sym2Count (r : Nat) : 2 * sym2Count r = r * (r + 1) := by
  induction r with
  | zero => simp [sym2Count]
  | succ k ih =>
    simp only [sym2Count, Nat.mul_add]
    rw [ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

def stdBasis {R : Type u} (CR : CommRing R) {r : Nat} (i : Fin r) : Fin r → R :=
  fun k => if k = i then CR.one else CR.zero

def rank1Mat {R : Type u} (CR : CommRing R) {r : Nat} (u : Fin r → R) : Fin r → Fin r → R :=
  fun i j => CR.mul (u i) (u j)

def IsSym {R : Type u} {r : Nat} (M : Fin r → Fin r → R) : Prop :=
  ∀ i j, M i j = M j i

def quadForm {R : Type u} (CR : CommRing R) {r : Nat}
    (A : Fin r → Fin r → R) (m : Fin r → R) : R :=
  CR.finSum (fun i => CR.finSum (fun j => CR.mul (CR.mul (m i) (A i j)) (m j)))

theorem quadForm_stdBasis {R : Type u} (CR : CommRing R) {r : Nat}
    (A : Fin r → Fin r → R) (i : Fin r) :
    quadForm CR A (stdBasis CR i) = A i i := by
  unfold quadForm
  rw [CR.finSum_single i]
  · rw [CR.finSum_single i]
    · simp [stdBasis, CR.one_mul, CR.mul_one]
    · intro j hj; simp [stdBasis, hj, CR.mul_zero]
  · intro i' hi'
    simp only [stdBasis, hi', ↓reduceIte, CR.zero_mul, CR.finSum_zero]

/-- Exact cocycle equivalence: a symmetric matrix `A` with `m^T A m = 0` for all `m`
    vanishes identically (assuming `2` is not a zero divisor). -/
theorem sym_eq_zero_of_quadForm_zero {R : Type u} (CR : CommRing R) {r : Nat}
    (h2free : ∀ x : R, CR.add x x = CR.zero → x = CR.zero)
    (A : Fin r → Fin r → R) (hsym : IsSym A)
    (hz : ∀ m : Fin r → R, quadForm CR A m = CR.zero) :
    ∀ i j, A i j = CR.zero := by
  have hdiag : ∀ i, A i i = CR.zero := fun i => by
    rw [← quadForm_stdBasis CR A i]; exact hz (stdBasis CR i)
  intro i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · let m : Fin r → R := fun k => CR.add (stdBasis CR i k) (stdBasis CR j k)
    have hm_zero : quadForm CR A m = CR.zero := hz m
    have hval : quadForm CR A m = CR.add (A i j) (A i j) := by
      unfold quadForm
      have hrow : (fun a => CR.finSum (fun b => CR.mul (CR.mul (m a) (A a b)) (m b))) =
          (fun a => CR.mul (m a) (CR.add (A a i) (A a j))) := by
        funext a
        have hswap : (fun b => CR.mul (CR.mul (m a) (A a b)) (m b)) =
            (fun b => CR.mul (m a) (CR.mul (A a b) (m b))) := by
          funext b; exact CR.mul_assoc _ _ _
        rw [hswap, ← CR.finSum_mul_left]
        congr 1
        have hexp : (fun b => CR.mul (A a b) (m b)) =
            (fun b => CR.add (CR.mul (A a b) (stdBasis CR i b)) (CR.mul (A a b) (stdBasis CR j b))) := by
          funext b; exact CR.left_distrib _ _ _
        rw [hexp, CR.finSum_add]
        congr 1
        · rw [CR.finSum_single i]
          · simp [stdBasis, CR.mul_one]
          · intro b hb; simp [stdBasis, hb, CR.mul_zero]
        · rw [CR.finSum_single j]
          · simp [stdBasis, CR.mul_one]
          · intro b hb; simp [stdBasis, hb, CR.mul_zero]
      rw [hrow]
      have hexp2 : (fun a => CR.mul (m a) (CR.add (A a i) (A a j))) =
          (fun a => CR.add (CR.mul (stdBasis CR i a) (CR.add (A a i) (A a j)))
                           (CR.mul (stdBasis CR j a) (CR.add (A a i) (A a j)))) := by
        funext a; exact CR.right_distrib _ _ _
      rw [hexp2, CR.finSum_add]
      have h1 : CR.finSum (fun a => CR.mul (stdBasis CR i a) (CR.add (A a i) (A a j))) =
          CR.add (A i i) (A i j) := by
        rw [CR.finSum_single i]
        · simp [stdBasis, CR.one_mul]
        · intro a ha; simp [stdBasis, ha, CR.zero_mul]
      have h2 : CR.finSum (fun a => CR.mul (stdBasis CR j a) (CR.add (A a i) (A a j))) =
          CR.add (A j i) (A j j) := by
        rw [CR.finSum_single j]
        · simp [stdBasis, CR.one_mul]
        · intro a ha; simp [stdBasis, ha, CR.zero_mul]
      rw [h1, h2, hdiag i, hdiag j, CR.zero_add, CR.add_zero, hsym j i]
    rw [hval] at hm_zero
    exact h2free (A i j) hm_zero

/-- Minimal vector-space interface over an arbitrary `Field K`. -/
structure KVec (K V : Type u) where
  F : Field K
  zero : V
  add : V → V → V
  neg : V → V
  smul : K → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul F.one x = x
  zero_smul : ∀ x, smul F.zero x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (F.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (F.mul a b) x = smul a (smul b x)

namespace KVec

variable {K V : Type u} (VS : KVec K V)

theorem add_zero (x : V) : VS.add x VS.zero = x := by rw [VS.add_comm, VS.zero_add]
theorem add_neg_cancel (x : V) : VS.add x (VS.neg x) = VS.zero := by
  rw [VS.add_comm, VS.neg_add_cancel]

theorem smul_zero (a : K) : VS.smul a VS.zero = VS.zero := by
  calc VS.smul a VS.zero = VS.smul a (VS.smul VS.F.zero VS.zero) := by rw [VS.zero_smul]
    _ = VS.smul (VS.F.mul a VS.F.zero) VS.zero := (VS.mul_smul _ _ _).symm
    _ = VS.zero := by rw [VS.F.toCommRing.mul_zero, VS.zero_smul]

theorem neg_eq_neg_one_smul (x : V) : VS.neg x = VS.smul (VS.F.neg VS.F.one) x := by
  have h : VS.add x (VS.smul (VS.F.neg VS.F.one) x) = VS.zero := by
    calc VS.add x (VS.smul (VS.F.neg VS.F.one) x)
        = VS.add (VS.smul VS.F.one x) (VS.smul (VS.F.neg VS.F.one) x) := by rw [VS.one_smul]
      _ = VS.smul (VS.F.add VS.F.one (VS.F.neg VS.F.one)) x := (VS.add_smul _ _ _).symm
      _ = VS.zero := by rw [VS.F.toCommRing.add_neg_cancel, VS.zero_smul]
  have h1 := congrArg (VS.add (VS.neg x)) h
  rw [← VS.add_assoc, VS.neg_add_cancel, VS.zero_add, VS.add_zero] at h1
  exact h1.symm

theorem neg_smul (a : K) (x : V) : VS.neg (VS.smul a x) = VS.smul (VS.F.neg a) x := by
  rw [VS.neg_eq_neg_one_smul, ← VS.mul_smul, VS.F.toCommRing.neg_mul, VS.F.one_mul]

def lc (VS : KVec K V) : List K → List V → V
  | _, [] => VS.zero
  | [], _ => VS.zero
  | c :: cs, v :: vs => VS.add (VS.smul c v) (lc VS cs vs)

def span (L : List V) (x : V) : Prop :=
  ∃ cs : List K, cs.length = L.length ∧ VS.lc cs L = x

def indep (S : List V) : Prop :=
  ∀ cs : List K, cs.length = S.length → VS.lc cs S = VS.zero → ∀ c ∈ cs, c = VS.F.zero

theorem lc_zeros (L : List V) : VS.lc (L.map (fun _ => VS.F.zero)) L = VS.zero := by
  induction L with
  | nil => rfl
  | cons v vs ih => simp [lc, VS.zero_smul, VS.zero_add, ih]

theorem lc_append (c1 c2 : List K) (v1 v2 : List V) (h1 : c1.length = v1.length) :
    VS.lc (c1 ++ c2) (v1 ++ v2) = VS.add (VS.lc c1 v1) (VS.lc c2 v2) := by
  induction c1 generalizing v1 with
  | nil =>
    cases v1 with
    | nil => change VS.lc c2 v2 = VS.add VS.zero (VS.lc c2 v2); exact (VS.zero_add _).symm
    | cons _ _ => cases h1
  | cons c cs ih =>
    cases v1 with
    | nil => cases h1
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h1
      simp only [List.cons_append, lc, ih vs h1, VS.add_assoc]

theorem lc_smul (a : K) (cs : List K) (vs : List V) :
    VS.smul a (VS.lc cs vs) = VS.lc (cs.map (VS.F.mul a)) vs := by
  induction cs generalizing vs with
  | nil => cases vs <;> simp [lc, VS.smul_zero]
  | cons c cs ih =>
    cases vs with
    | nil => simp [lc, VS.smul_zero]
    | cons v vs => simp only [lc, List.map_cons, VS.smul_add, VS.mul_smul, ih]

theorem lc_neg (cs : List K) (vs : List V) :
    VS.neg (VS.lc cs vs) = VS.lc (cs.map VS.F.neg) vs := by
  have h := VS.lc_smul (VS.F.neg VS.F.one) cs vs
  rw [← VS.neg_eq_neg_one_smul] at h
  rw [h]
  congr 1
  congr 1; funext c
  rw [VS.F.toCommRing.neg_mul, VS.F.one_mul]

theorem lc_add_same (c1 c2 : List K) (vs : List V)
    (h1 : c1.length = vs.length) (h2 : c2.length = vs.length) :
    VS.add (VS.lc c1 vs) (VS.lc c2 vs) = VS.lc (List.zipWith VS.F.add c1 c2) vs := by
  induction vs generalizing c1 c2 with
  | nil => simp [lc, VS.zero_add]
  | cons v vs ih =>
    cases c1 with
    | nil => cases h1
    | cons a as =>
      cases c2 with
      | nil => cases h2
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        simp only [lc, List.zipWith_cons_cons, VS.add_smul, ← ih as bs h1 h2]
        calc VS.add (VS.add (VS.smul a v) (VS.lc as vs)) (VS.add (VS.smul b v) (VS.lc bs vs))
            = VS.add (VS.smul a v) (VS.add (VS.lc as vs) (VS.add (VS.smul b v) (VS.lc bs vs))) :=
              VS.add_assoc _ _ _
          _ = VS.add (VS.smul a v) (VS.add (VS.smul b v) (VS.add (VS.lc as vs) (VS.lc bs vs))) := by
              congr 1; rw [← VS.add_assoc (VS.lc as vs), VS.add_comm (VS.lc as vs), VS.add_assoc]
          _ = VS.add (VS.add (VS.smul a v) (VS.smul b v)) (VS.add (VS.lc as vs) (VS.lc bs vs)) :=
              (VS.add_assoc _ _ _).symm

theorem span_zero (L : List V) : VS.span L VS.zero :=
  ⟨L.map (fun _ => VS.F.zero), by simp, VS.lc_zeros L⟩

theorem span_cons_of_span {x : V} {L : List V} (h : VS.span L x) (y : V) :
    VS.span (y :: L) x := by
  rcases h with ⟨cs, hl, he⟩
  exact ⟨VS.F.zero :: cs, by simp [hl], by simp [lc, VS.zero_smul, VS.zero_add, he]⟩

theorem span_head (x : V) (L : List V) : VS.span (x :: L) x :=
  ⟨VS.F.one :: L.map (fun _ => VS.F.zero), by simp,
    by simp [lc, VS.one_smul, VS.lc_zeros, VS.add_zero]⟩

theorem span_of_mem {x : V} {L : List V} (h : x ∈ L) : VS.span L x := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => exact VS.span_head x ys
    | tail _ h' => exact VS.span_cons_of_span (ih h') y

theorem span_add {L : List V} {u v : V} (hu : VS.span L u) (hv : VS.span L v) :
    VS.span L (VS.add u v) := by
  rcases hu with ⟨c1, hl1, he1⟩
  rcases hv with ⟨c2, hl2, he2⟩
  exact ⟨List.zipWith VS.F.add c1 c2, by simp [List.length_zipWith, hl1, hl2],
    by rw [← VS.lc_add_same c1 c2 L hl1 hl2, he1, he2]⟩

theorem span_smul {L : List V} (a : K) {u : V} (hu : VS.span L u) :
    VS.span L (VS.smul a u) := by
  rcases hu with ⟨cs, hl, he⟩
  exact ⟨cs.map (VS.F.mul a), by simp [hl], by rw [← VS.lc_smul, he]⟩

theorem span_neg {L : List V} {u : V} (hu : VS.span L u) :
    VS.span L (VS.neg u) := by
  rw [VS.neg_eq_neg_one_smul]; exact VS.span_smul _ hu

theorem span_trans {A B : List V} {x : V} (hAB : ∀ a ∈ A, VS.span B a) (hx : VS.span A x) :
    VS.span B x := by
  rcases hx with ⟨cs, hlen, heq⟩
  rw [← heq]
  have hlc_in : ∀ (A0 : List V) (cs0 : List K), (∀ a ∈ A0, VS.span B a) →
      cs0.length = A0.length → VS.span B (VS.lc cs0 A0) := by
    intro A0; induction A0 with
    | nil => intro cs0 _ _; simp [lc, VS.span_zero]
    | cons a as ih =>
      intro cs0 hA0 hl0; cases cs0 with
      | nil => cases hl0
      | cons c cs' =>
        simp only [List.length_cons, Nat.succ.injEq] at hl0
        simp only [lc]
        exact VS.span_add (VS.span_smul c (hA0 a (List.mem_cons_self ..)))
          (ih cs' (fun b hb => hA0 b (List.mem_cons_of_mem _ hb)) hl0)
  exact hlc_in A cs hAB hlen

/-- Structural pivot extraction: given a linear combination with at least one
    nonzero coefficient, isolate that term and move it to the head. -/
theorem extract_nonzero (decEq : (a b : K) → Decidable (a = b))
    (cs : List K) (vs : List V) (hlen : cs.length = vs.length)
    (hnz : ∃ c ∈ cs, c ≠ VS.F.zero) :
    ∃ (p : V) (P' : List V) (cp : K) (cs' : List K),
      vs.Perm (p :: P') ∧ cs'.length = P'.length ∧ cp ≠ VS.F.zero ∧
      VS.lc cs vs = VS.add (VS.smul cp p) (VS.lc cs' P') := by
  induction vs generalizing cs with
  | nil =>
    cases cs with
    | nil => rcases hnz with ⟨_, hm, _⟩; cases hm
    | cons _ _ => cases hlen
  | cons v rest ih =>
    cases cs with
    | nil => cases hlen
    | cons c crest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases decEq c VS.F.zero with
      | isFalse hc =>
        exact ⟨v, rest, c, crest, List.Perm.refl _, hlen, hc, rfl⟩
      | isTrue hc =>
        subst hc
        have hnz' : ∃ d ∈ crest, d ≠ VS.F.zero := by
          rcases hnz with ⟨d, hd, hdn⟩
          cases hd with
          | head => exact absurd rfl hdn
          | tail _ hdt => exact ⟨d, hdt, hdn⟩
        rcases ih crest hlen hnz' with ⟨p, P', cp, cs', hperm, hclen, hcp, heq⟩
        refine ⟨p, v :: P', cp, VS.F.zero :: cs', ?_, by simp [hclen], hcp, ?_⟩
        · exact (hperm.cons v).trans (List.Perm.swap p v P')
        · simp only [lc, VS.zero_smul, VS.zero_add, heq]

/-- Constructive Steinitz exchange core: if `A` is linearly independent and
    `A subset span(B)`, then `A` extends by `P` to span `B` with `|A| + |P| = |B|`. -/
theorem steinitz_core (decEq : (a b : K) → Decidable (a = b))
    (A B : List V) (hspan : ∀ a ∈ A, VS.span B a) (hind : VS.indep A) :
    ∃ P : List V, (∀ b ∈ B, VS.span (A ++ P) b) ∧ A.length + P.length = B.length := by
  induction A with
  | nil => exact ⟨B, fun b hb => VS.span_of_mem hb, by simp⟩
  | cons a A' ih =>
    have hspan' : ∀ x ∈ A', VS.span B x := fun x hx => hspan x (List.mem_cons_of_mem _ hx)
    have hind' : VS.indep A' := by
      intro cs hl he c hc
      have h0 := hind (VS.F.zero :: cs) (by simp [hl]) (by simp [lc, VS.zero_smul, VS.zero_add, he])
      exact h0 c (List.mem_cons_of_mem _ hc)
    rcases ih hspan' hind' with ⟨P, hPspan, hlen⟩
    have ha_in_B : VS.span B a := hspan a (List.mem_cons_self ..)
    have ha_in_AP : VS.span (A' ++ P) a := VS.span_trans hPspan ha_in_B
    rcases ha_in_AP with ⟨cs, hclen, hceq⟩
    let cA := cs.take A'.length
    let cP := cs.drop A'.length
    have hlenA : cA.length = A'.length := by simp [cA, hclen, List.length_take]
    have hlenP : cP.length = P.length := by simp [cP, hclen, List.length_drop, List.length_append]
    have hlc_split : VS.add (VS.lc cA A') (VS.lc cP P) = a := by
      rw [← VS.lc_append cA cP A' P hlenA, List.take_append_drop, hceq]
    have hcP_nz : ∃ c ∈ cP, c ≠ VS.F.zero := by
      -- Constructively scan `cP` using `decEq`
      have hscan : ∀ l : List K, (∃ c ∈ l, c ≠ VS.F.zero) ∨ (∀ c ∈ l, c = VS.F.zero) := by
        intro l; induction l with
        | nil => right; intro _ h; cases h
        | cons x xs ihx =>
          cases decEq x VS.F.zero with
          | isFalse hx => left; exact ⟨x, List.mem_cons_self .., hx⟩
          | isTrue hx =>
            rcases ihx with ⟨d, hd, hdn⟩ | hall
            · left; exact ⟨d, List.mem_cons_of_mem _ hd, hdn⟩
            · right; intro d hd
              cases hd with | head => exact hx | tail _ hdt => exact hall d hdt
      rcases hscan cP with hpos | hall
      · exact hpos
      · have hPzero : VS.lc cP P = VS.zero := by
          have hzero_list : ∀ (cs0 : List K) (ps0 : List V),
              cs0.length = ps0.length → (∀ d ∈ cs0, d = VS.F.zero) →
              VS.lc cs0 ps0 = VS.zero := by
            intro cs0; induction cs0 with
            | nil => intro ps0 _ _; cases ps0 <;> rfl
            | cons x xs ihx =>
              intro ps0 hl ha0; cases ps0 with
              | nil => cases hl
              | cons p ps =>
                simp only [List.length_cons, Nat.succ.injEq] at hl
                simp only [lc, ha0 x (List.mem_cons_self ..), VS.zero_smul, VS.zero_add]
                exact ihx ps hl (fun d hd => ha0 d (List.mem_cons_of_mem _ hd))
          exact hzero_list cP P hlenP hall
        rw [hPzero, VS.add_zero] at hlc_split
        have hrel : VS.lc (VS.F.one :: cA.map VS.F.neg) (a :: A') = VS.zero := by
          simp only [lc, VS.one_smul, ← VS.lc_neg, hlc_split, VS.add_neg_cancel]
        have h1zero := hind (VS.F.one :: cA.map VS.F.neg) (by simp [hlenA]) hrel
          VS.F.one (List.mem_cons_self ..)
        exact absurd h1zero VS.F.one_ne_zero
    rcases VS.extract_nonzero decEq cP P hlenP hcP_nz with
      ⟨p, P', cp, cs', hperm, hcs'len, hcp, hPeval⟩
    have hp_len : P'.length + 1 = P.length := by
      have := hperm.length_eq; simp at this; omega
    have hNewLen : (a :: A').length + P'.length = B.length := by
      simp only [List.length_cons]; omega
    refine ⟨P', ?_, hNewLen⟩
    have hp_in_new : VS.span ((a :: A') ++ P') p := by
      have ha_sp : VS.span ((a :: A') ++ P') a := VS.span_of_mem (List.mem_cons_self ..)
      have hcA_sp : VS.span ((a :: A') ++ P') (VS.lc cA A') := by
        refine VS.span_trans (A := A') ?_ ⟨cA, hlenA, rfl⟩
        intro x hx
        exact VS.span_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have hcs'_sp : VS.span ((a :: A') ++ P') (VS.lc cs' P') := by
        refine VS.span_trans (A := P') ?_ ⟨cs', hcs'len, rfl⟩
        intro x hx
        exact VS.span_of_mem (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      have hcp_eq : VS.smul cp p = VS.add a (VS.add (VS.neg (VS.lc cA A')) (VS.neg (VS.lc cs' P'))) := by
        rw [hPeval] at hlc_split
        have h1 : VS.add (VS.smul cp p) (VS.add (VS.lc cA A') (VS.lc cs' P')) = a := by
          have hswap : VS.add (VS.smul cp p) (VS.add (VS.lc cA A') (VS.lc cs' P')) =
              VS.add (VS.lc cA A') (VS.add (VS.smul cp p) (VS.lc cs' P')) := by
            rw [← VS.add_assoc, VS.add_comm (VS.smul cp p), VS.add_assoc]
          exact hswap.trans hlc_split
        have h2 := congrArg (fun z => VS.add z (VS.add (VS.neg (VS.lc cA A')) (VS.neg (VS.lc cs' P')))) h1
        rw [← h2, VS.add_assoc]
        have hcancel : VS.add (VS.add (VS.lc cA A') (VS.lc cs' P'))
            (VS.add (VS.neg (VS.lc cA A')) (VS.neg (VS.lc cs' P'))) = VS.zero := by
          calc VS.add (VS.add (VS.lc cA A') (VS.lc cs' P'))
                (VS.add (VS.neg (VS.lc cA A')) (VS.neg (VS.lc cs' P')))
              = VS.add (VS.lc cA A') (VS.add (VS.lc cs' P')
                  (VS.add (VS.neg (VS.lc cA A')) (VS.neg (VS.lc cs' P')))) := VS.add_assoc _ _ _
            _ = VS.add (VS.lc cA A') (VS.add (VS.neg (VS.lc cA A'))
                  (VS.add (VS.lc cs' P') (VS.neg (VS.lc cs' P')))) := by
                congr 1; rw [← VS.add_assoc (VS.lc cs' P'), VS.add_comm (VS.lc cs' P'), VS.add_assoc]
            _ = VS.add (VS.add (VS.lc cA A') (VS.neg (VS.lc cA A')))
                  (VS.add (VS.lc cs' P') (VS.neg (VS.lc cs' P'))) := (VS.add_assoc _ _ _).symm
            _ = VS.zero := by rw [VS.add_neg_cancel, VS.add_neg_cancel, VS.zero_add]
        rw [hcancel, VS.add_zero]
      have hsm_sp : VS.span ((a :: A') ++ P') (VS.smul cp p) := by
        rw [hcp_eq]
        exact VS.span_add ha_sp (VS.span_add (VS.span_neg hcA_sp) (VS.span_neg hcs'_sp))
      have hinv := VS.span_smul (VS.F.inv cp) hsm_sp
      have hcpinv : VS.F.mul (VS.F.inv cp) cp = VS.F.one := by
        rw [VS.F.mul_comm]; exact VS.F.mul_inv_cancel cp hcp
      rw [← VS.mul_smul, hcpinv, VS.one_smul] at hinv
      exact hinv
    intro b hb
    apply VS.span_trans (A := A' ++ P) _ (hPspan b hb)
    intro w hw
    rcases List.mem_append.mp hw with hwA | hwP
    · exact VS.span_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hwA))
    · have hw' : w ∈ p :: P' := hperm.subset hwP
      cases hw' with
      | head => exact hp_in_new
      | tail _ hwP' => exact VS.span_of_mem (List.mem_cons_of_mem _ (List.mem_append_right _ hwP'))

/-- Dimension lower bound over any `Field K`: `|A| <= |B|` whenever `A` is
    linearly independent and contained in `span(B)`. -/
theorem steinitz_length_le (decEq : (a b : K) → Decidable (a = b))
    (A B : List V) (hind : VS.indep A) (hspan : ∀ a ∈ A, VS.span B a) :
    A.length ≤ B.length := by
  rcases VS.steinitz_core decEq A B hspan hind with ⟨P, _, hlen⟩
  omega

end KVec

/-- Function-space `KVec` on `r x r` matrices over any `Field K`. -/
def matKVec {K : Type u} (KF : Field K) (r : Nat) : KVec K (Fin r → Fin r → K) where
  F := KF
  zero := fun _ _ => KF.zero
  add := fun A B i j => KF.add (A i j) (B i j)
  neg := fun A i j => KF.neg (A i j)
  smul := fun c A i j => KF.mul c (A i j)
  add_assoc := fun A B C => by funext i j; exact KF.add_assoc _ _ _
  add_comm := fun A B => by funext i j; exact KF.add_comm _ _
  zero_add := fun A => by funext i j; exact KF.zero_add _
  neg_add_cancel := fun A => by funext i j; exact KF.neg_add_cancel _
  one_smul := fun A => by funext i j; exact KF.one_mul _
  zero_smul := fun A => by funext i j; exact KF.toCommRing.zero_mul _
  smul_add := fun c A B => by funext i j; exact KF.left_distrib _ _ _
  add_smul := fun a b A => by funext i j; exact KF.toCommRing.right_distrib _ _ _
  mul_smul := fun a b A => by funext i j; exact KF.mul_assoc _ _ _

/-- Elementary symmetric basis matrix `E_{ij} + E_{ji}` (or `E_{ii}` when `i = j`). -/
def elemSym {K : Type u} (KF : Field K) {r : Nat} (p : Fin r × Fin r) : Fin r → Fin r → K :=
  fun a b => if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then KF.one else KF.zero

def upperPairs (r : Nat) : List (Fin r × Fin r) :=
  (List.finRange r).flatMap (fun i =>
    ((List.finRange r).filter (fun j => decide (i.val ≤ j.val))).map (fun j => (i, j)))

theorem upperPairs_mem_iff {r : Nat} (p : Fin r × Fin r) :
    p ∈ upperPairs r ↔ p.1.val ≤ p.2.val := by
  simp only [upperPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨i, j, hij, heq⟩; rw [← heq]; exact hij
  · intro h; exact ⟨p.1, p.2, h, rfl⟩

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj
    · generalize List.finRange k = xs at ih ⊢
      induction xs with
      | nil => exact List.nodup_nil
      | cons x xs ihx =>
        rcases List.nodup_cons.mp ih with ⟨hx, hxs⟩
        refine List.nodup_cons.mpr ⟨?_, ihx hxs⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        exact hx ((Fin.succ_inj.mp heq) ▸ hy)

theorem upperPairs_nodup (r : Nat) : (upperPairs r).Nodup := by
  have hnodup_flat : ∀ (xs : List (Fin r)), xs.Nodup →
      (xs.flatMap (fun i =>
        ((List.finRange r).filter (fun j => decide (i.val ≤ j.val))).map (fun j => (i, j)))).Nodup := by
    intro xs hxs
    induction xs with
    | nil => exact List.nodup_nil
    | cons i is ih =>
      rcases List.nodup_cons.mp hxs with ⟨hni, his⟩
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih his, ?_⟩
      · have hfilt : ((List.finRange r).filter (fun j => decide (i.val ≤ j.val))).Nodup :=
          (finRange_nodup r).filter _
        clear hni his ih
        have hmap_nd : ∀ ys : List (Fin r), ys.Nodup → (ys.map (fun j => (i, j))).Nodup := by
          intro ys; induction ys with
          | nil => intro _; exact List.nodup_nil
          | cons j js ihj =>
            intro hy
            rcases List.nodup_cons.mp hy with ⟨hnj, hjs⟩
            refine List.nodup_cons.mpr ⟨?_, ihj hjs⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨j', hj', heq⟩
            have hsnd : j' = j := congrArg Prod.snd heq; rw [hsnd] at hj'; exact hnj hj'
        exact hmap_nd _ hfilt
      · intro p hp1 q hp2 hpq
        subst hpq
        rcases List.mem_map.mp hp1 with ⟨j1, _, h1⟩
        rcases List.mem_flatMap.mp hp2 with ⟨i2, hi2, h2⟩
        rcases List.mem_map.mp h2 with ⟨j2, _, h3⟩
        have : i = i2 := by
          have := congrArg Prod.fst (h1.trans h3.symm)
          exact this
        exact hni (this ▸ hi2)
  exact hnodup_flat (List.finRange r) (finRange_nodup r)

theorem upperPairs_length_mul_two (r : Nat) : 2 * (upperPairs r).length = r * (r + 1) := by
  have hrow_len : ∀ i : Fin r,
      ((List.finRange r).filter (fun j => decide (i.val ≤ j.val))).length = r - i.val := by
    intro i

    have hcnt : ∀ m k, ((List.finRange m).filter (fun a => decide (k ≤ a.val))).length = m - k := by
      intro m
      induction m with
      | zero => intro k; simp
      | succ m' ihm =>
        intro k
        cases k with
        | zero => simp only [Nat.zero_le, decide_true, Nat.sub_zero]; rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
        | succ k' =>
          rw [List.finRange_succ]
          simp only [List.filter_cons, Fin.val_zero, show ¬(k' + 1 ≤ 0) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_map, List.length_map]
          have heq : ((fun a : Fin (m' + 1) => decide (k' + 1 ≤ a.val)) ∘ Fin.succ) =
              (fun a : Fin m' => decide (k' ≤ a.val)) := by
            funext a; simp only [Function.comp_apply, Fin.val_succ]
            congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
          rw [heq, ihm k']; omega
    exact hcnt r i.val
  have hlen_sum : ∀ (xs : List (Fin r)),
      (xs.flatMap (fun i =>
        ((List.finRange r).filter (fun j => decide (i.val ≤ j.val))).map (fun j => (i, j)))).length =
      (xs.map (fun i => r - i.val)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons i is ih => simp [ih, hrow_len i]
  have hsum_tri : ∀ m, 2 * (((List.finRange m).map (fun i => m - i.val)).sum) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ihm =>
      rw [List.finRange_succ]
      simp only [List.map_cons, Fin.val_zero, Nat.sub_zero, List.sum_cons, List.map_map]
      have heq : ((fun i : Fin (m' + 1) => m' + 1 - i.val) ∘ Fin.succ) =
          (fun i : Fin m' => m' - i.val) := by
        funext i; simp only [Function.comp_apply, Fin.val_succ]; omega
      rw [heq, Nat.mul_add, ihm]
      have h1 : 2 * (m' + 1) + m' * (m' + 1) = (m' + 1) * (m' + 2) := by
        rw [Nat.mul_comm 2 (m' + 1), Nat.mul_comm m' (m' + 1), ← Nat.mul_add]
        congr 1; omega
      exact h1
  rw [upperPairs, hlen_sum, hsum_tri]

/-- Deck-transformation cocycle rigidity (`prop:rank-vs-degree`, general `r : Nat`!):
    over ANY `Field K` (with decidable equality) and ANY library `C : List (Fin r -> K)`,
    if every rank-1 symmetric matrix `u u^T` for `u in {e_i} union {e_i + e_j}` lies in
    `span_K { c c^T | c in C }`, then `r * (r + 1) <= 2 * C.length`, i.e.,
    `R_theta >= binom(r + 1, 2)`. -/
theorem rank_vs_degree_cocycle_rigidity {K : Type u} (KF : Field K)
    (decEq : (a b : K) → Decidable (a = b))
    (r : Nat) (C : List (Fin r → K))
    (hspan_all : ∀ u : Fin r → K,
      (matKVec KF r).span (C.map (rank1Mat KF.toCommRing)) (rank1Mat KF.toCommRing u)) :
    r * (r + 1) ≤ 2 * C.length := by
  let VS := matKVec KF r
  let L := C.map (rank1Mat KF.toCommRing)
  let S := (upperPairs r).map (elemSym KF)
  have hS_span : ∀ M ∈ S, VS.span L M := by
    intro M hM
    rcases List.mem_map.mp hM with ⟨⟨i, j⟩, hp, rfl⟩
    by_cases hij : i = j
    · subst hij
      have heq : elemSym KF (i, i) = rank1Mat KF.toCommRing (stdBasis KF.toCommRing i) := by
        funext a b
        simp only [elemSym, rank1Mat, stdBasis]
        by_cases ha : a = i <;> by_cases hb : b = i <;>
          simp [ha, hb, KF.one_mul, KF.toCommRing.mul_zero, KF.toCommRing.zero_mul]
      rw [heq]; exact hspan_all _
    · let ei := stdBasis KF.toCommRing i
      let ej := stdBasis KF.toCommRing j
      let eij : Fin r → K := fun k => KF.add (ei k) (ej k)
      have heq : elemSym KF (i, j) =
          VS.add (rank1Mat KF.toCommRing eij)
            (VS.add (VS.neg (rank1Mat KF.toCommRing ei))
                    (VS.neg (rank1Mat KF.toCommRing ej))) := by
        funext a b
        change (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then KF.one else KF.zero) =
          KF.add (KF.mul (KF.add (ei a) (ej a)) (KF.add (ei b) (ej b)))
            (KF.add (KF.neg (KF.mul (ei a) (ei b))) (KF.neg (KF.mul (ej a) (ej b))))
        simp only [ei, ej, stdBasis]
        have hji : j ≠ i := fun h => hij h.symm
        by_cases ha1 : a = i
        · rw [ha1]
          by_cases hb1 : b = i
          · rw [hb1]; simp [hij, KF.toCommRing.add_zero, KF.one_mul,
              KF.toCommRing.mul_zero, KF.toCommRing.neg_zero, KF.toCommRing.add_neg_cancel]
          · by_cases hb2 : b = j
            · rw [hb2]; simp [hij, hji, KF.toCommRing.add_zero, KF.zero_add, KF.one_mul,
                KF.toCommRing.zero_mul, KF.toCommRing.neg_zero]
            · simp [hij, hb1, hb2, KF.toCommRing.add_zero, KF.toCommRing.mul_zero,
                KF.toCommRing.neg_zero]
        · by_cases ha2 : a = j
          · rw [ha2]
            by_cases hb1 : b = i
            · rw [hb1]; simp [hij, hji, KF.toCommRing.add_zero, KF.zero_add, KF.one_mul,
                KF.toCommRing.zero_mul, KF.toCommRing.neg_zero]
            · by_cases hb2 : b = j
              · rw [hb2]; simp [hji, KF.zero_add, KF.one_mul, KF.toCommRing.zero_mul,
                  KF.toCommRing.neg_zero, KF.toCommRing.add_neg_cancel]
              · simp [hji, hb1, hb2, KF.zero_add, KF.toCommRing.mul_zero, KF.toCommRing.neg_zero]
          · simp [ha1, ha2, KF.zero_add, KF.toCommRing.zero_mul, KF.toCommRing.neg_zero]
      rw [heq]
      exact VS.span_add (hspan_all eij)
        (VS.span_add (VS.span_neg (hspan_all ei)) (VS.span_neg (hspan_all ej)))
  have hS_indep : VS.indep S := by
    have heval : ∀ (ps : List (Fin r × Fin r)) (cs : List K),
        ps.Nodup → (∀ p ∈ ps, p.1.val ≤ p.2.val) → cs.length = ps.length →
        ∀ (p : Fin r × Fin r) (c : K), (p, c) ∈ List.zip ps cs →
        (VS.lc cs (ps.map (elemSym KF))) p.1 p.2 = c := by
      intro ps cs hnd hup hlen p c hmem
      induction ps generalizing cs with
      | nil => cases hmem
      | cons q qs ih =>
        cases cs with
        | nil => cases hlen
        | cons d ds =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rcases List.nodup_cons.mp hnd with ⟨hqn, hqnd⟩
          have hqu : q.1.val ≤ q.2.val := hup q (List.mem_cons_self ..)
          have hqsu : ∀ q' ∈ qs, q'.1.val ≤ q'.2.val :=
            fun q' hq' => hup q' (List.mem_cons_of_mem _ hq')
          have hzero_not_mem : ∀ (p0 : Fin r × Fin r) (ps0 : List (Fin r × Fin r))
              (cs0 : List K), p0 ∉ ps0 → p0.1.val ≤ p0.2.val →
              (∀ q' ∈ ps0, q'.1.val ≤ q'.2.val) → cs0.length = ps0.length →
              (VS.lc cs0 (ps0.map (elemSym KF))) p0.1 p0.2 = KF.zero := by
            intro p0 ps0 cs0 hn0 hp0 hup0 hl0
            induction ps0 generalizing cs0 with
            | nil => simp [KVec.lc, VS, matKVec]
            | cons r0 rs0 ihr =>
              cases cs0 with
              | nil => cases hl0
              | cons e es =>
                simp only [List.length_cons, Nat.succ.injEq] at hl0
                have hne : p0 ≠ r0 := fun heq => hn0 (heq ▸ List.mem_cons_self ..)
                have hnr : p0 ∉ rs0 := fun hm => hn0 (List.mem_cons_of_mem _ hm)
                have hr0u : r0.1.val ≤ r0.2.val := hup0 r0 (List.mem_cons_self ..)
                have hcond : ¬ ((p0.1 = r0.1 ∧ p0.2 = r0.2) ∨ (p0.1 = r0.2 ∧ p0.2 = r0.1)) := by
                  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact hne (Prod.ext h1 h2)
                  · have h1v : p0.1.val = r0.2.val := congrArg Fin.val h1
                    have h2v : p0.2.val = r0.1.val := congrArg Fin.val h2
                    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
                change KF.add (KF.mul e (if (p0.1 = r0.1 ∧ p0.2 = r0.2) ∨
                    (p0.1 = r0.2 ∧ p0.2 = r0.1) then KF.one else KF.zero))
                  ((VS.lc es (rs0.map (elemSym KF))) p0.1 p0.2) = KF.zero
                rw [ite_eq_right hcond, KF.toCommRing.mul_zero, KF.zero_add]
                exact ihr es hnr (fun q' hq' => hup0 q' (List.mem_cons_of_mem _ hq')) hl0
          simp only [List.zip_cons_cons, List.mem_cons] at hmem
          rcases hmem with hhead | htail
          · have hpq : p = q := congrArg Prod.fst hhead
            have hcd : c = d := congrArg Prod.snd hhead
            rw [hpq, hcd]
            change KF.add (KF.mul d (if (q.1 = q.1 ∧ q.2 = q.2) ∨
                (q.1 = q.2 ∧ q.2 = q.1) then KF.one else KF.zero))
              ((VS.lc ds (qs.map (elemSym KF))) q.1 q.2) = d
            rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩), KF.toCommRing.mul_one,
                hzero_not_mem q qs ds hqn hqu hqsu hlen, KF.toCommRing.add_zero]
          · have hp_in : p ∈ qs := by
              have hmem_zip : ∀ {α β : Type _} (l1 : List α) (l2 : List β) (a : α) (b : β),
                  (a, b) ∈ List.zip l1 l2 → a ∈ l1 := by
                intro α β l1; induction l1 with
                | nil => intro _ _ _ h; cases h
                | cons x xs ihx =>
                  intro l2 a b h; cases l2 with
                  | nil => cases h
                  | cons y ys =>
                    cases h with
                    | head => exact List.mem_cons_self ..
                    | tail _ ht => exact List.mem_cons_of_mem _ (ihx ys a b ht)
              exact hmem_zip qs ds p c htail
            have hne : p ≠ q := fun heq => hqn (heq ▸ hp_in)
            have hpu : p.1.val ≤ p.2.val := hqsu p hp_in
            have hcond : ¬ ((p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hne (Prod.ext h1 h2)
              · have h1v : p.1.val = q.2.val := congrArg Fin.val h1
                have h2v : p.2.val = q.1.val := congrArg Fin.val h2
                exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
            change KF.add (KF.mul d (if (p.1 = q.1 ∧ p.2 = q.2) ∨
                (p.1 = q.2 ∧ p.2 = q.1) then KF.one else KF.zero))
              ((VS.lc ds (qs.map (elemSym KF))) p.1 p.2) = c
            rw [ite_eq_right hcond, KF.toCommRing.mul_zero, KF.zero_add]
            exact ih ds hqnd hqsu hlen htail
    intro cs hlen hzero c hc
    have hlen' : cs.length = (upperPairs r).length := by dsimp [S] at hlen; rwa [List.length_map] at hlen
    have hpair : ∃ p, (p, c) ∈ List.zip (upperPairs r) cs := by
      have hzip_mem : ∀ {α β : Type _} (ps : List α) (cs0 : List β) (x : β),
          cs0.length = ps.length → x ∈ cs0 → ∃ p, (p, x) ∈ List.zip ps cs0 := by
        intro α β ps; induction ps with
        | nil => intro cs0 _ hl hm; cases cs0 with | nil => cases hm | cons _ _ => cases hl
        | cons q qs ih =>
          intro cs0 x hl hm; cases cs0 with
          | nil => cases hl
          | cons d ds =>
            simp only [List.length_cons, Nat.succ.injEq] at hl
            cases hm with
            | head => exact ⟨q, List.mem_cons_self ..⟩
            | tail _ hdt =>
              rcases ih ds x hl hdt with ⟨p, hp⟩
              exact ⟨p, List.mem_cons_of_mem _ hp⟩
      exact hzip_mem (upperPairs r) cs c hlen' hc
    rcases hpair with ⟨p, hp⟩
    have hv := heval (upperPairs r) cs (upperPairs_nodup r)
      (fun q hq => (upperPairs_mem_iff q).mp hq) hlen' p c hp
    rw [hzero] at hv
    exact hv.symm
  have hle : S.length ≤ L.length := VS.steinitz_length_le decEq S L hS_indep hS_span
  have hSlen : 2 * S.length = r * (r + 1) := by
    simpa [S] using upperPairs_length_mul_two r
  have hLlen : L.length = C.length := by simp [L]
  omega

/-- CM `E^2` target independence (`prop:q-indep`(1)):
    at fixed target shift `v_Q = -1`, `Q(u, -1) = Q_uu(u) + B_{QQ} - 2 * ∑ b_{i,Q} u_i`. -/
def snoc {α : Type u} {a : Nat} (u : Fin a → α) (last : α) : Fin (a + 1) → α :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else last

def quadFormSplitCM {R : Type u} (CR : CommRing R) {a : Nat}
    (Buu : Fin a → Fin a → R) (bQ : Fin a → R) (bQQ : R) (u : Fin a → R) : R :=
  let B : Fin (a + 1) → Fin (a + 1) → R := fun i j =>
    if hi : i.val < a then
      if hj : j.val < a then Buu ⟨i.val, hi⟩ ⟨j.val, hj⟩ else bQ ⟨i.val, hi⟩
    else
      if hj : j.val < a then bQ ⟨j.val, hj⟩ else bQQ
  quadForm CR B (snoc u (CR.neg CR.one))

theorem q_indep_cm_e2_decomposition {R : Type u} (CR : CommRing R) {a : Nat}
    (Buu : Fin a → Fin a → R) (bQ : Fin a → R) (bQQ : R) (u : Fin a → R) :
    quadFormSplitCM CR Buu bQ bQQ u =
    CR.add (quadForm CR Buu u)
      (CR.sub bQQ (CR.mul CR.two (CR.finSum (fun i => CR.mul (bQ i) (u i))))) := by
  have hfinSum_snoc : ∀ {m : Nat} (f : Fin (m + 1) → R),
      CR.finSum f = CR.add (CR.finSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m)) := by
    intro m
    induction m with
    | zero => intro f; change CR.add (f 0) CR.zero = CR.add CR.zero (f (Fin.last 0)); rw [CR.add_zero, CR.zero_add]; rfl
    | succ k ih =>
      intro f
      change CR.add (f 0) (CR.finSum (fun i : Fin (k + 1) => f i.succ)) = _
      rw [ih (fun i : Fin (k + 1) => f i.succ), ← CR.add_assoc]
      rfl
  unfold quadFormSplitCM quadForm
  rw [hfinSum_snoc]
  have hlt_last : ¬ (Fin.last a).val < a := by simp [Fin.last]
  have hlast : CR.finSum (fun j : Fin (a + 1) =>
      CR.mul (CR.mul (snoc u (CR.neg CR.one) (Fin.last a))
        (if hi : (Fin.last a).val < a then
          if hj : j.val < a then Buu ⟨(Fin.last a).val, hi⟩ ⟨j.val, hj⟩ else bQ ⟨(Fin.last a).val, hi⟩
         else
          if hj : j.val < a then bQ ⟨j.val, hj⟩ else bQQ))
        (snoc u (CR.neg CR.one) j)) =
      CR.add (CR.neg (CR.finSum (fun i : Fin a => CR.mul (bQ i) (u i)))) bQQ := by
    rw [hfinSum_snoc]
    congr 1
    · rw [← CR.finSum_neg]
      apply CR.finSum_ext; intro j
      have hj : j.castSucc.val < a := j.isLt
      have hjeq : (⟨j.castSucc.val, hj⟩ : Fin a) = j := Fin.ext rfl
      simp only [snoc, hlt_last, hj, ↓reduceDIte, hjeq]
      rw [CR.neg_mul, CR.one_mul, CR.neg_mul]
    · simp only [snoc, hlt_last, ↓reduceDIte]
      rw [CR.mul_neg, CR.mul_one, CR.neg_mul, CR.one_mul, CR.neg_neg]
  have hmain : CR.finSum (fun i : Fin a =>
      CR.finSum (fun j : Fin (a + 1) =>
        CR.mul (CR.mul (snoc u (CR.neg CR.one) i.castSucc)
          (if hi : i.castSucc.val < a then
            if hj : j.val < a then Buu ⟨i.castSucc.val, hi⟩ ⟨j.val, hj⟩ else bQ ⟨i.castSucc.val, hi⟩
           else
            if hj : j.val < a then bQ ⟨j.val, hj⟩ else bQQ))
          (snoc u (CR.neg CR.one) j))) =
      CR.add (CR.finSum (fun i : Fin a => CR.finSum (fun j : Fin a =>
        CR.mul (CR.mul (u i) (Buu i j)) (u j))))
        (CR.neg (CR.finSum (fun i : Fin a => CR.mul (bQ i) (u i)))) := by
    rw [← CR.finSum_neg, ← CR.finSum_add]
    apply CR.finSum_ext; intro i
    rw [hfinSum_snoc]
    have hi : i.castSucc.val < a := i.isLt
    congr 1
    · apply CR.finSum_ext; intro j
      have hj : j.castSucc.val < a := j.isLt
      have hieq : (⟨i.castSucc.val, hi⟩ : Fin a) = i := Fin.ext rfl
      have hjeq : (⟨j.castSucc.val, hj⟩ : Fin a) = j := Fin.ext rfl
      simp only [snoc, hi, hj, ↓reduceDIte, hieq, hjeq]
    · have hieq : (⟨i.castSucc.val, hi⟩ : Fin a) = i := Fin.ext rfl
      simp only [snoc, hi, hlt_last, ↓reduceDIte, hieq]
      rw [CR.mul_neg, CR.mul_one, CR.mul_comm (u i)]
  rw [hmain, hlast]
  unfold CommRing.sub
  rw [CR.two_mul_eq, CR.neg_add]
  calc CR.add (CR.add (CR.finSum fun i => CR.finSum fun j => CR.mul (CR.mul (u i) (Buu i j)) (u j))
        (CR.neg (CR.finSum fun i => CR.mul (bQ i) (u i))))
        (CR.add (CR.neg (CR.finSum fun i => CR.mul (bQ i) (u i))) bQQ)
      = CR.add (CR.finSum fun i => CR.finSum fun j => CR.mul (CR.mul (u i) (Buu i j)) (u j))
        (CR.add (CR.neg (CR.finSum fun i => CR.mul (bQ i) (u i)))
          (CR.add (CR.neg (CR.finSum fun i => CR.mul (bQ i) (u i))) bQQ)) := CR.add_assoc _ _ _
    _ = CR.add (CR.finSum fun i => CR.finSum fun j => CR.mul (CR.mul (u i) (Buu i j)) (u j))
        (CR.add bQQ (CR.add (CR.neg (CR.finSum fun i => CR.mul (bQ i) (u i)))
          (CR.neg (CR.finSum fun i => CR.mul (bQ i) (u i))))) := by
        congr 1
        rw [← CR.add_assoc, CR.add_comm _ bQQ]

theorem q_indep_cm_e2_diff_linear {R : Type u} (CR : CommRing R) {a : Nat}
    (Buu : Fin a → Fin a → R) (bQ bQ' : Fin a → R) (bQQ bQQ' : R) (u : Fin a → R) :
    CR.sub (quadFormSplitCM CR Buu bQ' bQQ' u) (quadFormSplitCM CR Buu bQ bQQ u) =
    CR.sub (CR.sub bQQ' bQQ)
      (CR.mul CR.two (CR.finSum (fun i => CR.mul (CR.sub (bQ' i) (bQ i)) (u i)))) := by
  rw [q_indep_cm_e2_decomposition, q_indep_cm_e2_decomposition]
  unfold CommRing.sub
  rw [CR.neg_add, CR.neg_add, CR.neg_neg]
  have hlin : CR.add (CR.neg (CR.mul CR.two (CR.finSum fun i => CR.mul (bQ' i) (u i))))
      (CR.mul CR.two (CR.finSum fun i => CR.mul (bQ i) (u i))) =
      CR.neg (CR.mul CR.two (CR.finSum fun i => CR.mul (CR.add (bQ' i) (CR.neg (bQ i))) (u i))) := by
    have hd : (fun i => CR.mul (CR.add (bQ' i) (CR.neg (bQ i))) (u i)) =
        (fun i => CR.add (CR.mul (bQ' i) (u i)) (CR.neg (CR.mul (bQ i) (u i)))) := by
      funext i; rw [CR.right_distrib, CR.neg_mul]
    rw [hd, CR.finSum_add, CR.finSum_neg, CR.left_distrib, CR.mul_neg, CR.neg_add, CR.neg_neg]
  let Q := quadForm CR Buu u
  let L' := CR.neg (CR.mul CR.two (CR.finSum fun i => CR.mul (bQ' i) (u i)))
  let L := CR.mul CR.two (CR.finSum fun i => CR.mul (bQ i) (u i))
  calc CR.add (CR.add Q (CR.add bQQ' L')) (CR.add (CR.neg Q) (CR.add (CR.neg bQQ) L))
      = CR.add (CR.add Q (CR.neg Q)) (CR.add (CR.add bQQ' (CR.neg bQQ)) (CR.add L' L)) := by
        calc CR.add (CR.add Q (CR.add bQQ' L')) (CR.add (CR.neg Q) (CR.add (CR.neg bQQ) L))
            = CR.add Q (CR.add (CR.add bQQ' L') (CR.add (CR.neg Q) (CR.add (CR.neg bQQ) L))) :=
              CR.add_assoc _ _ _
          _ = CR.add Q (CR.add (CR.neg Q) (CR.add (CR.add bQQ' L') (CR.add (CR.neg bQQ) L))) := by
              congr 1; rw [← CR.add_assoc, CR.add_comm (CR.add bQQ' L') (CR.neg Q), CR.add_assoc]
          _ = CR.add (CR.add Q (CR.neg Q)) (CR.add (CR.add bQQ' L') (CR.add (CR.neg bQQ) L)) :=
              (CR.add_assoc _ _ _).symm
          _ = CR.add (CR.add Q (CR.neg Q)) (CR.add (CR.add bQQ' (CR.neg bQQ)) (CR.add L' L)) := by
              congr 1
              calc CR.add (CR.add bQQ' L') (CR.add (CR.neg bQQ) L)
                  = CR.add bQQ' (CR.add L' (CR.add (CR.neg bQQ) L)) := CR.add_assoc _ _ _
                _ = CR.add bQQ' (CR.add (CR.neg bQQ) (CR.add L' L)) := by
                    congr 1; rw [← CR.add_assoc L', CR.add_comm L' (CR.neg bQQ), CR.add_assoc]
                _ = CR.add (CR.add bQQ' (CR.neg bQQ)) (CR.add L' L) := (CR.add_assoc _ _ _).symm
    _ = CR.add (CR.add bQQ' (CR.neg bQQ)) (CR.add L' L) := by rw [CR.add_neg_cancel, CR.zero_add]
    _ = _ := by rw [hlin]

def e4QuadSum {R : Type u} (CR : CommRing R) {a : Nat}
    (pAA pBB pCC pDD pAB pCD : Fin a → Fin a → R) (u v : Fin a → R) : R :=
  let uu := CR.finSum (fun i => CR.finSum (fun j =>
    CR.mul (CR.mul (u i) (CR.mul CR.two (CR.add (pAA i j) (pCC i j)))) (u j)))
  let vv := CR.finSum (fun i => CR.finSum (fun j =>
    CR.mul (CR.mul (v i) (CR.mul CR.two (CR.add (pBB i j) (pDD i j)))) (v j)))
  let uv := CR.finSum (fun i => CR.finSum (fun j =>
    CR.mul (CR.mul (u i)
      (CR.add (CR.sub (pAB j i) (pAB i j)) (CR.sub (pCD i j) (pCD j i)))) (v j)))
  CR.add uu (CR.add vv uv)

theorem q_dep_e4_uv_diag_zero {R : Type u} (CR : CommRing R) {a : Nat}
    (pAB pCD : Fin a → Fin a → R) (i : Fin a) :
    CR.add (CR.sub (pAB i i) (pAB i i)) (CR.sub (pCD i i) (pCD i i)) = CR.zero := by
  have h1 : CR.sub (pAB i i) (pAB i i) = CR.zero := (CR.sub_eq_zero_iff _ _).mpr rfl
  have h2 : CR.sub (pCD i i) (pCD i i) = CR.zero := (CR.sub_eq_zero_iff _ _).mpr rfl
  rw [h1, h2, CR.zero_add]

/-- General target dependence of the `E^4` quadratic form (`prop:q-indep`(2)):
    over any `CommRing R`, any `a : Nat`, any coordinate `i : Fin a`, any background
    blocks, and any shift `delta` with `2 * delta ≠ 0`, perturbing the `Q`-dependent
    diagonal entry `pCC i i` by `delta` shifts `e4QuadSum` at `(e_i, 0)` by exact
    `2 * delta`, changing the quadratic form value. -/
theorem q_dep_e4_target_changes_quadratic {R : Type u} (CR : CommRing R) {a : Nat}
    (i : Fin a) (delta : R) (hdelta : CR.mul CR.two delta ≠ CR.zero)
    (pAA pBB pCC pDD pAB pCD : Fin a → Fin a → R) :
    let pCC' : Fin a → Fin a → R := fun r c =>
      if r = i ∧ c = i then CR.add (pCC r c) delta else pCC r c
    let u := stdBasis CR i
    let z : Fin a → R := fun _ => CR.zero
    e4QuadSum CR pAA pBB pCC' pDD pAB pCD u z =
      CR.add (e4QuadSum CR pAA pBB pCC pDD pAB pCD u z) (CR.mul CR.two delta) ∧
    e4QuadSum CR pAA pBB pCC' pDD pAB pCD u z ≠
      e4QuadSum CR pAA pBB pCC pDD pAB pCD u z := by
  intro pCC' u z
  have heval : ∀ (M : Fin a → Fin a → R),
      e4QuadSum CR pAA pBB M pDD pAB pCD u z =
      CR.mul CR.two (CR.add (pAA i i) (M i i)) := by
    intro M
    unfold e4QuadSum
    have hvv : CR.finSum (fun r => CR.finSum (fun c =>
        CR.mul (CR.mul (z r) (CR.mul CR.two (CR.add (pBB r c) (pDD r c)))) (z c))) = CR.zero := by
      have hz : (fun r => CR.finSum (fun c =>
          CR.mul (CR.mul (z r) (CR.mul CR.two (CR.add (pBB r c) (pDD r c)))) (z c))) =
          (fun _ => CR.zero) := by
        funext r
        have hcz : (fun c =>
            CR.mul (CR.mul (z r) (CR.mul CR.two (CR.add (pBB r c) (pDD r c)))) (z c)) =
            (fun _ => CR.zero) := by
          funext c; dsimp only [z]; rw [CR.zero_mul, CR.zero_mul]
        rw [hcz, CR.finSum_zero]
      rw [hz, CR.finSum_zero]
    have huv : CR.finSum (fun r => CR.finSum (fun c =>
        CR.mul (CR.mul (u r)
          (CR.add (CR.sub (pAB c r) (pAB r c)) (CR.sub (pCD r c) (pCD c r)))) (z c))) = CR.zero := by
      have hz : (fun r => CR.finSum (fun c =>
          CR.mul (CR.mul (u r)
            (CR.add (CR.sub (pAB c r) (pAB r c)) (CR.sub (pCD r c) (pCD c r)))) (z c))) =
          (fun _ => CR.zero) := by
        funext r
        have hcz : (fun c =>
            CR.mul (CR.mul (u r)
              (CR.add (CR.sub (pAB c r) (pAB r c)) (CR.sub (pCD r c) (pCD c r)))) (z c)) =
            (fun _ => CR.zero) := by
          funext c; dsimp only [z]; rw [CR.mul_zero]
        rw [hcz, CR.finSum_zero]
      rw [hz, CR.finSum_zero]
    rw [hvv, huv]
    dsimp only
    rw [CR.add_zero, CR.add_zero]
    exact quadForm_stdBasis CR (fun r c => CR.mul CR.two (CR.add (pAA r c) (M r c))) i
  have hshift : e4QuadSum CR pAA pBB pCC' pDD pAB pCD u z =
      CR.add (e4QuadSum CR pAA pBB pCC pDD pAB pCD u z) (CR.mul CR.two delta) := by
    rw [heval pCC', heval pCC]
    dsimp only [pCC']
    rw [ite_eq_left ⟨rfl, rfl⟩, ← CR.add_assoc, CR.left_distrib]
  refine ⟨hshift, ?_⟩
  intro heq
  rw [hshift] at heq
  have hz : CR.mul CR.two delta = CR.zero :=
    CR.add_left_cancel (a := e4QuadSum CR pAA pBB pCC pDD pAB pCD u z)
      (by rw [CR.add_zero]; exact heq)
  exact hdelta hz

-- ============================================================================
-- Section 3: Valuation Invariance of Pade Obstruction (rem:mobius-pade)
-- ============================================================================

def coeffMul {R : Type u} (CR : CommRing R) (f g : Nat → R) (k : Nat) : R :=
  CR.finSum (fun i : Fin (k + 1) => CR.mul (f i.val) (g (k - i.val)))

def ModEq {R : Type u} (K : Nat) (f g : Nat → R) : Prop :=
  ∀ i, i ≤ K → f i = g i

def seriesPow {R : Type u} (CR : CommRing R) (f : Nat → R) : Nat → (Nat → R)
  | 0 => fun i => if i = 0 then CR.one else CR.zero
  | n + 1 => coeffMul CR (seriesPow CR f n) f

def shiftMul {R : Type u} (CR : CommRing R) (eta : Nat → R) : Nat → R
  | 0 => CR.zero
  | i + 1 => eta i

theorem seriesPow_shiftMul {R : Type u} (CR : CommRing R) (eta : Nat → R) (n : Nat) :
    (∀ i, i < n → seriesPow CR (shiftMul CR eta) n i = CR.zero) ∧
    seriesPow CR (shiftMul CR eta) n n = CR.pow (eta 0) n := by
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (by omega), rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihlt, iheq⟩
    constructor
    · intro i hi
      simp only [seriesPow, coeffMul]
      have hzero : (fun j : Fin (i + 1) =>
          CR.mul (seriesPow CR (shiftMul CR eta) k j.val) (shiftMul CR eta (i - j.val))) =
          (fun _ => CR.zero) := by
        funext j
        by_cases hj : j.val < k
        · rw [ihlt j.val hj, CR.zero_mul]
        · have hij : i - j.val = 0 := by omega
          rw [hij]; simp [shiftMul, CR.mul_zero]
      rw [hzero, CR.finSum_zero]
    · simp only [seriesPow, coeffMul]
      rw [CR.finSum_single ⟨k, by omega⟩]
      · have hsub1 : k + 1 - k = 1 := by omega
        simp only [hsub1, shiftMul]
        rw [iheq]; rfl
      · intro j hj
        have hjval : j.val ≠ k := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < k
        · rw [ihlt j.val hlt, CR.zero_mul]
        · have hsub : k + 1 - j.val = 0 := by omega
          rw [hsub]; simp [shiftMul, CR.mul_zero]

theorem phi_comp_modEq {R : Type u} (CR : CommRing R) (eta : Nat → R) (K : Nat) :
    let phiPsi : Nat → R := fun i =>
      CR.add (if i = 0 then CR.one else CR.zero) (seriesPow CR (shiftMul CR eta) K i)
    let target : Nat → R := fun i =>
      if i = 0 then CR.one else if i = K then CR.pow (eta 0) K else CR.zero
    K ≥ 1 → ModEq K phiPsi target := by
  intro phiPsi target hK i hi
  rcases seriesPow_shiftMul CR eta K with ⟨hlt, heq⟩
  by_cases hi0 : i = 0
  · subst hi0; simp [phiPsi, target, hlt 0 (by omega), CR.add_zero]
  · by_cases hiK : i = K
    · subst hiK; simp [phiPsi, target, hi0, heq, CR.zero_add]
    · simp [phiPsi, target, hi0, hiK, hlt i (by omega), CR.zero_add]

/-- Valuation invariance of Pade obstruction (`rem:mobius-pade`) over ANY `CommRing`. -/
theorem rem_mobius_pade {R : Type u} (CR : CommRing R) (decEq : (a b : R) → Decidable (a = b))
    (eta P Q : Nat → R) (K : Nat)
    (hK : 2 ≤ K) (hunit : CR.pow (eta 0) K ≠ CR.zero) (hQ0 : Q 0 = CR.one)
    (hpade : ModEq K P (coeffMul CR Q
      (fun i => CR.add (if i = 0 then CR.one else CR.zero)
        (seriesPow CR (shiftMul CR eta) K i)))) :
    (∀ i, i < K → CR.sub (P i) (Q i) = CR.zero) ∧
    CR.sub (P K) (Q K) = CR.pow (eta 0) K ∧
    (P K ≠ CR.zero ∨ Q K ≠ CR.zero) := by
  have hphi := phi_comp_modEq CR eta K (by omega)
  have hcoeff : ∀ i, i ≤ K →
      coeffMul CR Q
        (fun j => CR.add (if j = 0 then CR.one else CR.zero)
          (seriesPow CR (shiftMul CR eta) K j)) i =
      CR.add (Q i) (if i = K then CR.pow (eta 0) K else CR.zero) := by
    intro i hi
    unfold coeffMul
    have hrep : (fun j : Fin (i + 1) =>
        CR.mul (Q j.val)
          (CR.add (if i - j.val = 0 then CR.one else CR.zero)
            (seriesPow CR (shiftMul CR eta) K (i - j.val)))) =
        (fun j : Fin (i + 1) =>
          CR.add (CR.mul (Q j.val) (if i - j.val = 0 then CR.one else CR.zero))
                 (CR.mul (Q j.val) (if i - j.val = K then CR.pow (eta 0) K else CR.zero))) := by
      funext j
      change CR.mul (Q j.val) ((fun m => CR.add (if m = 0 then CR.one else CR.zero)
        (seriesPow CR (shiftMul CR eta) K m)) (i - j.val)) = _
      rw [hphi (i - j.val) (by omega)]
      dsimp only
      rw [← CR.left_distrib]
      congr 1
      by_cases hz : i - j.val = 0
      · have hneK : i - j.val ≠ K := by omega
        rw [ite_eq_left hz, ite_eq_left hz, ite_eq_right hneK]
        exact (CR.add_zero _).symm
      · simp only [hz, ↓reduceIte]
        exact (CR.zero_add _).symm
    rw [hrep, CR.finSum_add]
    congr 1
    · rw [CR.finSum_single ⟨i, by omega⟩]
      · simp [CR.mul_one]
      · intro j hj
        have : i - j.val ≠ 0 := by have : j.val ≠ i := fun h => hj (Fin.ext h); omega
        simp [this, CR.mul_zero]
    · by_cases hiK : i = K
      · rw [CR.finSum_single ⟨0, by omega⟩]
        · simp [hiK, hQ0, CR.one_mul]
        · intro j hj
          have hne : i - j.val ≠ K := by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega
          simp [hne, CR.mul_zero]
      · have hz : (fun j : Fin (i + 1) =>
            CR.mul (Q j.val) (if i - j.val = K then CR.pow (eta 0) K else CR.zero)) =
            (fun _ => CR.zero) := by
          funext j; have hne : i - j.val ≠ K := by omega
          rw [ite_eq_right hne, CR.mul_zero]
        rw [hz, CR.finSum_zero, ite_eq_right hiK]
  have hlt : ∀ i, i < K → CR.sub (P i) (Q i) = CR.zero := by
    intro i hi
    have hPi := hpade i (by omega)
    rw [hcoeff i (by omega)] at hPi
    have hne : i ≠ K := by omega
    simp only [hne, ↓reduceIte, CR.add_zero] at hPi
    exact (CR.sub_eq_zero_iff (P i) (Q i)).mpr hPi
  have hKeq : CR.sub (P K) (Q K) = CR.pow (eta 0) K := by
    have hPK := hpade K (Nat.le_refl K)
    rw [hcoeff K (Nat.le_refl K)] at hPK
    simp only [↓reduceIte] at hPK
    rw [hPK]
    unfold CommRing.sub
    rw [CR.add_comm (Q K), CR.add_assoc, CR.add_neg_cancel, CR.add_zero]
  refine ⟨hlt, hKeq, ?_⟩
  cases decEq (P K) CR.zero with
  | isTrue hP =>
    right; intro hQ
    rw [hP, hQ] at hKeq
    have : CR.sub CR.zero CR.zero = CR.zero := (CR.sub_eq_zero_iff _ _).mpr rfl
    rw [this] at hKeq
    exact hunit hKeq.symm
  | isFalse hP => left; exact hP

/-- Mobius specialization `psi(w) = w / (1 - alpha * w)` has `eta(0) = 1` and
    `(1 - alpha * w) * eta(w) ≡ 1 (mod w^{K+1})`. -/
theorem mobius_eta_inverse_modEq {R : Type u} (CR : CommRing R) (alpha : R) (K : Nat) :
    let oneSubAlphaW : Nat → R := fun i =>
      if i = 0 then CR.one else if i = 1 then CR.neg alpha else CR.zero
    let eta : Nat → R := fun i => CR.pow alpha i
    eta 0 = CR.one ∧
    ModEq K (coeffMul CR oneSubAlphaW eta) (fun i => if i = 0 then CR.one else CR.zero) := by
  intro oneSubAlphaW eta
  refine ⟨rfl, fun i _ => ?_⟩
  unfold coeffMul
  cases i with
  | zero => simp [CommRing.finSum, oneSubAlphaW, eta, CommRing.pow, CR.one_mul, CR.add_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsplit : CR.finSum (fun j : Fin (k + 2) =>
        CR.mul (oneSubAlphaW j.val) (eta (k + 1 - j.val))) =
        CR.add (CR.mul (oneSubAlphaW 0) (eta (k + 1)))
               (CR.mul (oneSubAlphaW 1) (eta k)) := by
      simp only [CommRing.finSum]
      congr 1
      have hsub : k + 1 - 1 = k := by omega
      simp only [Fin.val_zero, Fin.val_succ, hsub]
      have hz : CR.finSum (fun j : Fin k =>
          CR.mul (oneSubAlphaW (j.val + 2)) (eta (k + 1 - (j.val + 2)))) = CR.zero := by
        have heq : (fun j : Fin k =>
            CR.mul (oneSubAlphaW (j.val + 2)) (eta (k + 1 - (j.val + 2)))) =
            (fun _ => CR.zero) := by funext j; simp [oneSubAlphaW, CR.zero_mul]
        rw [heq, CR.finSum_zero]
      rw [hz, CR.add_zero]
    rw [hsplit]
    simp only [oneSubAlphaW, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, eta,
      CR.one_mul, CR.neg_mul, CommRing.pow]
    rw [CR.mul_comm (CR.pow alpha k) alpha]
    exact CR.add_neg_cancel _

-- ============================================================================
-- Section 4: Sharp-Box Fourier Support and Cleared l1-Mass Obstruction
-- ============================================================================

def countTrue {M : Nat} (p : Fin M → Bool) : Nat :=
  ((List.finRange M).filter p).length

theorem countTrue_add_countFalse {M : Nat} (p : Fin M → Bool) :
    countTrue p + countTrue (fun i => !(p i)) = M := by
  have hlen : ∀ (xs : List (Fin M)),
      (xs.filter p).length + (xs.filter (fun i => !(p i))).length = xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x <;> simp <;> omega
  simpa [countTrue, List.length_finRange] using hlen (List.finRange M)

def evalPoly {R : Type u} (CR : CommRing R) : {B : Nat} → (Fin B → R) → R → R
  | 0, _, _ => CR.zero
  | _ + 1, p, z => CR.add (p 0) (CR.mul z (evalPoly CR (fun i => p i.succ) z))

def polyIsNonzero {R : Type u} (CR : CommRing R) {B : Nat} (p : Fin B → R) : Prop :=
  ¬ (∀ i : Fin B, p i = CR.zero)

def hornerQuot {R : Type u} (CR : CommRing R) (r : R) :
    {m : Nat} → (Fin (m + 1) → R) → R × (Fin m → R)
  | 0, f => (f 0, Fin.elim0)
  | _ + 1, f =>
      let res := hornerQuot CR r (fun i => f i.succ)
      (CR.add (f 0) (CR.mul r res.1), fun i => Fin.cases res.1 (fun j => res.2 j) i)

theorem hornerQuot_spec {R : Type u} (CR : CommRing R) (r : R) :
    ∀ {m : Nat} (f : Fin (m + 1) → R),
      (hornerQuot CR r f).1 = evalPoly CR f r ∧
      (∀ z, evalPoly CR f z = CR.add (hornerQuot CR r f).1
        (CR.mul (CR.sub z r) (evalPoly CR (hornerQuot CR r f).2 z)))
  | 0, f => by simp [hornerQuot, evalPoly, CR.mul_zero, CR.add_zero]
  | m' + 1, f => by
      have ih := hornerQuot_spec CR r (fun i : Fin (m' + 1) => f i.succ)
      rcases ih with ⟨hrem, hfac⟩
      refine ⟨by simp [hornerQuot, evalPoly, hrem], fun z => ?_⟩
      change CR.add (f 0) (CR.mul z (evalPoly CR (fun i => f i.succ) z)) = _
      rw [hfac z]
      dsimp only [hornerQuot, evalPoly]
      have h0 : Fin.cases (motive := fun _ => R) (hornerQuot CR r (fun i => f i.succ)).1
          (fun j => (hornerQuot CR r (fun i => f i.succ)).2 j) 0 =
          (hornerQuot CR r (fun i => f i.succ)).1 := rfl
      have hs : (fun i : Fin m' =>
          Fin.cases (motive := fun _ => R) (hornerQuot CR r (fun i => f i.succ)).1
            (fun j => (hornerQuot CR r (fun i => f i.succ)).2 j) i.succ) =
          (hornerQuot CR r (fun i => f i.succ)).2 := by funext i; rfl
      rw [h0, hs]
      let top := (hornerQuot CR r (fun i => f i.succ)).1
      let qev := evalPoly CR (hornerQuot CR r (fun i => f i.succ)).2 z
      change CR.add (f 0) (CR.mul z (CR.add top (CR.mul (CR.sub z r) qev))) =
        CR.add (CR.add (f 0) (CR.mul r top))
          (CR.mul (CR.sub z r) (CR.add top (CR.mul z qev)))
      rw [CR.left_distrib z top, CR.left_distrib (CR.sub z r) top]
      have hsr : CR.mul (CR.sub z r) top = CR.add (CR.mul z top) (CR.neg (CR.mul r top)) := by
        unfold CommRing.sub; rw [CR.right_distrib, CR.neg_mul]
      rw [hsr]
      have hc1 : CR.mul z (CR.mul (CR.sub z r) qev) =
          CR.mul (CR.sub z r) (CR.mul z qev) := by
        rw [← CR.mul_assoc, CR.mul_comm z (CR.sub z r), CR.mul_assoc]
      rw [hc1]
      have hz_cancel : CR.add (CR.mul r top) (CR.neg (CR.mul r top)) = CR.zero :=
        CR.add_neg_cancel _
      calc CR.add (f 0) (CR.add (CR.mul z top) (CR.mul (CR.sub z r) (CR.mul z qev)))
          = CR.add (f 0) (CR.add (CR.add (CR.mul r top) (CR.neg (CR.mul r top)))
              (CR.add (CR.mul z top) (CR.mul (CR.sub z r) (CR.mul z qev)))) := by
            rw [hz_cancel, CR.zero_add]
        _ = CR.add (CR.add (f 0) (CR.mul r top))
              (CR.add (CR.add (CR.mul z top) (CR.neg (CR.mul r top)))
                (CR.mul (CR.sub z r) (CR.mul z qev))) := by
            rw [← CR.add_assoc (f 0) (CR.add (CR.mul r top) (CR.neg (CR.mul r top))),
                ← CR.add_assoc (f 0) (CR.mul r top) (CR.neg (CR.mul r top)),
                CR.add_assoc (CR.add (f 0) (CR.mul r top)) (CR.neg (CR.mul r top))]
            congr 1
            rw [← CR.add_assoc (CR.neg (CR.mul r top)),
                CR.add_comm (CR.neg (CR.mul r top)) (CR.mul z top), CR.add_assoc]

theorem hornerQuot_zero_imp {R : Type u} (CR : CommRing R) (r : R) :
    ∀ {m : Nat} (f : Fin (m + 1) → R),
      (hornerQuot CR r f).1 = CR.zero →
      (∀ i, (hornerQuot CR r f).2 i = CR.zero) →
      ∀ i, f i = CR.zero
  | 0, f, hrem, _, i => by
      have : i = 0 := Fin.ext (by omega)
      subst this; simpa [hornerQuot] using hrem
  | _ + 1, f, hrem, hq, i => by
      have htop : (hornerQuot CR r (fun j => f j.succ)).1 = CR.zero := by
        simpa [hornerQuot] using hq 0
      have hqt : ∀ j, (hornerQuot CR r (fun j' => f j'.succ)).2 j = CR.zero :=
        fun j => by simpa [hornerQuot] using hq j.succ
      have hf0 : f 0 = CR.zero := by
        simpa [hornerQuot, htop, CR.mul_zero, CR.add_zero] using hrem
      cases i using Fin.cases with
      | zero => exact hf0
      | succ j => exact hornerQuot_zero_imp CR r (fun j' => f j'.succ) htop hqt j

theorem poly_factor_of_root {R : Type u} (CR : CommRing R) {B : Nat}
    (p : Fin (B + 1) → R) (r : R) (hroot : evalPoly CR p r = CR.zero) :
    ∃ q : Fin B → R, (∀ z, evalPoly CR p z = CR.mul (CR.sub z r) (evalPoly CR q z)) ∧
      (polyIsNonzero CR p → polyIsNonzero CR q) := by
  have hsp := hornerQuot_spec CR r p
  have hrem0 : (hornerQuot CR r p).1 = CR.zero := hsp.1.trans hroot
  exact ⟨(hornerQuot CR r p).2, fun z => by rw [hsp.2 z, hrem0, CR.zero_add],
    fun hpnz hqall => hpnz (hornerQuot_zero_imp CR r p hrem0 hqall)⟩

/-- Univariate root bound over any `IntDomain`: nonzero degree `< B` polynomial
    has at most `B - 1` roots among distinct elements `xs`. -/
theorem poly_roots_le {R : Type u} (ID : IntDomain R) {B : Nat}
    (p : Fin B → R) (hpnz : polyIsNonzero ID.toCommRing p)
    (xs : List R) (hnodup : xs.Nodup)
    (hroots : ∀ x ∈ xs, evalPoly ID.toCommRing p x = ID.zero) :
    xs.length + 1 ≤ B := by
  induction B generalizing xs with
  | zero => exact absurd (fun i => i.elim0) hpnz
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons r rs =>
      have hr0 : evalPoly ID.toCommRing p r = ID.zero := hroots r (List.mem_cons_self ..)
      rcases poly_factor_of_root ID.toCommRing p r hr0 with ⟨q, hfac, hqnz_of⟩
      have hqnz : polyIsNonzero ID.toCommRing q := hqnz_of hpnz
      have ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
      have hroots' : ∀ x ∈ rs, evalPoly ID.toCommRing q x = ID.zero := by
        intro x hx
        have hpx : evalPoly ID.toCommRing p x = ID.zero := hroots x (List.mem_cons_of_mem _ hx)
        rw [hfac x] at hpx
        have hne : ID.toCommRing.sub x r ≠ ID.zero := by
          intro hsub
          have heq := (ID.toCommRing.sub_eq_zero_iff x r).mp hsub
          subst heq; exact hnotmem hx
        cases ID.mul_eq_zero _ _ hpx with
        | inl h1 => exact absurd h1 hne
        | inr h2 => exact h2
      have := ih q hqnz rs hnodup' hroots'
      simp only [List.length_cons]; omega

theorem poly_nonzero_count_ge {R : Type u} (ID : IntDomain R) {B M : Nat}
    (hBM : B ≤ M) (S : Fin M → R) (hinj : ∀ i j, S i = S j → i = j)
    (p : Fin B → R) (hpnz : polyIsNonzero ID.toCommRing p)
    (decEq : (a b : R) → Decidable (a = b)) :
    M - B + 1 ≤ countTrue (fun k => decide (evalPoly ID.toCommRing p (S k) ≠ ID.zero)) := by
  let isNZ : Fin M → Bool := fun k => decide (evalPoly ID.toCommRing p (S k) ≠ ID.zero)
  let rootIdxs := (List.finRange M).filter (fun k => !(isNZ k))
  let rootVals := rootIdxs.map S
  have hnodup_vals : rootVals.Nodup := by
    have hmap_nd : ∀ (l : List (Fin M)), l.Nodup → (l.map S).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hl
        refine List.nodup_cons.mpr ⟨?_, ih has⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
        exact ha (hinj b a hfb ▸ hb)
    exact hmap_nd rootIdxs ((finRange_nodup M).filter _)
  have hroots : ∀ x ∈ rootVals, evalPoly ID.toCommRing p x = ID.zero := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    have hf := (List.mem_filter.mp hk).2
    simp only [isNZ] at hf
    cases decEq (evalPoly ID.toCommRing p (S k)) ID.zero with
    | isTrue h => exact h
    | isFalse h => simp [h] at hf
  have hle := poly_roots_le ID p hpnz rootVals hnodup_vals hroots
  have hlen : rootVals.length = countTrue (fun k => !(isNZ k)) := by
    simp [rootVals, rootIdxs, countTrue]
  have htot : countTrue isNZ + countTrue (fun k => !(isNZ k)) = M :=
    countTrue_add_countFalse isNZ
  change M - B + 1 ≤ countTrue isNZ
  omega

/-- Multivariate polynomial of individual degree `< B` in `D` variables. -/
def MvPoly (R : Type u) (B : Nat) : Nat → Type u
  | 0 => R
  | D + 1 => Fin B → MvPoly R B D

def mvIsNonzero {R : Type u} (CR : CommRing R) {B : Nat} : {D : Nat} → MvPoly R B D → Prop
  | 0, c => c ≠ CR.zero
  | _ + 1, p => ∃ u : Fin B, mvIsNonzero CR (p u)

def mvEval {R : Type u} (CR : CommRing R) {B : Nat} :
    {D : Nat} → MvPoly R B D → (Fin D → R) → R
  | 0, c, _ => c
  | _ + 1, p, zs => evalPoly CR (fun u => mvEval CR (p u) (fun i => zs i.succ)) (zs 0)

def finCons {α : Type _} {D : Nat} (hd : α) (tl : Fin D → α) : Fin (D + 1) → α :=
  Fin.cases hd tl

def gridPts (M : Nat) : (D : Nat) → List (Fin D → Fin M)
  | 0 => [Fin.elim0]
  | D + 1 => (gridPts M D).flatMap (fun ks => (List.finRange M).map (fun k => finCons k ks))

def mvSupportCount {R : Type u} (CR : CommRing R) (decEq : (a b : R) → Decidable (a = b))
    {B M D : Nat} (S : Fin M → R) (p : MvPoly R B D) : Nat :=
  ((gridPts M D).filter (fun ks => decide (mvEval CR p (fun i => S (ks i)) ≠ CR.zero))).length

/-- Exact sharp-box Fourier support lower bound (`prop:fourier-mass`(1)) over ANY
    `IntDomain`, ANY `D >= 0`, ANY `B <= M`, and ANY distinct grid `S : Fin M -> R`:
    `|supp(mvEval p)| >= (M - B + 1)^D`. -/
theorem fourier_support_lower_bound {R : Type u} (ID : IntDomain R)
    (decEq : (a b : R) → Decidable (a = b))
    {B M : Nat} (hBM : B ≤ M) (S : Fin M → R) (hinj : ∀ i j, S i = S j → i = j) :
    ∀ {D : Nat} (p : MvPoly R B D), mvIsNonzero ID.toCommRing p →
      (M - B + 1) ^ D ≤ mvSupportCount ID.toCommRing decEq S p
  | 0, c, hc => by
      dsimp only [MvPoly] at c hc
      have hdec : @decide (c ≠ ID.zero) (@instDecidableNot _ (decEq c ID.zero)) = true :=
        @decide_eq_true _ (@instDecidableNot _ (decEq c ID.zero)) hc
      have hval : mvSupportCount ID.toCommRing decEq (B := B) (D := 0) S c =
          (([Fin.elim0].filter (fun _ => @decide (c ≠ ID.zero) (@instDecidableNot _ (decEq c ID.zero)))).length) := rfl
      rw [hval]
      simp only [List.filter_cons, hdec, ↓reduceIte, List.filter_nil, List.length_cons,
        List.length_nil]
      exact Nat.le_refl 1
  | D + 1, p, ⟨uStar, huStar⟩ => by
      have ih := fourier_support_lower_bound ID decEq hBM S hinj (p uStar) huStar
      have hsplit : ∀ (gs : List (Fin D → Fin M)),
          ((gs.flatMap (fun ks => (List.finRange M).map (fun k => finCons k ks))).filter
            (fun ks => decide (mvEval ID.toCommRing p (fun i => S (ks i)) ≠ ID.zero))).length =
          (gs.map (fun ks => countTrue (fun k =>
            decide (evalPoly ID.toCommRing (fun u => mvEval ID.toCommRing (p u) (fun i => S (ks i)))
              (S k) ≠ ID.zero)))).sum := by
        intro gs; induction gs with
        | nil => simp
        | cons ks gss ihg =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append,
            List.map_cons, List.sum_cons, ihg, List.filter_map, List.length_map, countTrue]
          congr 1
      have hmono : ∀ (gs : List (Fin D → Fin M)),
          (M - B + 1) * (gs.filter (fun ks =>
            decide (mvEval ID.toCommRing (p uStar) (fun i => S (ks i)) ≠ ID.zero))).length ≤
          (gs.map (fun ks => countTrue (fun k =>
            decide (evalPoly ID.toCommRing (fun u => mvEval ID.toCommRing (p u) (fun i => S (ks i)))
              (S k) ≠ ID.zero)))).sum := by
        intro gs; induction gs with
        | nil => simp
        | cons ks gss ihg =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hk : mvEval ID.toCommRing (p uStar) (fun i => S (ks i)) ≠ ID.zero
          · have hdt : decide (mvEval ID.toCommRing (p uStar) (fun i => S (ks i)) ≠ ID.zero) = true :=
              decide_eq_true hk
            rw [hdt]; simp only [↓reduceIte, List.length_cons, Nat.mul_succ]
            have hge := poly_nonzero_count_ge ID hBM S hinj
              (fun u => mvEval ID.toCommRing (p u) (fun i => S (ks i))) (fun hall => hk (hall uStar)) decEq
            omega
          · have hdf : decide (mvEval ID.toCommRing (p uStar) (fun i => S (ks i)) ≠ ID.zero) = false :=
              decide_eq_false hk
            rw [hdf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      calc (M - B + 1) ^ (D + 1)
          = (M - B + 1) * (M - B + 1) ^ D := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (M - B + 1) * mvSupportCount ID.toCommRing decEq S (p uStar) :=
            Nat.mul_le_mul_left _ ih
        _ ≤ mvSupportCount ID.toCommRing decEq S p := by
            unfold mvSupportCount
            rw [gridPts, hsplit]
            exact hmono (gridPts M D)

/-- Comparison inequality from `prop:fourier-mass`(1): for all `M >= 3` at `B = 2, D = 2`,
    `M < (M - 2 + 1)^2` (at `M = 3`, this gives `3 < 4`). -/
theorem fourier_beats_linear_alon (M : Nat) (hM : 3 ≤ M) :
    M < (M - 2 + 1) ^ 2 := by
  have hk : M = (M - 3) + 3 := by omega
  have hsub : M - 2 + 1 = (M - 3) + 2 := by omega
  rw [hsub, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

-- ----------------------------------------------------------------------------
-- Discrete l1-mass obstruction (cleared Nat/Int, zero Float)
-- ----------------------------------------------------------------------------

def finNatSum : {N : Nat} → (Fin N → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finNatSum (fun i => f i.succ)

theorem finNatSum_mul_left {N : Nat} (c : Nat) (f : Fin N → Nat) :
    c * finNatSum f = finNatSum (fun i => c * f i) := by
  induction N with
  | zero => simp [finNatSum]
  | succ k ih => simp only [finNatSum, Nat.mul_add, ih]

theorem finNatSum_add {N : Nat} (f g : Fin N → Nat) :
    finNatSum (fun i => f i + g i) = finNatSum f + finNatSum g := by
  induction N with
  | zero => simp [finNatSum]
  | succ k ih => simp only [finNatSum, ih]; omega

theorem finNatSum_const {N : Nat} (c : Nat) :
    finNatSum (fun _ : Fin N => c) = N * c := by
  induction N with
  | zero => simp [finNatSum]
  | succ k ih => simp only [finNatSum, ih, Nat.succ_mul]; omega

theorem finNatSum_le {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i ≤ g i) :
    finNatSum f ≤ finNatSum g := by
  induction N with
  | zero => simp [finNatSum]
  | succ k ih => simp only [finNatSum]; exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

/-- Finite discrete Cauchy-Schwarz inequality over `Nat`:
    `(∑ a_i)^2 <= N * ∑ a_i^2`. -/
theorem discrete_cauchy_schwarz_nat {N : Nat} (a : Fin N → Nat) :
    finNatSum a * finNatSum a ≤ N * finNatSum (fun i => a i * a i) := by
  induction N with
  | zero => simp [finNatSum]
  | succ k ih =>
    simp only [finNatSum]
    have hhead : 2 * (a 0 * finNatSum (fun i => a i.succ)) ≤
        k * (a 0 * a 0) + finNatSum (fun i => a i.succ * a i.succ) := by
      have hpair : ∀ (m : Nat) (x : Nat) (f : Fin m → Nat),
          2 * (x * finNatSum f) ≤ m * (x * x) + finNatSum (fun i => f i * f i) := by
        intro m x f; induction m with
        | zero => simp [finNatSum]
        | succ m' ihm =>
          simp only [finNatSum, Nat.mul_add, Nat.succ_mul]
          have ham : 2 * (x * f 0) ≤ x * x + f 0 * f 0 := by
            have hsq : (0 : Int) ≤ ((x : Int) - (f 0 : Int)) * ((x : Int) - (f 0 : Int)) := by
              by_cases h : (0 : Int) ≤ (x : Int) - (f 0 : Int)
              · exact Int.mul_nonneg h h
              · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
            have hexp : ((x : Int) - (f 0 : Int)) * ((x : Int) - (f 0 : Int)) =
                (x : Int) * (x : Int) + (f 0 : Int) * (f 0 : Int) - 2 * ((x : Int) * (f 0 : Int)) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have hc : (f 0 : Int) * (x : Int) = (x : Int) * (f 0 : Int) := Int.mul_comm _ _
              omega
            exact Int.ofNat_le.mp (by
              have hcast : ((2 * (x * f 0) : Nat) : Int) ≤ ((x * x + f 0 * f 0 : Nat) : Int) := by
                simpa [Int.natCast_mul, Int.natCast_add] using
                  (show 2 * ((x : Int) * (f 0 : Int)) ≤ (x : Int) * (x : Int) + (f 0 : Int) * (f 0 : Int) by omega)
              exact hcast)
          have hsub : 2 * (x * finNatSum (fun i => f i.succ)) ≤
              m' * (x * x) + finNatSum (fun i => f i.succ * f i.succ) := ihm (fun i => f i.succ)
          omega
      exact hpair k (a 0) (fun i => a i.succ)
    have hih := ih (fun i => a i.succ)
    have hexp_l : (a 0 + finNatSum (fun i => a i.succ)) * (a 0 + finNatSum (fun i => a i.succ)) =
        a 0 * a 0 + 2 * (a 0 * finNatSum (fun i => a i.succ)) +
        finNatSum (fun i => a i.succ) * finNatSum (fun i => a i.succ) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : finNatSum (fun i => a i.succ) * a 0 = a 0 * finNatSum (fun i => a i.succ) :=
        Nat.mul_comm _ _
      omega
    have hexp_r : (k + 1) * (a 0 * a 0 + finNatSum (fun i => a i.succ * a i.succ)) =
        a 0 * a 0 + k * (a 0 * a 0) + finNatSum (fun i => a i.succ * a i.succ) +
        k * finNatSum (fun i => a i.succ * a i.succ) := by
      rw [Nat.succ_mul, Nat.mul_add]; omega
    rw [hexp_l, hexp_r]; omega

theorem reverse_triangle_finNatSum {N : Nat} (g f d : Fin N → Nat)
    (htri : ∀ i, g i ≤ f i + d i) :
    finNatSum g ≤ finNatSum f + finNatSum d := by
  rw [← finNatSum_add]; exact finNatSum_le htri

/-- Cleared `Nat` version of `prop:fourier-mass`(2):
    taking discrete Parseval as a cleared integer equality hypothesis (analytic
    Parseval over `C` lies outside this module), `W_l1 <= L_ind` implies
    `(L_ind - W_l1)^2 <= B^D * eps^2`, i.e. `W_l1 >= L_ind - eps * sqrt(B^D)`. -/
theorem fourier_mass_l1_obstruction_cleared {Mpow Bpow : Nat}
    (absWhat absDeltaHat absIndHat : Fin Mpow → Nat)
    (absDeltaU : Fin Bpow → Nat) (eps : Nat)
    (hparseval : Mpow * finNatSum (fun k => absDeltaHat k * absDeltaHat k) =
                 finNatSum (fun u => absDeltaU u * absDeltaU u))
    (hbox_eps : ∀ u : Fin Bpow, absDeltaU u ≤ eps)
    (htri : ∀ k : Fin Mpow, absIndHat k ≤ absWhat k + absDeltaHat k) :
    let L_ind := finNatSum absIndHat
    let W_l1 := finNatSum absWhat
    W_l1 ≤ L_ind → (L_ind - W_l1) * (L_ind - W_l1) ≤ Bpow * (eps * eps) := by
  intro L_ind W_l1 hle
  have hrev : L_ind ≤ W_l1 + finNatSum absDeltaHat :=
    reverse_triangle_finNatSum absIndHat absWhat absDeltaHat htri
  have hdiff : L_ind - W_l1 ≤ finNatSum absDeltaHat := by omega
  have hsq_diff := Nat.mul_le_mul hdiff hdiff
  have hcs := discrete_cauchy_schwarz_nat absDeltaHat
  have hbox_sq : finNatSum (fun u => absDeltaU u * absDeltaU u) ≤ Bpow * (eps * eps) := by
    calc finNatSum (fun u => absDeltaU u * absDeltaU u)
        ≤ finNatSum (fun _ : Fin Bpow => eps * eps) :=
          finNatSum_le (fun u => Nat.mul_le_mul (hbox_eps u) (hbox_eps u))
      _ = Bpow * (eps * eps) := finNatSum_const (eps * eps)
  calc (L_ind - W_l1) * (L_ind - W_l1)
      ≤ finNatSum absDeltaHat * finNatSum absDeltaHat := hsq_diff
    _ ≤ Mpow * finNatSum (fun k => absDeltaHat k * absDeltaHat k) := hcs
    _ = finNatSum (fun u => absDeltaU u * absDeltaU u) := hparseval
    _ ≤ Bpow * (eps * eps) := hbox_sq

def prodL1Sum {M : Nat} (g : Fin M → Nat) : Nat → Nat
  | 0 => 1
  | D + 1 => finNatSum (fun k => g k * prodL1Sum g D)

theorem separable_l1_mass_eq_pow {M : Nat} (g : Fin M → Nat) (D : Nat) :
    prodL1Sum g D = (finNatSum g) ^ D := by
  induction D with
  | zero => simp [prodL1Sum]
  | succ k ih =>
    simp only [prodL1Sum, ih]
    have hcomm : (fun j : Fin M => g j * finNatSum g ^ k) =
        (fun j : Fin M => finNatSum g ^ k * g j) := by funext j; exact Nat.mul_comm _ _
    rw [hcomm, ← finNatSum_mul_left, Nat.pow_succ]

-- ============================================================================
-- Section 5: General Binomial Counts and Cuspidal S-Degree Bounds
-- ============================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_1 (n : Nat) : choose n 1 = n := by
  induction n with | zero => rfl | succ k ih => simp [choose, ih]; omega

theorem two_mul_choose_2 (n : Nat) : 2 * choose (n + 2) 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    change 2 * (choose (k + 2) 1 + choose (k + 2) 2) = (k + 3) * (k + 2)
    rw [Nat.mul_add, choose_1, ih, Nat.mul_comm 2 (k + 2), Nat.mul_comm (k + 3) (k + 2),
        ← Nat.mul_add]
    congr 1; omega

theorem six_mul_choose_3 (n : Nat) : 6 * choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    change 6 * (choose (k + 3) 2 + choose (k + 3) 3) = (k + 4) * (k + 3) * (k + 2)
    rw [Nat.mul_add, ih]
    have h2 : 6 * choose (k + 3) 2 = 3 * ((k + 3) * (k + 2)) := by
      have := two_mul_choose_2 (k + 1)
      change 2 * choose (k + 3) 2 = (k + 3) * (k + 2) at this
      calc 6 * choose (k + 3) 2 = 3 * (2 * choose (k + 3) 2) := by rw [← Nat.mul_assoc]
        _ = 3 * ((k + 3) * (k + 2)) := by rw [this]
    rw [h2]
    have h1 : 3 * ((k + 3) * (k + 2)) + (k + 3) * (k + 2) * (k + 1) =
        ((k + 3) * (k + 2)) * (k + 4) := by
      rw [Nat.mul_comm 3, ← Nat.mul_add]; congr 1; omega
    rw [h1, Nat.mul_comm ((k + 3) * (k + 2)) (k + 4), ← Nat.mul_assoc]

theorem twentyfour_mul_choose_4 (n : Nat) :
    24 * choose (n + 4) 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    change 24 * (choose (k + 4) 3 + choose (k + 4) 4) = (k + 5) * (k + 4) * (k + 3) * (k + 2)
    rw [Nat.mul_add, ih]
    have h3 : 24 * choose (k + 4) 3 = 4 * ((k + 4) * (k + 3) * (k + 2)) := by
      have := six_mul_choose_3 (k + 1)
      change 6 * choose (k + 4) 3 = (k + 4) * (k + 3) * (k + 2) at this
      calc 24 * choose (k + 4) 3 = 4 * (6 * choose (k + 4) 3) := by rw [← Nat.mul_assoc]
        _ = 4 * ((k + 4) * (k + 3) * (k + 2)) := by rw [this]
    rw [h3]
    have h1 : 4 * ((k + 4) * (k + 3) * (k + 2)) + (k + 4) * (k + 3) * (k + 2) * (k + 1) =
        ((k + 4) * (k + 3) * (k + 2)) * (k + 5) := by
      rw [Nat.mul_comm 4, ← Nat.mul_add]; congr 1; omega
    rw [h1, Nat.mul_comm ((k + 4) * (k + 3) * (k + 2)) (k + 5)]
    ac_rfl

theorem binom_2a4_4_sub_1_formula (a : Nat) :
    24 * (choose (2 * a + 4) 4 - 1) =
    (2 * a + 4) * (2 * a + 3) * (2 * a + 2) * (2 * a + 1) - 24 := by
  have h := twentyfour_mul_choose_4 (2 * a)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, h]

theorem choose_mono_left {n m : Nat} (h : n ≤ m) (k : Nat) :
    choose n k ≤ choose m k := by
  induction m generalizing n k with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; exact Nat.le_refl _
  | succ m' ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => subst heq; exact Nat.le_refl _
    | inr hlt =>
      have hle : n ≤ m' := by omega
      cases k with
      | zero => simp [choose]
      | succ k' =>
        change choose n (k' + 1) ≤ choose m' k' + choose m' (k' + 1)
        have hstep := ih hle (k' + 1)
        omega

/-- For all `a >= 10`, `binom(2a + 4, 4) - 1 >= 10,625`, with exact equality at `a = 10`. -/
theorem binom_2a4_4_sub_1_ge_of_ge10 (a : Nat) (ha : 10 ≤ a) :
    10625 ≤ choose (2 * a + 4) 4 - 1 ∧
    (a = 10 → choose (2 * a + 4) 4 - 1 = 10625) := by
  have h10 : choose (2 * 10 + 4) 4 - 1 = 10625 := by
    have hf := binom_2a4_4_sub_1_formula 10
    have hr : (2 * 10 + 4) * (2 * 10 + 3) * (2 * 10 + 2) * (2 * 10 + 1) - 24 = 24 * 10625 := by rfl
    rw [hr] at hf
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24) hf
  refine ⟨?_, fun heq => heq ▸ h10⟩
  have hmono : choose (2 * 10 + 4) 4 ≤ choose (2 * a + 4) 4 :=
    choose_mono_left (by omega) 4
  omega

theorem binom_2a8_4_formula (a : Nat) :
    24 * choose (2 * a + 8) 4 =
    (2 * a + 8) * (2 * a + 7) * (2 * a + 6) * (2 * a + 5) := by
  have h := twentyfour_mul_choose_4 (2 * a + 4)
  have he : 2 * a + 4 + 4 = 2 * a + 8 := by omega
  have h3 : 2 * a + 4 + 3 = 2 * a + 7 := by omega
  have h2 : 2 * a + 4 + 2 = 2 * a + 6 := by omega
  have h1 : 2 * a + 4 + 1 = 2 * a + 5 := by omega
  rw [he, h3, h2, h1] at h; exact h

theorem binom_a4_2_formula (a : Nat) :
    2 * choose (a + 4) 2 = (a + 4) * (a + 3) := by
  have h := two_mul_choose_2 (a + 2)
  have he1 : a + 2 + 2 = a + 4 := by omega
  have he2 : a + 2 + 1 = a + 3 := by omega
  rw [he1, he2] at h; exact h

theorem pairwise_pmax_sum_per_set (a : Nat) (ha : 1 ≤ a) :
    2 * choose a 2 + 2 * choose a 2 + a * (a - 1) = 3 * a * (a - 1) := by
  have h2c : 2 * choose a 2 = a * (a - 1) := by
    cases a with
    | zero => omega
    | succ k => cases k with
      | zero => simp [choose]
      | succ j => simpa using two_mul_choose_2 j
  rw [h2c, Nat.mul_assoc 3 a (a - 1)]; omega

/-- Exact general-`a` cuspidal `S`-degree bound for general `E^4`. -/
theorem cuspidal_S_degree_general_e4 (a M : Nat) (ha : 1 ≤ a) (hM : 1 ≤ M) :
    let s_cols := 2 * a
    let m_net := 2 * a
    let m_marks := 4 * a
    let S2 := s_cols * M * M + 2
    let Hr := s_cols * M + 2
    let deg_wt := 16 * Hr * Hr + S2 + M * M * (4 * m_net + choose m_net 2)
    let K := 2 * 4 * deg_wt + 4 * m_marks
    ((a * a + 4 * a) * M * M + 8 + 6 * a * (a - 1) * M * M + 12 * a =
      (7 * a * a - 2 * a) * M * M + 12 * a + 8) ∧
    (7 * a * a - 2 * a) * M * M + 12 * a + 8 ≤ 4 * deg_wt ∧
    4 * deg_wt < K := by
  intro s_cols m_net m_marks S2 Hr deg_wt K
  have hcomb : (a * a + 4 * a) + 6 * a * (a - 1) = 7 * a * a - 2 * a := by
    have h6 : 6 * a * (a - 1) = 6 * (a * a) - 6 * a := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_assoc]
    have h6le : 6 * a ≤ 6 * (a * a) := Nat.mul_le_mul_left 6 (Nat.le_mul_self a)
    have h7 : 7 * a * a = 7 * (a * a) := Nat.mul_assoc 7 a a
    rw [h6, h7]; omega
  refine ⟨?_, ?_, ?_⟩
  · have hf : (a * a + 4 * a) * M * M + 6 * a * (a - 1) * M * M =
        ((a * a + 4 * a) + 6 * a * (a - 1)) * M * M := by
      calc (a * a + 4 * a) * M * M + 6 * a * (a - 1) * M * M
          = ((a * a + 4 * a) * M + 6 * a * (a - 1) * M) * M := (Nat.add_mul _ _ M).symm
        _ = ((a * a + 4 * a) + 6 * a * (a - 1)) * M * M := by rw [← Nat.add_mul]
    rw [← hcomb]
    have hrearr : (a * a + 4 * a) * M * M + 8 + 6 * a * (a - 1) * M * M + 12 * a =
        ((a * a + 4 * a) * M * M + 6 * a * (a - 1) * M * M) + 12 * a + 8 := by omega
    rw [hrearr, hf]
  · have hHr_sq : Hr * Hr = 4 * a * a * M * M + 8 * a * M + 4 := by
      dsimp only [Hr, s_cols]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : 2 * a * M * (2 * a * M) = 4 * a * a * M * M := by
        calc 2 * a * M * (2 * a * M) = (2 * 2) * (a * a * M * M) := by ac_rfl
          _ = 4 * a * a * M * M := by ac_rfl
      have h2 : 2 * a * M * 2 = 4 * a * M := by
        calc 2 * a * M * 2 = (2 * 2) * (a * M) := by ac_rfl
          _ = 4 * a * M := by ac_rfl
      have h3 : 2 * (2 * a * M) = 4 * a * M := by
        calc 2 * (2 * a * M) = (2 * 2) * (a * M) := by ac_rfl
          _ = 4 * a * M := by ac_rfl
      rw [h1, h2, h3]
      have h22 : 2 * 2 = 4 := rfl
      have h44 : 4 * a * M + 4 * a * M = 8 * a * M := by
        rw [Nat.mul_assoc 4 a M, Nat.mul_assoc 8 a M, ← Nat.add_mul]
      rw [h22]; omega
    have h16Hr : 256 * a * a * M * M + 512 * a * M + 256 ≤ 4 * (16 * Hr * Hr) := by
      have hs : 4 * (16 * Hr * Hr) = 64 * (Hr * Hr) := by
        calc 4 * (16 * Hr * Hr) = (4 * 16) * (Hr * Hr) := by ac_rfl
          _ = 64 * (Hr * Hr) := by ac_rfl
      rw [hs, hHr_sq, Nat.mul_add, Nat.mul_add]
      have ha1 : 64 * (4 * a * a * M * M) = 256 * a * a * M * M := by
        calc 64 * (4 * a * a * M * M) = (64 * 4) * (a * a * M * M) := by ac_rfl
          _ = 256 * a * a * M * M := by ac_rfl
      have ha2 : 64 * (8 * a * M) = 512 * a * M := by
        calc 64 * (8 * a * M) = (64 * 8) * (a * M) := by ac_rfl
          _ = 512 * a * M := by ac_rfl
      rw [ha1, ha2]; omega
    have hdeg_ge : 4 * (16 * Hr * Hr) ≤ 4 * deg_wt := Nat.mul_le_mul_left 4 (by dsimp only [deg_wt]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have h7le : (7 * a * a - 2 * a) * M * M ≤ 256 * a * a * M * M := by
      have hsub : 7 * a * a - 2 * a ≤ 256 * a * a := by
        have h7 : 7 * a * a = 7 * (a * a) := Nat.mul_assoc 7 a a
        have h256 : 256 * a * a = 256 * (a * a) := Nat.mul_assoc 256 a a
        rw [h7, h256]; omega
      exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right M hsub)
    have h12le : 12 * a ≤ 512 * a * M := by
      calc 12 * a ≤ 512 * a := by omega
        _ = 512 * a * 1 := (Nat.mul_one _).symm
        _ ≤ 512 * a * M := Nat.mul_le_mul_left _ hM
    omega
  · dsimp only [K, m_marks]; omega

/-- Exact general-`a` cuspidal `S`-degree bound for CM `E^2`. -/
theorem cuspidal_S_degree_cm_e2 (a M : Nat) (ha : 1 ≤ a) (hM : 1 ≤ M) :
    let s_cols := a
    let m_net := a
    let m_marks := 2 * a
    let S2 := s_cols * M * M + 2
    let Hr := s_cols * M + 2
    let deg_wt := 16 * Hr * Hr + S2 + M * M * (4 * m_net + choose m_net 2)
    let K_cm := 2 * 2 * deg_wt + 4 * m_marks
    (2 * a * a + a) * M * M + 3 * a + 4 < K_cm := by
  intro s_cols m_net m_marks S2 Hr deg_wt K_cm
  have hHr_sq : Hr * Hr = a * a * M * M + 4 * a * M + 4 := by
    dsimp only [Hr, s_cols]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : a * M * (a * M) = a * a * M * M := by ac_rfl
    have h2 : a * M * 2 = 2 * a * M := by ac_rfl
    have h3 : 2 * (a * M) = 2 * a * M := by ac_rfl
    rw [h1, h2, h3]
    have h22 : 2 * 2 = 4 := rfl
    have h22a : 2 * a * M + 2 * a * M = 4 * a * M := by
      rw [Nat.mul_assoc 2 a M, Nat.mul_assoc 4 a M, ← Nat.add_mul]
    rw [h22]; omega
  have h64 : 64 * a * a * M * M + 256 * a * M + 256 ≤ 2 * 2 * deg_wt := by
    have hs : 2 * 2 * (16 * Hr * Hr) = 64 * (Hr * Hr) := by
      calc 2 * 2 * (16 * Hr * Hr) = (2 * 2 * 16) * (Hr * Hr) := by ac_rfl
        _ = 64 * (Hr * Hr) := by ac_rfl
    have hd : 2 * 2 * (16 * Hr * Hr) ≤ 2 * 2 * deg_wt :=
      Nat.mul_le_mul_left (2 * 2) (by dsimp only [deg_wt]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    rw [hs, hHr_sq, Nat.mul_add, Nat.mul_add] at hd
    have ha1 : 64 * (a * a * M * M) = 64 * a * a * M * M := by ac_rfl
    have ha2 : 64 * (4 * a * M) = 256 * a * M := by
      calc 64 * (4 * a * M) = (64 * 4) * (a * M) := by ac_rfl
        _ = 256 * a * M := by ac_rfl
    rw [ha1, ha2] at hd; exact hd
  have h2le : (2 * a * a + a) * M * M ≤ 64 * a * a * M * M := by
    have hcoef : 2 * a * a + a ≤ 64 * a * a := by
      have haa : a ≤ a * a := Nat.le_mul_self a
      have h2' : 2 * a * a = 2 * (a * a) := Nat.mul_assoc 2 a a
      have h64' : 64 * a * a = 64 * (a * a) := Nat.mul_assoc 64 a a
      rw [h2', h64']; omega
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right M hcoef)
  have h3a : 3 * a ≤ 256 * a * M := by
    calc 3 * a ≤ 256 * a := by omega
      _ = 256 * a * 1 := (Nat.mul_one _).symm
      _ ≤ 256 * a * M := Nat.mul_le_mul_left _ hM
  dsimp only [K_cm]; omega

/-- Constant-difference `[CD]` `S`-degree bound cleared by factor `4`. -/
theorem cd_S_degree_strictly_lt_K (m_fac m_net m_marks M : Nat) (hf : 1 ≤ m_fac) :
    let S2 := m_net * M * M + 2
    let K_cd := 2 * m_fac * (S2 + 4) + 4 * m_marks
    3 * m_fac * m_net * M * M + 8 * m_fac + 6 * m_marks < 4 * K_cd := by
  intro S2 K_cd
  have hK : 4 * K_cd = 8 * m_fac * m_net * M * M + 48 * m_fac + 16 * m_marks := by
    dsimp only [K_cd, S2]
    have h2 : m_net * M * M + 2 + 4 = m_net * M * M + 6 := by omega
    rw [h2, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have ha1 : 4 * (2 * m_fac * (m_net * M * M)) = 8 * m_fac * m_net * M * M := by
      calc 4 * (2 * m_fac * (m_net * M * M)) = (4 * 2) * (m_fac * m_net * M * M) := by ac_rfl
        _ = 8 * m_fac * m_net * M * M := by ac_rfl
    have ha2 : 4 * (2 * m_fac * 6) = 48 * m_fac := by
      calc 4 * (2 * m_fac * 6) = (4 * 2 * 6) * m_fac := by ac_rfl
        _ = 48 * m_fac := by ac_rfl
    have ha3 : 4 * (4 * m_marks) = 16 * m_marks := by
      calc 4 * (4 * m_marks) = (4 * 4) * m_marks := by ac_rfl
        _ = 16 * m_marks := by ac_rfl
    rw [ha1, ha2, ha3]
  rw [hK]
  have h1 : 3 * m_fac * m_net * M * M ≤ 8 * m_fac * m_net * M * M := by
    have : 3 * (m_fac * m_net * M * M) ≤ 8 * (m_fac * m_net * M * M) :=
      Nat.mul_le_mul_right _ (by omega)
    simpa [Nat.mul_assoc] using this
  omega

end DirectBoxGeneralWalshAndDegree

-- ============================================================================
-- Axiom Verification (#print axioms on every proved declaration)
-- ============================================================================

#print axioms DirectBoxGeneralWalshAndDegree.CommRing.add_zero
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.add_neg_cancel
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.mul_one
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.right_distrib
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.add_left_cancel
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.mul_zero
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.zero_mul
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.neg_eq_of_add_eq_zero
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.neg_mul
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.mul_neg
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.neg_neg
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.neg_zero
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.neg_add
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.sub_eq_zero_iff
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.two_mul_eq
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.finSum_zero
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.finSum_add
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.finSum_mul_left
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.finSum_neg
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.finSum_single
#print axioms DirectBoxGeneralWalshAndDegree.CommRing.finSum_ext
#print axioms DirectBoxGeneralWalshAndDegree.IntDomain.mul_ne_zero
#print axioms DirectBoxGeneralWalshAndDegree.walshBit_comm
#print axioms DirectBoxGeneralWalshAndDegree.walshBit_zero_right
#print axioms DirectBoxGeneralWalshAndDegree.walshBit_zero_left
#print axioms DirectBoxGeneralWalshAndDegree.walshBit_pow2
#print axioms DirectBoxGeneralWalshAndDegree.walsh_restriction_injective
#print axioms DirectBoxGeneralWalshAndDegree.natSum_mul_const
#print axioms DirectBoxGeneralWalshAndDegree.natSum_split_even_odd
#print axioms DirectBoxGeneralWalshAndDegree.walshSign_xor_mul
#print axioms DirectBoxGeneralWalshAndDegree.walshSign_succ_even
#print axioms DirectBoxGeneralWalshAndDegree.walshSign_succ_odd
#print axioms DirectBoxGeneralWalshAndDegree.walsh_orthogonality
#print axioms DirectBoxGeneralWalshAndDegree.walsh_cross_gauge_cancel
#print axioms DirectBoxGeneralWalshAndDegree.walsh_neg_one_not_in_GH
#print axioms DirectBoxGeneralWalshAndDegree.walsh_stabilizer_param_injective
#print axioms DirectBoxGeneralWalshAndDegree.walshBit_row_xor_closed
#print axioms DirectBoxGeneralWalshAndDegree.walsh_stabilizer_iff_mem_subgroup
#print axioms DirectBoxGeneralWalshAndDegree.walsh_coset_index_exact
#print axioms DirectBoxGeneralWalshAndDegree.two_mul_le_pow2_pred
#print axioms DirectBoxGeneralWalshAndDegree.walsh_branch_index_dichotomy
#print axioms DirectBoxGeneralWalshAndDegree.walsh_branch_exact_pow2
#print axioms DirectBoxGeneralWalshAndDegree.two_mul_sym2Count
#print axioms DirectBoxGeneralWalshAndDegree.quadForm_stdBasis
#print axioms DirectBoxGeneralWalshAndDegree.sym_eq_zero_of_quadForm_zero
#print axioms DirectBoxGeneralWalshAndDegree.KVec.add_zero
#print axioms DirectBoxGeneralWalshAndDegree.KVec.add_neg_cancel
#print axioms DirectBoxGeneralWalshAndDegree.KVec.smul_zero
#print axioms DirectBoxGeneralWalshAndDegree.KVec.neg_eq_neg_one_smul
#print axioms DirectBoxGeneralWalshAndDegree.KVec.neg_smul
#print axioms DirectBoxGeneralWalshAndDegree.KVec.lc_zeros
#print axioms DirectBoxGeneralWalshAndDegree.KVec.lc_append
#print axioms DirectBoxGeneralWalshAndDegree.KVec.lc_smul
#print axioms DirectBoxGeneralWalshAndDegree.KVec.lc_neg
#print axioms DirectBoxGeneralWalshAndDegree.KVec.lc_add_same
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_zero
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_cons_of_span
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_head
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_of_mem
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_add
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_smul
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_neg
#print axioms DirectBoxGeneralWalshAndDegree.KVec.span_trans
#print axioms DirectBoxGeneralWalshAndDegree.KVec.extract_nonzero
#print axioms DirectBoxGeneralWalshAndDegree.KVec.steinitz_core
#print axioms DirectBoxGeneralWalshAndDegree.KVec.steinitz_length_le
#print axioms DirectBoxGeneralWalshAndDegree.upperPairs_mem_iff
#print axioms DirectBoxGeneralWalshAndDegree.upperPairs_nodup
#print axioms DirectBoxGeneralWalshAndDegree.upperPairs_length_mul_two
#print axioms DirectBoxGeneralWalshAndDegree.rank_vs_degree_cocycle_rigidity
#print axioms DirectBoxGeneralWalshAndDegree.q_indep_cm_e2_decomposition
#print axioms DirectBoxGeneralWalshAndDegree.q_indep_cm_e2_diff_linear
#print axioms DirectBoxGeneralWalshAndDegree.q_dep_e4_uv_diag_zero
#print axioms DirectBoxGeneralWalshAndDegree.q_dep_e4_target_changes_quadratic
#print axioms DirectBoxGeneralWalshAndDegree.seriesPow_shiftMul
#print axioms DirectBoxGeneralWalshAndDegree.phi_comp_modEq
#print axioms DirectBoxGeneralWalshAndDegree.rem_mobius_pade
#print axioms DirectBoxGeneralWalshAndDegree.mobius_eta_inverse_modEq
#print axioms DirectBoxGeneralWalshAndDegree.countTrue_add_countFalse
#print axioms DirectBoxGeneralWalshAndDegree.hornerQuot_spec
#print axioms DirectBoxGeneralWalshAndDegree.hornerQuot_zero_imp
#print axioms DirectBoxGeneralWalshAndDegree.poly_factor_of_root
#print axioms DirectBoxGeneralWalshAndDegree.poly_roots_le
#print axioms DirectBoxGeneralWalshAndDegree.poly_nonzero_count_ge
#print axioms DirectBoxGeneralWalshAndDegree.fourier_support_lower_bound
#print axioms DirectBoxGeneralWalshAndDegree.fourier_beats_linear_alon
#print axioms DirectBoxGeneralWalshAndDegree.finNatSum_mul_left
#print axioms DirectBoxGeneralWalshAndDegree.finNatSum_add
#print axioms DirectBoxGeneralWalshAndDegree.finNatSum_const
#print axioms DirectBoxGeneralWalshAndDegree.finNatSum_le
#print axioms DirectBoxGeneralWalshAndDegree.discrete_cauchy_schwarz_nat
#print axioms DirectBoxGeneralWalshAndDegree.reverse_triangle_finNatSum
#print axioms DirectBoxGeneralWalshAndDegree.fourier_mass_l1_obstruction_cleared
#print axioms DirectBoxGeneralWalshAndDegree.separable_l1_mass_eq_pow
#print axioms DirectBoxGeneralWalshAndDegree.choose_1
#print axioms DirectBoxGeneralWalshAndDegree.two_mul_choose_2
#print axioms DirectBoxGeneralWalshAndDegree.six_mul_choose_3
#print axioms DirectBoxGeneralWalshAndDegree.twentyfour_mul_choose_4
#print axioms DirectBoxGeneralWalshAndDegree.binom_2a4_4_sub_1_formula
#print axioms DirectBoxGeneralWalshAndDegree.choose_mono_left
#print axioms DirectBoxGeneralWalshAndDegree.binom_2a4_4_sub_1_ge_of_ge10
#print axioms DirectBoxGeneralWalshAndDegree.binom_2a8_4_formula
#print axioms DirectBoxGeneralWalshAndDegree.binom_a4_2_formula
#print axioms DirectBoxGeneralWalshAndDegree.pairwise_pmax_sum_per_set
#print axioms DirectBoxGeneralWalshAndDegree.cuspidal_S_degree_general_e4
#print axioms DirectBoxGeneralWalshAndDegree.cuspidal_S_degree_cm_e2
#print axioms DirectBoxGeneralWalshAndDegree.cd_S_degree_strictly_lt_K
#print axioms DirectBoxGeneralWalshAndDegree.pow2_pos_helper
#print axioms DirectBoxGeneralWalshAndDegree.finRange_nodup
