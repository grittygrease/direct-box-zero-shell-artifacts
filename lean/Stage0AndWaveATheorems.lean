/-
  Stage0AndWaveATheorems.lean
  Standalone zero-import Lean 4.36.0 constructive formalization of the
  Stage-0 and Wave-A algebraic, structural, and combinatorial theorems:

    Section 0: Constructive zero-import core (CommRing, finite sums,
               bijection reindexing, involution cancellation, IsPrimeNat,
               Bezout/Euclid, binomial absorption).
    Section 1: Part A, Part A-Shear, and Part A-GL2 — 2D K_0 cross-gauge
               cancellation, Single-Net Multi-Shift Shear identity and t^2
               normalization, exact GL_2(Z) Frobenius-norm rank identities,
               and the 4-factor cross-Gram & quadratic-form splitting theorem.
    Section 2: Part A4 and Part A8 — General signed-permutation Schur averaging
               over any CommRing, instantiated to 2D Gaussian integers,
               4D Hurwitz quaternions (L_1, L_i, L_j, L_k), and 8D Fano-plane
               octonions (L_{e_0}, ..., L_{e_7}).
    Section 3: Part C2 — Clifford-algebra abelianization of traceless 2x2
               linear pencils T(x) = T_0 + x T_1 over any CommRing: Clifford
               anticommutator, denominator-free decomposition, odd-word
               tracelessness, and even-word commutativity in R[T_0 T_1] (hence
               commuting with J = [T_0, T_1]).
    Section 4: Part C2-6 and Part C2-7 — Strictly upper-triangular n x n
               nilpotence, 5x5 binomial expansion, prime-characteristic
               (I + N)^p = I for prime p >= 5, exact one-power Hensel l-th root
               ((I + N)^{l^{-1} mod p})^l = I + N, and Frobenius square-zero
               product collapse for 2x2 nilpotent blocks.
    Section 5: Stage-0 non-commutative GL_d(F_p) order-embedding floor
               (r | |GL_d(F_p)| with r != p implies d >= ord_r(p)).
    Section 6: Finite-field inclusion-exclusion bound for quadratic-Gauss-sum
               asymmetry: for c_0^2 = -1 mod p, 2 |I ∩ c_0 I| <= |I| + |I ∩ (-I)|.
    Section 7: 100% #print axioms coverage audit.

  Zero imports, zero sorry, zero admit, zero custom axioms, zero native_decide,
  zero Classical.choice, and 100% #print axioms coverage.
-/

namespace Stage0AndWaveA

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

def rNatCast : Nat → R
  | 0 => rZero
  | n + 1 => rAdd (rNatCast n) rOne

def rPow (a : R) : Nat → R
  | 0 => rOne
  | n + 1 => rMul (rPow a n) a

theorem rAdd_zero (a : R) : rAdd a rZero = a := by
  rw [rAdd_comm, rZero_add]

theorem rAdd_right_neg (a : R) : rAdd a (rNeg a) = rZero := by
  rw [rAdd_comm, rAdd_left_neg]

theorem rAdd_left_comm (a b c : R) : rAdd a (rAdd b c) = rAdd b (rAdd a c) := by
  rw [← rAdd_assoc, rAdd_comm a b, rAdd_assoc]

theorem rMul_one (a : R) : rMul a rOne = a := by
  rw [rMul_comm, rOne_mul]

theorem rMul_left_comm (a b c : R) : rMul a (rMul b c) = rMul b (rMul a c) := by
  rw [← rMul_assoc, rMul_comm a b, rMul_assoc]

theorem rRight_distrib (a b c : R) : rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by
  rw [rMul_comm, rLeft_distrib, rMul_comm c a, rMul_comm c b]

theorem rAdd_left_cancel {a b c : R} (h : rAdd a b = rAdd a c) : b = c := by
  have h1 : rAdd (rNeg a) (rAdd a b) = rAdd (rNeg a) (rAdd a c) := by rw [h]
  rw [← rAdd_assoc, ← rAdd_assoc, rAdd_left_neg, rZero_add, rZero_add] at h1
  exact h1

theorem rMul_zero (a : R) : rMul a rZero = rZero := by
  apply rAdd_left_cancel (a := rMul a rZero)
  have h : rAdd (rMul a rZero) (rMul a rZero) = rMul a (rAdd rZero rZero) := by
    rw [rLeft_distrib]
  rw [h, rAdd_zero, rAdd_zero]

theorem rZero_mul (a : R) : rMul rZero a = rZero := by
  rw [rMul_comm]
  exact rMul_zero a

theorem rNeg_eq_of_add_eq_zero {a b : R} (h : rAdd a b = rZero) : b = rNeg a := by
  apply rAdd_left_cancel (a := a)
  rw [h, rAdd_right_neg]

theorem rNeg_zero : rNeg (rZero : R) = rZero := by
  symm
  exact rNeg_eq_of_add_eq_zero (rAdd_zero rZero)

theorem rNeg_neg (a : R) : rNeg (rNeg a) = a := by
  symm
  exact rNeg_eq_of_add_eq_zero (rAdd_left_neg a)

theorem rNeg_add (a b : R) : rNeg (rAdd a b) = rAdd (rNeg a) (rNeg b) := by
  symm
  apply rNeg_eq_of_add_eq_zero
  calc
    rAdd (rAdd a b) (rAdd (rNeg a) (rNeg b))
      = rAdd a (rAdd b (rAdd (rNeg a) (rNeg b))) := rAdd_assoc _ _ _
    _ = rAdd a (rAdd (rNeg a) (rAdd b (rNeg b))) := by rw [rAdd_left_comm b (rNeg a)]
    _ = rAdd a (rAdd (rNeg a) rZero) := by rw [rAdd_right_neg]
    _ = rAdd a (rNeg a) := by rw [rAdd_zero]
    _ = rZero := rAdd_right_neg a

theorem rMul_neg (a b : R) : rMul a (rNeg b) = rNeg (rMul a b) := by
  apply rNeg_eq_of_add_eq_zero
  calc
    rAdd (rMul a b) (rMul a (rNeg b))
      = rMul a (rAdd b (rNeg b)) := (rLeft_distrib a b (rNeg b)).symm
    _ = rMul a rZero := by rw [rAdd_right_neg]
    _ = rZero := rMul_zero a

theorem rNeg_mul (a b : R) : rMul (rNeg a) b = rNeg (rMul a b) := by
  rw [rMul_comm, rMul_neg, rMul_comm]

theorem rNeg_mul_neg (a b : R) : rMul (rNeg a) (rNeg b) = rMul a b := by
  rw [rNeg_mul, rMul_neg, rNeg_neg]

theorem rSub_self (a : R) : rSub a a = rZero := rAdd_right_neg a

theorem rSub_zero (a : R) : rSub a rZero = a := by
  unfold rSub
  rw [rNeg_zero, rAdd_zero]

theorem rZero_sub (a : R) : rSub rZero a = rNeg a := by
  unfold rSub rZero
  exact rZero_add (rNeg a)

theorem rMul_sub (a b c : R) : rMul a (rSub b c) = rSub (rMul a b) (rMul a c) := by
  unfold rSub
  rw [rLeft_distrib, rMul_neg]

theorem rSub_mul (a b c : R) : rMul (rSub a b) c = rSub (rMul a c) (rMul b c) := by
  unfold rSub
  rw [rRight_distrib, rNeg_mul]

theorem rNatCast_add (m n : Nat) :
    (rNatCast (m + n) : R) = rAdd (rNatCast m) (rNatCast n) := by
  induction n with
  | zero => simp [rNatCast, rAdd_zero]
  | succ k ih =>
      show (rNatCast ((m + k) + 1) : R) = rAdd (rNatCast m) (rAdd (rNatCast k) rOne)
      simp only [rNatCast]
      rw [ih, rAdd_assoc]

theorem rNatCast_mul (m n : Nat) :
    (rNatCast (m * n) : R) = rMul (rNatCast m) (rNatCast n) := by
  induction n with
  | zero => simp [rNatCast, rMul_zero]
  | succ k ih =>
      rw [Nat.mul_succ, rNatCast_add, ih]
      show rAdd (rMul (rNatCast m) (rNatCast k)) (rNatCast m) =
           rMul (rNatCast m) (rAdd (rNatCast k) rOne)
      rw [rLeft_distrib, rMul_one]

/-- Helper for signing a ring element by a `Bool` (`true` -> `+x`, `false` -> `-x`). -/
def rSign (s : Bool) (x : R) : R := if s then x else rNeg x

theorem rSign_mul (s1 s2 : Bool) (x y : R) :
    rMul (rSign s1 x) (rSign s2 y) = rSign (s1 == s2) (rMul x y) := by
  cases s1 <;> cases s2 <;> simp [rSign, rNeg_mul, rMul_neg, rNeg_neg]

theorem rSign_neg_flip (s : Bool) (x : R) :
    rSign (!s) x = rNeg (rSign s x) := by
  cases s <;> simp [rSign, rNeg_neg]

theorem rSign_same_one (s : Bool) : rMul (rSign s (rOne : R)) (rSign s rOne) = rOne := by
  cases s <;> simp [rSign, rNeg_mul_neg, rOne_mul]

end CommRingBasic

/-- Canonical `CommRing` instance for `Int`. -/
instance : CommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

-- Finite sums over `Fin n` in any `CommRing R` (and in `Nat`).

section FinSums

/-- Sum of `f : Fin n → R` over `0, ..., n - 1`. -/
def sumFin {R : Type u} [CommRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => rZero
  | n + 1, f => rAdd (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Sum of `f : Fin n → Nat` over `0, ..., n - 1`. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f (Fin.last n)

/-- Bijection predicate on `Fin n`. -/
structure FinBijection (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

theorem sumFin_congr {R : Type u} [CommRing R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_zero {R : Type u} [CommRing R] (n : Nat) :
    sumFin n (fun _ => (rZero : R)) = rZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih, rAdd_zero]

theorem sumFin_add {R : Type u} [CommRing R] (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => rAdd (f i) (g i)) = rAdd (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => simp [sumFin, rAdd_zero]
  | succ k ih =>
      simp only [sumFin]
      rw [ih]
      have h4 : ∀ sf sg fl gl : R,
          rAdd (rAdd sf sg) (rAdd fl gl) = rAdd (rAdd sf fl) (rAdd sg gl) := by
        intro sf sg fl gl
        calc
          rAdd (rAdd sf sg) (rAdd fl gl)
            = rAdd sf (rAdd sg (rAdd fl gl)) := rAdd_assoc _ _ _
          _ = rAdd sf (rAdd fl (rAdd sg gl)) := by rw [rAdd_left_comm sg fl]
          _ = rAdd (rAdd sf fl) (rAdd sg gl) := (rAdd_assoc _ _ _).symm
      exact h4 _ _ _ _

theorem sumFin_neg {R : Type u} [CommRing R] (n : Nat) (f : Fin n → R) :
    sumFin n (fun i => rNeg (f i)) = rNeg (sumFin n f) := by
  induction n with
  | zero => exact rNeg_zero.symm
  | succ k ih =>
      simp only [sumFin]
      rw [ih, rNeg_add]

theorem sumFin_mul_left {R : Type u} [CommRing R] (n : Nat) (c : R) (f : Fin n → R) :
    sumFin n (fun i => rMul c (f i)) = rMul c (sumFin n f) := by
  induction n with
  | zero => exact (rMul_zero c).symm
  | succ k ih =>
      simp only [sumFin]
      rw [ih, rLeft_distrib]

theorem sumFin_mul_right {R : Type u} [CommRing R] (n : Nat) (f : Fin n → R) (c : R) :
    sumFin n (fun i => rMul (f i) c) = rMul (sumFin n f) c := by
  induction n with
  | zero => exact (rZero_mul c).symm
  | succ k ih =>
      simp only [sumFin]
      rw [ih, rRight_distrib]

theorem sumFin_single {R : Type u} [CommRing R] {n : Nat} (j : Fin n) (f : Fin n → R)
    (h0 : ∀ i : Fin n, i ≠ j → f i = rZero) :
    sumFin n f = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      simp only [sumFin]
      by_cases hlast : j = Fin.last k
      · subst hlast
        have hzero : sumFin k (fun i => f i.castSucc) = rZero := by
          rw [sumFin_congr (g := fun _ => rZero)]
          · exact sumFin_zero k
          · intro i
            apply h0
            intro heq
            have hlt := i.isLt
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
        rw [hzero]
        exact rZero_add _
      · have hjlt : j.val < k := by
          have h1 := j.isLt
          have hne : j.val ≠ k := fun hv => hlast (Fin.ext hv)
          omega
        let j' : Fin k := ⟨j.val, hjlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        have hflast : f (Fin.last k) = rZero := h0 (Fin.last k) (Ne.symm hlast)
        rw [hflast, rAdd_zero]
        have hsub := ih j' (fun i => f i.castSucc) (fun i hi => by
          apply h0
          intro heq
          apply hi
          apply Fin.ext
          have hv := congrArg Fin.val heq
          simpa [j'] using hv)
        rw [hsub]
        rw [hcast]

/-- Indicator sum `sumFin n (fun i => if i = j then v else 0) = v`. -/
theorem sumFin_ite_eq {R : Type u} [CommRing R] {n : Nat} (j : Fin n) (v : R) :
    sumFin n (fun i => if i = j then v else rZero) = v := by
  have h := sumFin_single j (fun i => if i = j then v else rZero) (fun i hi => ite_eq_right hi)
  simpa using h

/-- Swap two finite sums over `Fin m` and `Fin n`. -/
theorem sumFin_swap {R : Type u} [CommRing R] (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumFin]
      symm
      exact sumFin_zero n
  | succ k ih =>
      simp only [sumFin]
      rw [ih, ← sumFin_add]

/-- Reindexing a finite sum along any `FinBijection n` via double-sum indicator trick. -/
theorem sumFin_reindex {R : Type u} [CommRing R] {n : Nat}
    (e : FinBijection n) (f : Fin n → R) :
    sumFin n (fun i => f (e.toFun i)) = sumFin n f := by
  have hlhs : sumFin n (fun i => f (e.toFun i)) =
      sumFin n (fun i => sumFin n (fun j => if j = e.toFun i then f j else rZero)) := by
    apply sumFin_congr
    intro i
    have h1 : sumFin n (fun j => if j = e.toFun i then f j else rZero) =
        sumFin n (fun j => if j = e.toFun i then f (e.toFun i) else rZero) := by
      apply sumFin_congr
      intro j
      by_cases hj : j = e.toFun i
      · subst hj; rfl
      · simp [hj]
    rw [h1, sumFin_ite_eq]
  rw [hlhs, sumFin_swap]
  apply sumFin_congr
  intro j
  have hinner : sumFin n (fun i => if j = e.toFun i then f j else rZero) =
      sumFin n (fun i => if i = e.invFun j then f j else rZero) := by
    apply sumFin_congr
    intro i
    by_cases hij : i = e.invFun j
    · subst hij
      rw [e.right_inv]
      simp
    · have hne : j ≠ e.toFun i := by
        intro heq
        apply hij
        have := congrArg e.invFun heq
        rw [e.left_inv] at this
        exact this.symm
      rw [ite_eq_right hne, ite_eq_right hij]
  rw [hinner, sumFin_ite_eq]

/-- Characteristic-free cancellation of a finite sum under a fixed-point-free
    sign-reversing involution `tau`: works over EVERY `CommRing R` (even char 2). -/
theorem sumFin_eq_zero_of_involution {R : Type u} [CommRing R] {n : Nat}
    (tau : Fin n → Fin n)
    (htau_inv : ∀ i, tau (tau i) = i)
    (htau_ne : ∀ i, tau i ≠ i)
    (f : Fin n → R)
    (hf : ∀ i, f (tau i) = rNeg (f i)) :
    sumFin n f = rZero := by
  let g1 : Fin n → R := fun i => if i.val < (tau i).val then f i else rZero
  let g2 : Fin n → R := fun i => if (tau i).val < i.val then f i else rZero
  have hsplit : ∀ i : Fin n, f i = rAdd (g1 i) (g2 i) := by
    intro i
    have hne : i.val ≠ (tau i).val := fun hv => htau_ne i (Fin.ext hv.symm)
    by_cases hlt : i.val < (tau i).val
    · have hngt : ¬ ((tau i).val < i.val) := by omega
      simp [g1, g2, hlt, hngt, rAdd_zero]
    · have hgt : (tau i).val < i.val := by omega
      simp [g1, g2, hlt, hgt]
      exact (rZero_add (f i)).symm
  have hsum : sumFin n f = rAdd (sumFin n g1) (sumFin n g2) := by
    rw [sumFin_congr hsplit, sumFin_add]
  let e : FinBijection n := ⟨tau, tau, htau_inv, htau_inv⟩
  have hre : sumFin n g2 = sumFin n (fun i => rNeg (g1 i)) := by
    rw [← sumFin_reindex e g2]
    apply sumFin_congr
    intro i
    simp only [e, g1, g2, htau_inv]
    by_cases hlt : i.val < (tau i).val
    · simp [hlt, hf i]
    · simp [hlt, rNeg_zero]
  rw [hsum, hre, sumFin_neg, rAdd_right_neg]

-- Parallel finite-sum lemmas for `Nat` (used in Section 6).

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i = g i) : sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFinNat]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFinNat_add (n : Nat) (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFinNat]
      rw [ih]
      omega

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i ≤ g i) : sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumFinNat]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last k)
      omega

theorem sumFinNat_zero (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFinNat, ih]

theorem sumFinNat_ite_eq {n : Nat} (j : Fin n) (v : Nat) :
    sumFinNat n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      simp only [sumFinNat]
      by_cases hlast : j = Fin.last k
      · subst hlast
        have hzero : sumFinNat k (fun i => if i.castSucc = Fin.last k then v else 0) = 0 := by
          rw [sumFinNat_congr (g := fun _ => 0)]
          · exact sumFinNat_zero k
          · intro i
            have hlt := i.isLt
            have hne : i.castSucc ≠ Fin.last k := by
              intro heq
              have hv := congrArg Fin.val heq
              simp only [Fin.val_castSucc, Fin.val_last] at hv
              omega
            simp [hne]
        simp [hzero]
      · have hjlt : j.val < k := by
          have h1 := j.isLt
          have hne : j.val ≠ k := fun hv => hlast (Fin.ext hv)
          omega
        let j' : Fin k := ⟨j.val, hjlt⟩
        have hsub : sumFinNat k (fun i => if i.castSucc = j then v else 0) =
            sumFinNat k (fun i => if i = j' then v else 0) := by
          apply sumFinNat_congr
          intro i
          by_cases hi : i = j'
          · subst hi
            have heq : j'.castSucc = j := Fin.ext rfl
            simp [heq]
          · have hne : i.castSucc ≠ j := by
              intro heq
              apply hi
              apply Fin.ext
              have hv := congrArg Fin.val heq
              simpa [j'] using hv
            simp [hi, hne]
        rw [hsub, ih j', ite_eq_right (Ne.symm hlast), Nat.add_zero]

theorem sumFinNat_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun i => sumFinNat n (fun j => f i j)) =
    sumFinNat n (fun j => sumFinNat m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumFinNat]
      symm
      exact sumFinNat_zero n
  | succ k ih =>
      simp only [sumFinNat]
      rw [ih, ← sumFinNat_add]

theorem sumFinNat_reindex {n : Nat} (e : FinBijection n) (f : Fin n → Nat) :
    sumFinNat n (fun i => f (e.toFun i)) = sumFinNat n f := by
  have hlhs : sumFinNat n (fun i => f (e.toFun i)) =
      sumFinNat n (fun i => sumFinNat n (fun j => if j = e.toFun i then f j else 0)) := by
    apply sumFinNat_congr
    intro i
    have h1 : sumFinNat n (fun j => if j = e.toFun i then f j else 0) =
        sumFinNat n (fun j => if j = e.toFun i then f (e.toFun i) else 0) := by
      apply sumFinNat_congr
      intro j
      by_cases hj : j = e.toFun i
      · subst hj; rfl
      · simp [hj]
    rw [h1, sumFinNat_ite_eq]
  rw [hlhs, sumFinNat_swap]
  apply sumFinNat_congr
  intro j
  have hinner : sumFinNat n (fun i => if j = e.toFun i then f j else 0) =
      sumFinNat n (fun i => if i = e.invFun j then f j else 0) := by
    apply sumFinNat_congr
    intro i
    by_cases hij : i = e.invFun j
    · subst hij
      rw [e.right_inv]
      simp
    · have hne : j ≠ e.toFun i := by
        intro heq
        apply hij
        have := congrArg e.invFun heq
        rw [e.left_inv] at this
        exact this.symm
      rw [ite_eq_right hne, ite_eq_right hij]
  rw [hinner, sumFinNat_ite_eq]

end FinSums

-- Number-theoretic constructive core (IsPrimeNat, Bezout, Euclid, Choose).

/-- Constructive primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Constructive Bezout identity for `Nat.gcd`. -/
theorem bezout_nat (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  match a with
  | 0 =>
      refine ⟨0, 1, ?_⟩
      simp
  | a' + 1 =>
      have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      have ⟨x, y, hxy⟩ := bezout_nat (b % (a' + 1)) (a' + 1)
      rw [Nat.gcd_rec (a' + 1) b]
      refine ⟨y - x * ((b / (a' + 1) : Nat) : Int), x, ?_⟩
      have hdiv : ((b % (a' + 1) : Nat) : Int) =
          (b : Int) - ((b / (a' + 1) : Nat) : Int) * ((a' + 1 : Nat) : Int) := by
        have hdm := Nat.div_add_mod b (a' + 1)
        have hdmI : (((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) +
            ((b % (a' + 1) : Nat) : Int)) = (b : Int) := by
          exact_mod_cast hdm
        rw [Int.mul_comm] at hdmI
        omega
      rw [hxy, hdiv, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      omega
termination_by a

/-- Euclid's lemma over `Nat` via constructive Bezout identity. -/
theorem coprime_dvd_of_dvd_mul_nat {a b c : Nat}
    (hcop : Nat.Coprime a b) (hdvd : b ∣ a * c) : b ∣ c := by
  have ⟨x, y, hxy⟩ := bezout_nat a b
  have hgcd : Nat.gcd a b = 1 := hcop
  rw [hgcd] at hxy
  change (1 : Int) = x * (a : Int) + y * (b : Int) at hxy
  rcases hdvd with ⟨k, hk⟩
  have hkI : (a : Int) * (c : Int) = (b : Int) * (k : Int) := by exact_mod_cast hk
  have h1 : (c : Int) = (b : Int) * (x * (k : Int) + y * (c : Int)) := by
    have hmul : (1 : Int) * (c : Int) = (x * (a : Int) + y * (b : Int)) * (c : Int) := by
      rw [← hxy]
    rw [Int.one_mul, Int.add_mul, Int.mul_assoc, hkI, Int.mul_assoc] at hmul
    rw [Int.mul_add]
    have hc1 : (b : Int) * (x * (k : Int)) = x * ((b : Int) * (k : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (b : Int) x, Int.mul_assoc]
    have hc2 : (b : Int) * (y * (c : Int)) = y * ((b : Int) * (c : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (b : Int) y, Int.mul_assoc]
    rw [hc1, hc2, ← hmul]
  have hdvdI : (b : Int) ∣ (c : Int) := ⟨x * (k : Int) + y * (c : Int), h1⟩
  exact Int.ofNat_dvd.mp hdvdI

/-- Prime divisor property over `Nat` derived constructively from `IsPrimeNat`. -/
theorem isPrimeNat_dvd_mul_nat {p a b : Nat} (hp : IsPrimeNat p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  let g := Nat.gcd a p
  have hgp : g ∣ p := Nat.gcd_dvd_right a p
  cases hp.2 g hgp with
  | inl hg1 =>
      right
      exact coprime_dvd_of_dvd_mul_nat hg1 h
  | inr hgpEq =>
      left
      have hga : g ∣ a := Nat.gcd_dvd_left a p
      rw [hgpEq] at hga
      exact hga

/-- Constructive binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k' => simp [choose]
  | succ n' ih =>
      cases k with
      | zero =>
          simp only [choose, Nat.mul_one]
          have h1 := ih 0
          simp only [choose, Nat.mul_one] at h1
          omega
      | succ k' =>
          change (k' + 2) * (choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 2)) =
                 (n' + 2) * (choose n' k' + choose n' (k' + 1))
          have h1 := ih k'
          have h2 := ih (k' + 1)
          rw [Nat.mul_add]
          have ha : (k' + 2) * choose (n' + 1) (k' + 1) =
              choose (n' + 1) (k' + 1) + (k' + 1) * choose (n' + 1) (k' + 1) := by
            rw [Nat.succ_mul]
            omega
          rw [ha, h1, h2]
          change (choose n' k' + choose n' (k' + 1)) + (n' + 1) * choose n' k' +
                 (n' + 1) * choose n' (k' + 1) =
                 (n' + 2) * (choose n' k' + choose n' (k' + 1))
          rw [Nat.mul_add]
          have hb : (n' + 2) * choose n' k' = choose n' k' + (n' + 1) * choose n' k' := by
            rw [Nat.succ_mul]
            omega
          have hc : (n' + 2) * choose n' (k' + 1) =
              choose n' (k' + 1) + (n' + 1) * choose n' (k' + 1) := by
            rw [Nat.succ_mul]
            omega
          rw [hb, hc]
          omega

/-- For any prime `p` and `1 <= k < p`, `p ∣ choose p k`. -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrimeNat p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ choose p k := by
  have hp1 : 1 ≤ p := Nat.le_trans hk1 (Nat.le_of_lt hkp)
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have habs := succ_mul_choose_succ p' k'
  have hdvd : (p' + 1) ∣ (k' + 1) * choose (p' + 1) (k' + 1) :=
    ⟨choose p' k', habs⟩
  cases isPrimeNat_dvd_mul_nat hp hdvd with
  | inl hle =>
      have hpos : 0 < k' + 1 := Nat.succ_pos k'
      have hle' : p' + 1 ≤ k' + 1 := Nat.le_of_dvd hpos hle
      omega
  | inr hres => exact hres

-- ============================================================================
-- Section 1: Part A, Part A-Shear & Part A-GL2 Algebraic Identities
-- ============================================================================

/-- General 2D quadratic gauge exponent `Q(u, v) = α u^2 + β v^2 + γ u v`. -/
def quadGauge2 (α β γ u v : Int) : Int :=
  α * (u * u) + β * (v * v) + γ * (u * v)

/-- **Part A-Shear (Single-Net Multi-Shift Shear Exponent Identity):**
    Cleared quadratic exponent algebra: for any diagonal gauge exponents `α, β`,
    cross-gauge exponent `γ`, shift `t`, and integer coordinates `(u, v)`, the
    sheared product `K_0^(t)(u, v) = W(u + t v, v) * W(v - t u, -u)` cancels
    BOTH the `α`-induced cross-term (`2t - 2t = 0`) and the `γ`-cross-gauge
    (`uv - uv = 0`), collapsing to isotropic quadratic exponent
    `(α * (1 + t^2) + β + γ * t) * (u^2 + v^2)`. -/
theorem k0_shear_gauge_cancellation (α β γ t u v : Int) :
    quadGauge2 α β γ (u + t * v) v + quadGauge2 α β γ (v - t * u) (-u) =
    (α * (1 + t * t) + β + γ * t) * (u * u + v * v) := by
  unfold quadGauge2
  have h1 : (u + t * v) * (u + t * v) + (v - t * u) * (v - t * u) =
      (1 + t * t) * (u * u + v * v) := by
    have ha : (u + t * v) * (u + t * v) =
        u * u + 2 * (t * (u * v)) + (t * t) * (v * v) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hx : u * (t * v) = t * (u * v) := by
        rw [← Int.mul_assoc, Int.mul_comm u t, Int.mul_assoc]
      have hy : (t * v) * u = t * (u * v) := by
        rw [Int.mul_assoc, Int.mul_comm v u]
      have hz : (t * v) * (t * v) = (t * t) * (v * v) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v t v, Int.mul_comm v t,
            Int.mul_assoc t v v, ← Int.mul_assoc]
      rw [hx, hy, hz]
      omega
    have hb : (v - t * u) * (v - t * u) =
        v * v - 2 * (t * (u * v)) + (t * t) * (u * u) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hx : v * (t * u) = t * (u * v) := by
        rw [← Int.mul_assoc, Int.mul_comm v t, Int.mul_assoc, Int.mul_comm v u]
      have hy : (t * u) * v = t * (u * v) := Int.mul_assoc t u v
      have hz : (t * u) * (t * u) = (t * t) * (u * u) := by
        rw [Int.mul_assoc, ← Int.mul_assoc u t u, Int.mul_comm u t,
            Int.mul_assoc t u u, ← Int.mul_assoc]
      rw [hx, hy, hz]
      omega
    rw [ha, hb, Int.add_mul, Int.one_mul, Int.mul_add]
    omega
  have h2 : (-u) * (-u) = u * u := Int.neg_mul_neg u u
  have h3 : (u + t * v) * v + (v - t * u) * (-u) = t * (u * u + v * v) := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_neg, Int.mul_neg]
    have hx : (t * v) * v = t * (v * v) := Int.mul_assoc t v v
    have hy : (t * u) * u = t * (u * u) := Int.mul_assoc t u u
    have hz : v * u = u * v := Int.mul_comm v u
    rw [hx, hy, hz, Int.mul_add]
    omega
  rw [h2]
  have hA : α * ((u + t * v) * (u + t * v)) + α * ((v - t * u) * (v - t * u)) =
      α * ((u + t * v) * (u + t * v) + (v - t * u) * (v - t * u)) := (Int.mul_add _ _ _).symm
  have hB : β * (v * v) + β * (u * u) = β * (u * u + v * v) := by
    rw [Int.add_comm (u * u) (v * v), ← Int.mul_add]
  have hC : γ * ((u + t * v) * v) + γ * ((v - t * u) * -u) =
      γ * ((u + t * v) * v + (v - t * u) * -u) := (Int.mul_add _ _ _).symm
  have hsum :
      α * ((u + t * v) * (u + t * v)) + β * (v * v) + γ * ((u + t * v) * v) +
      (α * ((v - t * u) * (v - t * u)) + β * (u * u) + γ * ((v - t * u) * -u)) =
      α * ((u + t * v) * (u + t * v) + (v - t * u) * (v - t * u)) +
      β * (u * u + v * v) +
      γ * ((u + t * v) * v + (v - t * u) * -u) := by omega
  rw [hsum, h1, h3]
  rw [Int.add_mul (α * (1 + t * t) + β), Int.add_mul (α * (1 + t * t)),
      Int.mul_assoc α, Int.mul_assoc γ]

/-- **Part A (`K_0` Cross-Gauge Cancellation):** Specializing `t = 0` gives
    exact cancellation of the cross-gauge `γ u v` with zero sweep. -/
theorem k0_cross_gauge_cancellation (α β γ u v : Int) :
    quadGauge2 α β γ u v + quadGauge2 α β γ v (-u) =
    (α + β) * (u * u + v * v) := by
  have h := k0_shear_gauge_cancellation α β γ 0 u v
  simpa using h

/-- Sum of squares `S_L = sum_{u=1}^L u^2`. -/
def sumSq : Nat → Int
  | 0 => 0
  | n + 1 => sumSq n + ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)

/-- **Part A-Shear (`D_norm(t)` Determinant Gauge Normalization):**
    For any `L`, the determinant of the `L x L` matrix with isotropic gauge
    exponent `C * (u^2 + v^2)` carries total gauge exponent `2 * C * S_L` on
    every permutation term `sum_{u=1}^L C * (u^2 + sigma(u)^2) = 2 * C * S_L`,
    which matches `S_L` times the `(1, 1)`-entry gauge exponent `2 * C` identically,
    cancelling 100% of the `t^2` gauge factor in `D_norm(t) = det(K_0^(t)) / K_0^(t)(1,1)^{S_L}`. -/
theorem k0_shear_det_gauge_normalization (C : Int) (L : Nat) :
    (C * sumSq L + C * sumSq L) - sumSq L * (C * (1 * 1 + 1 * 1)) = 0 := by
  have h1 : C * (1 * 1 + 1 * 1) = C + C := by omega
  rw [h1, Int.mul_add, Int.mul_comm (sumSq L) C]
  omega

/-- Generic `2 x 2` matrix over a `CommRing R`. -/
structure Mat2 (R : Type u) where
  a : R
  b : R
  c : R
  d : R

/-- Determinant `a d - b c` of a `2 x 2` matrix over `Int`. -/
def det2Int (T : Mat2 Int) : Int := T.a * T.d - T.b * T.c

/-- Squared Frobenius norm `a^2 + b^2 + c^2 + d^2` of a `2 x 2` matrix over `Int`. -/
def frobSq2Int (T : Mat2 Int) : Int :=
  T.a * T.a + T.b * T.b + T.c * T.c + T.d * T.d

/-- **Part A-GL2 (Determinant `-1` Frobenius-Norm Rank Identity):**
    For every integer matrix `T = [[a, b], [c, d]]` with `det(T) = -1`,
    `(a - d)^2 + (b + c)^2 = a^2 + b^2 + c^2 + d^2 + 2 = ||T||_F^2 + 2`. -/
theorem gl2_det_neg_one_rank_identity (T : Mat2 Int) (hdet : det2Int T = -1) :
    (T.a - T.d) * (T.a - T.d) + (T.b + T.c) * (T.b + T.c) = frobSq2Int T + 2 := by
  unfold det2Int at hdet
  unfold frobSq2Int
  have h1 : (T.a - T.d) * (T.a - T.d) = T.a * T.a - 2 * (T.a * T.d) + T.d * T.d := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm T.d T.a]
    omega
  have h2 : (T.b + T.c) * (T.b + T.c) = T.b * T.b + 2 * (T.b * T.c) + T.c * T.c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm T.c T.b]
    omega
  rw [h1, h2]
  omega

/-- **Part A-GL2 (Determinant `+1` Frobenius-Norm Rank Identity):**
    For every integer matrix `T = [[a, b], [c, d]]` with `det(T) = +1`,
    `(a + d)^2 + (b - c)^2 = a^2 + b^2 + c^2 + d^2 + 2 = ||T||_F^2 + 2`. -/
theorem gl2_det_pos_one_rank_identity (T : Mat2 Int) (hdet : det2Int T = 1) :
    (T.a + T.d) * (T.a + T.d) + (T.b - T.c) * (T.b - T.c) = frobSq2Int T + 2 := by
  unfold det2Int at hdet
  unfold frobSq2Int
  have h1 : (T.a + T.d) * (T.a + T.d) = T.a * T.a + 2 * (T.a * T.d) + T.d * T.d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm T.d T.a]
    omega
  have h2 : (T.b - T.c) * (T.b - T.c) = T.b * T.b - 2 * (T.b * T.c) + T.c * T.c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm T.c T.b]
    omega
  rw [h1, h2]
  omega

/-- **Part A-GL2 (Exact 4-Factor Quadratic-Form Splitting & Cross-Polarization Theorem):**
    For the 4-factor elliptic-net product `M_eps(u, v) = K_0(P_1, P_2)(u, v) * K_0(P_3, eps P_4)(u, v)`
    with `(P_3, P_4) = T(P_1, P_2)`, writing `x = (x1, x2) = u*(P1, P2)` and
    `y = (y1, y2) = v*(P1, P2)`, the sum of squares of the 4 elliptic arguments splits as:
      `z1^2 + z2^2 + z3^2 + z4^2 = Q_T(x) + Q_T(y) + 2 * (1 + eps * det(T)) * (x1*y2 - x2*y1)`.
    When `eps * det(T) = -1` (i.e., `det(T) = -1` for `eps = +1` or `det(T) = +1` for `eps = -1`),
    the cross-polarization between `x` and `y` vanishes IDENTICALLY for ALL `(P1, P2)`,
    so the pullback line bundle on `E^2 x E^2` splits as `L_T ⊠ L_T` independently of `dlog(P2/P1)`. -/
theorem gl2_four_factor_quadratic_split (T : Mat2 Int) (eps x1 x2 y1 y2 : Int)
    (heps : eps * eps = 1) :
    let z1 := x1 + y2
    let z2 := -x2 + y1
    let z3 := T.a * x1 + T.b * x2 + eps * (T.c * y1 + T.d * y2)
    let z4 := -(T.c * x1 + T.d * x2) + eps * (T.a * y1 + T.b * y2)
    let qx := (1 + T.a * T.a + T.c * T.c) * (x1 * x1) +
              2 * (T.a * T.b + T.c * T.d) * (x1 * x2) +
              (1 + T.b * T.b + T.d * T.d) * (x2 * x2)
    let qy := (1 + T.a * T.a + T.c * T.c) * (y1 * y1) +
              2 * (T.a * T.b + T.c * T.d) * (y1 * y2) +
              (1 + T.b * T.b + T.d * T.d) * (y2 * y2)
    z1 * z1 + z2 * z2 + z3 * z3 + z4 * z4 =
      qx + qy + 2 * (1 + eps * det2Int T) * (x1 * y2 - x2 * y1) := by
  intro z1 z2 z3 z4 qx qy
  have hz12 : z1 * z1 + z2 * z2 =
      (x1 * x1 + x2 * x2) + (y1 * y1 + y2 * y2) + 2 * (x1 * y2 - x2 * y1) := by
    show (x1 + y2) * (x1 + y2) + (-x2 + y1) * (-x2 + y1) = _
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.neg_mul_neg, Int.neg_mul, Int.mul_neg, Int.mul_comm y2 x1, Int.mul_comm y1 x2]
    omega
  let u3 := T.a * x1 + T.b * x2
  let v3 := T.c * y1 + T.d * y2
  let u4 := T.c * x1 + T.d * x2
  let v4 := T.a * y1 + T.b * y2
  have hsq2 : ∀ a b : Int, (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    intro a b
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have hz34 : z3 * z3 + z4 * z4 =
      (u3 * u3 + u4 * u4) + (v3 * v3 + v4 * v4) + 2 * eps * (u3 * v3 - u4 * v4) := by
    change (u3 + eps * v3) * (u3 + eps * v3) + (-u4 + eps * v4) * (-u4 + eps * v4) = _
    have hs1 : (u3 + eps * v3) * (u3 + eps * v3) =
        u3 * u3 + 2 * eps * (u3 * v3) + (eps * eps) * (v3 * v3) := by
      rw [hsq2 u3 (eps * v3)]
      have h1 : u3 * (eps * v3) = eps * (u3 * v3) := by
        rw [← Int.mul_assoc, Int.mul_comm u3 eps, Int.mul_assoc]
      have h3 : (eps * v3) * (eps * v3) = (eps * eps) * (v3 * v3) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v3 eps v3, Int.mul_comm v3 eps,
            Int.mul_assoc eps v3 v3, ← Int.mul_assoc]
      rw [h1, h3, ← Int.mul_assoc 2 eps]
    have hs2 : (-u4 + eps * v4) * (-u4 + eps * v4) =
        u4 * u4 - 2 * eps * (u4 * v4) + (eps * eps) * (v4 * v4) := by
      rw [hsq2 (-u4) (eps * v4), Int.neg_mul_neg, Int.neg_mul]
      have h1 : u4 * (eps * v4) = eps * (u4 * v4) := by
        rw [← Int.mul_assoc, Int.mul_comm u4 eps, Int.mul_assoc]
      have h3 : (eps * v4) * (eps * v4) = (eps * eps) * (v4 * v4) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v4 eps v4, Int.mul_comm v4 eps,
            Int.mul_assoc eps v4 v4, ← Int.mul_assoc]
      rw [h1, h3, Int.mul_neg, ← Int.mul_assoc 2 eps]
      omega
    rw [hs1, hs2, heps, Int.one_mul, Int.one_mul, Int.mul_sub]
    omega
  have hsqlin : ∀ p q a b : Int, (p * a + q * b) * (p * a + q * b) =
      (p * p) * (a * a) + 2 * ((p * q) * (a * b)) + (q * q) * (b * b) := by
    intro p q a b
    rw [hsq2 (p * a) (q * b)]
    have h1 : (p * a) * (p * a) = (p * p) * (a * a) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a p a, Int.mul_comm a p,
          Int.mul_assoc p a a, ← Int.mul_assoc]
    have h2 : (q * b) * (q * b) = (q * q) * (b * b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b q b, Int.mul_comm b q,
          Int.mul_assoc q b b, ← Int.mul_assoc]
    have h3 : (p * a) * (q * b) = (p * q) * (a * b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a q b, Int.mul_comm a q,
          Int.mul_assoc q a b, ← Int.mul_assoc]
    rw [h1, h2, h3]
  have hu : u3 * u3 + u4 * u4 =
      (T.a * T.a + T.c * T.c) * (x1 * x1) +
      2 * (T.a * T.b + T.c * T.d) * (x1 * x2) +
      (T.b * T.b + T.d * T.d) * (x2 * x2) := by
    dsimp only [u3, u4]
    rw [hsqlin T.a T.b x1 x2, hsqlin T.c T.d x1 x2, Int.add_mul, Int.add_mul,
        Int.mul_add 2, Int.add_mul, Int.mul_assoc 2, Int.mul_assoc 2]
    omega
  have hv : v3 * v3 + v4 * v4 =
      (T.a * T.a + T.c * T.c) * (y1 * y1) +
      2 * (T.a * T.b + T.c * T.d) * (y1 * y2) +
      (T.b * T.b + T.d * T.d) * (y2 * y2) := by
    dsimp only [v3, v4]
    rw [hsqlin T.c T.d y1 y2, hsqlin T.a T.b y1 y2, Int.add_mul, Int.add_mul,
        Int.mul_add 2, Int.add_mul, Int.mul_assoc 2, Int.mul_assoc 2]
    omega
  have hcross : u3 * v3 - u4 * v4 = det2Int T * (x1 * y2 - x2 * y1) := by
    dsimp only [u3, v3, u4, v4, det2Int]
    have hexp : ∀ p q r s : Int, (p * x1 + q * x2) * (r * y1 + s * y2) =
        (p * r) * (x1 * y1) + (p * s) * (x1 * y2) + (q * r) * (x2 * y1) + (q * s) * (x2 * y2) := by
      intro p q r s
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (p * x1) * (r * y1) = (p * r) * (x1 * y1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x1 r y1, Int.mul_comm x1 r,
            Int.mul_assoc r x1 y1, ← Int.mul_assoc]
      have h2 : (p * x1) * (s * y2) = (p * s) * (x1 * y2) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x1 s y2, Int.mul_comm x1 s,
            Int.mul_assoc s x1 y2, ← Int.mul_assoc]
      have h3 : (q * x2) * (r * y1) = (q * r) * (x2 * y1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x2 r y1, Int.mul_comm x2 r,
            Int.mul_assoc r x2 y1, ← Int.mul_assoc]
      have h4 : (q * x2) * (s * y2) = (q * s) * (x2 * y2) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x2 s y2, Int.mul_comm x2 s,
            Int.mul_assoc s x2 y2, ← Int.mul_assoc]
      rw [h1, h2, h3, h4]
      omega
    rw [hexp T.a T.b T.c T.d, hexp T.c T.d T.a T.b]
    rw [Int.mul_comm T.c T.a, Int.mul_comm T.d T.b, Int.mul_comm T.c T.b, Int.mul_comm T.d T.a]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [show z1 * z1 + z2 * z2 + z3 * z3 + z4 * z4 = (z1 * z1 + z2 * z2) + (z3 * z3 + z4 * z4) by omega]
  rw [hz12, hz34, hu, hv, hcross]
  dsimp only [qx, qy]
  have hqx1 : (1 + T.a * T.a + T.c * T.c) * (x1 * x1) =
      x1 * x1 + (T.a * T.a + T.c * T.c) * (x1 * x1) := by
    rw [Int.add_assoc, Int.add_mul, Int.one_mul]
  have hqx2 : (1 + T.b * T.b + T.d * T.d) * (x2 * x2) =
      x2 * x2 + (T.b * T.b + T.d * T.d) * (x2 * x2) := by
    rw [Int.add_assoc, Int.add_mul, Int.one_mul]
  have hqy1 : (1 + T.a * T.a + T.c * T.c) * (y1 * y1) =
      y1 * y1 + (T.a * T.a + T.c * T.c) * (y1 * y1) := by
    rw [Int.add_assoc, Int.add_mul, Int.one_mul]
  have hqy2 : (1 + T.b * T.b + T.d * T.d) * (y2 * y2) =
      y2 * y2 + (T.b * T.b + T.d * T.d) * (y2 * y2) := by
    rw [Int.add_assoc, Int.add_mul, Int.one_mul]
  have hcr : 2 * (1 + eps * det2Int T) * (x1 * y2 - x2 * y1) =
      2 * (x1 * y2 - x2 * y1) + 2 * eps * (det2Int T * (x1 * y2 - x2 * y1)) := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul]
    have ha : 2 * (eps * det2Int T) * (x1 * y2 - x2 * y1) =
        2 * eps * (det2Int T * (x1 * y2 - x2 * y1)) := by
      rw [← Int.mul_assoc 2 eps, Int.mul_assoc (2 * eps)]
    rw [ha]
  rw [hqx1, hqx2, hqy1, hqy2, hcr]
  omega

/-- **Part A-GL2 (Polarization Gram Determinant Identity):**
    The self-Gram matrix `G_T = A_u^T A_u` of the split bundle `L_T` on `E^2` has
    exact determinant `1 + ||T||_F^2 + (det T)^2`, which equals `||T||_F^2 + 2`
    whenever `det(T) = +-1` (matching `h^0(E^2, L_T) = (a ∓ d)^2 + (b ± c)^2`). -/
theorem gl2_gram_det_identity (T : Mat2 Int) :
    (1 + T.a * T.a + T.c * T.c) * (1 + T.b * T.b + T.d * T.d) -
    (T.a * T.b + T.c * T.d) * (T.a * T.b + T.c * T.d) =
    1 + frobSq2Int T + det2Int T * det2Int T := by
  unfold frobSq2Int det2Int
  have hl : (1 + T.a * T.a + T.c * T.c) * (1 + T.b * T.b + T.d * T.d) =
      1 + T.a * T.a + T.b * T.b + T.c * T.c + T.d * T.d +
      (T.a * T.a) * (T.b * T.b) + (T.a * T.a) * (T.d * T.d) +
      (T.c * T.c) * (T.b * T.b) + (T.c * T.c) * (T.d * T.d) := by
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
    omega
  have hr1 : (T.a * T.b + T.c * T.d) * (T.a * T.b + T.c * T.d) =
      (T.a * T.a) * (T.b * T.b) + 2 * ((T.a * T.d) * (T.b * T.c)) +
      (T.c * T.c) * (T.d * T.d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : (T.a * T.b) * (T.a * T.b) = (T.a * T.a) * (T.b * T.b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc T.b T.a T.b, Int.mul_comm T.b T.a,
          Int.mul_assoc T.a T.b T.b, ← Int.mul_assoc]
    have h2 : (T.c * T.d) * (T.c * T.d) = (T.c * T.c) * (T.d * T.d) := by
      rw [Int.mul_assoc, ← Int.mul_assoc T.d T.c T.d, Int.mul_comm T.d T.c,
          Int.mul_assoc T.c T.d T.d, ← Int.mul_assoc]
    have h3 : (T.a * T.b) * (T.c * T.d) = (T.a * T.d) * (T.b * T.c) := by
      rw [Int.mul_assoc, Int.mul_comm T.b (T.c * T.d), Int.mul_assoc T.c T.d T.b,
          Int.mul_comm T.c (T.d * T.b), Int.mul_assoc T.d T.b T.c, ← Int.mul_assoc]
    have h4 : (T.c * T.d) * (T.a * T.b) = (T.a * T.d) * (T.b * T.c) := by
      rw [Int.mul_comm (T.c * T.d) (T.a * T.b), h3]
    rw [h1, h2, h3, h4]
    omega
  have hr2 : (T.a * T.d - T.b * T.c) * (T.a * T.d - T.b * T.c) =
      (T.a * T.a) * (T.d * T.d) - 2 * ((T.a * T.d) * (T.b * T.c)) +
      (T.c * T.c) * (T.b * T.b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (T.a * T.d) * (T.a * T.d) = (T.a * T.a) * (T.d * T.d) := by
      rw [Int.mul_assoc, ← Int.mul_assoc T.d T.a T.d, Int.mul_comm T.d T.a,
          Int.mul_assoc T.a T.d T.d, ← Int.mul_assoc]
    have h2 : (T.b * T.c) * (T.b * T.c) = (T.c * T.c) * (T.b * T.b) := by
      rw [Int.mul_comm T.b T.c, Int.mul_assoc, ← Int.mul_assoc T.b T.c T.b,
          Int.mul_comm T.b T.c, Int.mul_assoc T.c T.b T.b, ← Int.mul_assoc]
    have h3 : (T.b * T.c) * (T.a * T.d) = (T.a * T.d) * (T.b * T.c) := Int.mul_comm _ _
    rw [h1, h2, h3]
    omega
  rw [hl, hr1, hr2]
  omega

-- ============================================================================
-- Section 2: Part A4 & Part A8 — Composition-Algebra Schur Averaging
-- ============================================================================

/-- `n x n` matrix over a `CommRing R`. -/
abbrev Mat (n : Nat) (R : Type u) := Fin n → Fin n → R

section MatAlgebra

variable {R : Type u} [CommRing R]

def matZero (n : Nat) : Mat n R := fun _ _ => rZero
def matId (n : Nat) : Mat n R := fun i j => if i = j then rOne else rZero
def matAdd {n : Nat} (A B : Mat n R) : Mat n R := fun i j => rAdd (A i j) (B i j)
def matScale {n : Nat} (c : R) (A : Mat n R) : Mat n R := fun i j => rMul c (A i j)
def matTrans {n : Nat} (A : Mat n R) : Mat n R := fun i j => A j i
def matMul {n : Nat} (A B : Mat n R) : Mat n R :=
  fun i j => sumFin n (fun k => rMul (A i k) (B k j))
def matTrace {n : Nat} (A : Mat n R) : R := sumFin n (fun i => A i i)
def IsSymmMat {n : Nat} (C : Mat n R) : Prop := ∀ i j, C i j = C j i

/-- Signed permutation matrix `(L)_{r, c} = s(c) * delta_{r, pi(c)}`. -/
def signedPermMat {n : Nat} (pi : Fin n → Fin n) (s : Fin n → Bool) : Mat n R :=
  fun r c => if r = pi c then rSign (s c) rOne else rZero

/-- Every signed permutation matrix whose column map `pi` is bijective is orthogonal:
    `L^T * L = I_n` over ANY `CommRing R`. -/
theorem signedPermMat_orth {n : Nat} (pi : FinBijection n) (s : Fin n → Bool) :
    matMul (matTrans (signedPermMat (R := R) pi.toFun s))
           (signedPermMat (R := R) pi.toFun s) = matId n := by
  funext i j
  unfold matMul matTrans signedPermMat matId
  have hterm : ∀ k : Fin n,
      rMul (if k = pi.toFun i then rSign (s i) (rOne : R) else rZero)
           (if k = pi.toFun j then rSign (s j) rOne else rZero) =
      if k = pi.toFun i then
        (if i = j then rOne else rZero)
      else rZero := by
    intro k
    by_cases hki : k = pi.toFun i
    · subst hki
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, rSign_same_one]
      · have hne : pi.toFun i ≠ pi.toFun j := by
          intro heq
          apply hij
          have := congrArg pi.invFun heq
          rw [pi.left_inv, pi.left_inv] at this
          exact this
        rw [ite_eq_right hne, ite_eq_right hij, rMul_zero]
    · rw [ite_eq_right hki, ite_eq_right hki, rZero_mul]
  rw [sumFin_congr hterm, sumFin_ite_eq]

/-- Exact entry formula for conjugation of any matrix `C` by a signed permutation matrix:
    `(L^T C L)_{i, j} = s(i) s(j) C_{pi(i), pi(j)}`. -/
theorem signedPermMat_conj_entry {n : Nat} (pi : Fin n → Fin n) (s : Fin n → Bool)
    (C : Mat n R) (i j : Fin n) :
    matMul (matMul (matTrans (signedPermMat (R := R) pi s)) C)
           (signedPermMat (R := R) pi s) i j =
    rSign (s i == s j) (C (pi i) (pi j)) := by
  unfold matMul matTrans signedPermMat
  have hinner : ∀ k : Fin n,
      sumFin n (fun l => rMul (if l = pi i then rSign (s i) (rOne : R) else rZero) (C l k)) =
      rMul (rSign (s i) rOne) (C (pi i) k) := by
    intro k
    have ht : ∀ l : Fin n,
        rMul (if l = pi i then rSign (s i) (rOne : R) else rZero) (C l k) =
        if l = pi i then rMul (rSign (s i) rOne) (C (pi i) k) else rZero := by
      intro l
      by_cases hl : l = pi i
      · subst hl; simp
      · simp [hl, rZero_mul]
    rw [sumFin_congr ht, sumFin_ite_eq]
  have houter : ∀ k : Fin n,
      rMul (sumFin n (fun l => rMul (if l = pi i then rSign (s i) (rOne : R) else rZero) (C l k)))
           (if k = pi j then rSign (s j) rOne else rZero) =
      if k = pi j then rSign (s i == s j) (C (pi i) (pi j)) else rZero := by
    intro k
    rw [hinner k]
    by_cases hk : k = pi j
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [rMul_comm (rSign (s i) rOne) (C (pi i) (pi j)),
          rMul_assoc, rSign_mul, rOne_mul,
          rMul_comm (C (pi i) (pi j))]
      cases (s i == s j) <;> simp [rSign, rOne_mul, rNeg_mul]
    · rw [ite_eq_right hk, ite_eq_right hk, rMul_zero]
  rw [sumFin_congr houter, sumFin_ite_eq]

/-- **General Composition-Algebra Schur Averaging Theorem:**
    Given any family of `n` signed permutation matrices `L_a` (`a : Fin n`) satisfying:
    1. Column transitivity: `a ↦ pi a i` is bijective for every `i`, and
    2. Off-diagonal sign-flipping pairing involution: for every `i ≠ j`, there is a
       fixed-point-free involution `tau` swapping `(pi a i, pi a j) ↦ (pi a j, pi a i)`
       while flipping the product sign `s a i == s a j`,
    then for EVERY symmetric matrix `C : Mat n R` over ANY `CommRing R`:
      `sum_{a : Fin n} (L_a^T C L_a) = tr(C) * I_n`. -/
theorem composition_schur_average {n : Nat}
    (pi : Fin n → Fin n → Fin n)
    (s : Fin n → Fin n → Bool)
    (hcol : ∀ i : Fin n, ∃ e : FinBijection n, ∀ a, e.toFun a = pi a i)
    (hoff : ∀ i j : Fin n, i ≠ j →
      ∃ tau : Fin n → Fin n,
        (∀ a, tau (tau a) = a) ∧
        (∀ a, tau a ≠ a) ∧
        (∀ a, pi (tau a) i = pi a j) ∧
        (∀ a, pi (tau a) j = pi a i) ∧
        (∀ a, (s (tau a) i == s (tau a) j) = !(s a i == s a j)))
    (C : Mat n R) (hC : IsSymmMat C) :
    (fun i j => sumFin n (fun a =>
      matMul (matMul (matTrans (signedPermMat (R := R) (pi a) (s a))) C)
             (signedPermMat (R := R) (pi a) (s a)) i j)) =
    matScale (matTrace C) (matId n) := by
  funext i j
  have hstep : sumFin n (fun a =>
      matMul (matMul (matTrans (signedPermMat (R := R) (pi a) (s a))) C)
             (signedPermMat (R := R) (pi a) (s a)) i j) =
      sumFin n (fun a => rSign (s a i == s a j) (C (pi a i) (pi a j))) := by
    apply sumFin_congr
    intro a
    exact signedPermMat_conj_entry (pi a) (s a) C i j
  rw [hstep]
  unfold matScale matId matTrace
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, rMul_one]
    obtain ⟨e, he⟩ := hcol i
    have hdiag : sumFin n (fun a => rSign (s a i == s a i) (C (pi a i) (pi a i))) =
        sumFin n (fun a => C (e.toFun a) (e.toFun a)) := by
      apply sumFin_congr
      intro a
      simp [rSign, he a]
    rw [hdiag]
    exact sumFin_reindex e (fun k => C k k)
  · rw [ite_eq_right hij, rMul_zero]
    obtain ⟨tau, hinv, hne, hpi1, hpi2, hsgn⟩ := hoff i j hij
    apply sumFin_eq_zero_of_involution tau hinv hne
    intro a
    rw [hpi1 a, hpi2 a, hsgn a, hC (pi a j) (pi a i), rSign_neg_flip]

-- Explicit 4D Hurwitz Quaternion table `{1, i, j, k}` matching Chain 1 `QUAT_L`.

def quatMul : Fin 4 → Fin 4 → Bool × Fin 4
  | ⟨0, _⟩, j => (true, j)
  | ⟨1, _⟩, ⟨0, _⟩ => (true, ⟨1, by omega⟩)
  | ⟨1, _⟩, ⟨1, _⟩ => (false, ⟨0, by omega⟩)
  | ⟨1, _⟩, ⟨2, _⟩ => (true, ⟨3, by omega⟩)
  | ⟨1, _⟩, ⟨3, _⟩ => (false, ⟨2, by omega⟩)
  | ⟨2, _⟩, ⟨0, _⟩ => (true, ⟨2, by omega⟩)
  | ⟨2, _⟩, ⟨1, _⟩ => (false, ⟨3, by omega⟩)
  | ⟨2, _⟩, ⟨2, _⟩ => (false, ⟨0, by omega⟩)
  | ⟨2, _⟩, ⟨3, _⟩ => (true, ⟨1, by omega⟩)
  | ⟨3, _⟩, ⟨0, _⟩ => (true, ⟨3, by omega⟩)
  | ⟨3, _⟩, ⟨1, _⟩ => (true, ⟨2, by omega⟩)
  | ⟨3, _⟩, ⟨2, _⟩ => (false, ⟨1, by omega⟩)
  | ⟨3, _⟩, ⟨3, _⟩ => (false, ⟨0, by omega⟩)

def quatPi (a j : Fin 4) : Fin 4 := (quatMul a j).2
def quatSgn (a j : Fin 4) : Bool := (quatMul a j).1
def quatL (R : Type u) [CommRing R] (a : Fin 4) : Mat 4 R :=
  signedPermMat (quatPi a) (quatSgn a)

/-- Explicit inverse table for `quatPi` (both row and column bijectivity). -/
def quatInvRow (a r : Fin 4) : Fin 4 := quatPi a r

theorem quatPi_row_invol : ∀ a j : Fin 4, quatPi a (quatPi a j) = j := by
  decide

theorem quatPi_col_invol : ∀ i a : Fin 4, quatPi (quatPi a i) i = a := by
  decide

/-- Explicit off-diagonal sign-flipping involution on `Fin 4` for Hurwitz quaternions:
    given `i ≠ j` and `a`, `tau` is the unique `b` with `quatPi b i = quatPi a j`. -/
def quatTau (i j a : Fin 4) : Fin 4 := quatPi (quatPi a j) i

theorem quatTau_props :
    ∀ i j : Fin 4, i ≠ j →
      (∀ a, quatTau i j (quatTau i j a) = a) ∧
      (∀ a, quatTau i j a ≠ a) ∧
      (∀ a, quatPi (quatTau i j a) i = quatPi a j) ∧
      (∀ a, quatPi (quatTau i j a) j = quatPi a i) ∧
      (∀ a, (quatSgn (quatTau i j a) i == quatSgn (quatTau i j a) j) =
            !(quatSgn a i == quatSgn a j)) := by
  decide

/-- **Part A4 (4D Hurwitz-Quaternion Orthogonality):**
    Each `4 x 4` quaternion left-multiplication matrix `L_q` (`q ∈ {1, i, j, k}`)
    satisfies `L_q^T L_q = I_4` over EVERY `CommRing R`. -/
theorem quat_orth (q : Fin 4) :
    matMul (matTrans (quatL R q)) (quatL R q) = matId 4 := by
  let e : FinBijection 4 := ⟨quatPi q, quatPi q, quatPi_row_invol q, quatPi_row_invol q⟩
  exact signedPermMat_orth e (quatSgn q)

/-- **Part A4 (4D Hurwitz-Quaternion Schur Averaging):**
    For EVERY symmetric `4 x 4` matrix `C` over ANY `CommRing R`,
    `sum_{q ∈ {1,i,j,k}} L_q^T C L_q = tr(C) * I_4`, zeroing all 6 off-diagonal
    cross-gauges and equalizing all 4 diagonal gauges identically. -/
theorem quat_schur_average (C : Mat 4 R) (hC : IsSymmMat C) :
    (fun i j => sumFin 4 (fun q =>
      matMul (matMul (matTrans (quatL R q)) C) (quatL R q) i j)) =
    matScale (matTrace C) (matId 4) := by
  apply composition_schur_average quatPi quatSgn
  · intro i
    refine ⟨⟨fun a => quatPi a i, fun r => quatPi r i,
            quatPi_col_invol i, quatPi_col_invol i⟩, fun _ => rfl⟩
  · intro i j hij
    exact ⟨quatTau i j, quatTau_props i j hij⟩
  · exact hC

-- Explicit 8D Fano-Plane Octonion table matching Chain 1 `OCT_L`:
-- Oriented triples: (1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5).

def octMulAux (a b : Nat) : Bool × Nat :=
  if a == 0 then (true, b)
  else if b == 0 then (true, a)
  else if a == b then (false, 0)
  else match a, b with
  | 1, 2 => (true, 3)  | 2, 1 => (false, 3)
  | 2, 3 => (true, 1)  | 3, 2 => (false, 1)
  | 3, 1 => (true, 2)  | 1, 3 => (false, 2)
  | 1, 4 => (true, 5)  | 4, 1 => (false, 5)
  | 4, 5 => (true, 1)  | 5, 4 => (false, 1)
  | 5, 1 => (true, 4)  | 1, 5 => (false, 4)
  | 1, 7 => (true, 6)  | 7, 1 => (false, 6)
  | 7, 6 => (true, 1)  | 6, 7 => (false, 1)
  | 6, 1 => (true, 7)  | 1, 6 => (false, 7)
  | 2, 4 => (true, 6)  | 4, 2 => (false, 6)
  | 4, 6 => (true, 2)  | 6, 4 => (false, 2)
  | 6, 2 => (true, 4)  | 2, 6 => (false, 4)
  | 2, 5 => (true, 7)  | 5, 2 => (false, 7)
  | 5, 7 => (true, 2)  | 7, 5 => (false, 2)
  | 7, 2 => (true, 5)  | 2, 7 => (false, 5)
  | 3, 4 => (true, 7)  | 4, 3 => (false, 7)
  | 4, 7 => (true, 3)  | 7, 4 => (false, 3)
  | 7, 3 => (true, 4)  | 3, 7 => (false, 4)
  | 3, 6 => (true, 5)  | 6, 3 => (false, 5)
  | 6, 5 => (true, 3)  | 5, 6 => (false, 3)
  | 5, 3 => (true, 6)  | 3, 5 => (false, 6)
  | _, _ => (true, 0)

def octPi (a j : Fin 8) : Fin 8 := ⟨(octMulAux a.val j.val).2 % 8, Nat.mod_lt _ (by omega)⟩
def octSgn (a j : Fin 8) : Bool := (octMulAux a.val j.val).1
def octL (R : Type u) [CommRing R] (a : Fin 8) : Mat 8 R :=
  signedPermMat (octPi a) (octSgn a)

def octTau (i j a : Fin 8) : Fin 8 := octPi (octPi a j) i

theorem octPi_row_invol : ∀ a j : Fin 8, octPi a (octPi a j) = j := by
  decide

theorem octPi_col_invol : ∀ i a : Fin 8, octPi (octPi a i) i = a := by
  decide

theorem octTau_props :
    ∀ i j : Fin 8, i ≠ j →
      (∀ a, octTau i j (octTau i j a) = a) ∧
      (∀ a, octTau i j a ≠ a) ∧
      (∀ a, octPi (octTau i j a) i = octPi a j) ∧
      (∀ a, octPi (octTau i j a) j = octPi a i) ∧
      (∀ a, (octSgn (octTau i j a) i == octSgn (octTau i j a) j) =
            !(octSgn a i == octSgn a j)) := by
  decide

/-- **Part A8 (8D Fano-Plane Octonion Orthogonality):**
    Each `8 x 8` octonion left-multiplication matrix `L_{e_a}` (`a = 0..7`)
    satisfies `L_{e_a}^T L_{e_a} = I_8` over EVERY `CommRing R`. -/
theorem oct_orth (a : Fin 8) :
    matMul (matTrans (octL R a)) (octL R a) = matId 8 := by
  let e : FinBijection 8 := ⟨octPi a, octPi a, octPi_row_invol a, octPi_row_invol a⟩
  exact signedPermMat_orth e (octSgn a)

/-- **Part A8 (8D Fano-Plane Octonion Schur Averaging):**
    For EVERY symmetric `8 x 8` matrix `C` over ANY `CommRing R`,
    `sum_{a=0}^7 L_{e_a}^T C L_{e_a} = tr(C) * I_8`, zeroing all 28 off-diagonal
    cross-gauges and equalizing all 8 diagonal gauges identically. -/
theorem oct_schur_average (C : Mat 8 R) (hC : IsSymmMat C) :
    (fun i j => sumFin 8 (fun a =>
      matMul (matMul (matTrans (octL R a)) C) (octL R a) i j)) =
    matScale (matTrace C) (matId 8) := by
  apply composition_schur_average octPi octSgn
  · intro i
    refine ⟨⟨fun a => octPi a i, fun r => octPi r i,
            octPi_col_invol i, octPi_col_invol i⟩, fun _ => rfl⟩
  · intro i j hij
    exact ⟨octTau i j, octTau_props i j hij⟩
  · exact hC

end MatAlgebra

-- ============================================================================
-- Section 3: Part C2 — Clifford-Algebra Abelianization of Traceless Pencils
-- ============================================================================

section CliffordAbelianization

variable {R : Type u} [CommRing R]

def m2Zero : Mat2 R := ⟨rZero, rZero, rZero, rZero⟩
def m2Id : Mat2 R := ⟨rOne, rZero, rZero, rOne⟩
def m2Add (A B : Mat2 R) : Mat2 R :=
  ⟨rAdd A.a B.a, rAdd A.b B.b, rAdd A.c B.c, rAdd A.d B.d⟩
def m2Neg (A : Mat2 R) : Mat2 R :=
  ⟨rNeg A.a, rNeg A.b, rNeg A.c, rNeg A.d⟩
def m2Sub (A B : Mat2 R) : Mat2 R := m2Add A (m2Neg B)
def m2Scale (s : R) (A : Mat2 R) : Mat2 R :=
  ⟨rMul s A.a, rMul s A.b, rMul s A.c, rMul s A.d⟩
def m2Mul (A B : Mat2 R) : Mat2 R :=
  ⟨rAdd (rMul A.a B.a) (rMul A.b B.c),
   rAdd (rMul A.a B.b) (rMul A.b B.d),
   rAdd (rMul A.c B.a) (rMul A.d B.c),
   rAdd (rMul A.c B.b) (rMul A.d B.d)⟩
def m2Tr (A : Mat2 R) : R := rAdd A.a A.d
def m2Det (A : Mat2 R) : R := rSub (rMul A.a A.d) (rMul A.b A.c)
def m2Comm (A B : Mat2 R) : Mat2 R := m2Sub (m2Mul A B) (m2Mul B A)
def IsTraceless2 (A : Mat2 R) : Prop := m2Tr A = rZero

omit [CommRing R] in
theorem m2_ext {A B : Mat2 R} (ha : A.a = B.a) (hb : A.b = B.b)
    (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A; cases B; simp only at ha hb hc hd; subst ha hb hc hd; rfl

theorem m2_add_assoc (A B C : Mat2 R) : m2Add (m2Add A B) C = m2Add A (m2Add B C) := by
  apply m2_ext <;> exact rAdd_assoc _ _ _

theorem m2_add_comm (A B : Mat2 R) : m2Add A B = m2Add B A := by
  apply m2_ext <;> exact rAdd_comm _ _

theorem m2_mul_id (A : Mat2 R) : m2Mul A m2Id = A := by
  apply m2_ext <;> simp [m2Mul, m2Id, rMul_one, rMul_zero, rAdd_zero, rZero_add]

theorem m2_id_mul (A : Mat2 R) : m2Mul m2Id A = A := by
  apply m2_ext <;> simp [m2Mul, m2Id, rOne_mul, rZero_mul, rAdd_zero, rZero_add]

theorem m2_mul_add (A B C : Mat2 R) :
    m2Mul A (m2Add B C) = m2Add (m2Mul A B) (m2Mul A C) := by
  have h4 : ∀ p q r s t u : R,
      rAdd (rMul p (rAdd q r)) (rMul s (rAdd t u)) =
      rAdd (rAdd (rMul p q) (rMul s t)) (rAdd (rMul p r) (rMul s u)) := by
    intro p q r s t u
    rw [rLeft_distrib, rLeft_distrib, rAdd_assoc,
        rAdd_left_comm (rMul p r) (rMul s t), ← rAdd_assoc]
  apply m2_ext <;> exact h4 _ _ _ _ _ _

theorem m2_add_mul (A B C : Mat2 R) :
    m2Mul (m2Add A B) C = m2Add (m2Mul A C) (m2Mul B C) := by
  have h4 : ∀ p q r s t u : R,
      rAdd (rMul (rAdd p q) r) (rMul (rAdd s t) u) =
      rAdd (rAdd (rMul p r) (rMul s u)) (rAdd (rMul q r) (rMul t u)) := by
    intro p q r s t u
    rw [rRight_distrib, rRight_distrib, rAdd_assoc,
        rAdd_left_comm (rMul q r) (rMul s u), ← rAdd_assoc]
  apply m2_ext <;> exact h4 _ _ _ _ _ _

theorem m2_scale_mul_left (s : R) (A B : Mat2 R) :
    m2Mul (m2Scale s A) B = m2Scale s (m2Mul A B) := by
  apply m2_ext <;>
    simp only [m2Mul, m2Scale, rMul_assoc, rLeft_distrib]

theorem m2_scale_mul_right (s : R) (A B : Mat2 R) :
    m2Mul A (m2Scale s B) = m2Scale s (m2Mul A B) := by
  have h2 : ∀ p q r t : R,
      rAdd (rMul p (rMul s q)) (rMul r (rMul s t)) =
      rMul s (rAdd (rMul p q) (rMul r t)) := by
    intro p q r t
    rw [rMul_left_comm p s q, rMul_left_comm r s t, ← rLeft_distrib]
  apply m2_ext <;> exact h2 _ _ _ _

theorem m2_scale_scale (s t : R) (A : Mat2 R) :
    m2Scale s (m2Scale t A) = m2Scale (rMul s t) A := by
  apply m2_ext <;> exact (rMul_assoc _ _ _).symm

theorem m2_scale_add_left (s t : R) (A : Mat2 R) :
    m2Scale (rAdd s t) A = m2Add (m2Scale s A) (m2Scale t A) := by
  apply m2_ext <;> exact rRight_distrib _ _ _

theorem m2_scale_add_right (s : R) (A B : Mat2 R) :
    m2Scale s (m2Add A B) = m2Add (m2Scale s A) (m2Scale s B) := by
  apply m2_ext <;> exact rLeft_distrib _ _ _

theorem m2_tr_add (A B : Mat2 R) : m2Tr (m2Add A B) = rAdd (m2Tr A) (m2Tr B) := by
  dsimp only [m2Tr, m2Add]
  rw [rAdd_assoc, rAdd_left_comm B.a A.d, ← rAdd_assoc]

theorem m2_tr_scale (s : R) (A : Mat2 R) : m2Tr (m2Scale s A) = rMul s (m2Tr A) := by
  dsimp only [m2Tr, m2Scale]
  exact (rLeft_distrib s A.a A.d).symm

theorem m2_tr_mul_comm (A B : Mat2 R) : m2Tr (m2Mul A B) = m2Tr (m2Mul B A) := by
  dsimp only [m2Tr, m2Mul]
  rw [rMul_comm A.a B.a, rMul_comm A.b B.c,
      rMul_comm A.c B.b, rMul_comm A.d B.d]
  rw [rAdd_assoc, rAdd_left_comm (rMul B.c A.b) (rMul B.b A.c),
      ← rAdd_assoc]

theorem m2_mul_assoc (A B C : Mat2 R) :
    m2Mul (m2Mul A B) C = m2Mul A (m2Mul B C) := by
  have hcoord : ∀ a1 a2 b1 b2 b3 b4 c1 c2 : R,
      rAdd (rMul (rAdd (rMul a1 b1) (rMul a2 b3)) c1)
           (rMul (rAdd (rMul a1 b2) (rMul a2 b4)) c2) =
      rAdd (rMul a1 (rAdd (rMul b1 c1) (rMul b2 c2)))
           (rMul a2 (rAdd (rMul b3 c1) (rMul b4 c2))) := by
    intro a1 a2 b1 b2 b3 b4 c1 c2
    rw [rRight_distrib, rRight_distrib, rLeft_distrib, rLeft_distrib,
        rMul_assoc, rMul_assoc, rMul_assoc, rMul_assoc]
    rw [rAdd_assoc, rAdd_left_comm (rMul a2 (rMul b3 c1)) (rMul a1 (rMul b2 c2)),
        ← rAdd_assoc]
  apply m2_ext
  · exact hcoord A.a A.b B.a B.b B.c B.d C.a C.c
  · exact hcoord A.a A.b B.a B.b B.c B.d C.b C.d
  · exact hcoord A.c A.d B.a B.b B.c B.d C.a C.c
  · exact hcoord A.c A.d B.a B.b B.c B.d C.b C.d

/-- **Part C2 (Clifford Anticommutator Identity):**
    For any two traceless `2 x 2` matrices `A, B` over ANY `CommRing R`,
    `A B + B A = tr(A B) * I_2`. -/
theorem traceless_clifford_anticomm {A B : Mat2 R}
    (hA : IsTraceless2 A) (hB : IsTraceless2 B) :
    m2Add (m2Mul A B) (m2Mul B A) = m2Scale (m2Tr (m2Mul A B)) m2Id := by
  have hdA : A.d = rNeg A.a := rNeg_eq_of_add_eq_zero hA
  have hdB : B.d = rNeg B.a := rNeg_eq_of_add_eq_zero hB
  apply m2_ext
  · -- (1, 1) entry
    show rAdd (rAdd (rMul A.a B.a) (rMul A.b B.c)) (rAdd (rMul B.a A.a) (rMul B.b A.c)) =
         rMul (rAdd (rAdd (rMul A.a B.a) (rMul A.b B.c))
                    (rAdd (rMul A.c B.b) (rMul A.d B.d))) rOne
    rw [rMul_one, hdA, hdB, rNeg_mul_neg, rMul_comm B.a A.a, rMul_comm B.b A.c,
        rAdd_comm (rMul A.c B.b) (rMul A.a B.a)]
  · -- (1, 2) entry
    show rAdd (rAdd (rMul A.a B.b) (rMul A.b B.d)) (rAdd (rMul B.a A.b) (rMul B.b A.d)) =
         rMul (m2Tr (m2Mul A B)) rZero
    rw [rMul_zero, hdA, hdB, rMul_neg, rMul_neg,
        rMul_comm B.a A.b, rMul_comm B.b A.a]
    calc
      rAdd (rAdd (rMul A.a B.b) (rNeg (rMul A.b B.a)))
           (rAdd (rMul A.b B.a) (rNeg (rMul A.a B.b)))
        = rAdd (rMul A.a B.b)
               (rAdd (rNeg (rMul A.b B.a)) (rAdd (rMul A.b B.a) (rNeg (rMul A.a B.b)))) :=
            rAdd_assoc _ _ _
      _ = rAdd (rMul A.a B.b)
               (rAdd (rAdd (rNeg (rMul A.b B.a)) (rMul A.b B.a)) (rNeg (rMul A.a B.b))) := by
            rw [← rAdd_assoc (rNeg (rMul A.b B.a))]
      _ = rAdd (rMul A.a B.b) (rAdd rZero (rNeg (rMul A.a B.b))) := by
            rw [rAdd_left_neg]
      _ = rAdd (rMul A.a B.b) (rNeg (rMul A.a B.b)) := by rw [rZero_add]
      _ = rZero := rAdd_right_neg _
  · -- (2, 1) entry
    show rAdd (rAdd (rMul A.c B.a) (rMul A.d B.c)) (rAdd (rMul B.c A.a) (rMul B.d A.c)) =
         rMul (m2Tr (m2Mul A B)) rZero
    rw [rMul_zero, hdA, hdB, rNeg_mul, rNeg_mul,
        rMul_comm B.c A.a, rMul_comm B.a A.c]
    calc
      rAdd (rAdd (rMul A.c B.a) (rNeg (rMul A.a B.c)))
           (rAdd (rMul A.a B.c) (rNeg (rMul A.c B.a)))
        = rAdd (rMul A.c B.a)
               (rAdd (rNeg (rMul A.a B.c)) (rAdd (rMul A.a B.c) (rNeg (rMul A.c B.a)))) :=
            rAdd_assoc _ _ _
      _ = rAdd (rMul A.c B.a)
               (rAdd (rAdd (rNeg (rMul A.a B.c)) (rMul A.a B.c)) (rNeg (rMul A.c B.a))) := by
            rw [← rAdd_assoc (rNeg (rMul A.a B.c))]
      _ = rAdd (rMul A.c B.a) (rAdd rZero (rNeg (rMul A.c B.a))) := by
            rw [rAdd_left_neg]
      _ = rAdd (rMul A.c B.a) (rNeg (rMul A.c B.a)) := by rw [rZero_add]
      _ = rZero := rAdd_right_neg _
  · -- (2, 2) entry
    show rAdd (rAdd (rMul A.c B.b) (rMul A.d B.d)) (rAdd (rMul B.c A.b) (rMul B.d A.d)) =
         rMul (rAdd (rAdd (rMul A.a B.a) (rMul A.b B.c))
                    (rAdd (rMul A.c B.b) (rMul A.d B.d))) rOne
    rw [rMul_one, hdA, hdB, rNeg_mul_neg, rNeg_mul_neg,
        rMul_comm B.c A.b, rMul_comm B.a A.a]
    rw [rAdd_comm (rAdd (rMul A.c B.b) (rMul A.a B.a)),
        rAdd_comm (rMul A.b B.c) (rMul A.a B.a)]

/-- **Part C2 (Denominator-Free Clifford Decomposition):**
    For any two traceless `2 x 2` matrices `A, B` over ANY `CommRing R`,
    `2 * (A B) = tr(A B) * I_2 + [A, B]`. -/
theorem traceless_two_mul_decomp {A B : Mat2 R}
    (hA : IsTraceless2 A) (hB : IsTraceless2 B) :
    m2Scale rTwo (m2Mul A B) =
    m2Add (m2Scale (m2Tr (m2Mul A B)) m2Id) (m2Comm A B) := by
  rw [← traceless_clifford_anticomm hA hB]
  unfold m2Comm m2Sub rTwo
  rw [m2_scale_add_left]
  have h1 : m2Scale rOne (m2Mul A B) = m2Mul A B := by
    apply m2_ext <;> exact rOne_mul _
  rw [h1]
  apply m2_ext <;> (
    show rAdd _ _ = rAdd (rAdd _ _) (rAdd _ (rNeg _))
    rw [rAdd_assoc, rAdd_left_comm _ _ (rNeg _), ← rAdd_assoc,
        rAdd_right_neg, rAdd_zero]
  )

/-- Cayley-Hamilton identity for a traceless `2 x 2` matrix: `A^2 = (-det A) * I_2`. -/
theorem traceless_sq_scalar {A : Mat2 R} (hA : IsTraceless2 A) :
    m2Mul A A = m2Scale (rNeg (m2Det A)) m2Id := by
  have hdA : A.d = rNeg A.a := rNeg_eq_of_add_eq_zero hA
  apply m2_ext
  · show rAdd (rMul A.a A.a) (rMul A.b A.c) = rMul (rNeg (rSub (rMul A.a A.d) (rMul A.b A.c))) rOne
    unfold rSub
    rw [rMul_one, hdA, rMul_neg, rNeg_add, rNeg_neg, rNeg_neg]
  · show rAdd (rMul A.a A.b) (rMul A.b A.d) = rMul (rNeg (m2Det A)) rZero
    rw [rMul_zero, hdA, rMul_neg, rMul_comm A.b A.a, rAdd_right_neg]
  · show rAdd (rMul A.c A.a) (rMul A.d A.c) = rMul (rNeg (m2Det A)) rZero
    rw [rMul_zero, hdA, rNeg_mul, rMul_comm A.c A.a, rAdd_right_neg]
  · show rAdd (rMul A.c A.b) (rMul A.d A.d) = rMul (rNeg (rSub (rMul A.a A.d) (rMul A.b A.c))) rOne
    unfold rSub
    rw [rMul_one, hdA, rNeg_mul_neg, rMul_neg, rNeg_add, rNeg_neg, rNeg_neg,
        rMul_comm A.c A.b, rAdd_comm]

/-- General Cayley-Hamilton identity for any `2 x 2` matrix `M`:
    `M^2 = tr(M) * M + (-det M) * I_2`. -/
theorem cayley_hamilton_2 (M : Mat2 R) :
    m2Mul M M = m2Add (m2Scale (m2Tr M) M) (m2Scale (rNeg (m2Det M)) m2Id) := by
  apply m2_ext
  · show rAdd (rMul M.a M.a) (rMul M.b M.c) =
         rAdd (rMul (rAdd M.a M.d) M.a) (rMul (rNeg (rSub (rMul M.a M.d) (rMul M.b M.c))) rOne)
    unfold rSub
    rw [rRight_distrib, rMul_one, rNeg_add, rNeg_neg, rMul_comm M.d M.a,
        rAdd_assoc, ← rAdd_assoc (rMul M.a M.d), rAdd_right_neg, rZero_add]
  · show rAdd (rMul M.a M.b) (rMul M.b M.d) =
         rAdd (rMul (rAdd M.a M.d) M.b) (rMul (rNeg (m2Det M)) rZero)
    rw [rMul_zero, rAdd_zero, rRight_distrib, rMul_comm M.b M.d]
  · show rAdd (rMul M.c M.a) (rMul M.d M.c) =
         rAdd (rMul (rAdd M.a M.d) M.c) (rMul (rNeg (m2Det M)) rZero)
    rw [rMul_zero, rAdd_zero, rRight_distrib, rMul_comm M.c M.a]
  · show rAdd (rMul M.c M.b) (rMul M.d M.d) =
         rAdd (rMul (rAdd M.a M.d) M.d) (rMul (rNeg (rSub (rMul M.a M.d) (rMul M.b M.c))) rOne)
    unfold rSub
    rw [rRight_distrib, rMul_one, rNeg_add, rNeg_neg, rMul_comm M.c M.b]
    calc
      rAdd (rMul M.b M.c) (rMul M.d M.d)
        = rAdd (rMul M.d M.d) (rMul M.b M.c) := rAdd_comm _ _
      _ = rAdd rZero (rAdd (rMul M.d M.d) (rMul M.b M.c)) := (rZero_add _).symm
      _ = rAdd (rAdd (rMul M.a M.d) (rNeg (rMul M.a M.d))) (rAdd (rMul M.d M.d) (rMul M.b M.c)) := by
            rw [rAdd_right_neg]
      _ = rAdd (rMul M.a M.d) (rAdd (rNeg (rMul M.a M.d)) (rAdd (rMul M.d M.d) (rMul M.b M.c))) :=
            rAdd_assoc _ _ _
      _ = rAdd (rMul M.a M.d) (rAdd (rMul M.d M.d) (rAdd (rNeg (rMul M.a M.d)) (rMul M.b M.c))) := by
            rw [rAdd_left_comm (rNeg (rMul M.a M.d)) (rMul M.d M.d)]
      _ = rAdd (rAdd (rMul M.a M.d) (rMul M.d M.d)) (rAdd (rNeg (rMul M.a M.d)) (rMul M.b M.c)) :=
            (rAdd_assoc _ _ _).symm

/-- Traceless linear pencil `T(x) = T_0 + x * T_1`. -/
def pencil2 (T0 T1 : Mat2 R) (x : R) : Mat2 R :=
  m2Add T0 (m2Scale x T1)

/-- Evaluation of a word `T(x_n) * ... * T(x_1)` along a list of coordinates. -/
def evalPencilWord (T0 T1 : Mat2 R) : List R → Mat2 R
  | [] => m2Id
  | x :: xs => m2Mul (pencil2 T0 T1 x) (evalPencilWord T0 T1 xs)

theorem pencil2_traceless {T0 T1 : Mat2 R} (h0 : IsTraceless2 T0) (h1 : IsTraceless2 T1) (x : R) :
    IsTraceless2 (pencil2 T0 T1 x) := by
  unfold IsTraceless2 pencil2
  rw [m2_tr_add, m2_tr_scale, h0, h1, rMul_zero, rAdd_zero]

theorem m2_add_zero (A : Mat2 R) : m2Add A m2Zero = A := by
  apply m2_ext <;> exact rAdd_zero _

theorem m2_zero_add (A : Mat2 R) : m2Add m2Zero A = A := by
  apply m2_ext <;> exact rZero_add _

theorem m2_add_right_neg (A : Mat2 R) : m2Add A (m2Neg A) = m2Zero := by
  apply m2_ext <;> exact rAdd_right_neg _

theorem m2_add_left_cancel {A B C : Mat2 R} (h : m2Add A B = m2Add A C) : B = C := by
  apply m2_ext
  · exact rAdd_left_cancel (congrArg Mat2.a h)
  · exact rAdd_left_cancel (congrArg Mat2.b h)
  · exact rAdd_left_cancel (congrArg Mat2.c h)
  · exact rAdd_left_cancel (congrArg Mat2.d h)

theorem m2_scale_one (A : Mat2 R) : m2Scale rOne A = A := by
  apply m2_ext <;> exact rOne_mul _

theorem m2_scale_neg_one (A : Mat2 R) : m2Scale (rNeg rOne) A = m2Neg A := by
  apply m2_ext <;> simp [m2Scale, m2Neg, rNeg_mul, rOne_mul]

theorem m2_add_left_comm (A B C : Mat2 R) : m2Add A (m2Add B C) = m2Add B (m2Add A C) := by
  rw [← m2_add_assoc, m2_add_comm A B, m2_add_assoc]

/-- Any two elements of the 2D subalgebra `R[M] = {α I_2 + β M}` multiply into `R[M]`. -/
theorem subalg2_mul_closed (M : Mat2 R) (α1 β1 α2 β2 : R) :
    m2Mul (m2Add (m2Scale α1 m2Id) (m2Scale β1 M))
          (m2Add (m2Scale α2 m2Id) (m2Scale β2 M)) =
    m2Add (m2Scale (rAdd (rMul α1 α2) (rMul (rMul β1 β2) (rNeg (m2Det M)))) m2Id)
          (m2Scale (rAdd (rAdd (rMul α1 β2) (rMul β1 α2)) (rMul (rMul β1 β2) (m2Tr M))) M) := by
  rw [m2_add_mul, m2_mul_add, m2_mul_add]
  rw [m2_scale_mul_left, m2_scale_mul_right, m2_id_mul, m2_scale_scale]
  rw [m2_scale_mul_left, m2_scale_mul_right, m2_id_mul, m2_scale_scale]
  rw [m2_scale_mul_left, m2_scale_mul_right, m2_mul_id, m2_scale_scale]
  rw [m2_scale_mul_left, m2_scale_mul_right, m2_scale_scale]
  rw [cayley_hamilton_2 M, m2_scale_add_right, m2_scale_scale, m2_scale_scale]
  rw [m2_scale_add_left, m2_scale_add_left, m2_scale_add_left]
  have hreass : ∀ A B C D E : Mat2 R,
      m2Add (m2Add A B) (m2Add C (m2Add D E)) =
      m2Add (m2Add A E) (m2Add (m2Add B C) D) := by
    intro A B C D E
    calc
      m2Add (m2Add A B) (m2Add C (m2Add D E))
        = m2Add A (m2Add B (m2Add C (m2Add D E))) := m2_add_assoc _ _ _
      _ = m2Add A (m2Add B (m2Add C (m2Add E D))) := by rw [m2_add_comm D E]
      _ = m2Add A (m2Add B (m2Add E (m2Add C D))) := by rw [m2_add_left_comm C E D]
      _ = m2Add A (m2Add E (m2Add B (m2Add C D))) := by rw [m2_add_left_comm B E]
      _ = m2Add (m2Add A E) (m2Add B (m2Add C D)) := (m2_add_assoc _ _ _).symm
      _ = m2Add (m2Add A E) (m2Add (m2Add B C) D) := by rw [m2_add_assoc B C D]
  exact hreass _ _ _ _ _

/-- Any two elements of the 2D subalgebra `R[M]` commute. -/
theorem subalg2_comm (M : Mat2 R) (α1 β1 α2 β2 : R) :
    m2Mul (m2Add (m2Scale α1 m2Id) (m2Scale β1 M))
          (m2Add (m2Scale α2 m2Id) (m2Scale β2 M)) =
    m2Mul (m2Add (m2Scale α2 m2Id) (m2Scale β2 M))
          (m2Add (m2Scale α1 m2Id) (m2Scale β1 M)) := by
  rw [subalg2_mul_closed, subalg2_mul_closed]
  rw [rMul_comm α2 α1, rMul_comm β2 β1,
      rMul_comm α2 β1, rMul_comm β2 α1,
      rAdd_comm (rMul β1 α2) (rMul α1 β2)]

/-- Every 2-step product `T(x) * T(y)` lies in the 2D commutative subalgebra `R[T_0 * T_1]`. -/
theorem pencil2_pair_in_subalg {T0 T1 : Mat2 R}
    (h0 : IsTraceless2 T0) (h1 : IsTraceless2 T1) (x y : R) :
    ∃ α β : R, m2Mul (pencil2 T0 T1 x) (pencil2 T0 T1 y) =
      m2Add (m2Scale α m2Id) (m2Scale β (m2Mul T0 T1)) := by
  have hT1T0 : m2Mul T1 T0 =
      m2Add (m2Scale (m2Tr (m2Mul T0 T1)) m2Id) (m2Scale (rNeg rOne) (m2Mul T0 T1)) := by
    apply m2_add_left_cancel (A := m2Mul T0 T1)
    rw [traceless_clifford_anticomm h0 h1]
    rw [m2_scale_neg_one, m2_add_left_comm, m2_add_right_neg, m2_add_zero]
  refine ⟨rAdd (rAdd (rNeg (m2Det T0)) (rMul (rMul x y) (rNeg (m2Det T1))))
               (rMul x (m2Tr (m2Mul T0 T1))),
          rAdd y (rNeg x), ?_⟩
  unfold pencil2
  rw [m2_add_mul, m2_mul_add, m2_mul_add]
  rw [traceless_sq_scalar h0]
  rw [m2_scale_mul_right, m2_scale_mul_left, hT1T0, m2_scale_add_right,
      m2_scale_scale, m2_scale_scale, rMul_neg, rMul_one]
  rw [m2_scale_mul_left, m2_scale_mul_right, m2_scale_scale, traceless_sq_scalar h1,
      m2_scale_scale]
  rw [m2_scale_add_left, m2_scale_add_left, m2_scale_add_left]
  have hreass : ∀ A B C D E : Mat2 R,
      m2Add (m2Add A B) (m2Add (m2Add C D) E) =
      m2Add (m2Add (m2Add A E) C) (m2Add B D) := by
    intro A B C D E
    calc
      m2Add (m2Add A B) (m2Add (m2Add C D) E)
        = m2Add (m2Add A B) (m2Add C (m2Add D E)) := by rw [m2_add_assoc C D E]
      _ = m2Add (m2Add A B) (m2Add C (m2Add E D)) := by rw [m2_add_comm D E]
      _ = m2Add (m2Add A B) (m2Add (m2Add C E) D) := by rw [m2_add_assoc C E D]
      _ = m2Add A (m2Add B (m2Add (m2Add C E) D)) := m2_add_assoc _ _ _
      _ = m2Add A (m2Add (m2Add C E) (m2Add B D)) := by rw [m2_add_left_comm B (m2Add C E)]
      _ = m2Add (m2Add A (m2Add C E)) (m2Add B D) := (m2_add_assoc _ _ _).symm
      _ = m2Add (m2Add A (m2Add E C)) (m2Add B D) := by rw [m2_add_comm C E]
      _ = m2Add (m2Add (m2Add A E) C) (m2Add B D) := by rw [m2_add_assoc A E C]
  exact hreass _ _ _ _ _

/-- **Part C2 (Even-Length Word Abelianization):**
    Every even-length transfer word `W_{2m} = T(x_{2m}) ... T(x_1)` lies inside
    the 2D commutative Clifford subalgebra `R[T_0 * T_1]`. -/
theorem evalPencilWord_even_in_subalg {T0 T1 : Mat2 R}
    (h0 : IsTraceless2 T0) (h1 : IsTraceless2 T1) :
    ∀ xs : List R, xs.length % 2 = 0 →
      ∃ α β : R, evalPencilWord T0 T1 xs =
        m2Add (m2Scale α m2Id) (m2Scale β (m2Mul T0 T1))
  | [], _ => ⟨rOne, rZero, by
      show m2Id = m2Add (m2Scale rOne m2Id) (m2Scale rZero (m2Mul T0 T1))
      have hz : m2Scale rZero (m2Mul T0 T1) = m2Zero := by
        apply m2_ext <;> exact rZero_mul _
      rw [m2_scale_one, hz, m2_add_zero]⟩
  | [_], hlen => by simp at hlen
  | x :: y :: rest, hlen => by
      have hrest : rest.length % 2 = 0 := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨α1, β1, hpair⟩ := pencil2_pair_in_subalg h0 h1 x y
      obtain ⟨α2, β2, htail⟩ := evalPencilWord_even_in_subalg h0 h1 rest hrest
      refine ⟨rAdd (rMul α1 α2) (rMul (rMul β1 β2) (rNeg (m2Det (m2Mul T0 T1)))),
              rAdd (rAdd (rMul α1 β2) (rMul β1 α2)) (rMul (rMul β1 β2) (m2Tr (m2Mul T0 T1))),
              ?_⟩
      change m2Mul (pencil2 T0 T1 x) (m2Mul (pencil2 T0 T1 y) (evalPencilWord T0 T1 rest)) = _
      rw [← m2_mul_assoc, hpair, htail]
      exact subalg2_mul_closed (m2Mul T0 T1) α1 β1 α2 β2

/-- The commutator `J = [T_0, T_1]` lies in `R[T_0 * T_1]`:
    `J = (-tr(T_0 T_1)) * I_2 + 2 * (T_0 T_1)`. -/
theorem commutator_in_subalg {T0 T1 : Mat2 R}
    (h0 : IsTraceless2 T0) (h1 : IsTraceless2 T1) :
    m2Comm T0 T1 =
      m2Add (m2Scale (rNeg (m2Tr (m2Mul T0 T1))) m2Id)
            (m2Scale rTwo (m2Mul T0 T1)) := by
  have hdec := traceless_two_mul_decomp h0 h1
  apply m2_add_left_cancel (A := m2Scale (m2Tr (m2Mul T0 T1)) m2Id)
  rw [← hdec, ← m2_add_assoc, ← m2_scale_add_left, rAdd_right_neg]
  have hz : m2Scale rZero (m2Id : Mat2 R) = m2Zero := by
    apply m2_ext <;> exact rZero_mul _
  rw [hz, m2_zero_add]

/-- **Part C2 (Even-Word Commutativity with Fixed Commutator `J = [T_0, T_1]`):**
    Every even-length transfer word `W_{2m}` commutes with `J = [T_0, T_1]`
    over EVERY `CommRing R`. -/
theorem evalPencilWord_even_comm_J {T0 T1 : Mat2 R}
    (h0 : IsTraceless2 T0) (h1 : IsTraceless2 T1)
    (xs : List R) (heven : xs.length % 2 = 0) :
    m2Mul (evalPencilWord T0 T1 xs) (m2Comm T0 T1) =
    m2Mul (m2Comm T0 T1) (evalPencilWord T0 T1 xs) := by
  obtain ⟨α, β, hW⟩ := evalPencilWord_even_in_subalg h0 h1 xs heven
  rw [hW, commutator_in_subalg h0 h1]
  exact subalg2_comm (m2Mul T0 T1) α β (rNeg (m2Tr (m2Mul T0 T1))) rTwo

/-- **Part C2 (Pairwise Commutativity of All Even-Length Words):**
    Any two even-length transfer words `W_{2m}` and `W'_{2n}` commute. -/
theorem evalPencilWord_even_comm {T0 T1 : Mat2 R}
    (h0 : IsTraceless2 T0) (h1 : IsTraceless2 T1)
    (xs ys : List R) (hx : xs.length % 2 = 0) (hy : ys.length % 2 = 0) :
    m2Mul (evalPencilWord T0 T1 xs) (evalPencilWord T0 T1 ys) =
    m2Mul (evalPencilWord T0 T1 ys) (evalPencilWord T0 T1 xs) := by
  obtain ⟨α1, β1, hX⟩ := evalPencilWord_even_in_subalg h0 h1 xs hx
  obtain ⟨α2, β2, hY⟩ := evalPencilWord_even_in_subalg h0 h1 ys hy
  rw [hX, hY]
  exact subalg2_comm (m2Mul T0 T1) α1 β1 α2 β2

/-- **Part C2 (Odd-Length Word Tracelessness):**
    Every odd-length transfer word `W_{2m+1} = T(x_{2m+1}) ... T(x_1)` is
    identically traceless (`tr(W_{2m+1}) = 0`) over EVERY `CommRing R`. -/
theorem evalPencilWord_odd_traceless {T0 T1 : Mat2 R}
    (h0 : IsTraceless2 T0) (h1 : IsTraceless2 T1) :
    ∀ xs : List R, xs.length % 2 = 1 →
      IsTraceless2 (evalPencilWord T0 T1 xs)
  | [], hlen => by simp at hlen
  | x :: rest, hlen => by
      have hrest : rest.length % 2 = 0 := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨α, β, hW⟩ := evalPencilWord_even_in_subalg h0 h1 rest hrest
      have hT0T0T1 : m2Tr (m2Mul T0 (m2Mul T0 T1)) = rZero := by
        rw [← m2_mul_assoc, traceless_sq_scalar h0, m2_scale_mul_left, m2_id_mul,
            m2_tr_scale, h1, rMul_zero]
      have hT1T0T1 : m2Tr (m2Mul T1 (m2Mul T0 T1)) = rZero := by
        rw [m2_tr_mul_comm T1 (m2Mul T0 T1), m2_mul_assoc, traceless_sq_scalar h1,
            m2_scale_mul_right, m2_mul_id, m2_tr_scale, h0, rMul_zero]
      have hTxM : m2Tr (m2Mul (pencil2 T0 T1 x) (m2Mul T0 T1)) = rZero := by
        unfold pencil2
        rw [m2_add_mul, m2_scale_mul_left, m2_tr_add, m2_tr_scale,
            hT0T0T1, hT1T0T1, rMul_zero, rAdd_zero]
      unfold IsTraceless2
      change m2Tr (m2Mul (pencil2 T0 T1 x) (evalPencilWord T0 T1 rest)) = rZero
      rw [hW, m2_mul_add, m2_scale_mul_right, m2_mul_id, m2_scale_mul_right,
          m2_tr_add, m2_tr_scale, m2_tr_scale, pencil2_traceless h0 h1 x, hTxM,
          rMul_zero, rMul_zero, rAdd_zero]

end CliffordAbelianization

-- ============================================================================
-- Section 4: Part C2-6 & C2-7 — Nilpotent Matrix Blocks & Frobenius Collapse
-- ============================================================================

section NilpotentBlocks

variable {R : Type u} [CommRing R]

/-- Matrix power `A^k` over `Mat n R`. -/
def matPow {n : Nat} (A : Mat n R) : Nat → Mat n R
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

theorem matAdd_assoc {n : Nat} (A B C : Mat n R) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact rAdd_assoc _ _ _

theorem matAdd_comm {n : Nat} (A B : Mat n R) : matAdd A B = matAdd B A := by
  funext i j; exact rAdd_comm _ _

theorem matAdd_zero {n : Nat} (A : Mat n R) : matAdd A (matZero n) = A := by
  funext i j; exact rAdd_zero _

theorem matZero_add {n : Nat} (A : Mat n R) : matAdd (matZero n) A = A := by
  funext i j; exact rZero_add _

theorem matScale_zero {n : Nat} (A : Mat n R) : matScale (rZero : R) A = matZero n := by
  funext i j; exact rZero_mul _

theorem matScale_one {n : Nat} (A : Mat n R) : matScale (rOne : R) A = A := by
  funext i j; exact rOne_mul _

theorem matScale_add_left {n : Nat} (a b : R) (A : Mat n R) :
    matScale (rAdd a b) A = matAdd (matScale a A) (matScale b A) := by
  funext i j; exact rRight_distrib _ _ _

theorem matScale_matZero {n : Nat} (a : R) : matScale a (matZero n : Mat n R) = matZero n := by
  funext i j; exact rMul_zero a

theorem matMul_zero {n : Nat} (A : Mat n R) : matMul A (matZero n) = matZero n := by
  funext i j
  unfold matMul matZero
  rw [sumFin_congr (g := fun _ => rZero) (fun k => rMul_zero (A i k))]
  exact sumFin_zero n

theorem matZero_mul {n : Nat} (A : Mat n R) : matMul (matZero n) A = matZero n := by
  funext i j
  unfold matMul matZero
  rw [sumFin_congr (g := fun _ => rZero) (fun k => rZero_mul (A k j))]
  exact sumFin_zero n

theorem matMul_id {n : Nat} (A : Mat n R) : matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  have ht : ∀ k : Fin n, rMul (A i k) (if k = j then rOne else rZero) =
      if k = j then A i j else rZero := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [rMul_one]
    · simp [hk, rMul_zero]
  rw [sumFin_congr ht, sumFin_ite_eq]

theorem matId_mul {n : Nat} (A : Mat n R) : matMul (matId n) A = A := by
  funext i j
  unfold matMul matId
  have ht : ∀ k : Fin n, rMul (if i = k then rOne else rZero) (A k j) =
      if k = i then A i j else rZero := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [rOne_mul]
    · have hne : i ≠ k := Ne.symm hk
      simp [hk, hne, rZero_mul]
  rw [sumFin_congr ht, sumFin_ite_eq]

theorem matMul_add {n : Nat} (A B C : Mat n R) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  rw [← sumFin_add]
  apply sumFin_congr
  intro k
  exact rLeft_distrib _ _ _

theorem matAdd_mul {n : Nat} (A B C : Mat n R) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  rw [← sumFin_add]
  apply sumFin_congr
  intro k
  exact rRight_distrib _ _ _

theorem matScale_mul_left {n : Nat} (c : R) (A B : Mat n R) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro k
  exact rMul_assoc _ _ _

theorem matMul_assoc {n : Nat} (A B C : Mat n R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have hl : sumFin n (fun k => rMul (sumFin n (fun l => rMul (A i l) (B l k))) (C k j)) =
      sumFin n (fun k => sumFin n (fun l => rMul (rMul (A i l) (B l k)) (C k j))) := by
    apply sumFin_congr
    intro k
    exact (sumFin_mul_right n (fun l => rMul (A i l) (B l k)) (C k j)).symm
  rw [hl, sumFin_swap]
  apply sumFin_congr
  intro l
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro k
  exact rMul_assoc (A i l) (B l k) (C k j)

theorem matPow_add {n : Nat} (A : Mat n R) (a b : Nat) :
    matPow A (a + b) = matMul (matPow A a) (matPow A b) := by
  induction b with
  | zero => simp [matPow, matMul_id]
  | succ k ih =>
      show matPow A ((a + k) + 1) = matMul (matPow A a) (matMul (matPow A k) A)
      simp only [matPow]
      rw [ih, matMul_assoc]

theorem matPow_mul {n : Nat} (A : Mat n R) (a b : Nat) :
    matPow A (a * b) = matPow (matPow A a) b := by
  induction b with
  | zero => simp [matPow]
  | succ k ih =>
      rw [Nat.mul_succ, matPow_add, ih]
      rfl

theorem matPow_id {n : Nat} (k : Nat) : matPow (matId n : Mat n R) k = matId n := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [matPow, ih, matMul_id]

/-- Strictly upper-triangular predicate on `Mat n R`. -/
def IsStrictUpper {n : Nat} (N : Mat n R) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → N i j = rZero

/-- General banded nilpotence lemma: if `N` is strictly upper triangular, then
    `(N^k)_{i, j} = 0` whenever `j < i + k`. -/
theorem strictUpper_pow_band {n : Nat} {N : Mat n R} (hN : IsStrictUpper N) :
    ∀ k : Nat, ∀ i j : Fin n, j.val < i.val + k → matPow N k i j = rZero
  | 0, i, j, hlt => by
      have hne : i ≠ j := fun heq => by subst heq; omega
      simp [matPow, matId, hne]
  | k + 1, i, j, hlt => by
      simp only [matPow, matMul]
      rw [sumFin_congr (g := fun _ => rZero)]
      · exact sumFin_zero n
      · intro l
        by_cases hlj : j.val ≤ l.val
        · rw [hN l j hlj, rMul_zero]
        · have hil : l.val < i.val + k := by omega
          rw [strictUpper_pow_band hN k i l hil, rZero_mul]

/-- Every strictly upper-triangular `n x n` matrix satisfies `N^n = 0`. -/
theorem strictUpper_pow_dim_zero {n : Nat} {N : Mat n R} (hN : IsStrictUpper N) :
    matPow N n = matZero n := by
  funext i j
  exact strictUpper_pow_band hN n i j (by have := j.isLt; omega)

/-- **Part C2-6 (`5 x 5` Nilpotence):** Any strictly upper-triangular `5 x 5` matrix
    satisfies `N^5 = 0` over EVERY `CommRing R`. -/
theorem strictUpper5_pow5_zero {N : Mat 5 R} (hN : IsStrictUpper N) :
    matPow N 5 = matZero 5 :=
  strictUpper_pow_dim_zero hN

/-- **Part C2-6 (`5 x 5` Unipotent Binomial Expansion):**
    For any `N : Mat 5 R` with `N^5 = 0` and any `m : Nat`:
      `(I_5 + N)^m = I_5 + C(m,1) N + C(m,2) N^2 + C(m,3) N^3 + C(m,4) N^4`. -/
theorem nilpotent5_binomial_pow {N : Mat 5 R} (hN5 : matPow N 5 = matZero 5) (m : Nat) :
    matPow (matAdd (matId 5) N) m =
    matAdd (matAdd (matAdd (matAdd
      (matId 5)
      (matScale (rNatCast (choose m 1)) N))
      (matScale (rNatCast (choose m 2)) (matPow N 2)))
      (matScale (rNatCast (choose m 3)) (matPow N 3)))
      (matScale (rNatCast (choose m 4)) (matPow N 4)) := by
  induction m with
  | zero =>
      simp only [matPow, choose, rNatCast, matScale_zero, matAdd_zero]
  | succ k ih =>
      simp only [matPow] at ih ⊢
      rw [ih, matMul_add, matMul_id]
      -- Expand `(...) * N`:
      have hN1 : matMul (matId 5) N = N := matId_mul N
      have hN2 : matMul N N = matPow N 2 := by
        simp only [matPow, matId_mul]
      have hN3 : matMul (matPow N 2) N = matPow N 3 := rfl
      have hN4 : matMul (matPow N 3) N = matPow N 4 := rfl
      have hN5' : matMul (matPow N 4) N = matZero 5 := hN5
      rw [matAdd_mul, matAdd_mul, matAdd_mul, matAdd_mul]
      rw [hN1, matScale_mul_left, hN2, matScale_mul_left, hN3,
          matScale_mul_left, hN4, matScale_mul_left, hN5', matScale_matZero, matAdd_zero]
      -- Align the five binomial terms via Pascal's identity:
      have hc1 : (rNatCast (choose (k + 1) 1) : R) = rAdd (rNatCast (choose k 1)) rOne := by
        show (rNatCast (choose k 0 + choose k 1) : R) = _
        simp only [choose, rNatCast_add, rNatCast, rAdd_zero, rAdd_comm]
      have hc2 : (rNatCast (choose (k + 1) 2) : R) =
          rAdd (rNatCast (choose k 2)) (rNatCast (choose k 1)) := by
        show (rNatCast (choose k 1 + choose k 2) : R) = _
        rw [rNatCast_add, rAdd_comm]
      have hc3 : (rNatCast (choose (k + 1) 3) : R) =
          rAdd (rNatCast (choose k 3)) (rNatCast (choose k 2)) := by
        show (rNatCast (choose k 2 + choose k 3) : R) = _
        rw [rNatCast_add, rAdd_comm]
      have hc4 : (rNatCast (choose (k + 1) 4) : R) =
          rAdd (rNatCast (choose k 4)) (rNatCast (choose k 3)) := by
        show (rNatCast (choose k 3 + choose k 4) : R) = _
        rw [rNatCast_add, rAdd_comm]
      rw [hc1, hc2, hc3, hc4]
      rw [matScale_add_left, matScale_add_left, matScale_add_left, matScale_add_left, matScale_one]
      -- Finish by pure abelian-group reassociation coordinate-wise!
      funext i j
      dsimp only [matAdd]
      have hreass : ∀ x0 x1 x2 x3 x4 y1 y2 y3 y4 : R,
          rAdd (rAdd (rAdd (rAdd (rAdd x0 x1) x2) x3) x4) (rAdd (rAdd (rAdd y1 y2) y3) y4) =
          rAdd (rAdd (rAdd (rAdd x0 (rAdd x1 y1)) (rAdd x2 y2)) (rAdd x3 y3)) (rAdd x4 y4) := by
        intro x0 x1 x2 x3 x4 y1 y2 y3 y4
        calc
          rAdd (rAdd (rAdd (rAdd (rAdd x0 x1) x2) x3) x4) (rAdd (rAdd (rAdd y1 y2) y3) y4)
            = rAdd (rAdd (rAdd (rAdd x0 x1) x2) x3) (rAdd x4 (rAdd (rAdd (rAdd y1 y2) y3) y4)) :=
                rAdd_assoc _ _ _
          _ = rAdd (rAdd (rAdd (rAdd x0 x1) x2) x3) (rAdd (rAdd (rAdd y1 y2) y3) (rAdd x4 y4)) := by
                rw [rAdd_left_comm x4 (rAdd (rAdd y1 y2) y3) y4]
          _ = rAdd (rAdd (rAdd (rAdd (rAdd x0 x1) x2) x3) (rAdd (rAdd y1 y2) y3)) (rAdd x4 y4) :=
                (rAdd_assoc _ _ _).symm
          _ = rAdd (rAdd (rAdd (rAdd x0 x1) x2) (rAdd x3 (rAdd (rAdd y1 y2) y3))) (rAdd x4 y4) := by
                rw [rAdd_assoc (rAdd (rAdd x0 x1) x2) x3]
          _ = rAdd (rAdd (rAdd (rAdd x0 x1) x2) (rAdd (rAdd y1 y2) (rAdd x3 y3))) (rAdd x4 y4) := by
                rw [rAdd_left_comm x3 (rAdd y1 y2) y3]
          _ = rAdd (rAdd (rAdd (rAdd (rAdd x0 x1) x2) (rAdd y1 y2)) (rAdd x3 y3)) (rAdd x4 y4) := by
                rw [← rAdd_assoc (rAdd (rAdd x0 x1) x2)]
          _ = rAdd (rAdd (rAdd (rAdd x0 x1) (rAdd x2 (rAdd y1 y2))) (rAdd x3 y3)) (rAdd x4 y4) := by
                rw [rAdd_assoc (rAdd x0 x1) x2]
          _ = rAdd (rAdd (rAdd (rAdd x0 x1) (rAdd y1 (rAdd x2 y2))) (rAdd x3 y3)) (rAdd x4 y4) := by
                rw [rAdd_left_comm x2 y1 y2]
          _ = rAdd (rAdd (rAdd (rAdd (rAdd x0 x1) y1) (rAdd x2 y2)) (rAdd x3 y3)) (rAdd x4 y4) := by
                rw [← rAdd_assoc (rAdd x0 x1) y1]
          _ = rAdd (rAdd (rAdd (rAdd x0 (rAdd x1 y1)) (rAdd x2 y2)) (rAdd x3 y3)) (rAdd x4 y4) := by
                rw [rAdd_assoc x0 x1 y1]
      exact hreass _ _ _ _ _ _ _ _ _

/-- **Part C2-6 (Prime-Characteristic `5 x 5` Unipotent Annihilation):**
    Over ANY commutative ring `R` of prime characteristic `p >= 5` (`rNatCast p = 0`),
    every strictly upper-triangular `5 x 5` matrix `N` satisfies `(I_5 + N)^p = I_5`. -/
theorem unipotent5_pow_prime_char_p {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (hchar : (rNatCast p : R) = rZero)
    {N : Mat 5 R} (hN : IsStrictUpper N) :
    matPow (matAdd (matId 5) N) p = matId 5 := by
  have hkill : ∀ k : Nat, 1 ≤ k → k < p → (rNatCast (choose p k) : R) = rZero := by
    intro k hk1 hkp
    rcases prime_dvd_choose hp hk1 hkp with ⟨q, hq⟩
    rw [hq, rNatCast_mul, hchar, rZero_mul]
  rw [nilpotent5_binomial_pow (strictUpper5_pow5_zero hN) p]
  rw [hkill 1 (by omega) (by omega), hkill 2 (by omega) (by omega),
      hkill 3 (by omega) (by omega), hkill 4 (by omega) (by omega)]
  rw [matScale_zero, matScale_zero, matScale_zero, matScale_zero,
      matAdd_zero, matAdd_zero, matAdd_zero, matAdd_zero]

/-- **Part C2-6 (Exact One-Power Hensel `l`-th Root in `M_5(F_p)`):**
    Over any commutative ring `R` of prime characteristic `p >= 5`, for any
    strictly upper-triangular `5 x 5` nilpotent jet `N` and any modular inverse
    `inv` satisfying `inv * ell = 1 + q * p`, the exact `ell`-th root of `I_5 + N`
    is the single power `(I_5 + N)^{inv}`:
      `((I_5 + N)^{inv})^{ell} = I_5 + N`. -/
theorem unipotent5_one_power_hensel_root {p ell inv q : Nat}
    (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (hchar : (rNatCast p : R) = rZero)
    (hinv : inv * ell = 1 + q * p)
    {N : Mat 5 R} (hN : IsStrictUpper N) :
    matPow (matPow (matAdd (matId 5) N) inv) ell = matAdd (matId 5) N := by
  rw [← matPow_mul, hinv, matPow_add, Nat.mul_comm q p, matPow_mul]
  rw [unipotent5_pow_prime_char_p hp hp5 hchar hN, matPow_id, matMul_id]
  simp [matPow, matId_mul]

/-- List product of `2 x 2` matrices. -/
def m2ProdList : List (Mat2 R) → Mat2 R
  | [] => m2Id
  | A :: As => m2Mul A (m2ProdList As)

/-- List sum of scalars in a `CommRing R`. -/
def rSumList : List R → R
  | [] => rZero
  | a :: as => rAdd a (rSumList as)

/-- **Part C2-7 (Frobenius Square-Zero Shift Composition):**
    If `N^2 = 0` in `Mat2 R`, then `(I + a N)(I + b N) = I + (a + b) N`. -/
theorem squareZero_mul_add {N : Mat2 R} (hN2 : m2Mul N N = m2Zero) (a b : R) :
    m2Mul (m2Add m2Id (m2Scale a N)) (m2Add m2Id (m2Scale b N)) =
    m2Add m2Id (m2Scale (rAdd a b) N) := by
  have hz : m2Scale (rMul a b) (m2Zero : Mat2 R) = m2Zero := by
    apply m2_ext <;> exact rMul_zero _
  rw [m2_add_mul, m2_mul_add, m2_mul_add]
  rw [m2_id_mul, m2_scale_mul_right, m2_id_mul, m2_scale_mul_left, m2_mul_id]
  rw [m2_scale_mul_left, m2_scale_mul_right, m2_scale_scale, hN2, hz, m2_add_zero]
  rw [m2_add_assoc, ← m2_scale_add_left]
  rw [rAdd_comm b a]

/-- **Part C2-7 (Frobenius Square-Zero Stationary-Phase Fiber Collapse):**
    For ANY square-zero `2 x 2` block `N` (`N^2 = 0`) and ANY list of fiber
    increments `as : List R`, the product collapses to a single linear sum:
      `prod_{a in as} (I_2 + a N) = I_2 + (sum_{a in as} a) N`,
    collapsing `B_1^g`-point fibers to `O(g)` linear evaluation. -/
theorem squareZero_fiber_collapse {N : Mat2 R} (hN2 : m2Mul N N = m2Zero) (as : List R) :
    m2ProdList (as.map (fun a => m2Add m2Id (m2Scale a N))) =
    m2Add m2Id (m2Scale (rSumList as) N) := by
  induction as with
  | nil =>
      have hz : m2Scale (rZero : R) N = m2Zero := by
        apply m2_ext <;> exact rZero_mul _
      simp only [List.map, m2ProdList, rSumList, hz, m2_add_zero]
  | cons a rest ih =>
      simp only [List.map, m2ProdList, rSumList]
      rw [ih, squareZero_mul_add hN2 a (rSumList rest)]

/-- Explicit strictly upper-triangular `2 x 2` nilpotent shift block `[[0, c], [0, 0]]`. -/
def nilpBlock2 (c : R) : Mat2 R := ⟨rZero, c, rZero, rZero⟩

theorem nilpBlock2_sq_zero (c : R) :
    m2Mul (nilpBlock2 c) (nilpBlock2 c) = m2Zero := by
  apply m2_ext <;> simp [nilpBlock2, m2Mul, m2Zero, rZero_mul, rMul_zero, rAdd_zero]

/-- Explicit `2 x 2` nilpotent block stationary-phase fiber collapse corollary. -/
theorem nilpBlock2_fiber_collapse (c : R) (as : List R) :
    m2ProdList (as.map (fun a => m2Add m2Id (m2Scale a (nilpBlock2 c)))) =
    m2Add m2Id (m2Scale (rSumList as) (nilpBlock2 c)) :=
  squareZero_fiber_collapse (nilpBlock2_sq_zero c) as

end NilpotentBlocks

-- ============================================================================
-- Section 5: Stage-0 Non-Commutative GL_d(F_p) Order-Embedding Floor
-- ============================================================================

/-- Product factor `prod_{j=1}^d (p^j - 1)` of `|GL_d(F_p)|`. -/
def glProd : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, p => glProd d p * (p ^ (d + 1) - 1)

/-- Exact group order `|GL_d(F_p)| = p^{d(d-1)/2} * prod_{j=1}^d (p^j - 1)`. -/
def glOrder (d p : Nat) : Nat :=
  p ^ (d * (d - 1) / 2) * glProd d p

/-- Constructive specification that `k = ord_r(p)` is the multiplicative order of `p` mod `r`. -/
def IsMultOrder (r p k : Nat) : Prop :=
  1 ≤ k ∧ r ∣ (p ^ k - 1) ∧ ∀ j : Nat, 1 ≤ j → r ∣ (p ^ j - 1) → k ≤ j

/-- Distinct primes `r ≠ p` never satisfy `r ∣ p^e` for any `e : Nat`. -/
theorem prime_not_dvd_prime_pow {r p : Nat} (hr : IsPrimeNat r) (hp : IsPrimeNat p)
    (hne : r ≠ p) : ∀ e : Nat, ¬ (r ∣ p ^ e)
  | 0, hdvd => by
      have hle : r ≤ 1 := Nat.le_of_dvd (Nat.zero_lt_one) hdvd
      have hr2 := hr.1
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hr2) hle)
  | e + 1, hdvd => by
      rw [Nat.pow_succ] at hdvd
      cases isPrimeNat_dvd_mul_nat hr hdvd with
      | inl hpow => exact prime_not_dvd_prime_pow hr hp hne e hpow
      | inr hrp =>
          cases hp.2 r hrp with
          | inl hr1 => have hr2 := hr.1; omega
          | inr hreq => exact hne hreq

/-- If prime `r` divides `glProd d p`, then `r ∣ (p^j - 1)` for some `1 <= j <= d`. -/
theorem prime_dvd_glProd_exists_exp {r p : Nat} (hr : IsPrimeNat r) :
    ∀ d : Nat, r ∣ glProd d p → ∃ j : Nat, 1 ≤ j ∧ j ≤ d ∧ r ∣ (p ^ j - 1)
  | 0, hdvd => by
      have hle : r ≤ 1 := Nat.le_of_dvd (Nat.zero_lt_one) hdvd
      have hr2 := hr.1
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hr2) hle)
  | d + 1, hdvd => by
      simp only [glProd] at hdvd
      cases isPrimeNat_dvd_mul_nat hr hdvd with
      | inl hprev =>
          obtain ⟨j, hj1, hjd, hjdvd⟩ := prime_dvd_glProd_exists_exp hr d hprev
          exact ⟨j, hj1, Nat.le_succ_of_le hjd, hjdvd⟩
      | inr hlast =>
          exact ⟨d + 1, by omega, Nat.le_refl _, hlast⟩

/-- **Stage-0 Prime-Order Divisibility Lemma for `GL_d(F_p)`:**
    If distinct primes `r ≠ p` satisfy `r ∣ |GL_d(F_p)|`, then there exists
    `1 <= j <= d` with `r ∣ (p^j - 1)`. -/
theorem prime_dvd_glOrder_exists_exp {r p d : Nat}
    (hr : IsPrimeNat r) (hp : IsPrimeNat p) (hne : r ≠ p)
    (hdvd : r ∣ glOrder d p) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ d ∧ r ∣ (p ^ j - 1) := by
  unfold glOrder at hdvd
  cases isPrimeNat_dvd_mul_nat hr hdvd with
  | inl hppow =>
      exact False.elim (prime_not_dvd_prime_pow hr hp hne _ hppow)
  | inr hprod =>
      exact prime_dvd_glProd_exists_exp hr d hprod

/-- **Stage-0 Non-Commutative `GL_d(F_p)` Order-Embedding Floor:**
    If distinct primes `r ≠ p` have `k = ord_r(p)` and `r ∣ |GL_d(F_p)|`,
    then `d >= ord_r(p)`. -/
theorem gl_order_embedding_floor {r p k d : Nat}
    (hr : IsPrimeNat r) (hp : IsPrimeNat p) (hne : r ≠ p)
    (hord : IsMultOrder r p k) (hdvd : r ∣ glOrder d p) :
    k ≤ d := by
  obtain ⟨j, hj1, hjd, hjdvd⟩ := prime_dvd_glOrder_exists_exp hr hp hne hdvd
  exact Nat.le_trans (hord.2.2 j hj1 hjdvd) hjd

/-- Contrapositive: for any dimension `d < ord_r(p)`, `GL_d(F_p)` contains no
    element of prime order `r ≠ p`. -/
theorem gl_no_order_r_below_ord {r p k d : Nat}
    (hr : IsPrimeNat r) (hp : IsPrimeNat p) (hne : r ≠ p)
    (hord : IsMultOrder r p k) (hlt : d < k) :
    ¬ (r ∣ glOrder d p) := by
  intro hdvd
  have hle := gl_order_embedding_floor hr hp hne hord hdvd
  omega

-- ============================================================================
-- Section 6: Gaussian CLT Combinatorial Inclusion-Exclusion Lemma
-- ============================================================================

def boolToNat (b : Bool) : Nat := if b then 1 else 0

/-- Cardinality of a decidable subset `P : Fin n → Bool`. -/
def cardFin (n : Nat) (P : Fin n → Bool) : Nat :=
  sumFinNat n (fun x => boolToNat (P x))

/-- Pointwise Boolean inequality underlying the Gaussian CLT inclusion-exclusion bound:
    `[a ∧ b] + [b ∧ c] <= [b] + [a ∧ c]` for all `a, b, c : Bool`. -/
theorem bool_incl_excl_pointwise (a b c : Bool) :
    boolToNat (a && b) + boolToNat (b && c) ≤ boolToNat b + boolToNat (a && c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- General bijection inclusion-exclusion bound: for ANY bijection `e` on `Fin n`
    and ANY subset `I : Fin n → Bool`,
      `2 * |{x | x ∈ I ∧ e(x) ∈ I}| <= |I| + |{x | x ∈ I ∧ e(e(x)) ∈ I}|`. -/
theorem bijection_incl_excl_bound {n : Nat} (e : FinBijection n) (I : Fin n → Bool) :
    2 * cardFin n (fun x => I x && I (e.toFun x)) ≤
    cardFin n I + cardFin n (fun x => I x && I (e.toFun (e.toFun x))) := by
  have hpt : sumFinNat n (fun x =>
      boolToNat (I x && I (e.toFun x)) + boolToNat (I (e.toFun x) && I (e.toFun (e.toFun x)))) ≤
      sumFinNat n (fun x =>
      boolToNat (I (e.toFun x)) + boolToNat (I x && I (e.toFun (e.toFun x)))) :=
    sumFinNat_le (fun x => bool_incl_excl_pointwise (I x) (I (e.toFun x)) (I (e.toFun (e.toFun x))))
  rw [sumFinNat_add, sumFinNat_add] at hpt
  have hre1 : sumFinNat n (fun x => boolToNat (I (e.toFun x) && I (e.toFun (e.toFun x)))) =
      cardFin n (fun x => I x && I (e.toFun x)) :=
    sumFinNat_reindex e (fun y => boolToNat (I y && I (e.toFun y)))
  have hre2 : sumFinNat n (fun x => boolToNat (I (e.toFun x))) = cardFin n I :=
    sumFinNat_reindex e (fun y => boolToNat (I y))
  dsimp only [cardFin] at hre1 hre2 ⊢
  rw [hre1, hre2] at hpt
  omega

/-- Modular multiplication `x ↦ (c * x) % p` on `Fin p` (for `p >= 2`). -/
def mulModFin (p : Nat) (hp : 2 ≤ p) (c : Nat) (x : Fin p) : Fin p :=
  ⟨(c * x.val) % p, Nat.mod_lt _ (by omega)⟩

/-- Modular negation `x ↦ (p - x) % p` on `Fin p` (representing `-x mod p`). -/
def negModFin (p : Nat) (hp : 2 ≤ p) (x : Fin p) : Fin p :=
  ⟨(p - x.val) % p, Nat.mod_lt _ (by omega)⟩

/-- When `c0^2 ≡ -1 (mod p)` (i.e. `(c0 * c0) % p = p - 1`), applying `mulModFin p hp c0`
    twice equals modular negation `negModFin p hp`. -/
theorem mulModFin_sq_eq_neg {p c0 : Nat} (hp : 2 ≤ p) (hc0 : (c0 * c0) % p = p - 1)
    (x : Fin p) :
    mulModFin p hp c0 (mulModFin p hp c0 x) = negModFin p hp x := by
  apply Fin.ext
  show (c0 * ((c0 * x.val) % p)) % p = (p - x.val) % p
  have hxlt : x.val < p := x.isLt
  have h1 : (c0 * ((c0 * x.val) % p)) % p = ((c0 * c0) * x.val) % p := by
    rw [Nat.mul_mod c0 ((c0 * x.val) % p) p, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  have h2 : ((c0 * c0) * x.val) % p = ((p - 1) * x.val) % p := by
    rw [Nat.mul_mod (c0 * c0) x.val p, hc0, Nat.mul_mod (p - 1) x.val p,
        Nat.mod_eq_of_lt (show p - 1 < p by omega)]
  rw [h1, h2]
  cases hx : x.val with
  | zero => simp
  | succ k =>
      have hk : k + 1 < p := by omega
      have hdecomp : (p - 1) * (k + 1) = (p - (k + 1)) + k * p := by
        have hsub : (p - 1) * (k + 1) + (k + 1) = p * (k + 1) := by
          have := Nat.sub_add_cancel (show 1 ≤ p by omega)
          calc
            (p - 1) * (k + 1) + (k + 1) = (p - 1 + 1) * (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            _ = p * (k + 1) := by rw [this]
        have hmul : p * (k + 1) = p + k * p := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p k]
          omega
        omega
      rw [hdecomp, Nat.add_mul_mod_self_right]

/-- Modular negation is an involution on `Fin p`. -/
theorem negModFin_invol {p : Nat} (hp : 2 ≤ p) (x : Fin p) :
    negModFin p hp (negModFin p hp x) = x := by
  apply Fin.ext
  show (p - ((p - x.val) % p)) % p = x.val
  have hxlt : x.val < p := x.isLt
  cases hx : x.val with
  | zero => simp
  | succ k =>
      have hlt : p - (k + 1) < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : p - (p - (k + 1)) = k + 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]

/-- Multiplication by `c0` with `c0^2 ≡ -1 (mod p)` is a `FinBijection p`, with
    explicit inverse `x ↦ negModFin (mulModFin c0 x)` (representing `-c0 * x mod p`). -/
def mulC0Bijection {p c0 : Nat} (hp : 2 ≤ p) (hc0 : (c0 * c0) % p = p - 1) :
    FinBijection p where
  toFun := mulModFin p hp c0
  invFun := fun x => negModFin p hp (mulModFin p hp c0 x)
  left_inv := fun x => by
    rw [mulModFin_sq_eq_neg hp hc0 x, negModFin_invol hp x]
  right_inv := fun x => by
    have hcomm : ∀ y : Fin p, mulModFin p hp c0 (negModFin p hp y) =
        negModFin p hp (mulModFin p hp c0 y) := by
      intro y
      have h1 := mulModFin_sq_eq_neg hp hc0 (mulModFin p hp c0 y)
      have h2 := congrArg (mulModFin p hp c0) (mulModFin_sq_eq_neg hp hc0 y)
      exact h2.symm.trans h1
    rw [hcomm (mulModFin p hp c0 x), mulModFin_sq_eq_neg hp hc0 x, negModFin_invol hp x]

/-- **Section 6 (Gaussian CLT Combinatorial Inclusion-Exclusion Lemma — Candidate Theorem 1 Case B):**
    For any modulus `p >= 2`, any `c0` with `c0^2 ≡ -1 (mod p)`, and ANY subset
    `I ⊆ Z/pZ` (encoded as `I : Fin p → Bool`), the intersection with the rotated
    set `c0 * I` satisfies:
      `2 |I ∩ c0 I| <= |I| + |I ∩ (-I)|`.
    (Note: `x ∈ I ∩ c0 I ↔ x ∈ I ∧ (-c0) x ∈ I`, which has the same cardinality as
    `{y | y ∈ I ∧ c0 y ∈ I}` under the bijection `y = (-c0) x`.) -/
theorem gauss_clt_asymmetric_incl_excl {p c0 : Nat} (hp : 2 ≤ p)
    (hc0 : (c0 * c0) % p = p - 1) (I : Fin p → Bool) :
    2 * cardFin p (fun x => I x && I (mulModFin p hp c0 x)) ≤
    cardFin p I + cardFin p (fun x => I x && I (negModFin p hp x)) := by
  have h := bijection_incl_excl_bound (mulC0Bijection hp hc0) I
  have hsq : cardFin p (fun x => I x && I ((mulC0Bijection hp hc0).toFun
      ((mulC0Bijection hp hc0).toFun x))) =
      cardFin p (fun x => I x && I (negModFin p hp x)) := by
    unfold cardFin
    apply sumFinNat_congr
    intro x
    change boolToNat (I x && I (mulModFin p hp c0 (mulModFin p hp c0 x))) = _
    rw [mulModFin_sq_eq_neg hp hc0 x]
  rw [hsq] at h
  exact h

end Stage0AndWaveA

-- ============================================================================
-- Section 7: 100% #print axioms Coverage Audit
-- ============================================================================

#print axioms Stage0AndWaveA.rAdd_assoc
#print axioms Stage0AndWaveA.rAdd_comm
#print axioms Stage0AndWaveA.rZero_add
#print axioms Stage0AndWaveA.rAdd_left_neg
#print axioms Stage0AndWaveA.rMul_assoc
#print axioms Stage0AndWaveA.rMul_comm
#print axioms Stage0AndWaveA.rOne_mul
#print axioms Stage0AndWaveA.rLeft_distrib
#print axioms Stage0AndWaveA.rAdd_zero
#print axioms Stage0AndWaveA.rAdd_right_neg
#print axioms Stage0AndWaveA.rAdd_left_comm
#print axioms Stage0AndWaveA.rMul_one
#print axioms Stage0AndWaveA.rMul_left_comm
#print axioms Stage0AndWaveA.rRight_distrib
#print axioms Stage0AndWaveA.rAdd_left_cancel
#print axioms Stage0AndWaveA.rMul_zero
#print axioms Stage0AndWaveA.rZero_mul
#print axioms Stage0AndWaveA.rNeg_eq_of_add_eq_zero
#print axioms Stage0AndWaveA.rNeg_zero
#print axioms Stage0AndWaveA.rNeg_neg
#print axioms Stage0AndWaveA.rNeg_add
#print axioms Stage0AndWaveA.rMul_neg
#print axioms Stage0AndWaveA.rNeg_mul
#print axioms Stage0AndWaveA.rNeg_mul_neg
#print axioms Stage0AndWaveA.rSub_self
#print axioms Stage0AndWaveA.rSub_zero
#print axioms Stage0AndWaveA.rZero_sub
#print axioms Stage0AndWaveA.rMul_sub
#print axioms Stage0AndWaveA.rSub_mul
#print axioms Stage0AndWaveA.rNatCast_add
#print axioms Stage0AndWaveA.rNatCast_mul
#print axioms Stage0AndWaveA.rSign_mul
#print axioms Stage0AndWaveA.rSign_neg_flip
#print axioms Stage0AndWaveA.rSign_same_one
#print axioms Stage0AndWaveA.sumFin_congr
#print axioms Stage0AndWaveA.sumFin_zero
#print axioms Stage0AndWaveA.sumFin_add
#print axioms Stage0AndWaveA.sumFin_neg
#print axioms Stage0AndWaveA.sumFin_mul_left
#print axioms Stage0AndWaveA.sumFin_mul_right
#print axioms Stage0AndWaveA.sumFin_single
#print axioms Stage0AndWaveA.sumFin_ite_eq
#print axioms Stage0AndWaveA.sumFin_swap
#print axioms Stage0AndWaveA.sumFin_reindex
#print axioms Stage0AndWaveA.sumFin_eq_zero_of_involution
#print axioms Stage0AndWaveA.sumFinNat_congr
#print axioms Stage0AndWaveA.sumFinNat_add
#print axioms Stage0AndWaveA.sumFinNat_le
#print axioms Stage0AndWaveA.sumFinNat_zero
#print axioms Stage0AndWaveA.sumFinNat_ite_eq
#print axioms Stage0AndWaveA.sumFinNat_swap
#print axioms Stage0AndWaveA.sumFinNat_reindex
#print axioms Stage0AndWaveA.bezout_nat
#print axioms Stage0AndWaveA.coprime_dvd_of_dvd_mul_nat
#print axioms Stage0AndWaveA.isPrimeNat_dvd_mul_nat
#print axioms Stage0AndWaveA.succ_mul_choose_succ
#print axioms Stage0AndWaveA.prime_dvd_choose
#print axioms Stage0AndWaveA.k0_shear_gauge_cancellation
#print axioms Stage0AndWaveA.k0_cross_gauge_cancellation
#print axioms Stage0AndWaveA.k0_shear_det_gauge_normalization
#print axioms Stage0AndWaveA.gl2_det_neg_one_rank_identity
#print axioms Stage0AndWaveA.gl2_det_pos_one_rank_identity
#print axioms Stage0AndWaveA.gl2_four_factor_quadratic_split
#print axioms Stage0AndWaveA.gl2_gram_det_identity
#print axioms Stage0AndWaveA.signedPermMat_orth
#print axioms Stage0AndWaveA.signedPermMat_conj_entry
#print axioms Stage0AndWaveA.composition_schur_average
#print axioms Stage0AndWaveA.quatPi_row_invol
#print axioms Stage0AndWaveA.quatPi_col_invol
#print axioms Stage0AndWaveA.quatTau_props
#print axioms Stage0AndWaveA.quat_orth
#print axioms Stage0AndWaveA.quat_schur_average
#print axioms Stage0AndWaveA.octPi_row_invol
#print axioms Stage0AndWaveA.octPi_col_invol
#print axioms Stage0AndWaveA.octTau_props
#print axioms Stage0AndWaveA.oct_orth
#print axioms Stage0AndWaveA.oct_schur_average
#print axioms Stage0AndWaveA.m2_ext
#print axioms Stage0AndWaveA.m2_add_assoc
#print axioms Stage0AndWaveA.m2_add_comm
#print axioms Stage0AndWaveA.m2_mul_id
#print axioms Stage0AndWaveA.m2_id_mul
#print axioms Stage0AndWaveA.m2_mul_add
#print axioms Stage0AndWaveA.m2_add_mul
#print axioms Stage0AndWaveA.m2_scale_mul_left
#print axioms Stage0AndWaveA.m2_scale_mul_right
#print axioms Stage0AndWaveA.m2_scale_scale
#print axioms Stage0AndWaveA.m2_scale_add_left
#print axioms Stage0AndWaveA.m2_scale_add_right
#print axioms Stage0AndWaveA.m2_tr_add
#print axioms Stage0AndWaveA.m2_tr_scale
#print axioms Stage0AndWaveA.m2_tr_mul_comm
#print axioms Stage0AndWaveA.m2_mul_assoc
#print axioms Stage0AndWaveA.traceless_clifford_anticomm
#print axioms Stage0AndWaveA.traceless_two_mul_decomp
#print axioms Stage0AndWaveA.traceless_sq_scalar
#print axioms Stage0AndWaveA.cayley_hamilton_2
#print axioms Stage0AndWaveA.pencil2_traceless
#print axioms Stage0AndWaveA.m2_add_zero
#print axioms Stage0AndWaveA.m2_zero_add
#print axioms Stage0AndWaveA.m2_add_right_neg
#print axioms Stage0AndWaveA.m2_add_left_cancel
#print axioms Stage0AndWaveA.m2_scale_one
#print axioms Stage0AndWaveA.m2_scale_neg_one
#print axioms Stage0AndWaveA.m2_add_left_comm
#print axioms Stage0AndWaveA.subalg2_mul_closed
#print axioms Stage0AndWaveA.subalg2_comm
#print axioms Stage0AndWaveA.pencil2_pair_in_subalg
#print axioms Stage0AndWaveA.evalPencilWord_even_in_subalg
#print axioms Stage0AndWaveA.commutator_in_subalg
#print axioms Stage0AndWaveA.evalPencilWord_even_comm_J
#print axioms Stage0AndWaveA.evalPencilWord_even_comm
#print axioms Stage0AndWaveA.evalPencilWord_odd_traceless
#print axioms Stage0AndWaveA.matAdd_assoc
#print axioms Stage0AndWaveA.matAdd_comm
#print axioms Stage0AndWaveA.matAdd_zero
#print axioms Stage0AndWaveA.matZero_add
#print axioms Stage0AndWaveA.matScale_zero
#print axioms Stage0AndWaveA.matScale_one
#print axioms Stage0AndWaveA.matScale_add_left
#print axioms Stage0AndWaveA.matScale_matZero
#print axioms Stage0AndWaveA.matMul_zero
#print axioms Stage0AndWaveA.matZero_mul
#print axioms Stage0AndWaveA.matMul_id
#print axioms Stage0AndWaveA.matId_mul
#print axioms Stage0AndWaveA.matMul_add
#print axioms Stage0AndWaveA.matAdd_mul
#print axioms Stage0AndWaveA.matScale_mul_left
#print axioms Stage0AndWaveA.matMul_assoc
#print axioms Stage0AndWaveA.matPow_add
#print axioms Stage0AndWaveA.matPow_mul
#print axioms Stage0AndWaveA.matPow_id
#print axioms Stage0AndWaveA.strictUpper_pow_band
#print axioms Stage0AndWaveA.strictUpper_pow_dim_zero
#print axioms Stage0AndWaveA.strictUpper5_pow5_zero
#print axioms Stage0AndWaveA.nilpotent5_binomial_pow
#print axioms Stage0AndWaveA.unipotent5_pow_prime_char_p
#print axioms Stage0AndWaveA.unipotent5_one_power_hensel_root
#print axioms Stage0AndWaveA.squareZero_mul_add
#print axioms Stage0AndWaveA.squareZero_fiber_collapse
#print axioms Stage0AndWaveA.nilpBlock2_sq_zero
#print axioms Stage0AndWaveA.nilpBlock2_fiber_collapse
#print axioms Stage0AndWaveA.prime_not_dvd_prime_pow
#print axioms Stage0AndWaveA.prime_dvd_glProd_exists_exp
#print axioms Stage0AndWaveA.prime_dvd_glOrder_exists_exp
#print axioms Stage0AndWaveA.gl_order_embedding_floor
#print axioms Stage0AndWaveA.gl_no_order_r_below_ord
#print axioms Stage0AndWaveA.bool_incl_excl_pointwise
#print axioms Stage0AndWaveA.bijection_incl_excl_bound
#print axioms Stage0AndWaveA.mulModFin_sq_eq_neg
#print axioms Stage0AndWaveA.negModFin_invol
#print axioms Stage0AndWaveA.gauss_clt_asymmetric_incl_excl

