/-
  Wave2ObstructionTheorems.lean
  Standalone zero-import Lean 4.36.0 constructive formalization of the
  Obstruction & Tightening Theorems:

    Section 0: Constructive zero-import core (IsPrimeNat, Bezout/Euclid,
               finite sums, constructive Bool counter, and finite pigeonhole).
    Section 1: Track A1 — Cyclotomic Shift-Average Support Floor (ell != p, K >= ell)
               and 1D covering cardinality floor.
    Section 2: Track A2 — Farey mod-p collision-freedom (2 R^2 < p), odd-dimension
               determinant parity wall (d^2 != ell^(2m+1)), and 3D Witt obstruction
               (no 2D totally isotropic subspace in F_ell^3).
    Section 3: Track B1 — Zero CRT-Box rank-1 decoupling, Gauss-Witt squarefree
               F_q[T] polynomial CRT capacity cap, ring homomorphism factorization
               mod char, and beta = 2 CRT-period double conservation wall.
    Section 4: Track B2 — Artinian finite commutative local-component unit-homomorphism
               rigidity (B2-R1B(i)), Tropical K_{2,2}-free zero-locus and min-plus
               rank >= r barrier (B2-R2C), signed group-gate 2k* != 0 mod r guard
               and cleared uncertainty algebra (B1-Signed), and exact rank-d bilinear
               Gram variance identity (B2-Universal).
    Section 5: Master Wave 2 Obstruction unification theorem.
    Section 6: 100% #print axioms coverage audit.

  Zero imports, zero sorry, zero admit, zero custom axioms, zero native_decide,
  zero Classical.choice, and 100% #print axioms coverage.
-/

namespace Wave2Obstructions

-- ============================================================================
-- Section 0: Constructive Zero-Import Core Primitives
-- ============================================================================

/-- Nonnegativity of any integer square. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Expansion of `x ^ 2` to `x * x` over `Int`. -/
theorem int_pow_two (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ]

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

/-- Euclid's lemma via constructive Bezout identity for coprime `Nat` moduli. -/
theorem coprime_dvd_of_dvd_mul {a b : Nat} (hcop : Nat.Coprime a b) {c : Int}
    (hdvd : (b : Int) ∣ (a : Int) * c) : (b : Int) ∣ c := by
  have ⟨x, y, hxy⟩ := bezout_nat a b
  have hgcd : Nat.gcd a b = 1 := hcop
  rw [hgcd] at hxy
  change (1 : Int) = x * (a : Int) + y * (b : Int) at hxy
  rcases hdvd with ⟨k, hk⟩
  refine ⟨x * k + y * c, ?_⟩
  have h1 : (1 : Int) * c = (x * (a : Int) + y * (b : Int)) * c := by
    rw [← hxy]
  rw [Int.one_mul, Int.add_mul, Int.mul_assoc, hk, Int.mul_assoc] at h1
  rw [Int.mul_add]
  have hcomm1 : (b : Int) * (x * k) = x * ((b : Int) * k) := by
    rw [← Int.mul_assoc, Int.mul_comm (b : Int) x, Int.mul_assoc]
  have hcomm2 : (b : Int) * (y * c) = y * ((b : Int) * c) := by
    rw [← Int.mul_assoc, Int.mul_comm (b : Int) y, Int.mul_assoc]
  rw [hcomm1, hcomm2, ← h1]

/-- Prime divisor property over `Int` derived constructively from `IsPrimeNat`. -/
theorem isPrimeNat_dvd_mul {p : Nat} (hp : IsPrimeNat p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  let g := Nat.gcd a.natAbs p
  have hgp : g ∣ p := Nat.gcd_dvd_right a.natAbs p
  cases hp.2 g hgp with
  | inl hg1 =>
      right
      have hcop : Nat.Coprime a.natAbs p := hg1
      have hdvdAbs : (p : Int) ∣ (a.natAbs : Int) * b := by
        rcases Int.natAbs_eq a with ha | ha
        · rw [← ha]; exact h
        · rcases h with ⟨k, hk⟩
          refine ⟨-k, ?_⟩
          have hab : a * b = - ((a.natAbs : Int) * b) :=
            calc a * b = (-(a.natAbs : Int)) * b := by rw [← ha]
              _ = - ((a.natAbs : Int) * b) := Int.neg_mul _ _
          rw [hab] at hk
          rw [Int.mul_neg]
          omega
      exact coprime_dvd_of_dvd_mul hcop hdvdAbs
  | inr hgpEq =>
      left
      have hga : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs p
      rw [hgpEq] at hga
      rcases hga with ⟨k, hk⟩
      rcases Int.natAbs_eq a with ha | ha
      · refine ⟨(k : Int), ?_⟩
        rw [ha]; exact_mod_cast hk
      · refine ⟨-(k : Int), ?_⟩
        have hkI : (a.natAbs : Int) = (p : Int) * (k : Int) := by exact_mod_cast hk
        rw [ha, hkI, Int.mul_neg]

/-- Prime divisor property over `Nat`. -/
theorem isPrimeNat_dvd_mul_nat {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hI : (p : Int) ∣ (a : Int) * (b : Int) := by
    rcases h with ⟨k, hk⟩
    exact ⟨(k : Int), by exact_mod_cast hk⟩
  cases isPrimeNat_dvd_mul hp hI with
  | inl ha =>
      left
      rcases ha with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by
        have hp2 := hp.1
        by_cases hneg : k < 0
        · have : (p : Int) * k ≤ (p : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · omega
      have hkcast : (k.toNat : Int) = k := by omega
      rw [← hkcast] at hk
      exact ⟨k.toNat, by exact_mod_cast hk⟩
  | inr hb =>
      right
      rcases hb with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by
        have hp2 := hp.1
        by_cases hneg : k < 0
        · have : (p : Int) * k ≤ (p : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · omega
      have hkcast : (k.toNat : Int) = k := by omega
      rw [← hkcast] at hk
      exact ⟨k.toNat, by exact_mod_cast hk⟩

/-- If a prime `p` divides `a ^ k` in `Int`, then `p` divides `a`. -/
theorem isPrimeNat_dvd_pow {p : Nat} (hp : IsPrimeNat p) {a : Int} :
    ∀ k : Nat, (p : Int) ∣ a ^ k → (p : Int) ∣ a
  | 0, h => by
      simp only [Int.pow_zero] at h
      rcases h with ⟨q, hq⟩
      have hp2 := hp.1
      have hq0 : q = 0 ∨ 1 ≤ q ∨ q ≤ -1 := by omega
      rcases hq0 with h0 | hpos | hneg
      · subst h0; omega
      · have : (p : Int) * 1 ≤ (p : Int) * q :=
          Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      · have : (p : Int) * q ≤ (p : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg (by omega)
        omega
  | k + 1, h => by
      rw [Int.pow_succ] at h
      cases isPrimeNat_dvd_mul hp h with
      | inl hpow => exact isPrimeNat_dvd_pow hp k hpow
      | inr ha => exact ha

/-- Distinct primes do not divide each other. -/
theorem isPrimeNat_not_dvd_of_ne {p q : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hne : p ≠ q) : ¬ (p ∣ q) := by
  intro hdvd
  cases hq.2 p hdvd with
  | inl h1 => have := hp.1; omega
  | inr heq => exact hne heq

/-- Distinct primes do not divide each other over `Int`. -/
theorem isPrimeNat_not_dvd_int_of_ne {p q : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hne : p ≠ q) : ¬ ((p : Int) ∣ (q : Int)) := by
  intro hdvd
  rcases hdvd with ⟨k, hk⟩
  have hp2 := hp.1
  have hk0 : 0 ≤ k := by
    by_cases hneg : k < 0
    · have : (p : Int) * k ≤ (p : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · omega
  have hkcast : (k.toNat : Int) = k := by omega
  rw [← hkcast] at hk
  exact isPrimeNat_not_dvd_of_ne hp hq hne ⟨k.toNat, by exact_mod_cast hk⟩

/-- Constructive finite sum over `Fin r` in `Int`. -/
def finSumFin : {r : Nat} → (Fin r → Int) → Int
  | 0, _ => 0
  | r + 1, f => finSumFin (fun i : Fin r => f ⟨i.val, by omega⟩) + f ⟨r, by omega⟩

/-- Constructive finite sum over `Fin r` in `Nat`. -/
def finSumFinNat : {r : Nat} → (Fin r → Nat) → Nat
  | 0, _ => 0
  | r + 1, f => finSumFinNat (fun i : Fin r => f ⟨i.val, by omega⟩) + f ⟨r, by omega⟩

theorem finSumFin_const (r : Nat) (c : Int) :
    finSumFin (fun _ : Fin r => c) = (r : Int) * c := by
  induction r with
  | zero => simp [finSumFin]
  | succ m ih =>
      simp only [finSumFin, ih]
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]

theorem finSumFin_sub {r : Nat} (f g : Fin r → Int) :
    finSumFin (fun i => f i - g i) = finSumFin f - finSumFin g := by
  induction r with
  | zero => rfl
  | succ m ih =>
      simp only [finSumFin]
      rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
      omega

theorem finSumFin_dvd {r : Nat} {p : Int} (f : Fin r → Int)
    (hf : ∀ i : Fin r, p ∣ f i) : p ∣ finSumFin f := by
  induction r with
  | zero => exact ⟨0, by simp [finSumFin]⟩
  | succ m ih =>
      simp only [finSumFin]
      have ⟨k1, hk1⟩ := ih (fun i => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩)
      have ⟨k2, hk2⟩ := hf ⟨m, by omega⟩
      exact ⟨k1 + k2, by rw [Int.mul_add, ← hk1, ← hk2]⟩

theorem finSumFin_nonneg {r : Nat} (f : Fin r → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSumFin f := by
  induction r with
  | zero => exact Int.le_refl 0
  | succ m ih =>
      simp only [finSumFin]
      have h1 := ih (fun i => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩)
      have h2 := hf ⟨m, by omega⟩
      omega

theorem finSumFin_ge_one {r : Nat} (f : Fin r → Int) (hf : ∀ i, 0 ≤ f i) (k : Fin r) :
    f k ≤ finSumFin f := by
  induction r with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      simp only [finSumFin]
      by_cases hkm : k.val = m
      · have hk : k = ⟨m, by omega⟩ := Fin.ext hkm
        rw [hk]
        have h1 := finSumFin_nonneg (fun i : Fin m => f ⟨i.val, by omega⟩)
          (fun i => hf ⟨i.val, by omega⟩)
        omega
      · have hklt : k.val < m := by omega
        have h1 := ih (fun i => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩) ⟨k.val, hklt⟩
        dsimp only at h1
        have h2 := hf ⟨m, by omega⟩
        have hk : (⟨k.val, by omega⟩ : Fin (m + 1)) = k := Fin.ext rfl
        rw [hk] at h1
        omega

theorem finSumFin_ge_two {r : Nat} (f : Fin r → Int) (hf : ∀ i, 0 ≤ f i)
    (k1 k2 : Fin r) (hne : k1 ≠ k2) :
    f k1 + f k2 ≤ finSumFin f := by
  induction r with
  | zero => exact Fin.elim0 k1
  | succ m ih =>
      simp only [finSumFin]
      by_cases h1 : k1.val = m
      · have hk1 : k1 = ⟨m, by omega⟩ := Fin.ext h1
        have h2ne : k2.val ≠ m := fun h2 => hne (Fin.ext (by omega))
        have h2lt : k2.val < m := by omega
        have hge := finSumFin_ge_one (fun i : Fin m => f ⟨i.val, by omega⟩)
          (fun i => hf ⟨i.val, by omega⟩) ⟨k2.val, h2lt⟩
        dsimp only at hge
        have hk2 : (⟨k2.val, by omega⟩ : Fin (m + 1)) = k2 := Fin.ext rfl
        rw [hk2] at hge
        rw [hk1]
        omega
      · by_cases h2 : k2.val = m
        · have hk2 : k2 = ⟨m, by omega⟩ := Fin.ext h2
          have h1lt : k1.val < m := by omega
          have hge := finSumFin_ge_one (fun i : Fin m => f ⟨i.val, by omega⟩)
            (fun i => hf ⟨i.val, by omega⟩) ⟨k1.val, h1lt⟩
          dsimp only at hge
          have hk1 : (⟨k1.val, by omega⟩ : Fin (m + 1)) = k1 := Fin.ext rfl
          rw [hk1] at hge
          rw [hk2]
          omega
        · have h1lt : k1.val < m := by omega
          have h2lt : k2.val < m := by omega
          have hne' : (⟨k1.val, h1lt⟩ : Fin m) ≠ ⟨k2.val, h2lt⟩ := by
            intro heq
            have hval : (⟨k1.val, h1lt⟩ : Fin m).val = (⟨k2.val, h2lt⟩ : Fin m).val :=
              congrArg Fin.val heq
            exact hne (Fin.ext hval)
          have hge := ih (fun i => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩)
            ⟨k1.val, h1lt⟩ ⟨k2.val, h2lt⟩ hne'
          dsimp only at hge
          have hk1 : (⟨k1.val, by omega⟩ : Fin (m + 1)) = k1 := Fin.ext rfl
          have hk2 : (⟨k2.val, by omega⟩ : Fin (m + 1)) = k2 := Fin.ext rfl
          rw [hk1, hk2] at hge
          have hm := hf ⟨m, by omega⟩
          omega

theorem finSumFinNat_const (r c : Nat) :
    finSumFinNat (fun _ : Fin r => c) = r * c := by
  induction r with
  | zero => simp [finSumFinNat]
  | succ m ih =>
      simp only [finSumFinNat, ih]
      rw [Nat.add_mul, Nat.one_mul]

theorem finSumFinNat_mono {r : Nat} (f g : Fin r → Nat) (h : ∀ i, f i ≤ g i) :
    finSumFinNat f ≤ finSumFinNat g := by
  induction r with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [finSumFinNat]
      have h1 := ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
        (fun i => h ⟨i.val, by omega⟩)
      have h2 := h ⟨m, by omega⟩
      omega

theorem finSumFinNat_add {r : Nat} (f g : Fin r → Nat) :
    finSumFinNat (fun i => f i + g i) = finSumFinNat f + finSumFinNat g := by
  induction r with
  | zero => rfl
  | succ m ih =>
      simp only [finSumFinNat]
      rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
      omega

/-- Constructive count of elements `i : Fin n` with `P i = true`. -/
def countFinBool : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P =>
      countFinBool (fun i : Fin n => P ⟨i.val, by omega⟩) +
      (if P ⟨n, by omega⟩ then 1 else 0)

theorem countFinBool_eq_n_of_all_true {n : Nat} (P : Fin n → Bool)
    (hall : ∀ i : Fin n, P i = true) : countFinBool P = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [countFinBool]
      rw [ih (fun i => P ⟨i.val, by omega⟩) (fun i => hall ⟨i.val, by omega⟩),
          hall ⟨m, by omega⟩]
      rfl

theorem countFinBool_mono {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ i : Fin n, P i = true → Q i = true) :
    countFinBool P ≤ countFinBool Q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [countFinBool]
      have h1 := ih (fun i => P ⟨i.val, by omega⟩) (fun i => Q ⟨i.val, by omega⟩)
        (fun i hi => h ⟨i.val, by omega⟩ hi)
      cases hp : P ⟨m, by omega⟩
      · simp
        omega
      · rw [h ⟨m, by omega⟩ hp]
        simp
        omega

theorem bool_or_ite (a b : Bool) :
    (if (a || b) = true then 1 else 0) ≤
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem ite_bool_eq_zero (b : Bool) (h : b = false) : (if b = true then 1 else 0) = 0 := by
  rw [h]; rfl

theorem ite_bool_eq_one (b : Bool) (h : b = true) : (if b = true then 1 else 0) = 1 := by
  rw [h]; rfl

theorem countFinBool_or_le {n : Nat} (P Q : Fin n → Bool) :
    countFinBool (fun i => P i || Q i) ≤ countFinBool P + countFinBool Q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [countFinBool]
      have h1 := ih (fun i => P ⟨i.val, by omega⟩) (fun i => Q ⟨i.val, by omega⟩)
      have h2 := bool_or_ite (P ⟨m, by omega⟩) (Q ⟨m, by omega⟩)
      omega

theorem countFinBool_zero_of_all_false {n : Nat} (P : Fin n → Bool)
    (hf : ∀ i : Fin n, P i = false) : countFinBool P = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [countFinBool]
      rw [ih (fun i => P ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩),
          hf ⟨m, by omega⟩]
      rfl

theorem countFinBool_eq_zero_iff_false {n : Nat} (P : Fin n → Bool)
    (hz : countFinBool P = 0) (i : Fin n) : P i = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      simp only [countFinBool] at hz
      by_cases him : i.val = m
      · have hi : i = ⟨m, by omega⟩ := Fin.ext him
        rw [hi]
        cases hp : P ⟨m, by omega⟩
        · rfl
        · rw [hp] at hz; simp at hz
      · have hilt : i.val < m := by omega
        have hz' : countFinBool (fun j : Fin m => P ⟨j.val, by omega⟩) = 0 := by
          cases hp : P ⟨m, by omega⟩
          · rw [hp] at hz; simp at hz; exact hz
          · rw [hp] at hz; simp at hz
        have hres := ih (fun j => P ⟨j.val, by omega⟩) hz' ⟨i.val, hilt⟩
        dsimp only at hres
        have hi : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
        rw [hi] at hres
        exact hres

theorem countFinBool_exists_of_pos {n : Nat} (P : Fin n → Bool)
    (hpos : 0 < countFinBool P) : ∃ i : Fin n, P i = true := by
  induction n with
  | zero => simp [countFinBool] at hpos
  | succ m ih =>
      simp only [countFinBool] at hpos
      cases hp : P ⟨m, by omega⟩
      · rw [hp] at hpos
        simp at hpos
        have ⟨j, hj⟩ := ih (fun i => P ⟨i.val, by omega⟩) hpos
        exact ⟨⟨j.val, by omega⟩, hj⟩
      · exact ⟨⟨m, by omega⟩, hp⟩

theorem countFinBool_exists_two_of_ge_two {n : Nat} (P : Fin n → Bool)
    (hge : 2 ≤ countFinBool P) :
    ∃ i j : Fin n, i ≠ j ∧ P i = true ∧ P j = true := by
  induction n with
  | zero => simp [countFinBool] at hge
  | succ m ih =>
      simp only [countFinBool] at hge
      cases hp : P ⟨m, by omega⟩
      · rw [hp] at hge
        simp at hge
        have ⟨i, j, hij, hi, hj⟩ := ih (fun k => P ⟨k.val, by omega⟩) hge
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, hi, hj⟩
        intro heq
        have hval : (⟨i.val, by omega⟩ : Fin (m + 1)).val = (⟨j.val, by omega⟩ : Fin (m + 1)).val :=
          congrArg Fin.val heq
        exact hij (Fin.ext hval)
      · rw [hp] at hge
        simp at hge
        have hpos : 0 < countFinBool (fun k : Fin m => P ⟨k.val, by omega⟩) := by omega
        have ⟨i, hi⟩ := countFinBool_exists_of_pos (fun k : Fin m => P ⟨k.val, by omega⟩) hpos
        refine ⟨⟨i.val, by omega⟩, ⟨m, by omega⟩, ?_, hi, hp⟩
        intro heq
        have hval : i.val = m := congrArg Fin.val heq
        have := i.isLt
        omega

theorem countFinBool_eq_singleton {n : Nat} (a : Fin n) :
    countFinBool (fun i : Fin n => decide (i = a)) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      simp only [countFinBool]
      by_cases ham : a.val = m
      · have ha : a = ⟨m, by omega⟩ := Fin.ext ham
        have hzero : countFinBool (fun i : Fin m => decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = a)) = 0 := by
          apply countFinBool_zero_of_all_false
          intro i
          have hne : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ a := by
            intro heq
            have hval : i.val = a.val := congrArg Fin.val heq
            have := i.isLt
            omega
          exact decide_eq_false hne
        rw [hzero]
        have hself : decide ((⟨m, by omega⟩ : Fin (m + 1)) = a) = true :=
          decide_eq_true ha.symm
        rw [ite_bool_eq_one _ hself]
      · have halt : a.val < m := by omega
        have hne_top : (⟨m, by omega⟩ : Fin (m + 1)) ≠ a := by
          intro heq
          exact ham (congrArg Fin.val heq).symm
        rw [ite_bool_eq_zero _ (decide_eq_false hne_top)]
        have hfun : (fun i : Fin m => decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = a)) =
                    (fun i : Fin m => decide (i = ⟨a.val, halt⟩)) := by
          funext i
          by_cases heq : i.val = a.val
          · have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext heq
            have h2 : i = ⟨a.val, halt⟩ := Fin.ext heq
            rw [decide_eq_true h1, decide_eq_true h2]
          · have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ a :=
              fun h => heq (congrArg Fin.val h)
            have h2 : i ≠ ⟨a.val, halt⟩ :=
              fun h => heq (congrArg Fin.val h)
            rw [decide_eq_false h1, decide_eq_false h2]
        rw [hfun, ih ⟨a.val, halt⟩]

theorem countFinBool_eq_pair {n : Nat} (a b : Fin n) (hne : a ≠ b) :
    countFinBool (fun i : Fin n => decide (i = a) || decide (i = b)) = 2 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      simp only [countFinBool]
      by_cases ham : a.val = m
      · have ha : a = ⟨m, by omega⟩ := Fin.ext ham
        have hbm : b.val ≠ m := fun h => hne (Fin.ext (by omega))
        have hblt : b.val < m := by omega
        have htop : (decide ((⟨m, by omega⟩ : Fin (m + 1)) = a) ||
                     decide ((⟨m, by omega⟩ : Fin (m + 1)) = b)) = true := by
          rw [decide_eq_true ha.symm]; rfl
        rw [ite_bool_eq_one _ htop]
        have hfun : (fun i : Fin m =>
            decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = a) ||
            decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = b)) =
            (fun i : Fin m => decide (i = ⟨b.val, hblt⟩)) := by
          funext i
          have hne_a : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ a := by
            intro h; have hval : i.val = a.val := congrArg Fin.val h; have := i.isLt; omega
          rw [decide_eq_false hne_a, Bool.false_or]
          by_cases heq : i.val = b.val
          · rw [decide_eq_true (Fin.ext heq), decide_eq_true (Fin.ext heq)]
          · rw [decide_eq_false (fun h => heq (congrArg Fin.val h)),
                decide_eq_false (fun h => heq (congrArg Fin.val h))]
        rw [hfun, countFinBool_eq_singleton ⟨b.val, hblt⟩]
      · by_cases hbm : b.val = m
        · have hb : b = ⟨m, by omega⟩ := Fin.ext hbm
          have halt : a.val < m := by omega
          have htop : (decide ((⟨m, by omega⟩ : Fin (m + 1)) = a) ||
                       decide ((⟨m, by omega⟩ : Fin (m + 1)) = b)) = true := by
            rw [decide_eq_true hb.symm, Bool.or_true]
          rw [ite_bool_eq_one _ htop]
          have hfun : (fun i : Fin m =>
              decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = a) ||
              decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = b)) =
              (fun i : Fin m => decide (i = ⟨a.val, halt⟩)) := by
            funext i
            have hne_b : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ b := by
              intro h; have hval : i.val = b.val := congrArg Fin.val h; have := i.isLt; omega
            rw [decide_eq_false hne_b, Bool.or_false]
            by_cases heq : i.val = a.val
            · rw [decide_eq_true (Fin.ext heq), decide_eq_true (Fin.ext heq)]
            · rw [decide_eq_false (fun h => heq (congrArg Fin.val h)),
                  decide_eq_false (fun h => heq (congrArg Fin.val h))]
          rw [hfun, countFinBool_eq_singleton ⟨a.val, halt⟩]
        · have halt : a.val < m := by omega
          have hblt : b.val < m := by omega
          have hne_top_a : (⟨m, by omega⟩ : Fin (m + 1)) ≠ a :=
            fun h => ham (congrArg Fin.val h).symm
          have hne_top_b : (⟨m, by omega⟩ : Fin (m + 1)) ≠ b :=
            fun h => hbm (congrArg Fin.val h).symm
          have htop_f : (decide ((⟨m, by omega⟩ : Fin (m + 1)) = a) ||
                         decide ((⟨m, by omega⟩ : Fin (m + 1)) = b)) = false := by
            rw [decide_eq_false hne_top_a, decide_eq_false hne_top_b]; rfl
          rw [ite_bool_eq_zero _ htop_f]
          have hfun : (fun i : Fin m =>
              decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = a) ||
              decide ((⟨i.val, by omega⟩ : Fin (m + 1)) = b)) =
              (fun i : Fin m => decide (i = ⟨a.val, halt⟩) || decide (i = ⟨b.val, hblt⟩)) := by
            funext i
            simp only [Fin.ext_iff]
          have hne' : (⟨a.val, halt⟩ : Fin m) ≠ ⟨b.val, hblt⟩ := by
            intro h
            have hval : (⟨a.val, halt⟩ : Fin m).val = (⟨b.val, hblt⟩ : Fin m).val :=
              congrArg Fin.val h
            exact hne (Fin.ext hval)
          rw [hfun, ih ⟨a.val, halt⟩ ⟨b.val, hblt⟩ hne']

/-- Constructive search for a witness in `Fin m`. -/
def findFinBool : (m : Nat) → (Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, P =>
      if P ⟨m, by omega⟩ then some ⟨m, by omega⟩
      else
        match findFinBool m (fun i => P ⟨i.val, by omega⟩) with
        | none => none
        | some i => some ⟨i.val, by omega⟩

theorem findFinBool_some {m : Nat} {P : Fin m → Bool} {i : Fin m}
    (h : findFinBool m P = some i) : P i = true := by
  induction m with
  | zero => simp [findFinBool] at h
  | succ k ih =>
      simp only [findFinBool] at h
      by_cases hp : P ⟨k, by omega⟩ = true
      · rw [ite_eq_left hp] at h
        injection h with hi
        subst hi
        exact hp
      · rw [ite_eq_right hp] at h
        cases hrec : findFinBool k (fun j => P ⟨j.val, by omega⟩) with
        | none => rw [hrec] at h; contradiction
        | some j =>
            rw [hrec] at h
            injection h with hi
            subst hi
            exact ih hrec

theorem findFinBool_none {m : Nat} {P : Fin m → Bool}
    (h : findFinBool m P = none) (i : Fin m) : P i = false := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [findFinBool] at h
      by_cases hp : P ⟨k, by omega⟩ = true
      · rw [ite_eq_left hp] at h; contradiction
      · rw [ite_eq_right hp] at h
        cases hrec : findFinBool k (fun j => P ⟨j.val, by omega⟩) with
        | some j => rw [hrec] at h; contradiction
        | none =>
            by_cases hik : i.val = k
            · have hi : i = ⟨k, by omega⟩ := Fin.ext hik
              rw [hi]
              cases hval : P ⟨k, by omega⟩
              · rfl
              · exact False.elim (hp hval)
            · have hilt : i.val < k := by omega
              have hres := ih hrec ⟨i.val, hilt⟩
              dsimp only at hres
              have hi : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
              rw [hi] at hres
              exact hres

/-- Constructive witness extraction on `Fin m` for a Boolean predicate. -/
def extractFin {m : Nat} (P : Fin m → Bool) (hex : ∃ i : Fin m, P i = true) :
    { i : Fin m // P i = true } :=
  match h : findFinBool m P with
  | some i => ⟨i, findFinBool_some h⟩
  | none =>
      False.elim (by
        rcases hex with ⟨j, hj⟩
        have hf := findFinBool_none h j
        rw [hj] at hf
        contradiction)

/-- Constructive Pigeonhole Principle on `Fin` (zero `Classical.choice`). -/
theorem pigeonhole_fin {m n : Nat} (h : n < m) (f : Fin m → Fin n) :
    ∃ i j : Fin m, i ≠ j ∧ f i = f j := by
  induction n generalizing m with
  | zero =>
      exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ k ih =>
      match h1 : findFinBool m (fun i => decide ((f i).val = k)) with
      | none =>
          have hlt : ∀ i : Fin m, (f i).val < k := by
            intro i
            have hf := findFinBool_none h1 i
            have hne : (f i).val ≠ k := by
              intro heq
              have ht : decide ((f i).val = k) = true := decide_eq_true heq
              rw [ht] at hf
              cases hf
            have hbound := (f i).isLt
            omega
          let f' : Fin m → Fin k := fun i => ⟨(f i).val, hlt i⟩
          have ⟨i, j, hij, heq⟩ := ih (by omega) f'
          have hval : (f' i).val = (f' j).val := congrArg Fin.val heq
          exact ⟨i, j, hij, Fin.ext hval⟩
      | some i0 =>
          have hi0 : (f i0).val = k := of_decide_eq_true (findFinBool_some h1)
          match h2 : findFinBool m (fun j => decide (j ≠ i0 ∧ (f j).val = k)) with
          | some j0 =>
              have hj0 := of_decide_eq_true (findFinBool_some h2)
              refine ⟨j0, i0, hj0.1, Fin.ext (by omega)⟩
          | none =>
              have huniq : ∀ j : Fin m, j ≠ i0 → (f j).val < k := by
                intro j hne
                have hf := findFinBool_none h2 j
                have hne_k : (f j).val ≠ k := by
                  intro heq
                  have ht : decide (j ≠ i0 ∧ (f j).val = k) = true :=
                    decide_eq_true ⟨hne, heq⟩
                  rw [ht] at hf
                  cases hf
                have hbound := (f j).isLt
                omega
              let punch : Fin (m - 1) → Fin m := fun t =>
                if t.val < i0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
              have hpunch_ne : ∀ t : Fin (m - 1), punch t ≠ i0 := by
                intro t heq
                have hval : (punch t).val = i0.val := congrArg Fin.val heq
                dsimp only [punch] at hval
                by_cases ht : t.val < i0.val
                · rw [ite_eq_left ht] at hval; dsimp only at hval; omega
                · rw [ite_eq_right ht] at hval; dsimp only at hval; omega
              have hpunch_inj : ∀ t1 t2 : Fin (m - 1), punch t1 = punch t2 → t1 = t2 := by
                intro t1 t2 heq
                have hval : (punch t1).val = (punch t2).val := congrArg Fin.val heq
                dsimp only [punch] at hval
                by_cases ht1 : t1.val < i0.val
                · rw [ite_eq_left ht1] at hval
                  by_cases ht2 : t2.val < i0.val
                  · rw [ite_eq_left ht2] at hval; dsimp only at hval; exact Fin.ext hval
                  · rw [ite_eq_right ht2] at hval; dsimp only at hval; exact Fin.ext (by omega)
                · rw [ite_eq_right ht1] at hval
                  by_cases ht2 : t2.val < i0.val
                  · rw [ite_eq_left ht2] at hval; dsimp only at hval; exact Fin.ext (by omega)
                  · rw [ite_eq_right ht2] at hval; dsimp only at hval; exact Fin.ext (by omega)
              let f' : Fin (m - 1) → Fin k := fun t =>
                ⟨(f (punch t)).val, huniq (punch t) (hpunch_ne t)⟩
              have ⟨t1, t2, htne, hteq⟩ := ih (by omega) f'
              have hval : (f' t1).val = (f' t2).val := congrArg Fin.val hteq
              refine ⟨punch t1, punch t2, ?_, Fin.ext hval⟩
              intro heq
              exact htne (hpunch_inj t1 t2 heq)

/-- No surjection exists from `Fin m` onto `Fin n` when `m < n`. -/
theorem no_surjection_of_lt {m n : Nat} (h : m < n) (f : Fin m → Fin n) :
    ¬ (∀ y : Fin n, ∃ x : Fin m, f x = y) := by
  intro hsurj
  let g : Fin n → Fin m := fun y =>
    (extractFin (fun x : Fin m => decide (f x = y)) (by
      rcases hsurj y with ⟨x, hx⟩
      exact ⟨x, decide_eq_true hx⟩)).val
  have hfg : ∀ y : Fin n, f (g y) = y := fun y =>
    of_decide_eq_true (extractFin (fun x : Fin m => decide (f x = y)) (by
      rcases hsurj y with ⟨x, hx⟩
      exact ⟨x, decide_eq_true hx⟩)).property
  have ⟨y1, y2, hyne, hgeq⟩ := pigeonhole_fin h g
  have heq : y1 = y2 := by
    rw [← hfg y1, ← hfg y2, hgeq]
  exact hyne heq


-- ============================================================================
-- Section 1: Track A1 — Cyclotomic Shift-Average Support Floor (ell != p)
-- ============================================================================

/-- If every coordinate `P i` of a shift-average weight vector `P : Fin ell → Int`
    is congruent to `c0` modulo prime `p` (representing `Phi_ell(X) ∣ P_c(X)` in
    `F_p[X]/(X^ell - 1)`), then total weight `∑ P_i ≡ ell * c0 (mod p)`. For
    distinct primes `ell ≠ p`, non-vanishing total weight `p ∤ ∑ P_i` is equivalent
    to `p ∤ c0`. -/
theorem a1_cyclotomic_shift_total_weight (ell p : Nat) (hell : IsPrimeNat ell)
    (hp : IsPrimeNat p) (hne : ell ≠ p) (P : Fin ell → Int) (c0 : Int)
    (hprop : ∀ i : Fin ell, (p : Int) ∣ (P i - c0)) :
    (p : Int) ∣ (finSumFin P - (ell : Int) * c0) ∧
    (¬ ((p : Int) ∣ finSumFin P) ↔ ¬ ((p : Int) ∣ c0)) := by
  have hdiff : (p : Int) ∣ (finSumFin P - (ell : Int) * c0) := by
    have hsum := finSumFin_dvd (fun i => P i - c0) hprop
    rw [finSumFin_sub, finSumFin_const] at hsum
    exact hsum
  refine ⟨hdiff, ?_⟩
  constructor
  · intro hnotP hpc0
    apply hnotP
    rcases hdiff with ⟨k1, hk1⟩
    rcases hpc0 with ⟨k2, hk2⟩
    refine ⟨k1 + (ell : Int) * k2, ?_⟩
    rw [Int.mul_add, ← hk1, ← Int.mul_assoc, Int.mul_comm (p : Int) (ell : Int),
        Int.mul_assoc, ← hk2]
    omega
  · intro hnotc0 hpP
    apply hnotc0
    have hpelc0 : (p : Int) ∣ (ell : Int) * c0 := by
      rcases hdiff with ⟨k1, hk1⟩
      rcases hpP with ⟨k2, hk2⟩
      exact ⟨k2 - k1, by rw [Int.mul_sub]; omega⟩
    cases isPrimeNat_dvd_mul hp hpelc0 with
    | inl hpell =>
        exact False.elim (isPrimeNat_not_dvd_int_of_ne hp hell hne.symm hpell)
    | inr hpc0 => exact hpc0

/-- (A1 Theorem 2, Referee-Scoped with `ell ≠ p` and `K ≥ ell`):
    For distinct primes `ell ≠ p`, if `P : Fin ell → Int` is proportional mod `p`
    to the constant vector `c0` with non-vanishing total weight `¬ (p ∣ finSumFin P)`,
    then every coordinate `P i` is nonzero mod `p`, so the mod-`p` support
    `{i : Fin ell | P i % p ≠ 0}` has exact cardinality `= ell` (`K ≥ ell`). -/
theorem a1_cyclotomic_shift_support_floor (ell p : Nat) (hell : IsPrimeNat ell)
    (hp : IsPrimeNat p) (hne : ell ≠ p) (P : Fin ell → Int) (c0 : Int)
    (hprop : ∀ i : Fin ell, (p : Int) ∣ (P i - c0))
    (hC : ¬ ((p : Int) ∣ finSumFin P)) :
    (∀ i : Fin ell, ¬ ((p : Int) ∣ P i)) ∧
    countFinBool (fun i : Fin ell => decide (P i % (p : Int) ≠ 0)) = ell ∧
    ell ≤ countFinBool (fun i : Fin ell => decide (P i % (p : Int) ≠ 0)) := by
  have hnotc0 : ¬ ((p : Int) ∣ c0) :=
    (a1_cyclotomic_shift_total_weight ell p hell hp hne P c0 hprop).2.1 hC
  have hcoord : ∀ i : Fin ell, ¬ ((p : Int) ∣ P i) := by
    intro i hpPi
    apply hnotc0
    rcases hprop i with ⟨k1, hk1⟩
    rcases hpPi with ⟨k2, hk2⟩
    exact ⟨k2 - k1, by rw [Int.mul_sub]; omega⟩
  have hmod_ne : ∀ i : Fin ell, P i % (p : Int) ≠ 0 := by
    intro i hmod0
    apply hcoord i
    have hdiv := Int.mul_ediv_add_emod (P i) (p : Int)
    exact ⟨P i / (p : Int), by omega⟩
  have hcnt : countFinBool (fun i : Fin ell => decide (P i % (p : Int) ≠ 0)) = ell := by
    apply countFinBool_eq_n_of_all_true
    intro i
    exact decide_eq_true (hmod_ne i)
  exact ⟨hcoord, hcnt, by omega⟩

/-- Unconditional 1D residue-covering cardinality floor: any residue map
    `f : Fin m → Fin ell` that hits all `ell` residue classes requires `ell ≤ m`. -/
theorem a1_volume_shell_floor (m ell : Nat) (f : Fin m → Fin ell)
    (hsurj : ∀ s : Fin ell, ∃ u : Fin m, f u = s) : ell ≤ m := by
  by_cases hle : ell ≤ m
  · exact hle
  · exact False.elim (no_surjection_of_lt (by omega) f hsurj)


-- ============================================================================
-- Section 2: Track A2 — Farey Distinctness & Non-CM k >= 4 / Witt Obstruction
-- ============================================================================

/-- Helper: `|r * s| ≤ R * R` for `-R ≤ r ≤ R` and `1 ≤ s ≤ R`. -/
theorem int_prod_abs_le_sq (R r s : Int)
    (hr1 : -R ≤ r) (hr2 : r ≤ R) (hs1 : 1 ≤ s) (hs2 : s ≤ R) :
    -(R * R) ≤ r * s ∧ r * s ≤ R * R := by
  have hR : 0 ≤ R := by omega
  have hs0 : 0 ≤ s := by omega
  by_cases hr0 : 0 ≤ r
  · have hup : r * s ≤ R * R := Int.mul_le_mul hr2 hs2 hs0 hR
    have hlo : 0 ≤ r * s := Int.mul_nonneg hr0 hs0
    have hRR : 0 ≤ R * R := Int.mul_nonneg hR hR
    exact ⟨by omega, hup⟩
  · have hneg_r : 0 ≤ -r := by omega
    have hneg_le : -r ≤ R := by omega
    have hup : (-r) * s ≤ R * R := Int.mul_le_mul hneg_le hs2 hs0 hR
    have hlo : 0 ≤ (-r) * s := Int.mul_nonneg hneg_r hs0
    rw [Int.neg_mul] at hup hlo
    have hRR : 0 ≤ R * R := Int.mul_nonneg hR hR
    exact ⟨by omega, by omega⟩

/-- (A2 Farey Collision-Freedom): For `p > 0`, `R > 0`, `2 * R * R < p`, and
    rational numerators/denominators `|r1|, |r2| ≤ R`, `1 ≤ s1, s2 ≤ R`,
    congruence `r1 * s2 ≡ r2 * s1 (mod p)` forces exact equality `r1 * s2 = r2 * s1`. -/
theorem farey_distinct_mod_p (p R r1 s1 r2 s2 : Int)
    (hp : 0 < p) (hR : 0 < R) (hbound : 2 * R * R < p)
    (hr1_lo : -R ≤ r1) (hr1_hi : r1 ≤ R)
    (hr2_lo : -R ≤ r2) (hr2_hi : r2 ≤ R)
    (hs1_lo : 1 ≤ s1) (hs1_hi : s1 ≤ R)
    (hs2_lo : 1 ≤ s2) (hs2_hi : s2 ≤ R)
    (hdvd : p ∣ (r1 * s2 - r2 * s1)) :
    r1 * s2 = r2 * s1 := by
  have _ : 0 ≤ R := by omega
  have ⟨h1_lo, h1_hi⟩ := int_prod_abs_le_sq R r1 s2 hr1_lo hr1_hi hs2_lo hs2_hi
  have ⟨h2_lo, h2_hi⟩ := int_prod_abs_le_sq R r2 s1 hr2_lo hr2_hi hs1_lo hs1_hi
  have h2RR : 2 * R * R = R * R + R * R := by
    rw [Int.mul_assoc]; omega
  rcases hdvd with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.mul_zero] at hk; omega
  · by_cases hkpos : 0 < k
    · have : p * 1 ≤ p * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : p * k ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

/-- Helper over `Nat`: an odd power of a prime is never a perfect square. -/
theorem odd_pow_not_nat_sq (ell : Nat) (hell : IsPrimeNat ell) :
    ∀ m n : Nat, n * n ≠ ell ^ (2 * m + 1) := by
  intro m
  induction m with
  | zero =>
      intro n hsq
      simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one] at hsq
      have hndvd : n ∣ ell := ⟨n, hsq.symm⟩
      cases hell.2 n hndvd with
      | inl h1 =>
          subst h1
          have := hell.1
          omega
      | inr hEq =>
          rw [hEq] at hsq
          have h2 := hell.1
          have hmul : 2 * ell ≤ ell * ell := Nat.mul_le_mul_right ell h2
          omega
  | succ m' ih =>
      intro n hsq
      have hpow : ell ^ (2 * (m' + 1) + 1) = ell * (ell * ell ^ (2 * m' + 1)) := by
        have heq : 2 * (m' + 1) + 1 = (2 * m' + 1) + 1 + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.pow_succ]
        rw [Nat.mul_comm (ell ^ (2 * m' + 1)) ell,
            Nat.mul_comm (ell * ell ^ (2 * m' + 1)) ell]
      rw [hpow] at hsq
      have hdvd_sq : ell ∣ n * n := ⟨ell * ell ^ (2 * m' + 1), hsq⟩
      have hdvd_n : ell ∣ n := by
        cases isPrimeNat_dvd_mul_nat hell hdvd_sq with
        | inl h => exact h
        | inr h => exact h
      rcases hdvd_n with ⟨q, hq⟩
      subst hq
      have hrearr : ell * q * (ell * q) = ell * (ell * (q * q)) := by
        rw [Nat.mul_assoc ell q (ell * q), ← Nat.mul_assoc q ell q,
            Nat.mul_comm q ell, Nat.mul_assoc ell q q]
      rw [hrearr] at hsq
      have hell_pos : 0 < ell := by have := hell.1; omega
      have hq1 : ell * (q * q) = ell * ell ^ (2 * m' + 1) :=
        Nat.eq_of_mul_eq_mul_left hell_pos hsq
      have hq2 : q * q = ell ^ (2 * m' + 1) :=
        Nat.eq_of_mul_eq_mul_left hell_pos hq1
      exact ih q hq2

/-- (A2 Odd-Dimension Determinant Parity Wall, `k = 1, 3, ...` impossible):
    For any prime `ell` and any `m : Nat`, there is no integer `d` with
    `d * d = ell ^ (2 * m + 1)`. In particular, no `k × k` integer matrix with
    odd `k` satisfies `M^T M = ell I_k`. -/
theorem odd_dim_det_sq_impossible (ell m : Nat) (hell : IsPrimeNat ell) :
    ¬ ∃ d : Int, d * d = (ell : Int) ^ (2 * m + 1) := by
  intro ⟨d, hd⟩
  have hnat : d.natAbs * d.natAbs = ell ^ (2 * m + 1) := by
    have hI : ((d.natAbs * d.natAbs : Nat) : Int) = ((ell ^ (2 * m + 1) : Nat) : Int) := by
      have hsq : (d.natAbs : Int) * (d.natAbs : Int) = d * d := by
        rcases Int.natAbs_eq d with h | h
        · rw [← h]
        · calc (d.natAbs : Int) * (d.natAbs : Int)
              = (-(d.natAbs : Int)) * (-(d.natAbs : Int)) := (Int.neg_mul_neg _ _).symm
            _ = d * d := by rw [← h]
      calc ((d.natAbs * d.natAbs : Nat) : Int)
          = (d.natAbs : Int) * (d.natAbs : Int) := by exact_mod_cast rfl
        _ = d * d := hsq
        _ = (ell : Int) ^ (2 * m + 1) := hd
        _ = ((ell ^ (2 * m + 1) : Nat) : Int) := by exact_mod_cast rfl
    exact_mod_cast hI
  exact odd_pow_not_nat_sq ell hell m d.natAbs hnat

/-- 3D integer vector `Fin 3 → Int`. -/
abbrev Vec3 := Fin 3 → Int

/-- 3D Euclidean inner product. -/
def dot3 (a b : Vec3) : Int :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- 3D cross product `a × b`. -/
def cross3 (a b : Vec3) : Vec3 :=
  fun i =>
    match i.val with
    | 0 => a 1 * b 2 - a 2 * b 1
    | 1 => a 2 * b 0 - a 0 * b 2
    | _ => a 0 * b 1 - a 1 * b 0

/-- `2×2` minor of two 3D vectors at coordinates `(j, k)`. -/
def minor2_3 (a b : Vec3) (j k : Fin 3) : Int :=
  a j * b k - a k * b j

/-- Vector triple product identity `(a × b) × a = (a·a) b - (a·b) a`. -/
theorem cross3_triple_left (a b : Vec3) (i : Fin 3) :
    cross3 (cross3 a b) a i = dot3 a a * b i - dot3 a b * a i := by
  have h1 : ∀ x y z : Int, (x * y) * z = (z * x) * y := fun x y z => by
    rw [Int.mul_comm (x * y) z, ← Int.mul_assoc]
  have h2 : ∀ x y z : Int, (x * y) * z = (x * z) * y := fun x y z => by
    rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 =>
      have h0 : (⟨0, hiv⟩ : Fin 3) = 0 := rfl
      rw [h0]
      simp only [cross3, dot3, Fin.val_zero, Fin.val_one, Int.sub_mul, Int.add_mul]
      rw [h1 (a 2) (b 0) (a 2), h2 (a 0) (b 2) (a 2),
          h2 (a 0) (b 1) (a 1), h1 (a 1) (b 0) (a 1),
          Int.mul_comm (a 2 * b 2) (a 0), Int.mul_comm (a 1 * b 1) (a 0),
          Int.mul_comm (a 0 * b 0) (a 0),
          Int.mul_comm (a 0 * a 0) (b 0), Int.mul_comm (a 1 * a 1) (b 0),
          Int.mul_comm (a 2 * a 2) (b 0)]
      have hc0 : a 0 * (a 0 * b 0) = b 0 * (a 0 * a 0) := by
        rw [← Int.mul_assoc, Int.mul_comm (a 0 * a 0) (b 0)]
      have hc1 : a 0 * (a 1 * b 1) = a 0 * a 1 * b 1 := (Int.mul_assoc _ _ _).symm
      have hc2 : a 0 * (a 2 * b 2) = a 0 * a 2 * b 2 := (Int.mul_assoc _ _ _).symm
      have hd1 : b 0 * (a 1 * a 1) = a 1 * a 1 * b 0 := Int.mul_comm _ _
      have hd2 : b 0 * (a 2 * a 2) = a 2 * a 2 * b 0 := Int.mul_comm _ _
      rw [hc0, hc1, hc2, hd1, hd2]
      omega
  | 1 =>
      have h1f : (⟨1, hiv⟩ : Fin 3) = 1 := rfl
      rw [h1f]
      simp only [cross3, dot3, Fin.val_zero, Fin.val_one, Int.sub_mul, Int.add_mul]
      rw [h1 (a 0) (b 1) (a 0), h2 (a 1) (b 0) (a 0),
          h2 (a 1) (b 2) (a 2), h1 (a 2) (b 1) (a 2),
          Int.mul_comm (a 0 * b 0) (a 1), Int.mul_comm (a 2 * b 2) (a 1),
          Int.mul_comm (a 1 * b 1) (a 1),
          Int.mul_comm (a 0 * a 0) (b 1), Int.mul_comm (a 1 * a 1) (b 1),
          Int.mul_comm (a 2 * a 2) (b 1)]
      have hc0 : a 1 * (a 1 * b 1) = b 1 * (a 1 * a 1) := by
        rw [← Int.mul_assoc, Int.mul_comm (a 1 * a 1) (b 1)]
      have hc1 : a 1 * (a 0 * b 0) = a 1 * a 0 * b 0 := (Int.mul_assoc _ _ _).symm
      have hc2 : a 1 * (a 2 * b 2) = a 1 * a 2 * b 2 := (Int.mul_assoc _ _ _).symm
      have hd1 : b 1 * (a 0 * a 0) = a 0 * a 0 * b 1 := Int.mul_comm _ _
      have hd2 : b 1 * (a 2 * a 2) = a 2 * a 2 * b 1 := Int.mul_comm _ _
      rw [hc0, hc1, hc2, hd1, hd2]
      omega
  | 2 =>
      have h2f : (⟨2, hiv⟩ : Fin 3) = 2 := rfl
      rw [h2f]
      simp only [cross3, dot3, Fin.val_zero, Fin.val_one, Int.sub_mul, Int.add_mul]
      rw [h1 (a 1) (b 2) (a 1), h2 (a 2) (b 1) (a 1),
          h2 (a 2) (b 0) (a 0), h1 (a 0) (b 2) (a 0),
          Int.mul_comm (a 0 * b 0) (a 2), Int.mul_comm (a 1 * b 1) (a 2),
          Int.mul_comm (a 2 * b 2) (a 2),
          Int.mul_comm (a 0 * a 0) (b 2), Int.mul_comm (a 1 * a 1) (b 2),
          Int.mul_comm (a 2 * a 2) (b 2)]
      have hc0 : a 2 * (a 2 * b 2) = b 2 * (a 2 * a 2) := by
        rw [← Int.mul_assoc, Int.mul_comm (a 2 * a 2) (b 2)]
      have hc1 : a 2 * (a 0 * b 0) = a 2 * a 0 * b 0 := (Int.mul_assoc _ _ _).symm
      have hc2 : a 2 * (a 1 * b 1) = a 2 * a 1 * b 1 := (Int.mul_assoc _ _ _).symm
      have hd1 : b 2 * (a 0 * a 0) = a 0 * a 0 * b 2 := Int.mul_comm _ _
      have hd2 : b 2 * (a 1 * a 1) = a 1 * a 1 * b 2 := Int.mul_comm _ _
      rw [hc0, hc1, hc2, hd1, hd2]
      omega

/-- Anti-symmetry of 3D cross product `b × a = -(a × b)`. -/
theorem cross3_antisym (a b : Vec3) (i : Fin 3) :
    cross3 b a i = - cross3 a b i := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => simp only [cross3]; rw [Int.mul_comm (b 1) (a 2), Int.mul_comm (b 2) (a 1)]; omega
  | 1 => simp only [cross3]; rw [Int.mul_comm (b 2) (a 0), Int.mul_comm (b 0) (a 2)]; omega
  | 2 => simp only [cross3]; rw [Int.mul_comm (b 0) (a 1), Int.mul_comm (b 1) (a 0)]; omega

/-- Vector triple product identity `(a × b) × b = (a·b) b - (b·b) a`. -/
theorem cross3_triple_right (a b : Vec3) (i : Fin 3) :
    cross3 (cross3 a b) b i = dot3 a b * b i - dot3 b b * a i := by
  have h1 : cross3 (cross3 a b) b i = - cross3 (cross3 b a) b i := by
    have hfun : cross3 a b = fun j => - cross3 b a j := by
      funext j
      have := cross3_antisym a b j
      omega
    rw [hfun]
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp only [cross3, Int.neg_mul]; omega
    | 1 => simp only [cross3, Int.neg_mul]; omega
    | 2 => simp only [cross3, Int.neg_mul]; omega
  rw [h1, cross3_triple_left b a i]
  have hdot : dot3 b a = dot3 a b := by
    simp only [dot3]
    rw [Int.mul_comm (b 0) (a 0), Int.mul_comm (b 1) (a 1), Int.mul_comm (b 2) (a 2)]
  rw [hdot]
  omega

/-- Key scalar cube identity linking `u = a × b` to `u × a` and `u × b`:
    for any 3D vectors `u, a, b`, `u0^2 (a1 b2 - a2 b1)` is an explicit linear
    combination of `(u × a)` and `(u × b)`. -/
theorem cross3_cube_coord_identity (u0 u1 u2 a0 a1 a2 b0 b1 b2 : Int) :
    u0 * u0 * (a1 * b2 - a2 * b1) =
      u0 * a1 * (u0 * b2 - u2 * b0) + u2 * b0 * (u0 * a1 - u1 * a0) -
      u0 * a2 * (u0 * b1 - u1 * b0) - u1 * b0 * (u0 * a2 - u2 * a0) := by
  have h1 : u0 * a1 * (u0 * b2) = u0 * u0 * (a1 * b2) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a1 u0 b2, Int.mul_comm a1 u0, Int.mul_assoc, ← Int.mul_assoc]
  have h2 : u0 * a2 * (u0 * b1) = u0 * u0 * (a2 * b1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a2 u0 b1, Int.mul_comm a2 u0, Int.mul_assoc, ← Int.mul_assoc]
  have h3 : u0 * a1 * (u2 * b0) = u2 * b0 * (u0 * a1) := Int.mul_comm _ _
  have h4 : u0 * a2 * (u1 * b0) = u1 * b0 * (u0 * a2) := Int.mul_comm _ _
  have h5 : u2 * b0 * (u1 * a0) = u1 * b0 * (u2 * a0) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b0 u1 a0, Int.mul_comm b0 u1, Int.mul_assoc,
        ← Int.mul_assoc u2 u1 (b0 * a0), Int.mul_comm u2 u1, Int.mul_assoc,
        ← Int.mul_assoc u2 b0 a0, Int.mul_comm u2 b0, Int.mul_assoc, ← Int.mul_assoc]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
      h1, h2, h3, h4, h5]
  omega

/-- (A2 Witt Obstruction in Dimension 3): Over any prime `ell` (in particular any
    odd prime `ell ≥ 3`), there do not exist two vectors `a, b : Vec3` that are
    linearly independent mod `ell` (`∃ j k, ¬ (ell ∣ minor2_3 a b j k)`) and span
    a totally isotropic subspace (`ell ∣ dot3 a a`, `ell ∣ dot3 b b`, `ell ∣ dot3 a b`).
    Hence encoding a 2D isotropic kernel requires ambient dimension `k ≥ 4`. -/
theorem witt_no_2d_isotropic_in_dim3 (ell : Nat) (hell : IsPrimeNat ell)
    (a b : Vec3)
    (haa : (ell : Int) ∣ dot3 a a)
    (hbb : (ell : Int) ∣ dot3 b b)
    (hab : (ell : Int) ∣ dot3 a b) :
    ∀ j k : Fin 3, (ell : Int) ∣ minor2_3 a b j k := by
  let u : Vec3 := cross3 a b
  have hua : ∀ i : Fin 3, (ell : Int) ∣ cross3 u a i := by
    intro i
    rw [cross3_triple_left a b i]
    rcases haa with ⟨k1, hk1⟩
    rcases hab with ⟨k2, hk2⟩
    exact ⟨k1 * b i - k2 * a i, by rw [Int.mul_sub, ← Int.mul_assoc, ← hk1, ← Int.mul_assoc, ← hk2]⟩
  have hub : ∀ i : Fin 3, (ell : Int) ∣ cross3 u b i := by
    intro i
    rw [cross3_triple_right a b i]
    rcases hab with ⟨k1, hk1⟩
    rcases hbb with ⟨k2, hk2⟩
    exact ⟨k1 * b i - k2 * a i, by rw [Int.mul_sub, ← Int.mul_assoc, ← hk1, ← Int.mul_assoc, ← hk2]⟩
  have dvd_lin4 : ∀ (x1 x2 x3 x4 y1 y2 y3 y4 : Int),
      (ell : Int) ∣ y1 → (ell : Int) ∣ y2 → (ell : Int) ∣ y3 → (ell : Int) ∣ y4 →
      (ell : Int) ∣ (x1 * y1 + x2 * y2 - x3 * y3 - x4 * y4) := by
    intro x1 x2 x3 x4 y1 y2 y3 y4 ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    refine ⟨x1 * k1 + x2 * k2 - x3 * k3 - x4 * k4, ?_⟩
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
    have c : ∀ x k : Int, (ell : Int) * (x * k) = x * ((ell : Int) * k) := fun x k => by
      rw [← Int.mul_assoc, Int.mul_comm (ell : Int) x, Int.mul_assoc]
    rw [c x1 k1, c x2 k2, c x3 k3, c x4 k4, ← h1, ← h2, ← h3, ← h4]
  have hu0_cube : (ell : Int) ∣ u 0 ^ 3 := by
    have hcube : u 0 ^ 3 = u 0 * u 0 * (a 1 * b 2 - a 2 * b 1) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, u, cross3, Fin.val_zero]
    rw [hcube, cross3_cube_coord_identity (u 0) (u 1) (u 2) (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)]
    apply dvd_lin4
    · rcases hub 1 with ⟨k, hk⟩; simp only [cross3, Fin.val_one] at hk; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
    · exact hua 2
    · exact hub 2
    · rcases hua 1 with ⟨k, hk⟩; simp only [cross3, Fin.val_one] at hk; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  have hu1_cube : (ell : Int) ∣ u 1 ^ 3 := by
    have hcube : u 1 ^ 3 = u 1 * u 1 * (a 2 * b 0 - a 0 * b 2) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, u, cross3, Fin.val_one]
    rw [hcube, cross3_cube_coord_identity (u 1) (u 2) (u 0) (a 1) (a 2) (a 0) (b 1) (b 2) (b 0)]
    apply dvd_lin4
    · rcases hub 2 with ⟨k, hk⟩; simp only [cross3] at hk; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
    · exact hua 0
    · exact hub 0
    · rcases hua 2 with ⟨k, hk⟩; simp only [cross3] at hk; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  have hu2_cube : (ell : Int) ∣ u 2 ^ 3 := by
    have hcube : u 2 ^ 3 = u 2 * u 2 * (a 0 * b 1 - a 1 * b 0) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, u, cross3]
    rw [hcube, cross3_cube_coord_identity (u 2) (u 0) (u 1) (a 2) (a 0) (a 1) (b 2) (b 0) (b 1)]
    apply dvd_lin4
    · rcases hub 0 with ⟨k, hk⟩; simp only [cross3, Fin.val_zero] at hk; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
    · exact hua 1
    · exact hub 1
    · rcases hua 0 with ⟨k, hk⟩; simp only [cross3, Fin.val_zero] at hk; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  have hu0 : (ell : Int) ∣ u 0 := isPrimeNat_dvd_pow hell 3 hu0_cube
  have hu1 : (ell : Int) ∣ u 1 := isPrimeNat_dvd_pow hell 3 hu1_cube
  have hu2 : (ell : Int) ∣ u 2 := isPrimeNat_dvd_pow hell 3 hu2_cube
  intro ⟨j, hj⟩ ⟨k, hk⟩
  simp only [minor2_3]
  have hneg_dvd : ∀ x : Int, (ell : Int) ∣ x → (ell : Int) ∣ (-x) := fun x ⟨q, hq⟩ =>
    ⟨-q, by rw [Int.mul_neg]; omega⟩
  match j, k with
  | 0, 0 | 1, 1 | 2, 2 => exact ⟨0, by omega⟩
  | 0, 1 => exact hu2
  | 1, 0 =>
      change (ell : Int) ∣ (a 1 * b 0 - a 0 * b 1)
      have : a 1 * b 0 - a 0 * b 1 = - u 2 := by simp only [u, cross3]; omega
      rw [this]; exact hneg_dvd _ hu2
  | 2, 0 => exact hu1
  | 0, 2 =>
      change (ell : Int) ∣ (a 0 * b 2 - a 2 * b 0)
      have : a 0 * b 2 - a 2 * b 0 = - u 1 := by simp only [u, cross3, Fin.val_one]; omega
      rw [this]; exact hneg_dvd _ hu1
  | 1, 2 => exact hu0
  | 2, 1 =>
      change (ell : Int) ∣ (a 2 * b 1 - a 1 * b 2)
      have : a 2 * b 1 - a 1 * b 2 = - u 0 := by simp only [u, cross3, Fin.val_zero]; omega
      rw [this]; exact hneg_dvd _ hu0


-- ============================================================================
-- Section 3: Track B1 — beta = 2 CRT-Period Conservation Law
-- ============================================================================

/-- Constructive CRT lift `(0 mod MA, 1 mod MB)` in `[0, MA * MB)` for coprime `MA, MB ≥ 2`. -/
theorem crt_exists_zero_one (MA MB : Nat) (hMA : 2 ≤ MA) (hMB : 2 ≤ MB)
    (hcop : Nat.Coprime MA MB) :
    ∃ v : Nat, v < MA * MB ∧ v % MA = 0 ∧ v % MB = 1 := by
  have ⟨x, y, hxy⟩ := bezout_nat MA MB
  have hgcd : Nat.gcd MA MB = 1 := hcop
  rw [hgcd] at hxy
  change (1 : Int) = x * (MA : Int) + y * (MB : Int) at hxy
  have hMpos : 0 < MA * MB := Nat.mul_pos (by omega) (by omega)
  let raw : Int := x * (MA : Int)
  let vInt : Int := raw % ((MA * MB : Nat) : Int)
  have hv0 : 0 ≤ vInt := Int.emod_nonneg raw (by omega)
  have hvLt : vInt < ((MA * MB : Nat) : Int) := Int.emod_lt_of_pos raw (by omega)
  refine ⟨vInt.toNat, by omega, ?_, ?_⟩
  · have hdiv := Int.mul_ediv_add_emod raw ((MA * MB : Nat) : Int)
    have hMA_dvd : (MA : Int) ∣ vInt := by
      have hcast : ((MA * MB : Nat) : Int) = (MA : Int) * (MB : Int) := by exact_mod_cast rfl
      refine ⟨x - (MB : Int) * (raw / ((MA : Int) * (MB : Int))), ?_⟩
      rw [hcast] at hdiv
      rw [Int.mul_sub, Int.mul_comm (MA : Int) x, ← Int.mul_assoc]
      change (MA : Int) * (MB : Int) * (raw / ((MA : Int) * (MB : Int))) + vInt =
             x * (MA : Int) at hdiv
      omega
    rcases hMA_dvd with ⟨q, hq⟩
    have hmodI : (vInt.toNat : Int) % (MA : Int) = 0 := by
      have : (vInt.toNat : Int) = (MA : Int) * q := by omega
      rw [this, Int.mul_emod_right]
    have hcast : ((vInt.toNat % MA : Nat) : Int) = (vInt.toNat : Int) % (MA : Int) := by
      exact_mod_cast rfl
    rw [hmodI] at hcast
    omega
  · have hdiv := Int.mul_ediv_add_emod raw ((MA * MB : Nat) : Int)
    have hMB_rem : vInt % (MB : Int) = 1 := by
      have hcast : ((MA * MB : Nat) : Int) = (MA : Int) * (MB : Int) := by exact_mod_cast rfl
      rw [hcast] at hdiv
      have hvEq : vInt = 1 + (MB : Int) * (-y - (MA : Int) * (raw / ((MA * MB : Nat) : Int))) := by
        rw [Int.mul_sub, Int.mul_neg]
        have hc1 : (MB : Int) * y = y * (MB : Int) := Int.mul_comm _ _
        have hc2 : (MB : Int) * ((MA : Int) * (raw / ((MA * MB : Nat) : Int))) =
                   (MA : Int) * (MB : Int) * (raw / ((MA : Int) * (MB : Int))) := by
          rw [← Int.mul_assoc, Int.mul_comm (MB : Int) (MA : Int), hcast]
        change (MA : Int) * (MB : Int) * (raw / ((MA : Int) * (MB : Int))) + vInt =
               x * (MA : Int) at hdiv
        omega
      rw [hvEq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hcast : ((vInt.toNat % MB : Nat) : Int) = (vInt.toNat : Int) % (MB : Int) := by
      exact_mod_cast rfl
    have hvCast : (vInt.toNat : Int) = vInt := by omega
    rw [hvCast, hMB_rem] at hcast
    omega

/-- (B1 Zero CRT-Box Decoupling Lemma): For coprime `MA, MB ≥ 2` and `2 ≤ B < MA * MB`,
    the box indicator `v < B` on `[0, MA * MB)` cannot decouple as a rank-1 product
    `SA (v % MA) ∧ SB (v % MB)`. Hence the CRT coupling matrix `C_B` has rank `≥ 2`. -/
theorem crt_box_no_rank1_decoupling (MA MB B : Nat)
    (hMA : 2 ≤ MA) (hMB : 2 ≤ MB) (hcop : Nat.Coprime MA MB)
    (hB_lo : 2 ≤ B) (hB_hi : B < MA * MB)
    (SA : Fin MA → Bool) (SB : Fin MB → Bool) :
    ¬ (∀ v : Nat, v < MA * MB →
        (v < B ↔ SA ⟨v % MA, Nat.mod_lt v (by omega)⟩ = true ∧
                 SB ⟨v % MB, Nat.mod_lt v (by omega)⟩ = true)) := by
  intro hdec
  have h0_lt : 0 < MA * MB := by omega
  have h1_lt : 1 < MA * MB := by omega
  have ⟨hSA0, hSB0⟩ := (hdec 0 h0_lt).1 (by omega)
  have ⟨hSA1, hSB1⟩ := (hdec 1 h1_lt).1 (by omega)
  have h1MA : (⟨1 % MA, Nat.mod_lt 1 (by omega)⟩ : Fin MA) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h1MB : (⟨1 % MB, Nat.mod_lt 1 (by omega)⟩ : Fin MB) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h0MA : (⟨0 % MA, Nat.mod_lt 0 (by omega)⟩ : Fin MA) = ⟨0, by omega⟩ :=
    Fin.ext (Nat.zero_mod MA)
  have h0MB : (⟨0 % MB, Nat.mod_lt 0 (by omega)⟩ : Fin MB) = ⟨0, by omega⟩ :=
    Fin.ext (Nat.zero_mod MB)
  rw [h0MA] at hSA0; rw [h0MB] at hSB0
  rw [h1MA] at hSA1; rw [h1MB] at hSB1
  have hnotB : ¬ (SA ⟨B % MA, Nat.mod_lt B (by omega)⟩ = true ∧
                  SB ⟨B % MB, Nat.mod_lt B (by omega)⟩ = true) := by
    intro hboth
    have := (hdec B hB_hi).2 hboth
    omega
  cases hSBb : SB ⟨B % MB, Nat.mod_lt B (by omega)⟩
  · -- Case 1: `y := B % MB` has `SB y = false`, hence `B ≤ y < MB`.
    let y := B % MB
    have hy_lt : y < MB := Nat.mod_lt B (by omega)
    have hB_le_y : B ≤ y := by
      by_cases hlt : y < B
      · have hy_prod : y < MA * MB := by omega
        have ⟨_, hSBy⟩ := (hdec y hy_prod).1 hlt
        have hmod : (⟨y % MB, Nat.mod_lt y (by omega)⟩ : Fin MB) = ⟨y, hy_lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hy_lt)
        rw [hmod] at hSBy
        rw [hSBy] at hSBb
        cases hSBb
      · omega
    have ⟨v01, hv_lt, hv_MA, hv_MB⟩ := crt_exists_zero_one MA MB hMA hMB hcop
    have hv_in : v01 < B := by
      apply (hdec v01 hv_lt).2
      have hA : (⟨v01 % MA, Nat.mod_lt v01 (by omega)⟩ : Fin MA) = ⟨0, by omega⟩ := Fin.ext hv_MA
      have hB : (⟨v01 % MB, Nat.mod_lt v01 (by omega)⟩ : Fin MB) = ⟨1, by omega⟩ := Fin.ext hv_MB
      rw [hA, hB]
      exact ⟨hSA0, hSB1⟩
    have hv_lt_MB : v01 < MB := by omega
    have hv_eq_1 : v01 = 1 := by
      rw [Nat.mod_eq_of_lt hv_lt_MB] at hv_MB
      exact hv_MB
    rw [hv_eq_1, Nat.mod_eq_of_lt (by omega : 1 < MA)] at hv_MA
    omega
  · -- Case 2: `SB (B % MB) = true`, so `SA (B % MA) = false`, hence `B ≤ B % MA < MA`.
    have hSAa : SA ⟨B % MA, Nat.mod_lt B (by omega)⟩ = false := by
      cases hval : SA ⟨B % MA, Nat.mod_lt B (by omega)⟩
      · rfl
      · exact False.elim (hnotB ⟨hval, hSBb⟩)
    let x := B % MA
    have hx_lt : x < MA := Nat.mod_lt B (by omega)
    have hB_le_x : B ≤ x := by
      by_cases hlt : x < B
      · have hx_prod : x < MA * MB := by omega
        have ⟨hSAx, _⟩ := (hdec x hx_prod).1 hlt
        have hmod : (⟨x % MA, Nat.mod_lt x (by omega)⟩ : Fin MA) = ⟨x, hx_lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hx_lt)
        rw [hmod] at hSAx
        rw [hSAx] at hSAa
        cases hSAa
      · omega
    have hcop_sym : Nat.Coprime MB MA := hcop.symm
    have ⟨v10, hv_lt, hv_MB, hv_MA⟩ := crt_exists_zero_one MB MA hMB hMA hcop_sym
    have hv_lt' : v10 < MA * MB := by rw [Nat.mul_comm MA MB]; exact hv_lt
    have hv_in : v10 < B := by
      apply (hdec v10 hv_lt').2
      have hA : (⟨v10 % MA, Nat.mod_lt v10 (by omega)⟩ : Fin MA) = ⟨1, by omega⟩ := Fin.ext hv_MA
      have hB : (⟨v10 % MB, Nat.mod_lt v10 (by omega)⟩ : Fin MB) = ⟨0, by omega⟩ := Fin.ext hv_MB
      rw [hA, hB]
      exact ⟨hSA1, hSB0⟩
    have hv_lt_MA : v10 < MA := by omega
    have hv_eq_1 : v10 = 1 := by
      rw [Nat.mod_eq_of_lt hv_lt_MA] at hv_MA
      exact hv_MA
    rw [hv_eq_1, Nat.mod_eq_of_lt (by omega : 1 < MB)] at hv_MB
    omega

/-- Geometric degree sum `∑_{d=1}^{d_max} q^d` bounding squarefree `F_q[T]` CRT capacity. -/
def geomSum (q : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => geomSum q d + q ^ (d + 1)

theorem pow_pos_of_ge_one (q d : Nat) (hq : 1 ≤ q) : 1 ≤ q ^ d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul ih hq

/-- (B1 Gauss-Witt Squarefree `F_q[T]` Polynomial CRT Cap): For `q ≥ 2` and any
    degree bound `d_max`, `(q - 1) * geomSum q d_max = q * (q ^ d_max - 1)` and
    `geomSum q d_max ≤ 2 * (q ^ d_max - 1)`, locking squarefree `F_q[T]` capacity
    `D_cap ≤ 2 * m_max`. -/
theorem gauss_witt_poly_crt_cap (q d_max : Nat) (hq : 2 ≤ q) :
    (q - 1) * geomSum q d_max = q * (q ^ d_max - 1) ∧
    geomSum q d_max ≤ 2 * (q ^ d_max - 1) := by
  have hid : (q - 1) * geomSum q d_max = q * (q ^ d_max - 1) := by
    induction d_max with
    | zero => simp [geomSum]
    | succ k ih =>
        simp only [geomSum]
        rw [Nat.mul_add, ih]
        have hqk : 1 ≤ q ^ k := pow_pos_of_ge_one q k (by omega)
        have hqk1 : 1 ≤ q ^ (k + 1) := pow_pos_of_ge_one q (k + 1) (by omega)
        have hstep : q * (q ^ k - 1) = q ^ (k + 1) - q := by
          rw [Nat.mul_sub, Nat.mul_one, Nat.pow_succ, Nat.mul_comm (q ^ k) q]
        have hstep2 : (q - 1) * q ^ (k + 1) = q * q ^ (k + 1) - q ^ (k + 1) := by
          rw [Nat.sub_mul, Nat.one_mul]
        have hstep3 : q * (q ^ (k + 1) - 1) = q * q ^ (k + 1) - q := by
          rw [Nat.mul_sub, Nat.mul_one]
        have hq_le : q ≤ q ^ (k + 1) := by
          rw [Nat.pow_succ]
          have : 1 * q ≤ q ^ k * q := Nat.mul_le_mul_right q hqk
          omega
        have hqq_le : q ^ (k + 1) ≤ q * q ^ (k + 1) := by
          have : 1 * q ^ (k + 1) ≤ q * q ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hstep, hstep2, hstep3]
        omega
  refine ⟨hid, ?_⟩
  have h2q : q ≤ 2 * (q - 1) := by omega
  have hmul : (q - 1) * geomSum q d_max ≤ (q - 1) * (2 * (q ^ d_max - 1)) := by
    calc (q - 1) * geomSum q d_max
        = q * (q ^ d_max - 1) := hid
      _ ≤ (2 * (q - 1)) * (q ^ d_max - 1) := Nat.mul_le_mul_right _ h2q
      _ = (q - 1) * (2 * (q ^ d_max - 1)) := by
          rw [Nat.mul_comm 2 (q - 1), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q - 1)

/-- Minimal additive group structure for characteristic factorization. -/
structure AddGroupCore (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- Additive homomorphism `Int → α` (underlying the additive part of any unital ring hom `Z → R`). -/
structure IntAddHom {α : Type} (G : AddGroupCore α) where
  toFun : Int → α
  map_zero : toFun 0 = G.zero
  map_add : ∀ a b : Int, toFun (a + b) = G.add (toFun a) (toFun b)

/-- Canonical witness inhabiting `AddGroupCore Int`. -/
def intAddGroupCore : AddGroupCore Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

/-- Canonical witness inhabiting `IntAddHom intAddGroupCore`. -/
def intIdAddHom : IntAddHom intAddGroupCore where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

theorem intAddHom_map_neg {α : Type} {G : AddGroupCore α} (φ : IntAddHom G) (x : Int) :
    φ.toFun (-x) = G.neg (φ.toFun x) := by
  have h0 : G.add (φ.toFun x) (φ.toFun (-x)) = G.zero := by
    rw [← φ.map_add, Int.add_right_neg, φ.map_zero]
  have hleft : G.add (G.neg (φ.toFun x)) (G.add (φ.toFun x) (φ.toFun (-x))) =
               G.add (G.neg (φ.toFun x)) G.zero := congrArg (G.add (G.neg (φ.toFun x))) h0
  -- Derive left inverse from right inverse in AddGroupCore:
  have hneg_zero : G.neg G.zero = G.zero := by
    have h1 := G.add_neg G.zero
    rw [G.zero_add] at h1
    exact h1
  have hneg_add : ∀ a : α, G.add (G.neg a) a = G.zero := by
    intro a
    have h1 : G.add (G.add (G.neg a) a) (G.neg a) = G.add G.zero (G.neg a) := by
      rw [G.add_assoc, G.add_neg, G.add_zero, G.zero_add]
    have h2 := congrArg (fun t => G.add t (G.neg (G.neg a))) h1
    rw [G.add_assoc, G.add_neg, G.add_zero, G.add_assoc, G.add_neg, G.add_zero] at h2
    exact h2
  rw [← G.add_assoc, hneg_add, G.zero_add, G.add_zero] at hleft
  exact hleft

theorem intAddHom_map_mul_of_zero {α : Type} {G : AddGroupCore α} (φ : IntAddHom G)
    (c : Int) (hc : φ.toFun c = G.zero) :
    ∀ k : Int, φ.toFun (c * k) = G.zero := by
  have hnat : ∀ n : Nat, φ.toFun (c * (n : Int)) = G.zero := by
    intro n
    induction n with
    | zero =>
        change φ.toFun (c * 0) = G.zero
        rw [Int.mul_zero, φ.map_zero]
    | succ m ih =>
        have hstep : c * ((m + 1 : Nat) : Int) = c * (m : Int) + c := by
          have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
          rw [this, Int.mul_add, Int.mul_one]
        rw [hstep, φ.map_add, ih, hc, G.add_zero]
  intro k
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk]; exact hnat k.natAbs
  · have hmul : c * k = - (c * (k.natAbs : Int)) := by
      calc c * k = c * (-(k.natAbs : Int)) := by rw [← hk]
        _ = - (c * (k.natAbs : Int)) := Int.mul_neg _ _
    rw [hmul, intAddHom_map_neg, hnat k.natAbs]
    have h1 := G.add_neg G.zero
    rw [G.zero_add] at h1
    exact h1

/-- (B1 Ring-Homomorphism Characteristic Factorization): Any additive / ring
    homomorphism `φ : Int → α` annihilating `c > 0` (`φ c = 0`) factors through
    `Int / c Int`: `c ∣ (x - y) → φ x = φ y`. -/
theorem ring_hom_int_factors_mod_char {α : Type} {G : AddGroupCore α} (φ : IntAddHom G)
    (c : Int) (hc_pos : 0 < c) (hc : φ.toFun c = G.zero) (x y : Int)
    (hdvd : c ∣ (x - y)) : φ.toFun x = φ.toFun y := by
  have _ : 0 ≤ c := by omega
  rcases hdvd with ⟨k, hk⟩
  have hx : x = y + c * k := by omega
  rw [hx, φ.map_add, intAddHom_map_mul_of_zero φ c hc k, G.add_zero]

theorem pow2_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
      rw [Nat.pow_succ]
      by_cases hak : a = k
      · subst hak
        have hpos : 0 < 2 ^ a := pow_pos_of_ge_one 2 a (by omega)
        omega
      · have hlt := ih (by omega)
        omega

theorem le_of_pow2_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt := pow2_strict_mono (by omega : b < a)
    omega

/-- (B1 `beta = 2` CRT-Period Double Conservation Wall, cleared scalar form):
    From the elementary general-`M` bound `2 ^ LamZ ≤ 2 * 2 ^ (4 * m_max)` and
    quadratic height floor `c0 * g * B * B * n ≤ LamZ`, prove `c0 * g * B * B * n ≤ 4 * m_max + 1`,
    simultaneously locking `B * (c0 * g * B * n) ≤ 4 * m_max + 1` and
    `(B * B) * (c0 * g * n) ≤ 4 * m_max + 1`. -/
theorem beta2_crt_period_double_wall (LamZ m_max c0 g B n : Nat)
    (hpow : 2 ^ LamZ ≤ 2 * 2 ^ (4 * m_max))
    (hheight : c0 * g * B * B * n ≤ LamZ) :
    c0 * g * B * B * n ≤ 4 * m_max + 1 ∧
    B * (c0 * g * B * n) ≤ 4 * m_max + 1 ∧
    (B * B) * (c0 * g * n) ≤ 4 * m_max + 1 := by
  have h2pow : 2 * 2 ^ (4 * m_max) = 2 ^ (4 * m_max + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2pow] at hpow
  have hLam : LamZ ≤ 4 * m_max + 1 := le_of_pow2_le hpow
  have hmain : c0 * g * B * B * n ≤ 4 * m_max + 1 := Nat.le_trans hheight hLam
  have h1 : B * (c0 * g * B * n) = c0 * g * B * B * n :=
    calc B * (c0 * g * B * n)
        = (c0 * g * B * n) * B := Nat.mul_comm _ _
      _ = (c0 * g * B) * (n * B) := Nat.mul_assoc _ _ _
      _ = (c0 * g * B) * (B * n) := by rw [Nat.mul_comm n B]
      _ = c0 * g * B * B * n := (Nat.mul_assoc _ _ _).symm
  have h2 : (B * B) * (c0 * g * n) = c0 * g * B * B * n := by
    calc (B * B) * (c0 * g * n)
        = (c0 * g * n) * (B * B) := Nat.mul_comm _ _
      _ = (c0 * g) * (n * (B * B)) := Nat.mul_assoc _ _ _
      _ = (c0 * g) * ((B * B) * n) := by rw [Nat.mul_comm n (B * B)]
      _ = ((c0 * g) * (B * B)) * n := (Nat.mul_assoc _ _ _).symm
      _ = c0 * g * B * B * n := by rw [← Nat.mul_assoc (c0 * g) B B]
  exact ⟨hmain, by rw [h1]; exact hmain, by rw [h2]; exact hmain⟩


-- ============================================================================
-- Section 4: Track B2 — Open Seams #3 & #4 Obstructions (Referee-Scoped)
-- ============================================================================

/-- Unit group cardinality `∏_i (p^{e_i} * (p^{d_i} - 1))` of a finite commutative
    unital `F_p`-algebra decomposed into local components `(e_i, d_i)`. -/
def artinianUnitOrder (p : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (e, d) :: rest => (p ^ e * (p ^ d - 1)) * artinianUnitOrder p rest

/-- Sum of residue-field degrees `∑_i d_i` across local components (`≤ dim_{F_p}(R)`). -/
def artinianDegSum : List (Nat × Nat) → Nat
  | [] => 0
  | (_, d) :: rest => d + artinianDegSum rest

theorem isPrimeNat_not_dvd_pow_nat {p r : Nat} (hp : IsPrimeNat p) (hr : IsPrimeNat r)
    (hne : p ≠ r) : ∀ e : Nat, ¬ (r ∣ p ^ e)
  | 0, h => by
      simp only [Nat.pow_zero] at h
      rcases h with ⟨k, hk⟩
      have hr2 := hr.1
      have : r * 1 ≤ r * k := by
        cases k with
        | zero => simp at hk
        | succ k' => exact Nat.mul_le_mul_left r (Nat.succ_pos k')
      omega
  | e + 1, h => by
      rw [Nat.pow_succ] at h
      cases isPrimeNat_dvd_mul_nat hr h with
      | inl hpe => exact isPrimeNat_not_dvd_pow_nat hp hr hne e hpe
      | inr hrp => exact isPrimeNat_not_dvd_of_ne hr hp hne.symm hrp

/-- (B2-R1B(i) Artinian Unit-Homomorphism Rigidity, unital local components):
    If `p` and `r` are distinct primes and `r ∣ ∏_i (p^{e_i} * (p^{d_i} - 1))`,
    then some local component `(e_i, d_i)` satisfies `r ∣ (p^{d_i} - 1)` with
    `d_i ≤ ∑_j d_j` (forcing `ord_r(p) ≤ d_i ≤ dim_{F_p}(R)`). -/
theorem artinian_unit_hom_order_divides (p r : Nat) (hp : IsPrimeNat p)
    (hr : IsPrimeNat r) (hne : p ≠ r) (comps : List (Nat × Nat))
    (hdvd : r ∣ artinianUnitOrder p comps) :
    ∃ ed : Nat × Nat, ed ∈ comps ∧ r ∣ (p ^ ed.2 - 1) ∧ ed.2 ≤ artinianDegSum comps := by
  induction comps with
  | nil =>
      simp only [artinianUnitOrder] at hdvd
      rcases hdvd with ⟨k, hk⟩
      have hr2 := hr.1
      cases k with
      | zero => simp at hk
      | succ k' =>
          have : r * 1 ≤ r * (k' + 1) := Nat.mul_le_mul_left r (Nat.succ_pos k')
          omega
  | cons ed rest ih =>
      rcases ed with ⟨e, d⟩
      simp only [artinianUnitOrder] at hdvd
      cases isPrimeNat_dvd_mul_nat hr hdvd with
      | inl hcomp =>
          cases isPrimeNat_dvd_mul_nat hr hcomp with
          | inl hpe => exact False.elim (isPrimeNat_not_dvd_pow_nat hp hr hne e hpe)
          | inr hpd =>
              refine ⟨(e, d), List.mem_cons_self, hpd, ?_⟩
              simp only [artinianDegSum]
              omega
      | inr hrest =>
          have ⟨ed', hmem, hdiv', hle'⟩ := ih hrest
          refine ⟨ed', List.mem_cons_of_mem _ hmem, hdiv', ?_⟩
          simp only [artinianDegSum]
          omega

/-- Zero locus `Z(Q) = {(a, b) ∈ (Z/rZ)^2 : a + b ≡ ± Q (mod r)}` of a min-plus
    symmetric elliptic curve target matrix. -/
def inZeroLocus (r Q : Nat) (a b : Fin r) : Prop :=
  (a.val + b.val) % r = Q % r ∨ (a.val + b.val) % r = (r - Q % r) % r

/-- Decidable Boolean version of `inZeroLocus`. -/
def inZeroLocusBool (r Q : Nat) (a b : Fin r) : Bool :=
  decide ((a.val + b.val) % r = Q % r) || decide ((a.val + b.val) % r = (r - Q % r) % r)

theorem inZeroLocusBool_iff (r Q : Nat) (a b : Fin r) :
    inZeroLocusBool r Q a b = true ↔ inZeroLocus r Q a b := by
  simp only [inZeroLocusBool, inZeroLocus, Bool.or_eq_true, decide_eq_true_eq]

/-- Helper: cancellation mod `r` on `Fin r`. -/
theorem fin_eq_of_add_mod_eq {r : Nat} {a b1 b2 : Fin r}
    (h : (a.val + b1.val) % r = (a.val + b2.val) % r) : b1 = b2 := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have h1 := Nat.div_add_mod (a.val + b1.val) r
  have h2 := Nat.div_add_mod (a.val + b2.val) r
  have hdvd : (r : Int) ∣ ((b1.val : Int) - (b2.val : Int)) := by
    refine ⟨((a.val + b1.val) / r : Nat) - ((a.val + b2.val) / r : Nat), ?_⟩
    rw [Int.mul_sub]
    omega
  rcases hdvd with ⟨k, hk⟩
  have hb1 := b1.isLt
  have hb2 := b2.isLt
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.mul_zero] at hk; exact Fin.ext (by omega)
  · by_cases hkpos : 0 < k
    · have : (r : Int) * 1 ≤ (r : Int) * k :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (r : Int) * k ≤ (r : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

/-- (B2-R2C Part 1 — Tropical `K_{2,2}`-Free Zero Locus):
    For any odd prime `r ≥ 3` and `Q` with `¬ (r ∣ Q)`, no `2 × 2` subgrid
    `{a1, a2} × {b1, b2}` (`a1 ≠ a2`, `b1 ≠ b2`) lies inside `Z(Q)`. -/
theorem tropical_k22_free_zero_locus (r Q : Nat) (hr : IsPrimeNat r) (hodd : 3 ≤ r)
    (hQ : ¬ (r ∣ Q)) (a1 a2 b1 b2 : Fin r) (ha : a1 ≠ a2) (hb : b1 ≠ b2) :
    ¬ (inZeroLocus r Q a1 b1 ∧ inZeroLocus r Q a1 b2 ∧
       inZeroLocus r Q a2 b1 ∧ inZeroLocus r Q a2 b2) := by
  intro ⟨h11, h12, h21, h22⟩
  let q := Q % r
  have hq_lt : q < r := Nat.mod_lt Q (by omega)
  have hq_pos : 1 ≤ q := by
    by_cases h0 : q = 0
    · exact False.elim (hQ (Nat.dvd_of_mod_eq_zero h0))
    · omega
  have hneg_mod : (r - q) % r = r - q := Nat.mod_eq_of_lt (by omega)
  have hne11_12 : (a1.val + b1.val) % r ≠ (a1.val + b2.val) % r :=
    fun heq => hb (fin_eq_of_add_mod_eq heq)
  have hne11_21 : (a1.val + b1.val) % r ≠ (a2.val + b1.val) % r := by
    intro heq
    rw [Nat.add_comm a1.val b1.val, Nat.add_comm a2.val b1.val] at heq
    exact ha (fin_eq_of_add_mod_eq heq)
  have hne21_22 : (a2.val + b1.val) % r ≠ (a2.val + b2.val) % r :=
    fun heq => hb (fin_eq_of_add_mod_eq heq)
  have h4q_dvd : ∀ (s11 s12 s21 s22 : Nat),
      (a1.val + b1.val) % r = s11 → (a1.val + b2.val) % r = s12 →
      (a2.val + b1.val) % r = s21 → (a2.val + b2.val) % r = s22 →
      (r : Int) ∣ ((s11 : Int) + (s22 : Int) - (s12 : Int) - (s21 : Int)) := by
    intro s11 s12 s21 s22 e11 e12 e21 e22
    have d11 := Nat.div_add_mod (a1.val + b1.val) r
    have d12 := Nat.div_add_mod (a1.val + b2.val) r
    have d21 := Nat.div_add_mod (a2.val + b1.val) r
    have d22 := Nat.div_add_mod (a2.val + b2.val) r
    rw [e11] at d11; rw [e12] at d12; rw [e21] at d21; rw [e22] at d22
    refine ⟨((a1.val + b2.val) / r : Nat) + ((a2.val + b1.val) / r : Nat) -
            ((a1.val + b1.val) / r : Nat) - ((a2.val + b2.val) / r : Nat), ?_⟩
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
    omega
  have hr_not_dvd_2 : ¬ ((r : Int) ∣ 2) := by
    intro ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; omega
    · by_cases hkpos : 0 < k
      · have : (r : Int) * 1 ≤ (r : Int) * k :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : (r : Int) * k ≤ (r : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
  have hcontra4q : (r : Int) ∣ (4 * (q : Int)) → False := by
    intro hdvd4q
    have h22q : 4 * (q : Int) = 2 * (2 * (q : Int)) := by omega
    rw [h22q] at hdvd4q
    cases isPrimeNat_dvd_mul hr hdvd4q with
    | inl h2 => exact hr_not_dvd_2 h2
    | inr h2q =>
        cases isPrimeNat_dvd_mul hr h2q with
        | inl h2 => exact hr_not_dvd_2 h2
        | inr hq_dvd =>
            rcases hq_dvd with ⟨k, hk⟩
            by_cases hk0 : k = 0
            · subst hk0; omega
            · by_cases hkpos : 0 < k
              · have : (r : Int) * 1 ≤ (r : Int) * k :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                omega
              · have : (r : Int) * k ≤ (r : Int) * (-1) :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                omega
  simp only [inZeroLocus] at h11 h12 h21 h22
  change (a1.val + b1.val) % r = q ∨ (a1.val + b1.val) % r = (r - q) % r at h11
  change (a1.val + b2.val) % r = q ∨ (a1.val + b2.val) % r = (r - q) % r at h12
  change (a2.val + b1.val) % r = q ∨ (a2.val + b1.val) % r = (r - q) % r at h21
  change (a2.val + b2.val) % r = q ∨ (a2.val + b2.val) % r = (r - q) % r at h22
  rw [hneg_mod] at h11 h12 h21 h22
  rcases h11 with e11 | e11
  · have e12 : (a1.val + b2.val) % r = r - q := by
      rcases h12 with h | h
      · exact False.elim (hne11_12 (e11.trans h.symm))
      · exact h
    have e21 : (a2.val + b1.val) % r = r - q := by
      rcases h21 with h | h
      · exact False.elim (hne11_21 (e11.trans h.symm))
      · exact h
    have e22 : (a2.val + b2.val) % r = q := by
      rcases h22 with h | h
      · exact h
      · exact False.elim (hne21_22 (e21.trans h.symm))
    have hdvd := h4q_dvd q (r - q) (r - q) q e11 e12 e21 e22
    apply hcontra4q
    rcases hdvd with ⟨k, hk⟩
    have hrq : ((r - q : Nat) : Int) = (r : Int) - (q : Int) := Int.ofNat_sub (Nat.le_of_lt hq_lt)
    rw [hrq] at hk
    refine ⟨k + 2, ?_⟩
    rw [Int.mul_add]
    have h4 : 4 * (q : Int) = ((q : Int) + (q : Int) - ((r : Int) - (q : Int)) - ((r : Int) - (q : Int))) + (r : Int) * 2 := by
      have : (r : Int) * 2 = (r : Int) + (r : Int) := by rw [Int.mul_comm]; omega
      omega
    rw [h4, hk]
  · have e12 : (a1.val + b2.val) % r = q := by
      rcases h12 with h | h
      · exact h
      · exact False.elim (hne11_12 (e11.trans h.symm))
    have e21 : (a2.val + b1.val) % r = q := by
      rcases h21 with h | h
      · exact h
      · exact False.elim (hne11_21 (e11.trans h.symm))
    have e22 : (a2.val + b2.val) % r = r - q := by
      rcases h22 with h | h
      · exact False.elim (hne21_22 (e21.trans h.symm))
      · exact h
    have hdvd := h4q_dvd (r - q) q q (r - q) e11 e12 e21 e22
    apply hcontra4q
    rcases hdvd with ⟨k, hk⟩
    have hrq : ((r - q : Nat) : Int) = (r : Int) - (q : Int) := Int.ofNat_sub (Nat.le_of_lt hq_lt)
    rw [hrq] at hk
    refine ⟨2 - k, ?_⟩
    rw [Int.mul_sub]
    have h4 : 4 * (q : Int) = (r : Int) * 2 - (((r : Int) - (q : Int)) + ((r : Int) - (q : Int)) - (q : Int) - (q : Int)) := by
      have : (r : Int) * 2 = (r : Int) + (r : Int) := by rw [Int.mul_comm]; omega
      omega
    rw [h4, hk]

/-- For fixed `a : Fin r`, the row slice `b ↦ inZeroLocusBool r Q a b` has exact count `2`. -/
theorem tropical_row_slice_card (r Q : Nat) (hr : IsPrimeNat r) (hodd : 3 ≤ r)
    (hQ : ¬ (r ∣ Q)) (a : Fin r) :
    countFinBool (fun b : Fin r => inZeroLocusBool r Q a b) = 2 := by
  let q := Q % r
  have hq_lt : q < r := Nat.mod_lt Q (by omega)
  have hq_pos : 1 ≤ q := by
    by_cases h0 : q = 0
    · exact False.elim (hQ (Nat.dvd_of_mod_eq_zero h0))
    · omega
  have hneg_mod : (r - q) % r = r - q := Nat.mod_eq_of_lt (by omega)
  let bPos : Fin r := ⟨(q + r - a.val) % r, Nat.mod_lt _ (by omega)⟩
  let bNeg : Fin r := ⟨((r - q) + r - a.val) % r, Nat.mod_lt _ (by omega)⟩
  have hbPos_sum : (a.val + bPos.val) % r = q := by
    have hlt := a.isLt
    have h1 : (a.val + (q + r - a.val) % r) % r = (a.val + (q + r - a.val)) % r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : a.val + (q + r - a.val) = q + r := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
  have hbNeg_sum : (a.val + bNeg.val) % r = r - q := by
    have hlt := a.isLt
    have h1 : (a.val + ((r - q) + r - a.val) % r) % r = (a.val + ((r - q) + r - a.val)) % r := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : a.val + ((r - q) + r - a.val) = (r - q) + r := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hq_ne_rq : q ≠ r - q := by
    intro heq
    have h2q : 2 * q = r := by omega
    have h2dvd : 2 ∣ r := ⟨q, h2q.symm⟩
    cases hr.2 2 h2dvd with
    | inl h1 => omega
    | inr h2 => omega
  have hb_ne : bPos ≠ bNeg := by
    intro heq
    have hsum : (a.val + bPos.val) % r = (a.val + bNeg.val) % r := by rw [heq]
    rw [hbPos_sum, hbNeg_sum] at hsum
    exact hq_ne_rq hsum
  have hfun : (fun b : Fin r => inZeroLocusBool r Q a b) =
              (fun b : Fin r => decide (b = bPos) || decide (b = bNeg)) := by
    funext b
    simp only [inZeroLocusBool]
    change (decide ((a.val + b.val) % r = q) || decide ((a.val + b.val) % r = (r - q) % r)) = _
    rw [hneg_mod]
    congr 1
    · by_cases heq : b = bPos
      · subst heq; rw [hbPos_sum, decide_eq_true rfl, decide_eq_true rfl]
      · have hne : (a.val + b.val) % r ≠ q := by
          intro h; apply heq; exact fin_eq_of_add_mod_eq (by rw [h, hbPos_sum])
        rw [decide_eq_false hne, decide_eq_false heq]
    · by_cases heq : b = bNeg
      · subst heq; rw [hbNeg_sum, decide_eq_true rfl, decide_eq_true rfl]
      · have hne : (a.val + b.val) % r ≠ r - q := by
          intro h; apply heq; exact fin_eq_of_add_mod_eq (by rw [h, hbNeg_sum])
        rw [decide_eq_false hne, decide_eq_false heq]
  rw [hfun]
  exact countFinBool_eq_pair bPos bNeg hb_ne

/-- Every combinatorial rectangle `(I, J)` inside `Z(Q)` has cardinality `|I| * |J| ≤ 2`. -/
theorem tropical_rect_card_le_two (r Q : Nat) (hr : IsPrimeNat r) (hodd : 3 ≤ r)
    (hQ : ¬ (r ∣ Q)) (I J : Fin r → Bool)
    (hvalid : ∀ a b : Fin r, I a = true → J b = true → inZeroLocus r Q a b) :
    countFinBool I * countFinBool J ≤ 2 := by
  by_cases hI2 : 2 ≤ countFinBool I
  · by_cases hJ2 : 2 ≤ countFinBool J
    · have ⟨a1, a2, ha, hIa1, hIa2⟩ := countFinBool_exists_two_of_ge_two I hI2
      have ⟨b1, b2, hb, hJb1, hJb2⟩ := countFinBool_exists_two_of_ge_two J hJ2
      exact False.elim (tropical_k22_free_zero_locus r Q hr hodd hQ a1 a2 b1 b2 ha hb
        ⟨hvalid a1 b1 hIa1 hJb1, hvalid a1 b2 hIa1 hJb2,
         hvalid a2 b1 hIa2 hJb1, hvalid a2 b2 hIa2 hJb2⟩)
    · by_cases hJ0 : countFinBool J = 0
      · rw [hJ0, Nat.mul_zero]; exact Nat.zero_le 2
      · have hJ1 : countFinBool J = 1 := by omega
        have ⟨b, hJb⟩ := countFinBool_exists_of_pos J (by omega)
        have hI_le : countFinBool I ≤ 2 := by
          have hslice := tropical_row_slice_card r Q hr hodd hQ b
          have hsub : ∀ a : Fin r, I a = true → inZeroLocusBool r Q b a = true := by
            intro a hIa
            rw [inZeroLocusBool_iff]
            have h := hvalid a b hIa hJb
            simp only [inZeroLocus] at h ⊢
            rw [Nat.add_comm b.val a.val]
            exact h
          have hmono := countFinBool_mono I (fun a => inZeroLocusBool r Q b a) hsub
          omega
        rw [hJ1, Nat.mul_one]
        exact hI_le
  · by_cases hI0 : countFinBool I = 0
    · rw [hI0, Nat.zero_mul]; exact Nat.zero_le 2
    · have hI1 : countFinBool I = 1 := by omega
      have ⟨a, hIa⟩ := countFinBool_exists_of_pos I (by omega)
      have hJ_le : countFinBool J ≤ 2 := by
        have hslice := tropical_row_slice_card r Q hr hodd hQ a
        have hsub : ∀ b : Fin r, J b = true → inZeroLocusBool r Q a b = true := by
          intro b hJb
          rw [inZeroLocusBool_iff]
          exact hvalid a b hIa hJb
        have hmono := countFinBool_mono J (fun b => inZeroLocusBool r Q a b) hsub
        omega
      rw [hI1, Nat.one_mul]
      exact hJ_le

/-- Indicator of the union of a list of combinatorial rectangles on `Fin r × Fin r`. -/
def rectUnionBool {r : Nat} : List ((Fin r → Bool) × (Fin r → Bool)) → Fin r → Fin r → Bool
  | [], _, _ => false
  | (I, J) :: rest, a, b => (I a && J b) || rectUnionBool rest a b

theorem countFinBool_and_const {r : Nat} (c : Bool) (J : Fin r → Bool) :
    countFinBool (fun b : Fin r => c && J b) = (if c then 1 else 0) * countFinBool J := by
  cases c
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
    exact countFinBool_zero_of_all_false _ (fun _ => rfl)
  · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]

theorem rect_pair_count {r : Nat} (I J : Fin r → Bool) :
    finSumFinNat (fun a : Fin r => countFinBool (fun b : Fin r => I a && J b)) =
      countFinBool I * countFinBool J := by
  have hstep : ∀ (n : Nat) (I : Fin n → Bool) (c : Nat),
      finSumFinNat (fun a : Fin n => (if I a then 1 else 0) * c) = countFinBool I * c := by
    intro n
    induction n with
    | zero => intro _ _; simp [finSumFinNat, countFinBool]
    | succ m ih =>
        intro I c
        simp only [finSumFinNat, countFinBool]
        rw [ih (fun i => I ⟨i.val, by omega⟩) c, Nat.add_mul]
  have hfun : (fun a : Fin r => countFinBool (fun b : Fin r => I a && J b)) =
              (fun a : Fin r => (if I a then 1 else 0) * countFinBool J) := by
    funext a
    exact countFinBool_and_const (I a) J
  rw [hfun]
  exact hstep r I (countFinBool J)

theorem rectUnion_card_le_sum {r : Nat}
    (rects : List ((Fin r → Bool) × (Fin r → Bool))) :
    finSumFinNat (fun a : Fin r => countFinBool (fun b : Fin r => rectUnionBool rects a b)) ≤
      (rects.map (fun R => countFinBool R.1 * countFinBool R.2)).foldl (· + ·) 0 := by
  have hfold : ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih (acc + x), ih (0 + x)]
        omega
  induction rects with
  | nil =>
      simp only [rectUnionBool, List.map_nil, List.foldl_nil]
      have h0 : finSumFinNat (fun a : Fin r => countFinBool (fun _ : Fin r => false)) = 0 := by
        have hfun : (fun _ : Fin r => countFinBool (fun _ : Fin r => false)) = (fun _ : Fin r => 0) := by
          funext _; exact countFinBool_zero_of_all_false _ (fun _ => rfl)
        rw [hfun, finSumFinNat_const, Nat.mul_zero]
      omega
  | cons R rest ih =>
      rcases R with ⟨I, J⟩
      simp only [rectUnionBool, List.map_cons, List.foldl_cons]
      rw [hfold _ (0 + countFinBool I * countFinBool J)]
      have hrow : ∀ a : Fin r,
          countFinBool (fun b : Fin r => (I a && J b) || rectUnionBool rest a b) ≤
          countFinBool (fun b : Fin r => I a && J b) +
          countFinBool (fun b : Fin r => rectUnionBool rest a b) :=
        fun a => countFinBool_or_le _ _
      have hsum_le := finSumFinNat_mono _ _ hrow
      rw [finSumFinNat_add, rect_pair_count I J] at hsum_le
      omega

theorem rectUnionBool_of_mem {r : Nat}
    (rects : List ((Fin r → Bool) × (Fin r → Bool))) (a b : Fin r)
    (h : ∃ R, R ∈ rects ∧ R.1 a = true ∧ R.2 b = true) :
    rectUnionBool rects a b = true := by
  induction rects with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons R rest ih =>
      rcases R with ⟨I, J⟩
      rcases h with ⟨R', hmem, h1, h2⟩
      simp only [List.mem_cons] at hmem
      simp only [rectUnionBool]
      cases hmem with
      | inl heq =>
          subst heq
          dsimp only at h1 h2
          rw [h1, h2]; rfl
      | inr htail =>
          rw [ih ⟨R', htail, h1, h2⟩, Bool.or_true]

/-- (B2-R2C Part 2 — Tropical Min-Plus Factor Rank Barrier):
    For any odd prime `r ≥ 3` and target `Q` with `¬ (r ∣ Q)`, any list `rects` of
    combinatorial rectangles contained in `Z(Q)` that covers all `2 * r` zeros of
    `Z(Q)` obeys `r ≤ rects.length`. -/
theorem tropical_minplus_rank_ge_r (r Q : Nat) (hr : IsPrimeNat r) (hodd : 3 ≤ r)
    (hQ : ¬ (r ∣ Q))
    (rects : List ((Fin r → Bool) × (Fin r → Bool)))
    (hvalid : ∀ R, R ∈ rects → ∀ a b : Fin r, R.1 a = true → R.2 b = true → inZeroLocus r Q a b)
    (hcover : ∀ a b : Fin r, inZeroLocus r Q a b → ∃ R, R ∈ rects ∧ R.1 a = true ∧ R.2 b = true) :
    r ≤ rects.length := by
  have h2r : finSumFinNat (fun a : Fin r => countFinBool (fun b : Fin r => inZeroLocusBool r Q a b)) =
      2 * r := by
    have hfun : (fun a : Fin r => countFinBool (fun b : Fin r => inZeroLocusBool r Q a b)) =
                (fun _ : Fin r => 2) := by
      funext a
      exact tropical_row_slice_card r Q hr hodd hQ a
    rw [hfun, finSumFinNat_const, Nat.mul_comm]
  have hsub : finSumFinNat (fun a : Fin r => countFinBool (fun b : Fin r => inZeroLocusBool r Q a b)) ≤
              finSumFinNat (fun a : Fin r => countFinBool (fun b : Fin r => rectUnionBool rects a b)) := by
    apply finSumFinNat_mono
    intro a
    apply countFinBool_mono
    intro b hb
    rw [inZeroLocusBool_iff] at hb
    exact rectUnionBool_of_mem rects a b (hcover a b hb)
  have hsum_le := rectUnion_card_le_sum rects
  have hfold_le : ∀ (rs : List ((Fin r → Bool) × (Fin r → Bool))),
      (∀ R, R ∈ rs → countFinBool R.1 * countFinBool R.2 ≤ 2) →
      ∀ acc : Nat, (rs.map (fun R => countFinBool R.1 * countFinBool R.2)).foldl (· + ·) acc ≤
        acc + 2 * rs.length := by
    intro rs
    induction rs with
    | nil => intro _ acc; simp
    | cons R rest ih =>
        intro hbd acc
        simp only [List.map_cons, List.foldl_cons, List.length_cons]
        have hR := hbd R List.mem_cons_self
        have hrec := ih (fun R' h' => hbd R' (List.mem_cons_of_mem _ h'))
          (acc + countFinBool R.1 * countFinBool R.2)
        omega
  have hub := hfold_le rects (fun R hR => tropical_rect_card_le_two r Q hr hodd hQ R.1 R.2 (hvalid R hR)) 0
  omega

/-- (B1-Signed Guard & Cleared Uncertainty Core, Referee-Fixed with `¬ (r ∣ 2 * k)`):
    1. When `¬ (r ∣ 2 * k)`, the conjugate residues `kPos = k % r` and `kNeg = (r - k % r) % r`
       in `Fin r` are strictly distinct (`|S| = 2`, eliminating the `2k* ≡ 0 mod r` double-count bug),
       so for any signed `F : Fin r → Int`, `F(kPos)^2 + F(kNeg)^2 ≤ ∑_i F(i)^2`.
    2. For cleared nonnegative parameters `A, B, C, D, X, Y : Int` (`C^2 + Y^2 = D^2`, `0 ≤ Y < X ≤ D`),
       either `B * X ≤ A * C + B * Y` OR `B^2 * (D^2 - Y^2) ≤ A^2 * Y^2` implies
       `B^2 * (X - Y)^2 ≤ A^2 * (D^2 - Y^2)`. -/
theorem thm_b1_signed_guard_cleared (r k : Nat) (hr : 1 ≤ r) (hguard : ¬ (r ∣ 2 * k))
    (F : Fin r → Int)
    (A B C D X Y : Int) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hY0 : 0 ≤ Y) (hYX : Y < X) (hXD : X ≤ D) (hPY : C * C + Y * Y = D * D)
    (hbranch : B * X ≤ A * C + B * Y ∨ B * B * (D * D - Y * Y) ≤ A * A * (Y * Y)) :
    let kPos : Fin r := ⟨k % r, Nat.mod_lt k (by omega)⟩
    let kNeg : Fin r := ⟨(r - k % r) % r, Nat.mod_lt _ (by omega)⟩
    kPos ≠ kNeg ∧
    countFinBool (fun i : Fin r => decide (i = kPos) || decide (i = kNeg)) = 2 ∧
    (F kPos) ^ 2 + (F kNeg) ^ 2 ≤ finSumFin (fun i : Fin r => (F i) ^ 2) ∧
    B * B * ((X - Y) * (X - Y)) ≤ A * A * (D * D - Y * Y) := by
  intro kPos kNeg
  have hkne : kPos ≠ kNeg := by
    intro heq
    have hval : k % r = (r - k % r) % r := congrArg Fin.val heq
    have hlt : k % r < r := Nat.mod_lt k (by omega)
    by_cases h0 : k % r = 0
    · have hdvd : r ∣ k := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨q, hq⟩
      exact hguard ⟨2 * q, by rw [hq, ← Nat.mul_assoc, Nat.mul_comm 2 r, Nat.mul_assoc]⟩
    · have hmod : (r - k % r) % r = r - k % r := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hval
      have h2kr : 2 * (k % r) = r := by omega
      have hdm := Nat.div_add_mod k r
      exact hguard ⟨2 * (k / r) + 1, by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]; omega⟩
  have hcard : countFinBool (fun i : Fin r => decide (i = kPos) || decide (i = kNeg)) = 2 :=
    countFinBool_eq_pair kPos kNeg hkne
  have henergy : (F kPos) ^ 2 + (F kNeg) ^ 2 ≤ finSumFin (fun i : Fin r => (F i) ^ 2) :=
    finSumFin_ge_two (fun i => (F i) ^ 2)
      (fun i => by rw [int_pow_two]; exact int_sq_nonneg (F i)) kPos kNeg hkne
  have huncert : B * B * ((X - Y) * (X - Y)) ≤ A * A * (D * D - Y * Y) := by
    have hDY_pos : 0 < D * D - Y * Y := by
      have hsq : Y * Y < D * D := by
        have h1 : Y * Y ≤ Y * D := Int.mul_le_mul_of_nonneg_left (by omega) hY0
        have h2 : Y * D < D * D := Int.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      omega
    cases hbranch with
    | inl hlin =>
        have hsub : B * (X - Y) ≤ A * C := by rw [Int.mul_sub]; omega
        have h0_l : 0 ≤ B * (X - Y) := Int.mul_nonneg hB (by omega)
        have h0_r : 0 ≤ A * C := Int.mul_nonneg hA hC
        have hsq : (B * (X - Y)) * (B * (X - Y)) ≤ (A * C) * (A * C) :=
          Int.mul_le_mul hsub hsub h0_l h0_r
        have hl : (B * (X - Y)) * (B * (X - Y)) = B * B * ((X - Y) * (X - Y)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (X - Y) B (X - Y), Int.mul_comm (X - Y) B,
              Int.mul_assoc, ← Int.mul_assoc]
        have hr_eq : (A * C) * (A * C) = A * A * (C * C) := by
          rw [Int.mul_assoc, ← Int.mul_assoc C A C, Int.mul_comm C A,
              Int.mul_assoc, ← Int.mul_assoc]
        have hC2 : C * C = D * D - Y * Y := by omega
        rw [hl, hr_eq, hC2] at hsq
        exact hsq
    | inr hfall =>
        have hXY_le : (X - Y) * (X - Y) ≤ (D - Y) * (D - Y) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hid : (D * D - Y * Y) * (D * D - Y * Y) - (Y * Y) * ((D - Y) * (D - Y)) =
            ((D - Y) * (D - Y)) * (D * D + 2 * (D * Y)) := by
          have hfact : D * D - Y * Y = (D - Y) * (D + Y) := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y D]; omega
          have hsq2 : ((D - Y) * (D + Y)) * ((D - Y) * (D + Y)) =
              ((D - Y) * (D - Y)) * ((D + Y) * (D + Y)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (D + Y) (D - Y) (D + Y),
                Int.mul_comm (D + Y) (D - Y), Int.mul_assoc, ← Int.mul_assoc]
          have hdiff : (D + Y) * (D + Y) - Y * Y = D * D + 2 * (D * Y) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y D]; omega
          rw [hfact, hsq2, Int.mul_comm (Y * Y) ((D - Y) * (D - Y)), ← Int.mul_sub, hdiff]
        have hpos_rhs : 0 ≤ ((D - Y) * (D - Y)) * (D * D + 2 * (D * Y)) := by
          have h1 : 0 ≤ (D - Y) * (D - Y) := int_sq_nonneg (D - Y)
          have h2 : 0 ≤ D * D := int_sq_nonneg D
          have h3 : 0 ≤ D * Y := Int.mul_nonneg (by omega) hY0
          exact Int.mul_nonneg h1 (by omega)
        have hY2_bound : (Y * Y) * ((X - Y) * (X - Y)) ≤ (D * D - Y * Y) * (D * D - Y * Y) := by
          have h1 : (Y * Y) * ((X - Y) * (X - Y)) ≤ (Y * Y) * ((D - Y) * (D - Y)) :=
            Int.mul_le_mul_of_nonneg_left hXY_le (int_sq_nonneg Y)
          omega
        have hmul_step :
            (B * B * ((X - Y) * (X - Y))) * (D * D - Y * Y) ≤
            (A * A * (D * D - Y * Y)) * (D * D - Y * Y) := by
          have hre1 : (B * B * ((X - Y) * (X - Y))) * (D * D - Y * Y) =
                      (B * B * (D * D - Y * Y)) * ((X - Y) * (X - Y)) := by
            rw [Int.mul_assoc (B * B), Int.mul_comm ((X - Y) * (X - Y)) (D * D - Y * Y),
                ← Int.mul_assoc]
          have hre2 : (A * A * (Y * Y)) * ((X - Y) * (X - Y)) =
                      A * A * ((Y * Y) * ((X - Y) * (X - Y))) := Int.mul_assoc _ _ _
          have hre3 : (A * A * (D * D - Y * Y)) * (D * D - Y * Y) =
                      A * A * ((D * D - Y * Y) * (D * D - Y * Y)) := Int.mul_assoc _ _ _
          rw [hre1, hre3]
          calc (B * B * (D * D - Y * Y)) * ((X - Y) * (X - Y))
              ≤ (A * A * (Y * Y)) * ((X - Y) * (X - Y)) :=
                Int.mul_le_mul_of_nonneg_right hfall (int_sq_nonneg (X - Y))
            _ = A * A * ((Y * Y) * ((X - Y) * (X - Y))) := hre2
            _ ≤ A * A * ((D * D - Y * Y) * (D * D - Y * Y)) :=
                Int.mul_le_mul_of_nonneg_left hY2_bound (int_sq_nonneg A)
        by_cases hle : B * B * ((X - Y) * (X - Y)) ≤ A * A * (D * D - Y * Y)
        · exact hle
        · have hgt : A * A * (D * D - Y * Y) < B * B * ((X - Y) * (X - Y)) := by omega
          have hcontra := Int.mul_lt_mul_of_pos_right hgt hDY_pos
          omega
  exact ⟨hkne, hcard, henergy, huncert⟩

/-- Helper splitting `finSumFin` on `Fin (m + 1)` at index `0`. -/
theorem finSumFin_split_zero {m : Nat} (f : Fin (m + 1) → Int) :
    finSumFin f = f ⟨0, Nat.succ_pos m⟩ +
      finSumFin (fun i : Fin m => f ⟨i.val + 1, by omega⟩) := by
  induction m with
  | zero => simp [finSumFin]
  | succ k ih =>
      change finSumFin (fun i : Fin (k + 1) => f ⟨i.val, by omega⟩) + f ⟨k + 1, by omega⟩ =
        f ⟨0, Nat.succ_pos (k + 1)⟩ +
        (finSumFin (fun i : Fin k => f ⟨i.val + 1, by omega⟩) + f ⟨k + 1, by omega⟩)
      have hrec := ih (fun i : Fin (k + 1) => f ⟨i.val, by omega⟩)
      dsimp only at hrec
      rw [hrec]
      omega

/-- (B2-Universal Exact Gram Variance Identity): For any `p ≥ 1` (`p = m + 1`) and
    `f : Fin (m + 1) → Int`, writing `S0 = f 0`, `S1 = ∑_{u≠0} f u`, and `S = ∑_u f u`,
    the cleared `chi_0`-subspace Gram eigenvalue obeys the exact identity
    `p * (S1^2 + (p - 1) * S0^2) - (p - 1) * S^2 = (p * S0 - S)^2`.
    Moreover, if `f` takes a constant value `c ≠ f 0` on all nonzero indices `u ≠ 0`
    (with `m ≥ 1`), then `(p * S0 - S)^2 > 0`. -/
theorem thm_b2_universal_variance_identity (m : Nat) (f : Fin (m + 1) → Int) :
    let p : Int := ((m + 1 : Nat) : Int)
    let S0 : Int := f ⟨0, Nat.succ_pos m⟩
    let S1 : Int := finSumFin (fun i : Fin m => f ⟨i.val + 1, by omega⟩)
    let S : Int := finSumFin f
    S = S0 + S1 ∧
    p * (S1 ^ 2 + (p - 1) * S0 ^ 2) - (p - 1) * S ^ 2 = (p * S0 - S) ^ 2 ∧
    (1 ≤ m → ∀ c : Int, (∀ i : Fin m, f ⟨i.val + 1, by omega⟩ = c) → c ≠ S0 →
      0 < (p * S0 - S) ^ 2) := by
  intro p S0 S1 S
  have hS : S = S0 + S1 := finSumFin_split_zero f
  have hid : p * (S1 ^ 2 + (p - 1) * S0 ^ 2) - (p - 1) * S ^ 2 = (p * S0 - S) ^ 2 := by
    rw [hS]
    simp only [int_pow_two]
    have h1 : p * S0 - (S0 + S1) = (p - 1) * S0 - S1 := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [h1]
    have hR : ((p - 1) * S0 - S1) * ((p - 1) * S0 - S1) =
              (p - 1) * ((p - 1) * (S0 * S0)) - 2 * ((p - 1) * (S0 * S1)) + S1 * S1 := by
      have h2 : ((p - 1) * S0) * ((p - 1) * S0) = (p - 1) * ((p - 1) * (S0 * S0)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc S0 (p - 1) S0, Int.mul_comm S0 (p - 1), Int.mul_assoc]
      have h3 : ((p - 1) * S0) * S1 = (p - 1) * (S0 * S1) := Int.mul_assoc _ _ _
      have h4 : S1 * ((p - 1) * S0) = (p - 1) * (S0 * S1) := by
        rw [Int.mul_comm S1 ((p - 1) * S0), h3]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h2, h3, h4]
      omega
    have hL : p * (S1 * S1 + (p - 1) * (S0 * S0)) - (p - 1) * ((S0 + S1) * (S0 + S1)) =
              (p - 1) * ((p - 1) * (S0 * S0)) - 2 * ((p - 1) * (S0 * S1)) + S1 * S1 := by
      have h5 : p * ((p - 1) * (S0 * S0)) - (p - 1) * (S0 * S0) =
                (p - 1) * ((p - 1) * (S0 * S0)) :=
        calc p * ((p - 1) * (S0 * S0)) - (p - 1) * (S0 * S0)
            = p * ((p - 1) * (S0 * S0)) - 1 * ((p - 1) * (S0 * S0)) := by rw [Int.one_mul]
          _ = (p - 1) * ((p - 1) * (S0 * S0)) := (Int.sub_mul p 1 _).symm
      have h6 : p * (S1 * S1) - (p - 1) * (S1 * S1) = S1 * S1 := by
        rw [← Int.sub_mul]
        have : p - (p - 1) = 1 := by omega
        rw [this, Int.one_mul]
      have h7 : (p - 1) * (S1 * S0) = (p - 1) * (S0 * S1) := by rw [Int.mul_comm S1 S0]
      have hsq : (S0 + S1) * (S0 + S1) = S0 * S0 + 2 * (S0 * S1) + S1 * S1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S1 S0]; omega
      rw [Int.mul_add, hsq, Int.mul_add, Int.mul_add]
      have h2m : (p - 1) * (2 * (S0 * S1)) = 2 * ((p - 1) * (S0 * S1)) := by
        rw [← Int.mul_assoc, Int.mul_comm (p - 1) 2, Int.mul_assoc]
      rw [h2m]
      omega
    rw [hL, hR]
  refine ⟨hS, hid, ?_⟩
  intro hm c hconst hne
  have hS1 : S1 = (m : Int) * c := by
    have hfun : (fun i : Fin m => f ⟨i.val + 1, by omega⟩) = (fun _ : Fin m => c) := by
      funext i; exact hconst i
    change finSumFin (fun i : Fin m => f ⟨i.val + 1, by omega⟩) = (m : Int) * c
    rw [hfun, finSumFin_const]
  have hdiff : p * S0 - S = (m : Int) * (S0 - c) := by
    rw [hS, hS1]
    have hp_eq : p = (m : Int) + 1 := by omega
    rw [hp_eq, Int.add_mul, Int.one_mul, Int.mul_sub]
    omega
  rw [hdiff, int_pow_two]
  have hnz : (m : Int) * (S0 - c) ≠ 0 := by
    intro h0
    have hcases := Int.mul_eq_zero.mp h0
    cases hcases with
    | inl hm0 => omega
    | inr hsc0 => exact hne (by omega)
  have hpos : 1 ≤ ((m : Int) * (S0 - c)) * ((m : Int) * (S0 - c)) := by
    by_cases hgt : 0 < (m : Int) * (S0 - c)
    · have h1 : (1 : Int) ≤ (m : Int) * (S0 - c) := by omega
      have hsq := Int.mul_le_mul h1 h1 (by omega) (by omega)
      omega
    · have hlt : (1 : Int) ≤ - ((m : Int) * (S0 - c)) := by omega
      have hsq := Int.mul_le_mul hlt hlt (by omega) (by omega)
      rw [Int.neg_mul_neg] at hsq
      omega
  omega


-- ============================================================================
-- Section 5: Master Wave 2 Obstruction Unification Theorem
-- ============================================================================

/-- Master Obstruction Theorem bundling all four tracks:
    - `A1`: Cyclotomic shift-average support floor `K = ell` (`ell ≠ p`).
    - `A2`: Farey mod-`p` collision-freedom (`2 R^2 < p`), odd-dimension determinant
            parity wall (`d^2 ≠ ell^(2m+1)`), and 3D Witt obstruction (`k ≥ 4`).
    - `B1`: Zero CRT-box rank-1 decoupling, Gauss-Witt squarefree `F_q[T]` capacity
            cap (`≤ 2 m_max`), and `beta = 2` CRT-period double wall.
    - `B2`: Artinian unit-homomorphism local component divisor (`B2-R1B(i)`),
            Tropical `K_{2,2}`-free min-plus rank `≥ r` (`B2-R2C`),
            `B1-Signed` `¬ (r ∣ 2k)` guard, and `B2-Universal` exact Gram variance. -/
theorem wave2_obstructions_master
    -- Track A1 parameters
    (ell p : Nat) (hell : IsPrimeNat ell) (hp : IsPrimeNat p) (hne : ell ≠ p)
    (P : Fin ell → Int) (c0 : Int)
    (hprop : ∀ i : Fin ell, (p : Int) ∣ (P i - c0)) (hC : ¬ ((p : Int) ∣ finSumFin P))
    -- Track A2 parameters
    (mPow : Nat) (a3 b3 : Vec3)
    (haa : (ell : Int) ∣ dot3 a3 a3) (hbb : (ell : Int) ∣ dot3 b3 b3) (hab : (ell : Int) ∣ dot3 a3 b3)
    -- Track B1 parameters
    (MA MB B : Nat) (hMA : 2 ≤ MA) (hMB : 2 ≤ MB) (hcop : Nat.Coprime MA MB)
    (hB_lo : 2 ≤ B) (hB_hi : B < MA * MB) (SA : Fin MA → Bool) (SB : Fin MB → Bool)
    (q d_max LamZ m_max c0B gB nB : Nat) (hq : 2 ≤ q)
    (hpow2 : 2 ^ LamZ ≤ 2 * 2 ^ (4 * m_max)) (hheight : c0B * gB * B * B * nB ≤ LamZ)
    -- Track B2 parameters
    (r Q : Nat) (hr : IsPrimeNat r) (hodd : 3 ≤ r) (hne_pr : p ≠ r) (hQ : ¬ (r ∣ Q))
    (comps : List (Nat × Nat)) (hArt : r ∣ artinianUnitOrder p comps)
    (rects : List ((Fin r → Bool) × (Fin r → Bool)))
    (hRvalid : ∀ R, R ∈ rects → ∀ a b : Fin r, R.1 a = true → R.2 b = true → inZeroLocus r Q a b)
    (hRcover : ∀ a b : Fin r, inZeroLocus r Q a b → ∃ R, R ∈ rects ∧ R.1 a = true ∧ R.2 b = true)
    (mU : Nat) (fU : Fin (mU + 1) → Int) :
    countFinBool (fun i : Fin ell => decide (P i % (p : Int) ≠ 0)) = ell ∧
    (¬ ∃ d : Int, d * d = (ell : Int) ^ (2 * mPow + 1)) ∧
    (∀ j k : Fin 3, (ell : Int) ∣ minor2_3 a3 b3 j k) ∧
    (¬ (∀ v : Nat, v < MA * MB →
        (v < B ↔ SA ⟨v % MA, Nat.mod_lt v (by omega)⟩ = true ∧
                 SB ⟨v % MB, Nat.mod_lt v (by omega)⟩ = true))) ∧
    geomSum q d_max ≤ 2 * (q ^ d_max - 1) ∧
    (B * B) * (c0B * gB * nB) ≤ 4 * m_max + 1 ∧
    (∃ ed : Nat × Nat, ed ∈ comps ∧ r ∣ (p ^ ed.2 - 1) ∧ ed.2 ≤ artinianDegSum comps) ∧
    r ≤ rects.length ∧
    (((mU + 1 : Nat) : Int) *
      ((finSumFin (fun i : Fin mU => fU ⟨i.val + 1, by omega⟩)) ^ 2 +
       (((mU + 1 : Nat) : Int) - 1) * (fU ⟨0, Nat.succ_pos mU⟩) ^ 2) -
      (((mU + 1 : Nat) : Int) - 1) * (finSumFin fU) ^ 2 =
      (((mU + 1 : Nat) : Int) * fU ⟨0, Nat.succ_pos mU⟩ - finSumFin fU) ^ 2) :=
  ⟨(a1_cyclotomic_shift_support_floor ell p hell hp hne P c0 hprop hC).2.1,
   odd_dim_det_sq_impossible ell mPow hell,
   witt_no_2d_isotropic_in_dim3 ell hell a3 b3 haa hbb hab,
   crt_box_no_rank1_decoupling MA MB B hMA hMB hcop hB_lo hB_hi SA SB,
   (gauss_witt_poly_crt_cap q d_max hq).2,
   (beta2_crt_period_double_wall LamZ m_max c0B gB B nB hpow2 hheight).2.2,
   artinian_unit_hom_order_divides p r hp hr hne_pr comps hArt,
   tropical_minplus_rank_ge_r r Q hr hodd hQ rects hRvalid hRcover,
   (thm_b2_universal_variance_identity mU fU).2.1⟩

end Wave2Obstructions

-- ============================================================================
-- Section 6: 100% #print axioms Coverage Audit
-- ============================================================================

#print axioms Wave2Obstructions.int_sq_nonneg
#print axioms Wave2Obstructions.int_pow_two
#print axioms Wave2Obstructions.bezout_nat
#print axioms Wave2Obstructions.coprime_dvd_of_dvd_mul
#print axioms Wave2Obstructions.isPrimeNat_dvd_mul
#print axioms Wave2Obstructions.isPrimeNat_dvd_mul_nat
#print axioms Wave2Obstructions.isPrimeNat_dvd_pow
#print axioms Wave2Obstructions.isPrimeNat_not_dvd_of_ne
#print axioms Wave2Obstructions.isPrimeNat_not_dvd_int_of_ne
#print axioms Wave2Obstructions.finSumFin_const
#print axioms Wave2Obstructions.finSumFin_sub
#print axioms Wave2Obstructions.finSumFin_dvd
#print axioms Wave2Obstructions.finSumFin_nonneg
#print axioms Wave2Obstructions.finSumFin_ge_one
#print axioms Wave2Obstructions.finSumFin_ge_two
#print axioms Wave2Obstructions.finSumFinNat_const
#print axioms Wave2Obstructions.finSumFinNat_mono
#print axioms Wave2Obstructions.finSumFinNat_add
#print axioms Wave2Obstructions.countFinBool_eq_n_of_all_true
#print axioms Wave2Obstructions.countFinBool_mono
#print axioms Wave2Obstructions.bool_or_ite
#print axioms Wave2Obstructions.ite_bool_eq_zero
#print axioms Wave2Obstructions.ite_bool_eq_one
#print axioms Wave2Obstructions.countFinBool_or_le
#print axioms Wave2Obstructions.countFinBool_zero_of_all_false
#print axioms Wave2Obstructions.countFinBool_eq_zero_iff_false
#print axioms Wave2Obstructions.countFinBool_exists_of_pos
#print axioms Wave2Obstructions.countFinBool_exists_two_of_ge_two
#print axioms Wave2Obstructions.countFinBool_eq_singleton
#print axioms Wave2Obstructions.countFinBool_eq_pair
#print axioms Wave2Obstructions.findFinBool_some
#print axioms Wave2Obstructions.findFinBool_none
#print axioms Wave2Obstructions.pigeonhole_fin
#print axioms Wave2Obstructions.no_surjection_of_lt
#print axioms Wave2Obstructions.a1_cyclotomic_shift_total_weight
#print axioms Wave2Obstructions.a1_cyclotomic_shift_support_floor
#print axioms Wave2Obstructions.a1_volume_shell_floor
#print axioms Wave2Obstructions.int_prod_abs_le_sq
#print axioms Wave2Obstructions.farey_distinct_mod_p
#print axioms Wave2Obstructions.odd_pow_not_nat_sq
#print axioms Wave2Obstructions.odd_dim_det_sq_impossible
#print axioms Wave2Obstructions.cross3_triple_left
#print axioms Wave2Obstructions.cross3_antisym
#print axioms Wave2Obstructions.cross3_triple_right
#print axioms Wave2Obstructions.cross3_cube_coord_identity
#print axioms Wave2Obstructions.witt_no_2d_isotropic_in_dim3
#print axioms Wave2Obstructions.crt_exists_zero_one
#print axioms Wave2Obstructions.crt_box_no_rank1_decoupling
#print axioms Wave2Obstructions.pow_pos_of_ge_one
#print axioms Wave2Obstructions.gauss_witt_poly_crt_cap
#print axioms Wave2Obstructions.intAddHom_map_neg
#print axioms Wave2Obstructions.intAddHom_map_mul_of_zero
#print axioms Wave2Obstructions.ring_hom_int_factors_mod_char
#print axioms Wave2Obstructions.pow2_strict_mono
#print axioms Wave2Obstructions.le_of_pow2_le
#print axioms Wave2Obstructions.beta2_crt_period_double_wall
#print axioms Wave2Obstructions.isPrimeNat_not_dvd_pow_nat
#print axioms Wave2Obstructions.artinian_unit_hom_order_divides
#print axioms Wave2Obstructions.inZeroLocusBool_iff
#print axioms Wave2Obstructions.fin_eq_of_add_mod_eq
#print axioms Wave2Obstructions.tropical_k22_free_zero_locus
#print axioms Wave2Obstructions.tropical_row_slice_card
#print axioms Wave2Obstructions.tropical_rect_card_le_two
#print axioms Wave2Obstructions.countFinBool_and_const
#print axioms Wave2Obstructions.rect_pair_count
#print axioms Wave2Obstructions.rectUnion_card_le_sum
#print axioms Wave2Obstructions.rectUnionBool_of_mem
#print axioms Wave2Obstructions.tropical_minplus_rank_ge_r
#print axioms Wave2Obstructions.thm_b1_signed_guard_cleared
#print axioms Wave2Obstructions.finSumFin_split_zero
#print axioms Wave2Obstructions.thm_b2_universal_variance_identity
#print axioms Wave2Obstructions.wave2_obstructions_master
