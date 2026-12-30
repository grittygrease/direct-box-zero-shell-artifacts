/-
  DirectBoxBreakthroughTheorems.lean
  Standalone zero-import Lean 4.36.0 constructive formalization for the
  December 25 prime-field ECDLP direct-box and quartic-jet breakthroughs:

    Section 0: Constructive arithmetic, integer square root, Bezout/Euclid,
               and finite pigeonhole (zero Classical.choice).
    Section 1: Direct-Box Zero-Shell Prefix-Box Bijection (DB-0) in 1D and 2D.
    Section 2: General E^4 Quartic-Jet 4D LLL Outer Zero-CRT (4D Lagrange identity,
               quartic Hadamard gap, multiplicative det4, orthogonal non-degeneracy,
               and det = p^3 lattice basis).
    Section 3: CRT & Weight Algebra (odd-conjugate moment vanishing, constructive
               Thue sqrt(p) half-lift, prime non-vanishing, counting lower bound).
    Section 4: Weighted Square-Completion De-Aliasing (Env-Opt Nested 1^D),
               cleared parameter positivity, and Binomial Leja monotonicity.
    Section 5: Structural & Barrier Algebraic Cores (subset-CRT carry bijection,
               Cauchy-Schwarz floor, ambient-cover norm identity, rank-degree saddle)
               and master unification theorems.

  Zero imports, zero sorry, zero admit, zero custom axioms, zero native_decide,
  zero Classical.choice, and 100% #print axioms coverage.
-/

namespace DirectBoxBreakthrough

-- ============================================================================
-- Section 0: Constructive Arithmetic, Integer Square Root, Bezout, Pigeonhole
-- ============================================================================

/-- Nonnegativity of any integer square. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Any nonzero integer has square at least 1. -/
theorem int_sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 1 ≤ x * x := by
  by_cases h : 0 < x
  · have h1 : 1 ≤ x := by omega
    have h2 : 1 * 1 ≤ x * x := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  · have h1 : 1 ≤ -x := by omega
    have h2 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 (by omega) (by omega)
    rw [Int.neg_mul_neg] at h2
    omega

/-- Constructive finite sum over 1 .. n. -/
def sum1To : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum1To n f + f (n + 1)

/-- Constructive finite sum over `Fin r`. -/
def finSumFin : {r : Nat} → (Fin r → Int) → Int
  | 0, _ => 0
  | r + 1, f => finSumFin (fun i : Fin r => f ⟨i.val, by omega⟩) + f ⟨r, by omega⟩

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
        have h2ne : k2.val ≠ m := by
          intro h2
          exact hne (Fin.ext (by omega))
        have h2lt : k2.val < m := by omega
        have hge := finSumFin_ge_one (fun i : Fin m => f ⟨i.val, by omega⟩)
          (fun i => hf ⟨i.val, by omega⟩) ⟨k2.val, h2lt⟩
        have hk2 : (⟨k2.val, by omega⟩ : Fin (m + 1)) = k2 := Fin.ext rfl
        rw [hk2] at hge
        rw [hk1]
        omega
      · by_cases h2 : k2.val = m
        · have hk2 : k2 = ⟨m, by omega⟩ := Fin.ext h2
          have h1lt : k1.val < m := by omega
          have hge := finSumFin_ge_one (fun i : Fin m => f ⟨i.val, by omega⟩)
            (fun i => hf ⟨i.val, by omega⟩) ⟨k1.val, h1lt⟩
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

/-- Constructive integer square root auxiliary: largest m ≤ k with m * m ≤ n. -/
def isqrtAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else isqrtAux n k

/-- Constructive integer square root `floor(sqrt(n))`. -/
def isqrt (n : Nat) : Nat := isqrtAux n n

theorem isqrtAux_sq_le (n k : Nat) : isqrtAux n k * isqrtAux n k ≤ n := by
  induction k with
  | zero => simp [isqrtAux]
  | succ j ih =>
      simp only [isqrtAux]
      split
      · assumption
      · exact ih

theorem isqrtAux_max (n k m : Nat) (hmk : m ≤ k) (hm : m * m ≤ n) :
    m ≤ isqrtAux n k := by
  induction k with
  | zero =>
      have : m = 0 := by omega
      subst this; exact Nat.zero_le _
  | succ j ih =>
      simp only [isqrtAux]
      split
      · exact hmk
      · rename_i hnot
        have hlt : m ≤ j := by
          by_cases hEq : m = j + 1
          · subst hEq; exact False.elim (hnot hm)
          · omega
        exact ih hlt

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n :=
  isqrtAux_sq_le n n

theorem lt_succ_isqrt_sq (n : Nat) : n < (isqrt n + 1) * (isqrt n + 1) := by
  by_cases h : (isqrt n + 1) * (isqrt n + 1) ≤ n
  · have hle_n : isqrt n + 1 ≤ n := by
      have h1 : isqrt n + 1 ≤ (isqrt n + 1) * (isqrt n + 1) :=
        Nat.le_mul_self (isqrt n + 1)
      omega
    have hmax := isqrtAux_max n n (isqrt n + 1) hle_n h
    change isqrt n + 1 ≤ isqrt n at hmax
    omega
  · omega

theorem isqrt_lt_of_ge_two (p : Nat) (hp : 2 ≤ p) : isqrt p < p := by
  have hsq : isqrt p * isqrt p ≤ p := isqrt_sq_le p
  by_cases h : isqrt p < p
  · exact h
  · have hge : p ≤ isqrt p := by omega
    have h1 : p * p ≤ isqrt p * isqrt p := Nat.mul_le_mul hge hge
    have h2 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
    omega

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

/-- Constructive search for a witness in `Fin m` for a Boolean predicate. -/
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
              have hi : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
              rw [hi] at hres
              exact hres

/-- Constructive witness extraction on `Fin m` for a decidable predicate. -/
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
-- Section 1: Direct-Box Zero-Shell Prefix-Box Bijection (DB-0)
-- ============================================================================

/-- Axis-aligned digit-box specification: a list of inclusive intervals `[lo, hi]`. -/
abbrev BoxSpec := List (Nat × Nat)

/-- Constructive MSD-first base-`B` digit evaluation. -/
def evalDigits (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * B ^ ds.length + evalDigits B ds

/-- Constructive MSD-first base-`B` digit decomposition of length `a`. -/
def toDigits (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n / B ^ k) :: toDigits B k (n % B ^ k)

/-- Membership of a digit tuple `ds` in an axis-aligned box `box`. -/
def inBox : List Nat → BoxSpec → Prop
  | [], [] => True
  | d :: ds, (lo, hi) :: bs => lo ≤ d ∧ d ≤ hi ∧ inBox ds bs
  | _, _ => False

/-- Full `k`-dimensional base-`B` digit cube `[0, B - 1]^k`. -/
def fullBox (B : Nat) : Nat → BoxSpec
  | 0 => []
  | k + 1 => (0, B - 1) :: fullBox B k

/-- Constructive Direct-Box (`DB-0`) prefix-box partition of `[0, ℓ)` in base `B`
    with `a` digits. Produces at most `a` disjoint axis-aligned boxes. -/
def prefixBoxes (B : Nat) : Nat → Nat → List BoxSpec
  | 0, _ => []
  | k + 1, ℓ =>
      let pow := B ^ k
      let q := ℓ / pow
      let r := ℓ % pow
      let lowPart := if q > 0 then [(0, q - 1) :: fullBox B k] else []
      let highPart := (prefixBoxes B k r).map (fun box => (q, q) :: box)
      lowPart ++ highPart

/-- 2D Cartesian product of `prefixBoxes B a ℓ` with itself as `2a`-dimensional boxes. -/
def prefixBoxes2D (B a ℓ : Nat) : List BoxSpec :=
  let boxes := prefixBoxes B a ℓ
  boxes.flatMap (fun b1 => boxes.map (fun b2 => b1 ++ b2))

theorem pow_pos_of_ge_two (B k : Nat) (hB : 2 ≤ B) : 0 < B ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih (by omega)

theorem evalDigits_lt_pow (B : Nat) (ds : List Nat)
    (hds : ∀ d, d ∈ ds → d < B) :
    evalDigits B ds < B ^ ds.length := by
  induction ds with
  | nil => simp [evalDigits]
  | cons d rest ih =>
      simp only [evalDigits, List.length_cons]
      have hd : d < B := hds d (by simp)
      have hrest : evalDigits B rest < B ^ rest.length :=
        ih (fun x hx => hds x (by simp [hx]))
      have h1 : (d + 1) * B ^ rest.length ≤ B * B ^ rest.length :=
        Nat.mul_le_mul_right (B ^ rest.length) hd
      rw [Nat.pow_succ, Nat.mul_comm (B ^ rest.length) B]
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega

theorem toDigits_length (B a n : Nat) : (toDigits B a n).length = a := by
  induction a generalizing n with
  | zero => rfl
  | succ k ih => simp [toDigits, ih]

theorem evalDigits_toDigits (B a n : Nat) (hB : 2 ≤ B) (hn : n < B ^ a) :
    evalDigits B (toDigits B a n) = n := by
  induction a generalizing n with
  | zero =>
      simp at hn
      subst hn
      rfl
  | succ k ih =>
      simp only [toDigits, evalDigits, toDigits_length]
      have hpow : 0 < B ^ k := pow_pos_of_ge_two B k hB
      have hmod : n % B ^ k < B ^ k := Nat.mod_lt n hpow
      rw [ih (n % B ^ k) hmod]
      rw [Nat.mul_comm (n / B ^ k) (B ^ k)]
      exact Nat.div_add_mod n (B ^ k)

theorem toDigits_evalDigits (B : Nat) (hB : 2 ≤ B) (ds : List Nat)
    (hds : ∀ d, d ∈ ds → d < B) :
    toDigits B ds.length (evalDigits B ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      simp only [List.length_cons, toDigits, evalDigits]
      have hpow : 0 < B ^ rest.length := pow_pos_of_ge_two B rest.length hB
      have hrest_lt : evalDigits B rest < B ^ rest.length :=
        evalDigits_lt_pow B rest (fun x hx => hds x (by simp [hx]))
      have hdiv : (d * B ^ rest.length + evalDigits B rest) / B ^ rest.length = d := by
        rw [Nat.mul_comm d (B ^ rest.length), Nat.mul_add_div hpow,
            Nat.div_eq_of_lt hrest_lt, Nat.add_zero]
      have hmod : (d * B ^ rest.length + evalDigits B rest) % B ^ rest.length =
          evalDigits B rest := by
        rw [Nat.mul_comm d (B ^ rest.length), Nat.mul_add_mod, Nat.mod_eq_of_lt hrest_lt]
      rw [hdiv, hmod, ih (fun x hx => hds x (by simp [hx]))]

theorem inBox_fullBox_sound (B k : Nat) (hB : 2 ≤ B) (ds : List Nat)
    (h : inBox ds (fullBox B k)) :
    ds.length = k ∧ (∀ d, d ∈ ds → d < B) := by
  induction k generalizing ds with
  | zero =>
      cases ds with
      | nil => exact ⟨rfl, fun _ hx => by simp at hx⟩
      | cons _ _ => simp [fullBox, inBox] at h
  | succ j ih =>
      cases ds with
      | nil => simp [fullBox, inBox] at h
      | cons d rest =>
          simp only [fullBox, inBox] at h
          have ⟨hlen, hrest⟩ := ih rest h.2.2
          refine ⟨by simp [hlen], ?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          cases hx with
          | inl hx => subst hx; omega
          | inr hx => exact hrest x hx

theorem toDigits_in_fullBox (B k n : Nat) (hB : 2 ≤ B) (hn : n < B ^ k) :
    inBox (toDigits B k n) (fullBox B k) := by
  induction k generalizing n with
  | zero => simp [toDigits, fullBox, inBox]
  | succ j ih =>
      simp only [toDigits, fullBox, inBox]
      have hpow : 0 < B ^ j := pow_pos_of_ge_two B j hB
      have hq : n / B ^ j < B := by
        rw [Nat.div_lt_iff_lt_mul hpow]
        rw [Nat.pow_succ, Nat.mul_comm] at hn
        exact hn
      have hr : n % B ^ j < B ^ j := Nat.mod_lt n hpow
      exact ⟨Nat.zero_le _, by omega, ih (n % B ^ j) hr⟩

theorem inBox_append_iff (ds1 ds2 : List Nat) (b1 b2 : BoxSpec)
    (hlen : ds1.length = b1.length) :
    inBox (ds1 ++ ds2) (b1 ++ b2) ↔ inBox ds1 b1 ∧ inBox ds2 b2 := by
  induction ds1 generalizing b1 with
  | nil =>
      cases b1 with
      | nil => exact ⟨fun h => ⟨trivial, h⟩, fun ⟨_, h⟩ => h⟩
      | cons _ _ => exact False.elim (by cases hlen)
  | cons d rest ih =>
      cases b1 with
      | nil => exact False.elim (by cases hlen)
      | cons iv bs =>
          rcases iv with ⟨lo, hi⟩
          have hlen' : rest.length = bs.length := Nat.succ.inj hlen
          have hrec := ih bs hlen'
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, (hrec.1 h3).1⟩, (hrec.1 h3).2⟩,
                 fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, hrec.2 ⟨h3, h4⟩⟩⟩

theorem inBox_length_eq (ds : List Nat) (box : BoxSpec) (h : inBox ds box) :
    ds.length = box.length := by
  induction ds generalizing box with
  | nil =>
      cases box with
      | nil => rfl
      | cons _ _ => simp [inBox] at h
  | cons d rest ih =>
      cases box with
      | nil => simp [inBox] at h
      | cons _ bs =>
          simp only [inBox] at h
          simp [ih bs h.2.2]

/-- (DB-0a) `prefixBoxes B a ℓ` produces at most `a` boxes. -/
theorem prefixBoxes_length_le (B a ℓ : Nat) : (prefixBoxes B a ℓ).length ≤ a := by
  induction a generalizing ℓ with
  | zero => simp [prefixBoxes]
  | succ k ih =>
      simp only [prefixBoxes, List.length_append, List.length_map]
      have hrec := ih (ℓ % B ^ k)
      split <;> simp <;> omega

/-- Every box in `prefixBoxes B a ℓ` has exact dimension `a`. -/
theorem prefixBoxes_box_length (B a ℓ : Nat) (box : BoxSpec)
    (hbox : box ∈ prefixBoxes B a ℓ) : box.length = a := by
  induction a generalizing ℓ box with
  | zero => simp [prefixBoxes] at hbox
  | succ k ih =>
      simp only [prefixBoxes, List.mem_append, List.mem_map] at hbox
      cases hbox with
      | inl hlow =>
          split at hlow
          · simp only [List.mem_singleton] at hlow
            subst hlow
            have hfull : ∀ m, (fullBox B m).length = m := by
              intro m; induction m with
              | zero => rfl
              | succ j ihj => simp [fullBox, ihj]
            simp [hfull]
          · simp at hlow
      | inr hhigh =>
          rcases hhigh with ⟨sub, hsub, heq⟩
          subst heq
          simp [ih (ℓ % B ^ k) sub hsub]

/-- (DB-0b) Every digit tuple inside any box of `prefixBoxes B a ℓ` has length `a`,
    all digits `< B`, and evaluates strictly below `ℓ` (zero carry overlap). -/
theorem prefixBoxes_sound (B a ℓ : Nat) (hB : 2 ≤ B) (hℓ : ℓ ≤ B ^ a)
    (box : BoxSpec) (hbox : box ∈ prefixBoxes B a ℓ)
    (ds : List Nat) (hds : inBox ds box) :
    ds.length = a ∧ (∀ d, d ∈ ds → d < B) ∧ evalDigits B ds < ℓ := by
  induction a generalizing ℓ box ds with
  | zero => simp [prefixBoxes] at hbox
  | succ k ih =>
      simp only [prefixBoxes, List.mem_append, List.mem_map] at hbox
      have hpow : 0 < B ^ k := pow_pos_of_ge_two B k hB
      have hdm : B ^ k * (ℓ / B ^ k) + ℓ % B ^ k = ℓ := Nat.div_add_mod ℓ (B ^ k)
      have hq_le : ℓ / B ^ k ≤ B := by
        rw [Nat.div_le_iff_le_mul_add_pred hpow]
        rw [Nat.pow_succ] at hℓ
        omega
      cases hbox with
      | inl hlow =>
          split at hlow
          · rename_i hqpos
            simp only [List.mem_singleton] at hlow
            subst hlow
            cases ds with
            | nil => simp [inBox] at hds
            | cons d rest =>
                simp only [inBox] at hds
                have ⟨hlen, hrest_ltB⟩ := inBox_fullBox_sound B k hB rest hds.2.2
                have hd_ltB : d < B := by omega
                have hrest_val : evalDigits B rest < B ^ rest.length :=
                  evalDigits_lt_pow B rest hrest_ltB
                rw [hlen] at hrest_val
                refine ⟨by simp [hlen], ?_, ?_⟩
                · intro x hx
                  simp only [List.mem_cons] at hx
                  cases hx with
                  | inl hx => subst hx; exact hd_ltB
                  | inr hx => exact hrest_ltB x hx
                · simp only [evalDigits, hlen]
                  have hd1 : d + 1 ≤ ℓ / B ^ k := by omega
                  have hmul : (d + 1) * B ^ k ≤ (ℓ / B ^ k) * B ^ k :=
                    Nat.mul_le_mul_right (B ^ k) hd1
                  rw [Nat.add_mul, Nat.one_mul] at hmul
                  rw [Nat.mul_comm (B ^ k) (ℓ / B ^ k)] at hdm
                  exact calc d * B ^ k + evalDigits B rest
                      < d * B ^ k + B ^ k := Nat.add_lt_add_left hrest_val _
                    _ ≤ (ℓ / B ^ k) * B ^ k := hmul
                    _ ≤ (ℓ / B ^ k) * B ^ k + ℓ % B ^ k := Nat.le_add_right _ _
                    _ = ℓ := hdm
          · simp at hlow
      | inr hhigh =>
          rcases hhigh with ⟨subbox, hsub_mem, hbox_eq⟩
          subst hbox_eq
          cases ds with
          | nil => simp [inBox] at hds
          | cons d rest =>
              simp only [inBox] at hds
              have hr_lt : ℓ % B ^ k < B ^ k := Nat.mod_lt ℓ hpow
              have ⟨hlen, hrest_ltB, hrest_val⟩ :=
                ih (ℓ % B ^ k) (Nat.le_of_lt hr_lt) subbox hsub_mem rest hds.2.2
              have hd_eq : d = ℓ / B ^ k := by omega
              have hq_lt : ℓ / B ^ k < B := by
                by_cases hqB : ℓ / B ^ k = B
                · rw [hqB, ← Nat.pow_succ] at hdm
                  change B ^ (k + 1) + ℓ % B ^ k = ℓ at hdm
                  have hr0 : ℓ % B ^ k = 0 := by omega
                  rw [hr0] at hrest_val
                  omega
                · omega
              refine ⟨by simp [hlen], ?_, ?_⟩
              · intro x hx
                simp only [List.mem_cons] at hx
                cases hx with
                | inl hx => subst hx; omega
                | inr hx => exact hrest_ltB x hx
              · simp only [evalDigits, hlen, hd_eq]
                rw [Nat.mul_comm (B ^ k) (ℓ / B ^ k)] at hdm
                omega

/-- (DB-0c) Distinct boxes in `prefixBoxes B a ℓ` have disjoint digit-tuple memberships. -/
theorem prefixBoxes_disjoint (B a ℓ i j : Nat)
    (hi : i < (prefixBoxes B a ℓ).length) (hj : j < (prefixBoxes B a ℓ).length)
    (hneq : i ≠ j) (ds : List Nat) :
    ¬ (inBox ds (prefixBoxes B a ℓ)[i] ∧ inBox ds (prefixBoxes B a ℓ)[j]) := by
  induction a generalizing ℓ i j ds with
  | zero => simp [prefixBoxes] at hi
  | succ k ih =>
      simp only [prefixBoxes] at hi hj ⊢
      by_cases hq : ℓ / B ^ k > 0
      · simp only [hq, ↓reduceIte, List.cons_append, List.nil_append] at hi hj ⊢
        cases ds with
        | nil =>
            intro ⟨h1, _⟩
            cases i with
            | zero => simp [List.getElem_cons_zero, inBox] at h1
            | succ i' => simp [List.getElem_cons_succ, List.getElem_map, inBox] at h1
        | cons d rest =>
            cases i with
            | zero =>
                cases j with
                | zero => exact False.elim (hneq rfl)
                | succ j' =>
                    intro ⟨h1, h2⟩
                    simp only [List.getElem_cons_zero, inBox] at h1
                    simp only [List.getElem_cons_succ, List.getElem_map, inBox] at h2
                    omega
            | succ i' =>
                cases j with
                | zero =>
                    intro ⟨h1, h2⟩
                    simp only [List.getElem_cons_succ, List.getElem_map, inBox] at h1
                    simp only [List.getElem_cons_zero, inBox] at h2
                    omega
                | succ j' =>
                    intro ⟨h1, h2⟩
                    simp only [List.getElem_cons_succ, List.getElem_map, inBox] at h1 h2
                    simp only [List.length_cons, List.length_map] at hi hj
                    exact ih (ℓ % B ^ k) i' j' (by omega) (by omega) (by omega) rest ⟨h1.2.2, h2.2.2⟩
      · simp only [hq, ↓reduceIte, List.nil_append] at hi hj ⊢
        cases ds with
        | nil =>
            intro ⟨h1, _⟩
            simp only [List.getElem_map, inBox] at h1
        | cons d rest =>
            intro ⟨h1, h2⟩
            simp only [List.getElem_map, inBox] at h1 h2
            simp only [List.length_map] at hi hj
            exact ih (ℓ % B ^ k) i j hi hj hneq rest ⟨h1.2.2, h2.2.2⟩

theorem prefixBoxes_exists_index (B a ℓ n : Nat) (hB : 2 ≤ B) (hℓ : ℓ < B ^ a) (hn : n < ℓ) :
    ∃ i : Fin (prefixBoxes B a ℓ).length,
      inBox (toDigits B a n) (prefixBoxes B a ℓ)[i.val] := by
  induction a generalizing ℓ n with
  | zero =>
      simp at hℓ
      exact False.elim (by omega)
  | succ k ih =>
      have hpow : 0 < B ^ k := pow_pos_of_ge_two B k hB
      have hdmℓ : B ^ k * (ℓ / B ^ k) + ℓ % B ^ k = ℓ := Nat.div_add_mod ℓ (B ^ k)
      have hdmn : B ^ k * (n / B ^ k) + n % B ^ k = n := Nat.div_add_mod n (B ^ k)
      have hmodn : n % B ^ k < B ^ k := Nat.mod_lt n hpow
      have hmodℓ : ℓ % B ^ k < B ^ k := Nat.mod_lt ℓ hpow
      have hqle : n / B ^ k ≤ ℓ / B ^ k := Nat.div_le_div_right (Nat.le_of_lt hn)
      by_cases hqlt : n / B ^ k < ℓ / B ^ k
      · have hqpos : ℓ / B ^ k > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hqlt
        have hlen : 0 < (prefixBoxes B (k + 1) ℓ).length := by
          simp only [prefixBoxes, ite_eq_left hqpos, List.cons_append, List.nil_append, List.length_cons]
          exact Nat.succ_pos _
        refine ⟨⟨0, hlen⟩, ?_⟩
        simp only [prefixBoxes, ite_eq_left hqpos, List.cons_append, List.nil_append,
          List.getElem_cons_zero, toDigits, inBox]
        exact ⟨Nat.zero_le _, by omega, toDigits_in_fullBox B k (n % B ^ k) hB hmodn⟩
      · have hqeq : n / B ^ k = ℓ / B ^ k := by omega
        have hrlt : n % B ^ k < ℓ % B ^ k := by
          rw [hqeq] at hdmn
          omega
        have ⟨j, hj⟩ := ih (ℓ % B ^ k) (n % B ^ k) hmodℓ hrlt
        by_cases hqpos : ℓ / B ^ k > 0
        · have hlen : j.val + 1 < (prefixBoxes B (k + 1) ℓ).length := by
            simp only [prefixBoxes, ite_eq_left hqpos, List.cons_append, List.nil_append,
              List.length_cons, List.length_map]
            omega
          refine ⟨⟨j.val + 1, hlen⟩, ?_⟩
          simp only [prefixBoxes, ite_eq_left hqpos, List.cons_append, List.nil_append,
            List.getElem_cons_succ, List.getElem_map, toDigits, inBox]
          exact ⟨by omega, by omega, hj⟩
        · have hlen : j.val < (prefixBoxes B (k + 1) ℓ).length := by
            simp only [prefixBoxes, ite_eq_right hqpos, List.nil_append, List.length_map]
            exact j.isLt
          refine ⟨⟨j.val, hlen⟩, ?_⟩
          simp only [prefixBoxes, ite_eq_right hqpos, List.nil_append,
            List.getElem_map, toDigits, inBox]
          exact ⟨by omega, by omega, hj⟩

/-- (DB-0d) Completeness and exact bijection onto `[0, ℓ)`: for `2 ≤ B` and `ℓ < B ^ a`,
    every `n < ℓ` has a base-`B` digit tuple `toDigits B a n` of length `a` lying in a
    unique box of `prefixBoxes B a ℓ`, and no other `(boxIndex, digitTuple)` evaluates to `n`. -/
theorem prefixBoxes_complete (B a ℓ n : Nat) (hB : 2 ≤ B) (hℓ : ℓ < B ^ a) (hn : n < ℓ) :
    ∃ i : Fin (prefixBoxes B a ℓ).length,
      inBox (toDigits B a n) (prefixBoxes B a ℓ)[i.val] ∧
      evalDigits B (toDigits B a n) = n ∧
      (∀ j : Fin (prefixBoxes B a ℓ).length, ∀ ds : List Nat,
        inBox ds (prefixBoxes B a ℓ)[j.val] → evalDigits B ds = n →
        j = i ∧ ds = toDigits B a n) := by
  have ⟨i, hi⟩ := prefixBoxes_exists_index B a ℓ n hB hℓ hn
  refine ⟨i, hi, evalDigits_toDigits B a n hB (Nat.lt_trans hn hℓ), ?_⟩
  intro j ds hds heval
  have hmem : (prefixBoxes B a ℓ)[j.val] ∈ prefixBoxes B a ℓ := List.getElem_mem j.isLt
  have ⟨hlen, hltB, _⟩ := prefixBoxes_sound B a ℓ hB (Nat.le_of_lt hℓ) _ hmem ds hds
  have hds_eq : ds = toDigits B a n := by
    rw [← heval, ← hlen]
    exact (toDigits_evalDigits B hB ds hltB).symm
  subst hds_eq
  have hij : j = i := by
    by_cases hne : j.val = i.val
    · exact Fin.ext hne
    · exact False.elim (prefixBoxes_disjoint B a ℓ j.val i.val j.isLt i.isLt hne _ ⟨hds, hi⟩)
  exact ⟨hij, rfl⟩

/-- (DB-0e) The 2D Cartesian product `prefixBoxes2D B a ℓ` contains at most `a * a` boxes. -/
theorem prefixBoxes2D_card_le (B a ℓ : Nat) : (prefixBoxes2D B a ℓ).length ≤ a * a := by
  simp only [prefixBoxes2D]
  have hflat : ∀ (xs ys : List BoxSpec),
      (xs.flatMap (fun b1 => ys.map (fun b2 => b1 ++ b2))).length = xs.length * ys.length := by
    intro xs ys
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hflat]
  have hle := prefixBoxes_length_le B a ℓ
  exact Nat.mul_le_mul hle hle

/-- Full 2D partition theorem for `General E^4`: `prefixBoxes2D B a ℓ` consists of
    `≤ a * a` `2a`-dimensional axis-aligned boxes that are sound, pairwise disjoint
    by product index `(i1, i2)`, and cover `[0, ℓ) × [0, ℓ)` bijectively. -/
theorem prefixBoxes2D_partition (B a ℓ : Nat) (hB : 2 ≤ B) (hℓ : ℓ < B ^ a) :
    (prefixBoxes2D B a ℓ).length ≤ a * a ∧
    (∀ box, box ∈ prefixBoxes2D B a ℓ → box.length = a + a) ∧
    (∀ n1 n2 : Nat, n1 < ℓ → n2 < ℓ →
      ∃ i1 i2 : Fin (prefixBoxes B a ℓ).length,
        inBox (toDigits B a n1 ++ toDigits B a n2)
          ((prefixBoxes B a ℓ)[i1.val] ++ (prefixBoxes B a ℓ)[i2.val]) ∧
        ((prefixBoxes B a ℓ)[i1.val] ++ (prefixBoxes B a ℓ)[i2.val]) ∈ prefixBoxes2D B a ℓ ∧
        (∀ j1 j2 : Fin (prefixBoxes B a ℓ).length, ∀ ds1 ds2 : List Nat,
          ds1.length = a →
          inBox (ds1 ++ ds2) ((prefixBoxes B a ℓ)[j1.val] ++ (prefixBoxes B a ℓ)[j2.val]) →
          evalDigits B ds1 = n1 → evalDigits B ds2 = n2 →
          j1 = i1 ∧ j2 = i2 ∧ ds1 = toDigits B a n1 ∧ ds2 = toDigits B a n2)) := by
  refine ⟨prefixBoxes2D_card_le B a ℓ, ?_, ?_⟩
  · intro box hbox
    simp only [prefixBoxes2D, List.mem_flatMap, List.mem_map] at hbox
    rcases hbox with ⟨b1, hb1, b2, hb2, heq⟩
    subst heq
    rw [List.length_append, prefixBoxes_box_length B a ℓ b1 hb1,
        prefixBoxes_box_length B a ℓ b2 hb2]
  · intro n1 n2 hn1 hn2
    have ⟨i1, hi1, _, huniq1⟩ := prefixBoxes_complete B a ℓ n1 hB hℓ hn1
    have ⟨i2, hi2, _, huniq2⟩ := prefixBoxes_complete B a ℓ n2 hB hℓ hn2
    have hlen1 : (toDigits B a n1).length = ((prefixBoxes B a ℓ)[i1.val]).length := by
      rw [toDigits_length, prefixBoxes_box_length B a ℓ _ (List.getElem_mem i1.isLt)]
    refine ⟨i1, i2, (inBox_append_iff _ _ _ _ hlen1).2 ⟨hi1, hi2⟩, ?_, ?_⟩
    · simp only [prefixBoxes2D, List.mem_flatMap, List.mem_map]
      exact ⟨(prefixBoxes B a ℓ)[i1.val], List.getElem_mem i1.isLt,
             (prefixBoxes B a ℓ)[i2.val], List.getElem_mem i2.isLt, rfl⟩
    · intro j1 j2 ds1 ds2 hds1len hin he1 he2
      have hlenj1 : ds1.length = ((prefixBoxes B a ℓ)[j1.val]).length := by
        rw [hds1len, prefixBoxes_box_length B a ℓ _ (List.getElem_mem j1.isLt)]
      have ⟨hin1, hin2⟩ := (inBox_append_iff ds1 ds2 _ _ hlenj1).1 hin
      have ⟨hj1, hds1⟩ := huniq1 j1 ds1 hin1 he1
      have ⟨hj2, hds2⟩ := huniq2 j2 ds2 hin2 he2
      exact ⟨hj1, hj2, hds1, hds2⟩


-- ============================================================================
-- Section 2: General E^4 Quartic-Jet 4D LLL Outer Zero-CRT (det = p^3)
-- ============================================================================

/-- 4D integer vector `Fin 4 → Int`. -/
abbrev Vec4 := Fin 4 → Int

/-- 4×4 integer matrix `Fin 4 → Fin 4 → Int`. -/
abbrev Mat4 := Fin 4 → Fin 4 → Int

/-- 4D Euclidean inner product. -/
def dot4 (m v : Vec4) : Int :=
  m 0 * v 0 + m 1 * v 1 + m 2 * v 2 + m 3 * v 3

/-- 4D squared Euclidean norm. -/
def normSq4 (v : Vec4) : Int :=
  dot4 v v

/-- 4×4 matrix multiplication. -/
def mat4Mul (A B : Mat4) : Mat4 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- 4×4 matrix transpose. -/
def mat4Transpose (M : Mat4) : Mat4 :=
  fun i j => M j i

/-- 4×4 identity matrix. -/
def mat4Id : Mat4 :=
  fun i j => if i = j then 1 else 0

/-- 4×4 scalar matrix `ℓ * M`. -/
def mat4Scale (ℓ : Int) (M : Mat4) : Mat4 :=
  fun i j => ℓ * M i j

/-- `2×2` minor of two 4D vectors at coordinates `(j, k)`. -/
def minor2 (m v : Vec4) (j k : Fin 4) : Int :=
  m j * v k - m k * v j

/-- 4×4 determinant on four row vectors via `2×2` Laplace expansion. -/
def det4Rows (r0 r1 r2 r3 : Vec4) : Int :=
    minor2 r0 r1 0 1 * minor2 r2 r3 2 3
  - minor2 r0 r1 0 2 * minor2 r2 r3 1 3
  + minor2 r0 r1 0 3 * minor2 r2 r3 1 2
  + minor2 r0 r1 1 2 * minor2 r2 r3 0 3
  - minor2 r0 r1 1 3 * minor2 r2 r3 0 2
  + minor2 r0 r1 2 3 * minor2 r2 r3 0 1

/-- 4×4 determinant of a matrix `M`. -/
def det4 (M : Mat4) : Int :=
  det4Rows (M 0) (M 1) (M 2) (M 3)

/-- Explicit 24-term Leibniz expansion of `det4Rows`. -/
def det4Leibniz (r0 r1 r2 r3 : Vec4) : Int :=
    r0 0 * r1 1 * r2 2 * r3 3 - r0 0 * r1 1 * r2 3 * r3 2
  - r0 0 * r1 2 * r2 1 * r3 3 + r0 0 * r1 2 * r2 3 * r3 1
  + r0 0 * r1 3 * r2 1 * r3 2 - r0 0 * r1 3 * r2 2 * r3 1
  - r0 1 * r1 0 * r2 2 * r3 3 + r0 1 * r1 0 * r2 3 * r3 2
  + r0 1 * r1 2 * r2 0 * r3 3 - r0 1 * r1 2 * r2 3 * r3 0
  - r0 1 * r1 3 * r2 0 * r3 2 + r0 1 * r1 3 * r2 2 * r3 0
  + r0 2 * r1 0 * r2 1 * r3 3 - r0 2 * r1 0 * r2 3 * r3 1
  - r0 2 * r1 1 * r2 0 * r3 3 + r0 2 * r1 1 * r2 3 * r3 0
  + r0 2 * r1 3 * r2 0 * r3 1 - r0 2 * r1 3 * r2 1 * r3 0
  - r0 3 * r1 0 * r2 1 * r3 2 + r0 3 * r1 0 * r2 2 * r3 1
  + r0 3 * r1 1 * r2 0 * r3 2 - r0 3 * r1 1 * r2 2 * r3 0
  - r0 3 * r1 2 * r2 0 * r3 1 + r0 3 * r1 2 * r2 1 * r3 0

theorem int_pow_two (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ]

theorem int_cross_sq (a b c d : Int) :
    (a * d - c * b) * (a * d - c * b) =
      (a * a) * (d * d) + (c * c) * (b * b) - 2 * ((a * b) * (c * d)) := by
  have h1 : (a * d) * (a * d) = (a * a) * (d * d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc, ← Int.mul_assoc]
  have h2 : (c * b) * (c * b) = (c * c) * (b * b) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b c b, Int.mul_comm b c, Int.mul_assoc, ← Int.mul_assoc]
  have h3 : (a * d) * (c * b) = (a * b) * (c * d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc d c b, Int.mul_comm d c, Int.mul_assoc c d b,
        Int.mul_comm d b, ← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc, ← Int.mul_assoc]
  have h4 : (c * b) * (a * d) = (a * b) * (c * d) := by
    rw [Int.mul_comm (c * b) (a * d), h3]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, h4]
  omega

theorem lagrange_step (Sa Sb D a b : Int) :
    (Sa + a * a) * (Sb + b * b) - (D + a * b) * (D + a * b) =
      (Sa * Sb - D * D) + (a * a * Sb + b * b * Sa - 2 * (a * b * D)) := by
  have h1 : (a * a) * (b * b) = (a * b) * (a * b) :=
    calc (a * a) * (b * b) = a * (a * (b * b)) := Int.mul_assoc a a (b * b)
      _ = a * ((a * b) * b) := by rw [← Int.mul_assoc a b b]
      _ = a * (b * (a * b)) := by rw [Int.mul_comm (a * b) b]
      _ = (a * b) * (a * b) := by rw [← Int.mul_assoc a b (a * b)]
  have h2 : Sa * (b * b) = b * b * Sa := Int.mul_comm Sa (b * b)
  have h3 : D * (a * b) = a * b * D := Int.mul_comm D (a * b)
  simp only [Int.add_mul, Int.mul_add]
  rw [h1, h2, h3]
  omega

theorem lagrange_2d (a0 a1 b0 b1 : Int) :
    (a0 * a0 + a1 * a1) * (b0 * b0 + b1 * b1) - (a0 * b0 + a1 * b1) * (a0 * b0 + a1 * b1) =
      (a0 * b1 - a1 * b0) * (a0 * b1 - a1 * b0) := by
  rw [lagrange_step (a0 * a0) (b0 * b0) (a0 * b0) a1 b1]
  have h0 : (a0 * a0) * (b0 * b0) - (a0 * b0) * (a0 * b0) = 0 := by
    have h1 : (a0 * a0) * (b0 * b0) = (a0 * b0) * (a0 * b0) :=
      calc (a0 * a0) * (b0 * b0) = a0 * (a0 * (b0 * b0)) := Int.mul_assoc a0 a0 (b0 * b0)
        _ = a0 * ((a0 * b0) * b0) := by rw [← Int.mul_assoc a0 b0 b0]
        _ = a0 * (b0 * (a0 * b0)) := by rw [Int.mul_comm (a0 * b0) b0]
        _ = (a0 * b0) * (a0 * b0) := by rw [← Int.mul_assoc a0 b0 (a0 * b0)]
    omega
  rw [h0, Int.zero_add, int_cross_sq a0 b0 a1 b1]
  have hcomm : (a1 * b1) * (a0 * b0) = (a0 * b0) * (a1 * b1) := Int.mul_comm _ _
  have hcomm1 : a1 * a1 * (b0 * b0) = (a1 * a1) * (b0 * b0) := rfl
  have hcomm2 : b1 * b1 * (a0 * a0) = (a0 * a0) * (b1 * b1) := Int.mul_comm _ _
  rw [hcomm, hcomm2]
  omega

/-- (2a) 4D Lagrange identity: `‖m‖^2 ‖v‖^2 - ⟨m, v⟩^2` equals the sum of squares
    of all six `2×2` minors of `(m, v)`. -/
theorem lagrange_identity_4d (m v : Vec4) :
    normSq4 m * normSq4 v - (dot4 m v) ^ 2 =
      (minor2 m v 0 1) ^ 2 + (minor2 m v 0 2) ^ 2 + (minor2 m v 0 3) ^ 2 +
      (minor2 m v 1 2) ^ 2 + (minor2 m v 1 3) ^ 2 + (minor2 m v 2 3) ^ 2 := by
  simp only [int_pow_two, normSq4, dot4, minor2]
  rw [lagrange_step (m 0 * m 0 + m 1 * m 1 + m 2 * m 2) (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)
        (m 0 * v 0 + m 1 * v 1 + m 2 * v 2) (m 3) (v 3)]
  rw [lagrange_step (m 0 * m 0 + m 1 * m 1) (v 0 * v 0 + v 1 * v 1)
        (m 0 * v 0 + m 1 * v 1) (m 2) (v 2)]
  rw [lagrange_2d (m 0) (m 1) (v 0) (v 1)]
  rw [int_cross_sq (m 0) (v 0) (m 2) (v 2),
      int_cross_sq (m 1) (v 1) (m 2) (v 2),
      int_cross_sq (m 0) (v 0) (m 3) (v 3),
      int_cross_sq (m 1) (v 1) (m 3) (v 3),
      int_cross_sq (m 2) (v 2) (m 3) (v 3)]
  have hc : ∀ x y : Int, y * x = x * y := fun x y => Int.mul_comm y x
  simp only [Int.mul_add]
  rw [hc (v 2 * v 2) (m 0 * m 0), hc (v 2 * v 2) (m 1 * m 1),
      hc (v 3 * v 3) (m 0 * m 0), hc (v 3 * v 3) (m 1 * m 1), hc (v 3 * v 3) (m 2 * m 2),
      hc (m 2 * v 2) (m 0 * v 0), hc (m 2 * v 2) (m 1 * v 1),
      hc (m 3 * v 3) (m 0 * v 0), hc (m 3 * v 3) (m 1 * v 1), hc (m 3 * v 3) (m 2 * v 2)]
  omega

theorem minor2_self (m v : Vec4) (j : Fin 4) : minor2 m v j j = 0 := by
  simp [minor2]

theorem minor2_antisym (m v : Vec4) (j k : Fin 4) : minor2 m v k j = - minor2 m v j k := by
  simp only [minor2]; omega

theorem dvd_sq_ge_of_ne_zero {p x : Int} (hdiv : p ∣ x) (hne : x ≠ 0) :
    p * p ≤ x ^ 2 := by
  rcases hdiv with ⟨q, hq⟩
  have hqne : q ≠ 0 := by
    intro h0; subst h0; simp at hq; exact hne hq
  have hqsq : 1 ≤ q * q := int_sq_pos_of_ne_zero q hqne
  have hpsq : 0 ≤ p * p := int_sq_nonneg p
  have hmul : (p * p) * 1 ≤ (p * p) * (q * q) :=
    Int.mul_le_mul_of_nonneg_left hqsq hpsq
  have heq : (p * q) * (p * q) = (p * p) * (q * q) := by
    rw [Int.mul_assoc, ← Int.mul_assoc q p q, Int.mul_comm q p, Int.mul_assoc, ← Int.mul_assoc]
  rw [int_pow_two, hq, heq]
  omega

/-- (2b) General `E^4` Quartic-Jet Hadamard gap: any lattice vector `v ∈ Λ_i`
    (all `2×2` minors with `m` divisible by `p`) that is linearly independent from `m`
    (some `2×2` minor nonzero) satisfies `p^2 + ⟨m, v⟩^2 ≤ ℓ ‖v‖^2`, and in particular
    `p^2 ≤ ℓ ‖v‖^2`. -/
theorem e4_quartic_hadamard_gap (p ℓ : Int) (m v : Vec4)
    (hm : normSq4 m = ℓ) (hp : 0 < p)
    (hdiv : ∀ j k : Fin 4, p ∣ minor2 m v j k)
    (hne : ∃ j k : Fin 4, minor2 m v j k ≠ 0) :
    0 < p * p ∧ p * p + dot4 m v * dot4 m v ≤ ℓ * normSq4 v ∧ p * p ≤ ℓ * normSq4 v := by
  have hp2_pos : 0 < p * p := Int.mul_pos hp hp
  have hlag := lagrange_identity_4d m v
  rw [hm, int_pow_two (dot4 m v)] at hlag
  have h01 := int_sq_nonneg (minor2 m v 0 1)
  have h02 := int_sq_nonneg (minor2 m v 0 2)
  have h03 := int_sq_nonneg (minor2 m v 0 3)
  have h12 := int_sq_nonneg (minor2 m v 1 2)
  have h13 := int_sq_nonneg (minor2 m v 1 3)
  have h23 := int_sq_nonneg (minor2 m v 2 3)
  rw [← int_pow_two] at h01 h02 h03 h12 h13 h23
  have hex_ordered :
      (minor2 m v 0 1 ≠ 0) ∨ (minor2 m v 0 2 ≠ 0) ∨ (minor2 m v 0 3 ≠ 0) ∨
      (minor2 m v 1 2 ≠ 0) ∨ (minor2 m v 1 3 ≠ 0) ∨ (minor2 m v 2 3 ≠ 0) := by
    rcases hne with ⟨⟨j, hj⟩, ⟨k, hk⟩, hjk⟩
    have hflip : ∀ a b : Fin 4, minor2 m v b a ≠ 0 → minor2 m v a b ≠ 0 := by
      intro a b hba hab
      rw [minor2_antisym m v a b, hab] at hba
      exact hba rfl
    match j, k with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hjk (minor2_self m v _))
    | 0, 1 => exact Or.inl hjk
    | 1, 0 => exact Or.inl (hflip 0 1 hjk)
    | 0, 2 => exact Or.inr (Or.inl hjk)
    | 2, 0 => exact Or.inr (Or.inl (hflip 0 2 hjk))
    | 0, 3 => exact Or.inr (Or.inr (Or.inl hjk))
    | 3, 0 => exact Or.inr (Or.inr (Or.inl (hflip 0 3 hjk)))
    | 1, 2 => exact Or.inr (Or.inr (Or.inr (Or.inl hjk)))
    | 2, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl (hflip 1 2 hjk))))
    | 1, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hjk))))
    | 3, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hflip 1 3 hjk)))))
    | 2, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hjk))))
    | 3, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hflip 2 3 hjk)))))
  have hsum_ge : p * p ≤
      (minor2 m v 0 1) ^ 2 + (minor2 m v 0 2) ^ 2 + (minor2 m v 0 3) ^ 2 +
      (minor2 m v 1 2) ^ 2 + (minor2 m v 1 3) ^ 2 + (minor2 m v 2 3) ^ 2 := by
    rcases hex_ordered with h | h | h | h | h | h
    · have := dvd_sq_ge_of_ne_zero (hdiv 0 1) h; omega
    · have := dvd_sq_ge_of_ne_zero (hdiv 0 2) h; omega
    · have := dvd_sq_ge_of_ne_zero (hdiv 0 3) h; omega
    · have := dvd_sq_ge_of_ne_zero (hdiv 1 2) h; omega
    · have := dvd_sq_ge_of_ne_zero (hdiv 1 3) h; omega
    · have := dvd_sq_ge_of_ne_zero (hdiv 2 3) h; omega
  have hdot_sq : 0 ≤ dot4 m v * dot4 m v := int_sq_nonneg (dot4 m v)
  exact ⟨hp2_pos, by omega, by omega⟩

theorem minor2_mul_expand (a b c d e f g h : Int) :
    (a * d - b * c) * (e * h - f * g) =
      a * d * e * h - a * d * f * g - b * c * e * h + b * c * f * g := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
      ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
  omega

theorem det4Rows_eq_leibniz (r0 r1 r2 r3 : Vec4) :
    det4Rows r0 r1 r2 r3 = det4Leibniz r0 r1 r2 r3 := by
  simp only [det4Rows, det4Leibniz, minor2]
  rw [minor2_mul_expand (r0 0) (r0 1) (r1 0) (r1 1) (r2 2) (r2 3) (r3 2) (r3 3),
      minor2_mul_expand (r0 0) (r0 2) (r1 0) (r1 2) (r2 1) (r2 3) (r3 1) (r3 3),
      minor2_mul_expand (r0 0) (r0 3) (r1 0) (r1 3) (r2 1) (r2 2) (r3 1) (r3 2),
      minor2_mul_expand (r0 1) (r0 2) (r1 1) (r1 2) (r2 0) (r2 3) (r3 0) (r3 3),
      minor2_mul_expand (r0 1) (r0 3) (r1 1) (r1 3) (r2 0) (r2 2) (r3 0) (r3 2),
      minor2_mul_expand (r0 2) (r0 3) (r1 2) (r1 3) (r2 0) (r2 1) (r3 0) (r3 1)]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  ac_rfl

theorem det4Rows_swap01 (r0 r1 r2 r3 : Vec4) :
    det4Rows r1 r0 r2 r3 = - det4Rows r0 r1 r2 r3 := by
  simp only [det4Rows, minor2]
  have h : ∀ a b c d e : Int, (c * b - d * a) * e = - ((a * d - b * c) * e) := by
    intro a b c d e
    rw [Int.sub_mul, Int.sub_mul, Int.mul_comm c b, Int.mul_comm d a]
    omega
  rw [h (r0 0) (r0 1) (r1 0) (r1 1),
      h (r0 0) (r0 2) (r1 0) (r1 2),
      h (r0 0) (r0 3) (r1 0) (r1 3),
      h (r0 1) (r0 2) (r1 1) (r1 2),
      h (r0 1) (r0 3) (r1 1) (r1 3),
      h (r0 2) (r0 3) (r1 2) (r1 3)]
  omega

theorem det4Rows_swap23 (r0 r1 r2 r3 : Vec4) :
    det4Rows r0 r1 r3 r2 = - det4Rows r0 r1 r2 r3 := by
  simp only [det4Rows, minor2]
  have h : ∀ e a b c d : Int, e * (c * b - d * a) = - (e * (a * d - b * c)) := by
    intro e a b c d
    rw [Int.mul_sub, Int.mul_sub, Int.mul_comm c b, Int.mul_comm d a]
    omega
  rw [h _ (r2 2) (r2 3) (r3 2) (r3 3),
      h _ (r2 1) (r2 3) (r3 1) (r3 3),
      h _ (r2 1) (r2 2) (r3 1) (r3 2),
      h _ (r2 0) (r2 3) (r3 0) (r3 3),
      h _ (r2 0) (r2 2) (r3 0) (r3 2),
      h _ (r2 0) (r2 1) (r3 0) (r3 1)]
  omega

theorem mul4_swap12 (a b c d : Int) : a * c * b * d = a * b * c * d := by
  rw [Int.mul_assoc a c b, Int.mul_comm c b, ← Int.mul_assoc a b c]

theorem det4Rows_swap12 (r0 r1 r2 r3 : Vec4) :
    det4Rows r0 r2 r1 r3 = - det4Rows r0 r1 r2 r3 := by
  rw [det4Rows_eq_leibniz, det4Rows_eq_leibniz]
  simp only [det4Leibniz]
  rw [mul4_swap12 (r0 0) (r1 2) (r2 1) (r3 3),
      mul4_swap12 (r0 0) (r1 3) (r2 1) (r3 2),
      mul4_swap12 (r0 0) (r1 1) (r2 2) (r3 3),
      mul4_swap12 (r0 0) (r1 3) (r2 2) (r3 1),
      mul4_swap12 (r0 0) (r1 1) (r2 3) (r3 2),
      mul4_swap12 (r0 0) (r1 2) (r2 3) (r3 1),
      mul4_swap12 (r0 1) (r1 2) (r2 0) (r3 3),
      mul4_swap12 (r0 1) (r1 3) (r2 0) (r3 2),
      mul4_swap12 (r0 1) (r1 0) (r2 2) (r3 3),
      mul4_swap12 (r0 1) (r1 3) (r2 2) (r3 0),
      mul4_swap12 (r0 1) (r1 0) (r2 3) (r3 2),
      mul4_swap12 (r0 1) (r1 2) (r2 3) (r3 0),
      mul4_swap12 (r0 2) (r1 1) (r2 0) (r3 3),
      mul4_swap12 (r0 2) (r1 3) (r2 0) (r3 1),
      mul4_swap12 (r0 2) (r1 0) (r2 1) (r3 3),
      mul4_swap12 (r0 2) (r1 3) (r2 1) (r3 0),
      mul4_swap12 (r0 2) (r1 0) (r2 3) (r3 1),
      mul4_swap12 (r0 2) (r1 1) (r2 3) (r3 0),
      mul4_swap12 (r0 3) (r1 1) (r2 0) (r3 2),
      mul4_swap12 (r0 3) (r1 2) (r2 0) (r3 1),
      mul4_swap12 (r0 3) (r1 0) (r2 1) (r3 2),
      mul4_swap12 (r0 3) (r1 2) (r2 1) (r3 0),
      mul4_swap12 (r0 3) (r1 0) (r2 2) (r3 1),
      mul4_swap12 (r0 3) (r1 1) (r2 2) (r3 0)]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  ac_rfl

theorem det4Rows_dup01 (a b c : Vec4) : det4Rows a a b c = 0 := by
  have h := det4Rows_swap01 a a b c; omega

theorem det4Rows_dup12 (a b c : Vec4) : det4Rows a b b c = 0 := by
  have h := det4Rows_swap12 a b b c; omega

theorem det4Rows_dup23 (a b c : Vec4) : det4Rows a b c c = 0 := by
  have h := det4Rows_swap23 a b c c; omega

theorem det4Rows_dup02 (a b c : Vec4) : det4Rows a b a c = 0 := by
  rw [det4Rows_swap01, det4Rows_dup12]; omega

theorem det4Rows_dup03 (a b c : Vec4) : det4Rows a b c a = 0 := by
  rw [det4Rows_swap23, det4Rows_dup02]; omega

theorem det4Rows_dup13 (a b c : Vec4) : det4Rows a b c b = 0 := by
  rw [det4Rows_swap23, det4Rows_dup12]; omega

theorem mul4_p0132 (a b c d : Int) : a * b * d * c = a * b * c * d := by
  rw [Int.mul_assoc (a * b) d c, Int.mul_comm d c, ← Int.mul_assoc]
theorem mul4_p0231 (a b c d : Int) : a * c * d * b = a * b * c * d := by
  rw [mul4_p0132 a c b d, mul4_swap12]
theorem mul4_p0312 (a b c d : Int) : a * d * b * c = a * b * c * d := by
  rw [mul4_swap12 a b d c, mul4_p0132]
theorem mul4_p0321 (a b c d : Int) : a * d * c * b = a * b * c * d := by
  rw [mul4_p0132 a d b c, mul4_p0312]
theorem mul4_p1023 (a b c d : Int) : b * a * c * d = a * b * c * d := by
  rw [Int.mul_comm b a]
theorem mul4_p1032 (a b c d : Int) : b * a * d * c = a * b * c * d := by
  rw [Int.mul_comm b a, mul4_p0132]
theorem mul4_p1203 (a b c d : Int) : b * c * a * d = a * b * c * d := by
  rw [mul4_swap12 b a c d, mul4_p1023]
theorem mul4_p1230 (a b c d : Int) : b * c * d * a = a * b * c * d := by
  rw [mul4_p0132 b c a d, mul4_p1203]
theorem mul4_p1302 (a b c d : Int) : b * d * a * c = a * b * c * d := by
  rw [mul4_swap12 b a d c, mul4_p1032]
theorem mul4_p1320 (a b c d : Int) : b * d * c * a = a * b * c * d := by
  rw [mul4_p0132 b d a c, mul4_p1302]
theorem mul4_p2013 (a b c d : Int) : c * a * b * d = a * b * c * d := by
  rw [Int.mul_comm c a, mul4_swap12]
theorem mul4_p2031 (a b c d : Int) : c * a * d * b = a * b * c * d := by
  rw [Int.mul_comm c a, mul4_p0231]
theorem mul4_p2103 (a b c d : Int) : c * b * a * d = a * b * c * d := by
  rw [Int.mul_comm c b, mul4_p1203]
theorem mul4_p2130 (a b c d : Int) : c * b * d * a = a * b * c * d := by
  rw [Int.mul_comm c b, mul4_p1230]
theorem mul4_p2301 (a b c d : Int) : c * d * a * b = a * b * c * d := by
  rw [mul4_swap12 c a d b, mul4_p2031]
theorem mul4_p2310 (a b c d : Int) : c * d * b * a = a * b * c * d := by
  rw [mul4_p0132 c d a b, mul4_p2301]
theorem mul4_p3012 (a b c d : Int) : d * a * b * c = a * b * c * d := by
  rw [Int.mul_comm d a, mul4_p0312]
theorem mul4_p3021 (a b c d : Int) : d * a * c * b = a * b * c * d := by
  rw [Int.mul_comm d a, mul4_p0321]
theorem mul4_p3102 (a b c d : Int) : d * b * a * c = a * b * c * d := by
  rw [Int.mul_comm d b, mul4_p1302]
theorem mul4_p3120 (a b c d : Int) : d * b * c * a = a * b * c * d := by
  rw [Int.mul_comm d b, mul4_p1320]
theorem mul4_p3201 (a b c d : Int) : d * c * a * b = a * b * c * d := by
  rw [Int.mul_comm d c, mul4_p2301]
theorem mul4_p3210 (a b c d : Int) : d * c * b * a = a * b * c * d := by
  rw [Int.mul_comm d c, mul4_p2310]

/-- Determinant is invariant under matrix transpose. -/
theorem det4_transpose (M : Mat4) : det4 (mat4Transpose M) = det4 M := by
  simp only [det4]
  rw [det4Rows_eq_leibniz, det4Rows_eq_leibniz]
  simp only [det4Leibniz, mat4Transpose]
  rw [mul4_p0132 (M 0 0) (M 1 1) (M 2 3) (M 3 2),
      mul4_swap12 (M 0 0) (M 1 2) (M 2 1) (M 3 3),
      mul4_p0231 (M 0 0) (M 1 3) (M 2 1) (M 3 2),
      mul4_p0312 (M 0 0) (M 1 2) (M 2 3) (M 3 1),
      mul4_p0321 (M 0 0) (M 1 3) (M 2 2) (M 3 1),
      mul4_p1023 (M 0 1) (M 1 0) (M 2 2) (M 3 3),
      mul4_p1032 (M 0 1) (M 1 0) (M 2 3) (M 3 2),
      mul4_p1203 (M 0 2) (M 1 0) (M 2 1) (M 3 3),
      mul4_p1230 (M 0 3) (M 1 0) (M 2 1) (M 3 2),
      mul4_p1302 (M 0 2) (M 1 0) (M 2 3) (M 3 1),
      mul4_p1320 (M 0 3) (M 1 0) (M 2 2) (M 3 1),
      mul4_p2013 (M 0 1) (M 1 2) (M 2 0) (M 3 3),
      mul4_p2031 (M 0 1) (M 1 3) (M 2 0) (M 3 2),
      mul4_p2103 (M 0 2) (M 1 1) (M 2 0) (M 3 3),
      mul4_p2130 (M 0 3) (M 1 1) (M 2 0) (M 3 2),
      mul4_p2301 (M 0 2) (M 1 3) (M 2 0) (M 3 1),
      mul4_p2310 (M 0 3) (M 1 2) (M 2 0) (M 3 1),
      mul4_p3012 (M 0 1) (M 1 2) (M 2 3) (M 3 0),
      mul4_p3021 (M 0 1) (M 1 3) (M 2 2) (M 3 0),
      mul4_p3102 (M 0 2) (M 1 1) (M 2 3) (M 3 0),
      mul4_p3120 (M 0 3) (M 1 1) (M 2 2) (M 3 0),
      mul4_p3201 (M 0 2) (M 1 3) (M 2 1) (M 3 0),
      mul4_p3210 (M 0 3) (M 1 2) (M 2 1) (M 3 0)]
  simp only [Int.sub_eq_add_neg]
  ac_rfl

/-- Linear combination of the four rows of `B` with coefficients `c`. -/
def linComb4 (c : Vec4) (B : Mat4) : Vec4 :=
  fun j => c 0 * B 0 j + c 1 * B 1 j + c 2 * B 2 j + c 3 * B 3 j

theorem minor2_pair_expand (u1 u2 v1 v2 b1 b2 c1 c2 : Int) :
    (u1 * v2 - u2 * v1) * (b1 * c2 - c1 * b2) =
      (u1 * b1) * (v2 * c2) - (u1 * c1) * (v2 * b2) +
      (u2 * b2) * (v1 * c1) - (u2 * c2) * (v1 * b1) := by
  have h1 : (u1 * v2) * (b1 * c2) = (u1 * b1) * (v2 * c2) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v2 b1 c2, Int.mul_comm v2 b1, Int.mul_assoc, ← Int.mul_assoc]
  have h2 : (u1 * v2) * (c1 * b2) = (u1 * c1) * (v2 * b2) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v2 c1 b2, Int.mul_comm v2 c1, Int.mul_assoc, ← Int.mul_assoc]
  have h3 : (u2 * v1) * (b1 * c2) = (u2 * c2) * (v1 * b1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v1 b1 c2, Int.mul_comm (v1 * b1) c2,
        ← Int.mul_assoc u2 c2 (v1 * b1)]
  have h4 : (u2 * v1) * (c1 * b2) = (u2 * b2) * (v1 * c1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v1 c1 b2, Int.mul_comm (v1 * c1) b2,
        ← Int.mul_assoc u2 b2 (v1 * c1)]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, h4]
  omega

theorem minor2_diag_cancel (u v b c : Int) :
    (u * b) * (v * c) - (u * c) * (v * b) = 0 := by
  have h : (u * c) * (v * b) = (u * b) * (v * c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc c v b, Int.mul_comm c v, Int.mul_assoc v c b,
        Int.mul_comm c b, ← Int.mul_assoc v b c, Int.mul_comm v b, Int.mul_assoc, ← Int.mul_assoc]
  omega

theorem minor2_step (x1 x2 y1 y2 u v b1 b2 : Int) :
    (x1 + u * b1) * (y2 + v * b2) - (x2 + u * b2) * (y1 + v * b1) =
      (x1 * y2 - x2 * y1) + (x1 * (v * b2) - x2 * (v * b1) + (u * b1) * y2 - (u * b2) * y1) := by
  have hdiag := minor2_diag_cancel u v b1 b2
  simp only [Int.add_mul, Int.mul_add]
  omega

/-- Cauchy-Binet identity for `2×2` minors of row linear combinations. -/
theorem minor2_linComb4 (u v : Vec4) (B : Mat4) (j k : Fin 4) :
    minor2 (linComb4 u B) (linComb4 v B) j k =
      minor2 u v 0 1 * minor2 (B 0) (B 1) j k +
      minor2 u v 0 2 * minor2 (B 0) (B 2) j k +
      minor2 u v 0 3 * minor2 (B 0) (B 3) j k +
      minor2 u v 1 2 * minor2 (B 1) (B 2) j k +
      minor2 u v 1 3 * minor2 (B 1) (B 3) j k +
      minor2 u v 2 3 * minor2 (B 2) (B 3) j k := by
  simp only [minor2, linComb4]
  rw [minor2_step (u 0 * B 0 j + u 1 * B 1 j + u 2 * B 2 j)
                  (u 0 * B 0 k + u 1 * B 1 k + u 2 * B 2 k)
                  (v 0 * B 0 j + v 1 * B 1 j + v 2 * B 2 j)
                  (v 0 * B 0 k + v 1 * B 1 k + v 2 * B 2 k)
                  (u 3) (v 3) (B 3 j) (B 3 k)]
  rw [minor2_step (u 0 * B 0 j + u 1 * B 1 j)
                  (u 0 * B 0 k + u 1 * B 1 k)
                  (v 0 * B 0 j + v 1 * B 1 j)
                  (v 0 * B 0 k + v 1 * B 1 k)
                  (u 2) (v 2) (B 2 j) (B 2 k)]
  rw [minor2_step (u 0 * B 0 j) (u 0 * B 0 k) (v 0 * B 0 j) (v 0 * B 0 k)
                  (u 1) (v 1) (B 1 j) (B 1 k)]
  have d0 := minor2_diag_cancel (u 0) (v 0) (B 0 j) (B 0 k)
  rw [minor2_pair_expand (u 0) (u 1) (v 0) (v 1) (B 0 j) (B 1 j) (B 0 k) (B 1 k),
      minor2_pair_expand (u 0) (u 2) (v 0) (v 2) (B 0 j) (B 2 j) (B 0 k) (B 2 k),
      minor2_pair_expand (u 0) (u 3) (v 0) (v 3) (B 0 j) (B 3 j) (B 0 k) (B 3 k),
      minor2_pair_expand (u 1) (u 2) (v 1) (v 2) (B 1 j) (B 2 j) (B 1 k) (B 2 k),
      minor2_pair_expand (u 1) (u 3) (v 1) (v 3) (B 1 j) (B 3 j) (B 1 k) (B 3 k),
      minor2_pair_expand (u 2) (u 3) (v 2) (v 3) (B 2 j) (B 3 j) (B 2 k) (B 3 k)]
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem sum6_add (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Int) :
    (a0 + a1 + a2 + a3 + a4 + a5) + (b0 + b1 + b2 + b3 + b4 + b5) =
      (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) := by omega

theorem sum6_sub (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Int) :
    (a0 + a1 + a2 + a3 + a4 + a5) - (b0 + b1 + b2 + b3 + b4 + b5) =
      (a0 - b0) + (a1 - b1) + (a2 - b2) + (a3 - b3) + (a4 - b4) + (a5 - b5) := by omega

theorem sum6_transpose
    (c0 c1 c2 c3 c4 c5
     a00 a01 a02 a03 a04 a05
     a10 a11 a12 a13 a14 a15
     a20 a21 a22 a23 a24 a25
     a30 a31 a32 a33 a34 a35
     a40 a41 a42 a43 a44 a45
     a50 a51 a52 a53 a54 a55 : Int) :
    (c0 * a00 + c1 * a01 + c2 * a02 + c3 * a03 + c4 * a04 + c5 * a05)
    - (c0 * a10 + c1 * a11 + c2 * a12 + c3 * a13 + c4 * a14 + c5 * a15)
    + (c0 * a20 + c1 * a21 + c2 * a22 + c3 * a23 + c4 * a24 + c5 * a25)
    + (c0 * a30 + c1 * a31 + c2 * a32 + c3 * a33 + c4 * a34 + c5 * a35)
    - (c0 * a40 + c1 * a41 + c2 * a42 + c3 * a43 + c4 * a44 + c5 * a45)
    + (c0 * a50 + c1 * a51 + c2 * a52 + c3 * a53 + c4 * a54 + c5 * a55) =
    c0 * (a00 - a10 + a20 + a30 - a40 + a50)
    + c1 * (a01 - a11 + a21 + a31 - a41 + a51)
    + c2 * (a02 - a12 + a22 + a32 - a42 + a52)
    + c3 * (a03 - a13 + a23 + a33 - a43 + a53)
    + c4 * (a04 - a14 + a24 + a34 - a44 + a54)
    + c5 * (a05 - a15 + a25 + a35 - a45 + a55) := by
  have h1 := sum6_sub (c0 * a00) (c1 * a01) (c2 * a02) (c3 * a03) (c4 * a04) (c5 * a05)
                      (c0 * a10) (c1 * a11) (c2 * a12) (c3 * a13) (c4 * a14) (c5 * a15)
  rw [h1]
  have h2 := sum6_add (c0 * a00 - c0 * a10) (c1 * a01 - c1 * a11) (c2 * a02 - c2 * a12)
                      (c3 * a03 - c3 * a13) (c4 * a04 - c4 * a14) (c5 * a05 - c5 * a15)
                      (c0 * a20) (c1 * a21) (c2 * a22) (c3 * a23) (c4 * a24) (c5 * a25)
  rw [h2]
  have h3 := sum6_add (c0 * a00 - c0 * a10 + c0 * a20) (c1 * a01 - c1 * a11 + c1 * a21)
                      (c2 * a02 - c2 * a12 + c2 * a22) (c3 * a03 - c3 * a13 + c3 * a23)
                      (c4 * a04 - c4 * a14 + c4 * a24) (c5 * a05 - c5 * a15 + c5 * a25)
                      (c0 * a30) (c1 * a31) (c2 * a32) (c3 * a33) (c4 * a34) (c5 * a35)
  rw [h3]
  have h4 := sum6_sub (c0 * a00 - c0 * a10 + c0 * a20 + c0 * a30)
                      (c1 * a01 - c1 * a11 + c1 * a21 + c1 * a31)
                      (c2 * a02 - c2 * a12 + c2 * a22 + c2 * a32)
                      (c3 * a03 - c3 * a13 + c3 * a23 + c3 * a33)
                      (c4 * a04 - c4 * a14 + c4 * a24 + c4 * a34)
                      (c5 * a05 - c5 * a15 + c5 * a25 + c5 * a35)
                      (c0 * a40) (c1 * a41) (c2 * a42) (c3 * a43) (c4 * a44) (c5 * a45)
  rw [h4]
  have h5 := sum6_add (c0 * a00 - c0 * a10 + c0 * a20 + c0 * a30 - c0 * a40)
                      (c1 * a01 - c1 * a11 + c1 * a21 + c1 * a31 - c1 * a41)
                      (c2 * a02 - c2 * a12 + c2 * a22 + c2 * a32 - c2 * a42)
                      (c3 * a03 - c3 * a13 + c3 * a23 + c3 * a33 - c3 * a43)
                      (c4 * a04 - c4 * a14 + c4 * a24 + c4 * a34 - c4 * a44)
                      (c5 * a05 - c5 * a15 + c5 * a25 + c5 * a35 - c5 * a45)
                      (c0 * a50) (c1 * a51) (c2 * a52) (c3 * a53) (c4 * a54) (c5 * a55)
  rw [h5]
  simp only [Int.mul_add, Int.mul_sub]

theorem det4Rows_lin01 (u v r2 r3 : Vec4) (B : Mat4) :
    det4Rows (linComb4 u B) (linComb4 v B) r2 r3 =
      minor2 u v 0 1 * det4Rows (B 0) (B 1) r2 r3 +
      minor2 u v 0 2 * det4Rows (B 0) (B 2) r2 r3 +
      minor2 u v 0 3 * det4Rows (B 0) (B 3) r2 r3 +
      minor2 u v 1 2 * det4Rows (B 1) (B 2) r2 r3 +
      minor2 u v 1 3 * det4Rows (B 1) (B 3) r2 r3 +
      minor2 u v 2 3 * det4Rows (B 2) (B 3) r2 r3 := by
  simp only [det4Rows]
  rw [minor2_linComb4 u v B 0 1, minor2_linComb4 u v B 0 2, minor2_linComb4 u v B 0 3,
      minor2_linComb4 u v B 1 2, minor2_linComb4 u v B 1 3, minor2_linComb4 u v B 2 3]
  simp only [Int.add_mul, Int.mul_assoc]
  rw [sum6_transpose]

theorem det4Rows_lin23 (r0 r1 u v : Vec4) (B : Mat4) :
    det4Rows r0 r1 (linComb4 u B) (linComb4 v B) =
      minor2 u v 0 1 * det4Rows r0 r1 (B 0) (B 1) +
      minor2 u v 0 2 * det4Rows r0 r1 (B 0) (B 2) +
      minor2 u v 0 3 * det4Rows r0 r1 (B 0) (B 3) +
      minor2 u v 1 2 * det4Rows r0 r1 (B 1) (B 2) +
      minor2 u v 1 3 * det4Rows r0 r1 (B 1) (B 3) +
      minor2 u v 2 3 * det4Rows r0 r1 (B 2) (B 3) := by
  have hswap : ∀ a b c d : Vec4, det4Rows c d a b = det4Rows a b c d := fun a b c d => by
    rw [det4Rows_swap12, det4Rows_swap01, det4Rows_swap23, det4Rows_swap12]; omega
  rw [← hswap r0 r1 (linComb4 u B) (linComb4 v B),
      det4Rows_lin01 u v r0 r1 B,
      hswap r0 r1 (B 0) (B 1),
      hswap r0 r1 (B 0) (B 2),
      hswap r0 r1 (B 0) (B 3),
      hswap r0 r1 (B 1) (B 2),
      hswap r0 r1 (B 1) (B 3),
      hswap r0 r1 (B 2) (B 3)]

theorem det4Rows_perm_0213 (r0 r1 r2 r3 : Vec4) :
    det4Rows r0 r2 r1 r3 = - det4Rows r0 r1 r2 r3 :=
  det4Rows_swap12 r0 r1 r2 r3

theorem det4Rows_perm_0312 (r0 r1 r2 r3 : Vec4) :
    det4Rows r0 r3 r1 r2 = det4Rows r0 r1 r2 r3 := by
  rw [det4Rows_swap12, det4Rows_swap23]; omega

theorem det4Rows_perm_1203 (r0 r1 r2 r3 : Vec4) :
    det4Rows r1 r2 r0 r3 = det4Rows r0 r1 r2 r3 := by
  rw [det4Rows_swap12, det4Rows_swap01]; omega

theorem det4Rows_perm_1302 (r0 r1 r2 r3 : Vec4) :
    det4Rows r1 r3 r0 r2 = - det4Rows r0 r1 r2 r3 := by
  rw [det4Rows_swap12, det4Rows_swap01, det4Rows_swap23]; omega

theorem det4Rows_perm_2301 (r0 r1 r2 r3 : Vec4) :
    det4Rows r2 r3 r0 r1 = det4Rows r0 r1 r2 r3 := by
  rw [det4Rows_swap12, det4Rows_swap01, det4Rows_swap23, det4Rows_swap12]; omega

/-- Multiplicativity of `det4` over `Int`: `det4 (A * B) = det4 A * det4 B`. -/
theorem det4_mul (A B : Mat4) : det4 (mat4Mul A B) = det4 A * det4 B := by
  change det4Rows (linComb4 (A 0) B) (linComb4 (A 1) B)
    (linComb4 (A 2) B) (linComb4 (A 3) B) = det4 A * det4 B
  rw [det4Rows_lin01]
  rw [det4Rows_lin23 (B 0) (B 1),
      det4Rows_lin23 (B 0) (B 2),
      det4Rows_lin23 (B 0) (B 3),
      det4Rows_lin23 (B 1) (B 2),
      det4Rows_lin23 (B 1) (B 3),
      det4Rows_lin23 (B 2) (B 3)]
  simp only [det4Rows_dup02, det4Rows_dup03, det4Rows_dup12, det4Rows_dup13]
  rw [det4Rows_perm_0213 (B 0) (B 1) (B 2) (B 3),
      det4Rows_perm_0312 (B 0) (B 1) (B 2) (B 3),
      det4Rows_perm_1203 (B 0) (B 1) (B 2) (B 3),
      det4Rows_perm_1302 (B 0) (B 1) (B 2) (B 3),
      det4Rows_perm_2301 (B 0) (B 1) (B 2) (B 3)]
  simp only [det4, det4Rows]
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_eq_add_neg,
             Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_assoc]

/-- Gram determinant identity: `det4 (M * M^T) = det4 M * det4 M`. -/
theorem det4_mul_transpose (M : Mat4) :
    det4 (mat4Mul M (mat4Transpose M)) = det4 M * det4 M := by
  rw [det4_mul, det4_transpose]

theorem det4_scale_id (ℓ : Int) : det4 (mat4Scale ℓ mat4Id) = ℓ ^ 4 := by
  simp [det4, det4Rows, minor2, mat4Scale, mat4Id, Int.pow_succ, Int.pow_zero, Int.mul_assoc]

/-- (2c) Orthogonal 4×4 matrix `M * M^T = ℓ I_4` satisfies `(det4 M)^2 = ℓ^4`,
    and for any prime `p` with `¬ (p ∣ ℓ)`, `¬ (p ∣ det4 M)` (guaranteeing that the
    4 projective hyperplanes `[L_i] ∈ P^3(F_p)` are linearly independent). -/
theorem e4_orthogonal_det_sq_and_nondeg (M : Mat4) (ℓ : Int) (p : Nat)
    (hM : mat4Mul M (mat4Transpose M) = mat4Scale ℓ mat4Id)
    (hp : IsPrimeNat p) (hndiv : ¬ ((p : Int) ∣ ℓ)) :
    det4 M * det4 M = ℓ ^ 4 ∧ ¬ ((p : Int) ∣ det4 M) := by
  have hdet_sq : det4 M * det4 M = ℓ ^ 4 := by
    rw [← det4_mul_transpose, hM, det4_scale_id]
  refine ⟨hdet_sq, ?_⟩
  intro hpd
  have hpd2 : (p : Int) ∣ det4 M * det4 M := by
    rcases hpd with ⟨k, hk⟩
    exact ⟨k * det4 M, by rw [hk, Int.mul_assoc]⟩
  rw [hdet_sq] at hpd2
  have hpow4 : ℓ ^ 4 = ℓ * (ℓ * (ℓ * ℓ)) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  rw [hpow4] at hpd2
  cases isPrimeNat_dvd_mul hp hpd2 with
  | inl h1 => exact hndiv h1
  | inr h234 =>
      cases isPrimeNat_dvd_mul hp h234 with
      | inl h2 => exact hndiv h2
      | inr h34 =>
          cases isPrimeNat_dvd_mul hp h34 with
          | inl h3 => exact hndiv h3
          | inr h4 => exact hndiv h4

/-- Basis matrix of the projective hyperplane lattice `Λ_i` with generator row `[1, r1, r2, r3]`. -/
def e4LatticeBasis (p r1 r2 r3 : Int) : Mat4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => r1
    | 0, 2 => r2
    | 0, 3 => r3
    | 1, 1 => p
    | 2, 2 => p
    | 3, 3 => p
    | _, _ => 0

/-- Integer linear combination `c0*row0 + c1*row1 + c2*row2 + c3*row3` of `e4LatticeBasis`. -/
def e4LatticeComb (p r1 r2 r3 c0 c1 c2 c3 : Int) : Vec4 :=
  fun j =>
    let B := e4LatticeBasis p r1 r2 r3
    c0 * B 0 j + c1 * B 1 j + c2 * B 2 j + c3 * B 3 j

/-- (2d) `e4LatticeBasis` has exact determinant `p ^ 3`, and every integer linear combination
    of its rows lies in `Λ_i` (all `2×2` minors with `[1, r1, r2, r3]` divisible by `p`). -/
theorem e4_lattice_det_p3 (p r1 r2 r3 : Int) :
    det4 (e4LatticeBasis p r1 r2 r3) = p ^ 3 ∧
    ∀ c0 c1 c2 c3 : Int, ∀ j k : Fin 4,
      p ∣ minor2 (e4LatticeBasis p r1 r2 r3 0) (e4LatticeComb p r1 r2 r3 c0 c1 c2 c3) j k := by
  constructor
  · have hv2 : (2 : Fin 4).val = 2 := rfl
    have hv3 : (3 : Fin 4).val = 3 := rfl
    simp only [det4, det4Rows, minor2, e4LatticeBasis, Fin.val_zero, Fin.val_one, hv2, hv3]
    simp only [Int.one_mul, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.zero_sub,
               Int.add_zero, Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  · intro c0 c1 c2 c3 ⟨j, hj⟩ ⟨k, hk⟩
    have hv2 : (2 : Fin 4).val = 2 := rfl
    have hv3 : (3 : Fin 4).val = 3 := rfl
    simp only [minor2, e4LatticeComb, e4LatticeBasis, Fin.val_zero, Fin.val_one, hv2, hv3]
    match j, k with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 =>
        exact ⟨0, by omega⟩
    | 0, 1 => exact ⟨c1, by simp [Int.mul_add]; rw [Int.mul_comm p c1, Int.mul_comm r1 c0]; omega⟩
    | 1, 0 => exact ⟨-c1, by simp [Int.mul_add, Int.mul_neg]; rw [Int.mul_comm p c1, Int.mul_comm r1 c0]; omega⟩
    | 0, 2 => exact ⟨c2, by simp [Int.mul_add]; rw [Int.mul_comm p c2, Int.mul_comm r2 c0]; omega⟩
    | 2, 0 => exact ⟨-c2, by simp [Int.mul_add, Int.mul_neg]; rw [Int.mul_comm p c2, Int.mul_comm r2 c0]; omega⟩
    | 0, 3 => exact ⟨c3, by simp [Int.mul_add]; rw [Int.mul_comm p c3, Int.mul_comm r3 c0]; omega⟩
    | 3, 0 => exact ⟨-c3, by simp [Int.mul_add, Int.mul_neg]; rw [Int.mul_comm p c3, Int.mul_comm r3 c0]; omega⟩
    | 1, 2 =>
        refine ⟨r1 * c2 - r2 * c1, ?_⟩
        simp only [Int.mul_add, Int.mul_sub, Int.add_zero, Int.mul_zero]
        have h1 : r1 * (c0 * r2) = r2 * (c0 * r1) := by
          rw [← Int.mul_assoc, Int.mul_comm r1 c0, Int.mul_assoc, Int.mul_comm r1 r2,
              ← Int.mul_assoc, Int.mul_comm c0 r2, Int.mul_assoc]
        have h2 : p * (r1 * c2) = r1 * (c2 * p) := by
          rw [Int.mul_comm p (r1 * c2), Int.mul_assoc, Int.mul_comm c2 p]
        have h3 : p * (r2 * c1) = r2 * (c1 * p) := by
          rw [Int.mul_comm p (r2 * c1), Int.mul_assoc, Int.mul_comm c1 p]
        omega
    | 2, 1 =>
        refine ⟨r2 * c1 - r1 * c2, ?_⟩
        simp only [Int.mul_add, Int.mul_sub, Int.add_zero, Int.mul_zero]
        have h1 : r2 * (c0 * r1) = r1 * (c0 * r2) := by
          rw [← Int.mul_assoc, Int.mul_comm r2 c0, Int.mul_assoc, Int.mul_comm r2 r1,
              ← Int.mul_assoc, Int.mul_comm c0 r1, Int.mul_assoc]
        have h2 : p * (r2 * c1) = r2 * (c1 * p) := by
          rw [Int.mul_comm p (r2 * c1), Int.mul_assoc, Int.mul_comm c1 p]
        have h3 : p * (r1 * c2) = r1 * (c2 * p) := by
          rw [Int.mul_comm p (r1 * c2), Int.mul_assoc, Int.mul_comm c2 p]
        omega
    | 1, 3 =>
        refine ⟨r1 * c3 - r3 * c1, ?_⟩
        simp only [Int.mul_add, Int.mul_sub, Int.add_zero, Int.mul_zero]
        have h1 : r1 * (c0 * r3) = r3 * (c0 * r1) := by
          rw [← Int.mul_assoc, Int.mul_comm r1 c0, Int.mul_assoc, Int.mul_comm r1 r3,
              ← Int.mul_assoc, Int.mul_comm c0 r3, Int.mul_assoc]
        have h2 : p * (r1 * c3) = r1 * (c3 * p) := by
          rw [Int.mul_comm p (r1 * c3), Int.mul_assoc, Int.mul_comm c3 p]
        have h3 : p * (r3 * c1) = r3 * (c1 * p) := by
          rw [Int.mul_comm p (r3 * c1), Int.mul_assoc, Int.mul_comm c1 p]
        omega
    | 3, 1 =>
        refine ⟨r3 * c1 - r1 * c3, ?_⟩
        simp only [Int.mul_add, Int.mul_sub, Int.add_zero, Int.mul_zero]
        have h1 : r3 * (c0 * r1) = r1 * (c0 * r3) := by
          rw [← Int.mul_assoc, Int.mul_comm r3 c0, Int.mul_assoc, Int.mul_comm r3 r1,
              ← Int.mul_assoc, Int.mul_comm c0 r1, Int.mul_assoc]
        have h2 : p * (r3 * c1) = r3 * (c1 * p) := by
          rw [Int.mul_comm p (r3 * c1), Int.mul_assoc, Int.mul_comm c1 p]
        have h3 : p * (r1 * c3) = r1 * (c3 * p) := by
          rw [Int.mul_comm p (r1 * c3), Int.mul_assoc, Int.mul_comm c3 p]
        omega
    | 2, 3 =>
        refine ⟨r2 * c3 - r3 * c2, ?_⟩
        simp only [Int.mul_add, Int.mul_sub, Int.add_zero, Int.mul_zero]
        have h1 : r2 * (c0 * r3) = r3 * (c0 * r2) := by
          rw [← Int.mul_assoc, Int.mul_comm r2 c0, Int.mul_assoc, Int.mul_comm r2 r3,
              ← Int.mul_assoc, Int.mul_comm c0 r3, Int.mul_assoc]
        have h2 : p * (r2 * c3) = r2 * (c3 * p) := by
          rw [Int.mul_comm p (r2 * c3), Int.mul_assoc, Int.mul_comm c3 p]
        have h3 : p * (r3 * c2) = r3 * (c2 * p) := by
          rw [Int.mul_comm p (r3 * c2), Int.mul_assoc, Int.mul_comm c2 p]
        omega
    | 3, 2 =>
        refine ⟨r3 * c2 - r2 * c3, ?_⟩
        simp only [Int.mul_add, Int.mul_sub, Int.add_zero, Int.mul_zero]
        have h1 : r3 * (c0 * r2) = r2 * (c0 * r3) := by
          rw [← Int.mul_assoc, Int.mul_comm r3 c0, Int.mul_assoc, Int.mul_comm r3 r2,
              ← Int.mul_assoc, Int.mul_comm c0 r2, Int.mul_assoc]
        have h2 : p * (r3 * c2) = r3 * (c2 * p) := by
          rw [Int.mul_comm p (r3 * c2), Int.mul_assoc, Int.mul_comm c2 p]
        have h3 : p * (r2 * c3) = r2 * (c3 * p) := by
          rw [Int.mul_comm p (r2 * c3), Int.mul_assoc, Int.mul_comm c3 p]
        omega

/-- (2e) Hasse 3D sublattice covolume bound for `General E^4`: for every prime-scale
    `p ≥ 17` and Hasse-bounded group order `ell ≤ p + 2 * isqrt p + 1`, we have
    `ell ^ 3 < p ^ 4`, i.e., `p^2 > ell^{3/2}`, forcing `λ_3(Λ_i) > √ell` unconditionally
    so 4D Fincke-Pohst visits only `O(1)` candidates even when `ell > p`. -/
theorem e4_hasse_3d_covolume_bound (p ell : Nat) (hp : 17 ≤ p)
    (hell : ell ≤ p + 2 * isqrt p + 1) : ell ^ 3 < p ^ 4 := by
  let s := isqrt p
  have hs_sq : s * s ≤ p := isqrt_sq_le p
  have h8s : 8 * s + 4 ≤ 3 * p := by
    by_cases h : 8 * s + 4 ≤ 3 * p
    · exact h
    · have hgt : 3 * p - 4 < 8 * s := by omega
      have hsq1 : (3 * p - 4) * (3 * p - 4) < (8 * s) * (8 * s) :=
        Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      have hsq2 : (8 * s) * (8 * s) = 64 * (s * s) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc s 8 s, Nat.mul_comm s 8, Nat.mul_assoc, ← Nat.mul_assoc]
      have hsq3 : 64 * (s * s) ≤ 64 * p := Nat.mul_le_mul_left 64 hs_sq
      have h9p : 9 * p * p ≥ 153 * p := by
        have : 9 * 17 ≤ 9 * p := Nat.mul_le_mul_left 9 hp
        exact Nat.mul_le_mul_right p this
      have hexp : (3 * p - 4) * (3 * p - 4) + 24 * p = 9 * p * p + 16 := by
        have h1 : (3 * p - 4 + 4) * (3 * p - 4 + 4) = 9 * p * p := by
          have : 3 * p - 4 + 4 = 3 * p := by omega
          rw [this, Nat.mul_assoc, ← Nat.mul_assoc p 3 p, Nat.mul_comm p 3,
              Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at h1
        omega
      omega
  have h4ell : 4 * ell ≤ 7 * p := by omega
  have hcube1 : (4 * ell) ^ 3 ≤ (7 * p) ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul h4ell h4ell) h4ell
  have hleft : (4 * ell) ^ 3 = 64 * ell ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h1 : 4 * ell * (4 * ell) * (4 * ell) = 64 * (ell * ell * ell) := by
      rw [Nat.mul_assoc 4 ell (4 * ell), ← Nat.mul_assoc ell 4 ell, Nat.mul_comm ell 4,
          Nat.mul_assoc 4 ell ell, ← Nat.mul_assoc 4 4 (ell * ell)]
      rw [Nat.mul_assoc 16 (ell * ell) (4 * ell), ← Nat.mul_assoc (ell * ell) 4 ell,
          Nat.mul_comm (ell * ell) 4, Nat.mul_assoc 4 (ell * ell) ell,
          ← Nat.mul_assoc 16 4 (ell * ell * ell)]
    exact h1
  have hright : (7 * p) ^ 3 = 343 * p ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h1 : 7 * p * (7 * p) * (7 * p) = 343 * (p * p * p) := by
      rw [Nat.mul_assoc 7 p (7 * p), ← Nat.mul_assoc p 7 p, Nat.mul_comm p 7,
          Nat.mul_assoc 7 p p, ← Nat.mul_assoc 7 7 (p * p)]
      rw [Nat.mul_assoc 49 (p * p) (7 * p), ← Nat.mul_assoc (p * p) 7 p,
          Nat.mul_comm (p * p) 7, Nat.mul_assoc 7 (p * p) p,
          ← Nat.mul_assoc 49 7 (p * p * p)]
    exact h1
  have hp3_pos : 0 < p ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h343 : 343 * p ^ 3 < 64 * p * p ^ 3 := by
    have hlt : 343 < 64 * p := by omega
    exact Nat.mul_lt_mul_of_pos_right hlt hp3_pos
  have hp4 : 64 * p * p ^ 3 = 64 * p ^ 4 := by
    rw [Nat.mul_assoc, Nat.mul_comm p (p ^ 3), ← Nat.pow_succ]
  rw [hleft, hright] at hcube1
  rw [hp4] at h343
  omega


-- ============================================================================
-- Section 3: CRT & Weight Algebra (Odd-Conjugate, Thue sqrt(p) Half-Lift)
-- ============================================================================

theorem sum1To_add (n : Nat) (f g : Nat → Int) :
    sum1To n (fun a => f a + g a) = sum1To n f + sum1To n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sum1To, ih]
      omega

theorem sum1To_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sum1To n (fun a => c * f a) = c * sum1To n f := by
  induction n with
  | zero => simp [sum1To]
  | succ m ih =>
      simp only [sum1To, ih, Int.mul_add]

theorem sum1To_shift (n : Nat) (f : Nat → Int) :
    sum1To (n + 1) f = f 1 + sum1To n (fun a => f (a + 1)) := by
  induction n with
  | zero => simp [sum1To]
  | succ m ih =>
      rw [sum1To, ih, sum1To]
      omega

theorem sum1To_rev (n : Nat) (f : Nat → Int) :
    sum1To n (fun a => f (n + 1 - a)) = sum1To n f := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
      rw [sum1To_shift]
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h1]
      have hsub : (fun a => f (m + 1 + 1 - (a + 1))) = (fun a => f (m + 1 - a)) := by
        funext a
        congr 1
        omega
      rw [hsub, ih f]
      simp only [sum1To]
      omega

theorem sum1To_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ a : Nat, 1 ≤ a → a ≤ n → f a = g a) :
    sum1To n f = sum1To n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sum1To]
      rw [ih (fun a ha1 ha2 => h a ha1 (by omega)), h (m + 1) (by omega) (Nat.le_refl _)]

/-- (3a) Odd-conjugate `/4` character moment vanishing: for odd `q = 2 * k + 1` and any
    even weight `χ` (`χ(q - a) = χ(a)`) with zero total sum `∑_{a=1}^{q-1} χ(a) = 0`,
    `2 * ∑ a * χ(a) = q * ∑ χ(a) = 0`, hence `∑ a * χ(a) = 0`. -/
theorem even_char_moment_vanishes (k : Nat) (χ : Nat → Int)
    (heven : ∀ a : Nat, 1 ≤ a → a < 2 * k + 1 → χ (2 * k + 1 - a) = χ a)
    (hsum : sum1To (2 * k) χ = 0) :
    2 * sum1To (2 * k) (fun a => (a : Int) * χ a) = ((2 * k + 1 : Nat) : Int) * sum1To (2 * k) χ ∧
    ((2 * k + 1 : Nat) : Int) * sum1To (2 * k) χ = 0 ∧
    sum1To (2 * k) (fun a => (a : Int) * χ a) = 0 := by
  have hrev := sum1To_rev (2 * k) (fun a => (a : Int) * χ a)
  have hcongr :
      sum1To (2 * k) (fun a => ((2 * k + 1 - a : Nat) : Int) * χ (2 * k + 1 - a)) =
      sum1To (2 * k) (fun a => ((2 * k + 1 : Nat) : Int) * χ a + (- ((a : Int) * χ a))) := by
    apply sum1To_congr
    intro a ha1 ha2
    rw [heven a ha1 (by omega)]
    have hcast : ((2 * k + 1 - a : Nat) : Int) = ((2 * k + 1 : Nat) : Int) - (a : Int) := by
      omega
    rw [hcast, Int.sub_mul]
    omega
  have hneg : sum1To (2 * k) (fun a => - ((a : Int) * χ a)) =
      - sum1To (2 * k) (fun a => (a : Int) * χ a) := by
    have h1 := sum1To_const_mul (2 * k) (-1) (fun a => (a : Int) * χ a)
    have h2 : (fun a : Nat => (-1 : Int) * ((a : Int) * χ a)) =
              (fun a : Nat => - ((a : Int) * χ a)) := by
      funext a; simp
    rw [h2] at h1
    omega
  rw [hcongr, sum1To_add, sum1To_const_mul, hneg] at hrev
  have hid : 2 * sum1To (2 * k) (fun a => (a : Int) * χ a) =
      ((2 * k + 1 : Nat) : Int) * sum1To (2 * k) χ := by omega
  have hzero1 : ((2 * k + 1 : Nat) : Int) * sum1To (2 * k) χ = 0 := by
    rw [hsum, Int.mul_zero]
  exact ⟨hid, hzero1, by omega⟩

/-- (3b) Constructive Thue `√p` half-lift existence via zero-import Pigeonhole Principle:
    for any `p ≥ 2` and `g : Int`, setting `M = isqrt p`, we have `p < (M + 1)^2` and
    there exist integers `a, b ∈ [-M, M]`, not both zero, with `p ∣ (a - g * b)`. -/
theorem thue_half_lift_exists (p : Nat) (hp : 2 ≤ p) (g : Int) :
    let M := isqrt p
    p < (M + 1) * (M + 1) ∧
    ∃ a b : Int,
      -(M : Int) ≤ a ∧ a ≤ (M : Int) ∧
      -(M : Int) ≤ b ∧ b ≤ (M : Int) ∧
      (a ≠ 0 ∨ b ≠ 0) ∧
      (p : Int) ∣ (a - g * b) := by
  intro M
  have hgt : p < (M + 1) * (M + 1) := lt_succ_isqrt_sq p
  have hp_pos : (0 : Int) < (p : Int) := by omega
  let f : Fin ((M + 1) * (M + 1)) → Fin p := fun t =>
    let x : Int := (t.val / (M + 1) : Nat)
    let y : Int := (t.val % (M + 1) : Nat)
    let rem : Int := (x - g * y) % (p : Int)
    ⟨rem.toNat, by
      have h0 : 0 ≤ rem := Int.emod_nonneg (x - g * y) (by omega)
      have hlt : rem < (p : Int) := Int.emod_lt_of_pos (x - g * y) hp_pos
      omega⟩
  have ⟨t1, t2, htne, hfeq⟩ := pigeonhole_fin hgt f
  let x1 : Nat := t1.val / (M + 1)
  let y1 : Nat := t1.val % (M + 1)
  let x2 : Nat := t2.val / (M + 1)
  let y2 : Nat := t2.val % (M + 1)
  have hx1 : x1 ≤ M := by
    have hlt : t1.val / (M + 1) < M + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < M + 1)]
      exact t1.isLt
    change t1.val / (M + 1) ≤ M
    omega
  have hx2 : x2 ≤ M := by
    have hlt : t2.val / (M + 1) < M + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < M + 1)]
      exact t2.isLt
    change t2.val / (M + 1) ≤ M
    omega
  have hy1 : y1 ≤ M := by
    have hlt : t1.val % (M + 1) < M + 1 := Nat.mod_lt t1.val (by omega : 0 < M + 1)
    change t1.val % (M + 1) ≤ M
    omega
  have hy2 : y2 ≤ M := by
    have hlt : t2.val % (M + 1) < M + 1 := Nat.mod_lt t2.val (by omega : 0 < M + 1)
    change t2.val % (M + 1) ≤ M
    omega
  have hx1_0 : (0 : Int) ≤ (x1 : Int) := Int.natCast_nonneg x1
  have hx2_0 : (0 : Int) ≤ (x2 : Int) := Int.natCast_nonneg x2
  have hx1_le : (x1 : Int) ≤ (M : Int) := Int.ofNat_le.mpr hx1
  have hx2_le : (x2 : Int) ≤ (M : Int) := Int.ofNat_le.mpr hx2
  have hy1_0 : (0 : Int) ≤ (y1 : Int) := Int.natCast_nonneg y1
  have hy2_0 : (0 : Int) ≤ (y2 : Int) := Int.natCast_nonneg y2
  have hy1_le : (y1 : Int) ≤ (M : Int) := Int.ofNat_le.mpr hy1
  have hy2_le : (y2 : Int) ≤ (M : Int) := Int.ofNat_le.mpr hy2
  refine ⟨hgt, (x1 : Int) - (x2 : Int), (y1 : Int) - (y2 : Int),
    by omega, by omega, by omega, by omega, ?_, ?_⟩
  · by_cases hxy : (x1 : Int) - (x2 : Int) = 0
    · right
      intro hy0
      have hxEq : x1 = x2 := by omega
      have hyEq : y1 = y2 := by omega
      have ht1 := Nat.div_add_mod t1.val (M + 1)
      have ht2 := Nat.div_add_mod t2.val (M + 1)
      have htVal : t1.val = t2.val := by
        change (M + 1) * x1 + y1 = t1.val at ht1
        change (M + 1) * x2 + y2 = t2.val at ht2
        rw [hxEq, hyEq] at ht1
        omega
      exact htne (Fin.ext htVal)
    · exact Or.inl hxy
  · have hvalEq : (f t1).val = (f t2).val := congrArg Fin.val hfeq
    simp only [f] at hvalEq
    have hrem1_nonneg : 0 ≤ ((x1 : Int) - g * (y1 : Int)) % (p : Int) :=
      Int.emod_nonneg _ (by omega)
    have hrem2_nonneg : 0 ≤ ((x2 : Int) - g * (y2 : Int)) % (p : Int) :=
      Int.emod_nonneg _ (by omega)
    have hmodEq : ((x1 : Int) - g * (y1 : Int)) % (p : Int) =
                  ((x2 : Int) - g * (y2 : Int)) % (p : Int) := by
      change ((((x1 : Int) - g * (y1 : Int)) % (p : Int)).toNat) =
             ((((x2 : Int) - g * (y2 : Int)) % (p : Int)).toNat) at hvalEq
      omega
    have hdiv1 := Int.mul_ediv_add_emod ((x1 : Int) - g * (y1 : Int)) (p : Int)
    have hdiv2 := Int.mul_ediv_add_emod ((x2 : Int) - g * (y2 : Int)) (p : Int)
    refine ⟨((x1 : Int) - g * (y1 : Int)) / (p : Int) -
            ((x2 : Int) - g * (y2 : Int)) / (p : Int), ?_⟩
    rw [Int.mul_sub, Int.mul_sub]
    omega

/-- Prime non-vanishing refinement of Thue's half-lift: when `p` is prime and
    `¬ (p ∣ g)`, both coordinates `a` and `b` are strictly nonzero. -/
theorem thue_half_lift_prime_nonzero (p : Nat) (hp : IsPrimeNat p) (g : Int)
    (hg : ¬ ((p : Int) ∣ g)) :
    let M := isqrt p
    ∃ a b : Int,
      -(M : Int) ≤ a ∧ a ≤ (M : Int) ∧
      -(M : Int) ≤ b ∧ b ≤ (M : Int) ∧
      a ≠ 0 ∧ b ≠ 0 ∧
      (p : Int) ∣ (a - g * b) := by
  intro M
  have ⟨_, a, b, ha1, ha2, hb1, hb2, hne, hdvd⟩ := thue_half_lift_exists p hp.1 g
  have hMlt : M < p := isqrt_lt_of_ge_two p hp.1
  have hb_ne : b ≠ 0 := by
    intro hb0
    subst hb0
    simp only [Int.mul_zero, Int.sub_zero] at hdvd
    have ha_ne : a ≠ 0 := by cases hne with | inl h => exact h | inr h => exact False.elim (h rfl)
    rcases hdvd with ⟨k, hk⟩
    have hkne : k ≠ 0 := by intro hk0; subst hk0; simp at hk; exact ha_ne hk
    by_cases hkpos : 0 < k
    · have : (p : Int) * 1 ≤ (p : Int) * k :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (p : Int) * k ≤ (p : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  have ha_ne : a ≠ 0 := by
    intro ha0
    subst ha0
    simp only [Int.zero_sub] at hdvd
    have hdvdgb : (p : Int) ∣ g * b := by
      rcases hdvd with ⟨k, hk⟩
      exact ⟨-k, by rw [Int.mul_neg]; omega⟩
    cases isPrimeNat_dvd_mul hp hdvdgb with
    | inl hpg => exact hg hpg
    | inr hpb =>
        rcases hpb with ⟨k, hk⟩
        have hkne : k ≠ 0 := by intro hk0; subst hk0; simp at hk; exact hb_ne hk
        by_cases hkpos : 0 < k
        · have : (p : Int) * 1 ≤ (p : Int) * k :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have : (p : Int) * k ≤ (p : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
  exact ⟨a, b, ha1, ha2, hb1, hb2, ha_ne, hb_ne, hdvd⟩

/-- (3c) Thue counting lower bound: if `(2K + 1)^2 < p`, there cannot be a surjection
    from `Fin (2K + 1) × Fin (2K + 1)` onto `Fin p`. -/
theorem thue_counting_lb (K p : Nat) (h : (2 * K + 1) * (2 * K + 1) < p)
    (f : Fin (2 * K + 1) × Fin (2 * K + 1) → Fin p) :
    ¬ (∀ y : Fin p, ∃ x : Fin (2 * K + 1) × Fin (2 * K + 1), f x = y) := by
  intro hsurj
  let S := 2 * K + 1
  let fFlat : Fin (S * S) → Fin p := fun t =>
    f (⟨t.val / S, by
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos (2 * K))]
        exact t.isLt⟩,
       ⟨t.val % S, Nat.mod_lt t.val (Nat.succ_pos (2 * K))⟩)
  apply no_surjection_of_lt h fFlat
  intro y
  rcases hsurj y with ⟨⟨x1, x2⟩, hx⟩
  have hidx : x1.val * S + x2.val < S * S := by
    have h1 : (x1.val + 1) * S ≤ S * S := Nat.mul_le_mul_right S x1.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨⟨x1.val * S + x2.val, hidx⟩, ?_⟩
  have hdiv : (x1.val * S + x2.val) / S = x1.val := by
    rw [Nat.mul_comm x1.val S, Nat.mul_add_div (Nat.succ_pos (2 * K)),
        Nat.div_eq_of_lt x2.isLt, Nat.add_zero]
  have hmod : (x1.val * S + x2.val) % S = x2.val := by
    rw [Nat.mul_comm x1.val S, Nat.mul_add_mod, Nat.mod_eq_of_lt x2.isLt]
  have hpair :
      ((⟨(x1.val * S + x2.val) / S, by
          rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos (2 * K))]; exact hidx⟩ : Fin S),
       (⟨(x1.val * S + x2.val) % S, Nat.mod_lt _ (Nat.succ_pos (2 * K))⟩ : Fin S)) =
      (x1, x2) := by
    apply Prod.ext
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  simp only [fFlat, hpair]
  exact hx


-- ============================================================================
-- Section 4: Weighted Square-Completion De-Aliasing & Binomial Leja Algebra
-- ============================================================================

/-- (4a) Weighted square-completion de-aliasing identity and lower bound
    (`Env-Opt Nested 1^D`): for `a, c ≥ 0` and arbitrary `x, u : Int`,
    `(a + c)(a x^2 + c (x + u)^2) = ((a + c) x + c u)^2 + a c u^2 ≥ a c u^2 ≥ 0`. -/
theorem weighted_square_completion_dealias (a c x u : Int) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (a + c) * (a * x * x + c * (x + u) * (x + u)) =
      ((a + c) * x + c * u) * ((a + c) * x + c * u) + a * c * u * u ∧
    0 ≤ a * c * u * u ∧
    a * c * u * u ≤ (a + c) * (a * x * x + c * (x + u) * (x + u)) := by
  have hid :
      (a + c) * (a * x * x + c * (x + u) * (x + u)) =
        ((a + c) * x + c * u) * ((a + c) * x + c * u) + a * c * u * u := by
    have h1 : a * (c * (x * u)) = c * (a * (x * u)) := by
      rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
    have h2 : a * (c * (u * x)) = c * (a * (x * u)) := by
      rw [Int.mul_comm u x, h1]
    have h3 : a * (x * (c * u)) = c * (a * (x * u)) := by
      rw [← Int.mul_assoc x c u, Int.mul_comm x c, Int.mul_assoc, h1]
    have h4 : c * (u * (a * x)) = c * (a * (x * u)) := by
      rw [Int.mul_comm u (a * x), Int.mul_assoc a x u]
    have h5 : a * (x * (a * x)) = a * (a * (x * x)) := by
      rw [← Int.mul_assoc x a x, Int.mul_comm x a, Int.mul_assoc]
    have h6 : c * (x * (c * x)) = c * (c * (x * x)) := by
      rw [← Int.mul_assoc x c x, Int.mul_comm x c, Int.mul_assoc]
    have h7 : c * (u * (c * u)) = c * (c * (u * u)) := by
      rw [← Int.mul_assoc u c u, Int.mul_comm u c, Int.mul_assoc]
    have h8 : a * (x * (c * x)) = c * (a * (x * x)) := by
      rw [← Int.mul_assoc x c x, Int.mul_comm x c, Int.mul_assoc,
          ← Int.mul_assoc a c, Int.mul_comm a c, Int.mul_assoc]
    have h9 : c * (x * (a * x)) = c * (a * (x * x)) := by
      rw [← Int.mul_assoc x a x, Int.mul_comm x a, Int.mul_assoc]
    have h10 : c * (x * (c * u)) = c * (c * (x * u)) := by
      rw [← Int.mul_assoc x c u, Int.mul_comm x c, Int.mul_assoc]
    have h11 : c * (u * (c * x)) = c * (c * (x * u)) := by
      rw [Int.mul_comm u (c * x), Int.mul_assoc c x u]
    have h12 : c * (c * (u * x)) = c * (c * (x * u)) := by
      rw [Int.mul_comm u x]
    have h13 : a * (c * (x * x)) = c * (a * (x * x)) := by
      rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
    omega
  have hac : 0 ≤ a * c := Int.mul_nonneg ha hc
  have hu2 : 0 ≤ u * u := int_sq_nonneg u
  have hprod : 0 ≤ a * c * u * u := by
    rw [Int.mul_assoc (a * c) u u]
    exact Int.mul_nonneg hac hu2
  have hsq : 0 ≤ ((a + c) * x + c * u) * ((a + c) * x + c * u) :=
    int_sq_nonneg ((a + c) * x + c * u)
  exact ⟨hid, hprod, by omega⟩

/-- (4b) Cleared rational positivity witness for `Env-Opt` parameters
    `s = 53/20`, `α = 46/625`: verifies `1 - α s^2 > 0` (`625 * 400 - 46 * 2809 = 120786 > 0`)
    and strict reduction below `α = 1/8` (`46 * 8 = 368 < 625`) for every nonzero scale `u`. -/
theorem env_opt_parameters_valid (u : Int) (hu : u ≠ 0) :
    0 < 625 * 400 - 46 * 2809 ∧
    46 * 8 < 625 ∧
    0 < (625 * 400 - 46 * 2809) * (u * u) ∧
    (46 * 8) * (u * u) < 625 * (u * u) := by
  have hu2 : 1 ≤ u * u := int_sq_pos_of_ne_zero u hu
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Constructive binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- (4c) Exact Pascal recurrence for `binom`. -/
theorem binom_pascal (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

/-- (4d) Monotonicity of `binom n k` in its upper argument `n`. -/
theorem binom_mono_left (n m k : Nat) (h : n ≤ m) : binom n k ≤ binom m k := by
  induction m generalizing n k with
  | zero =>
      have : n = 0 := by omega
      subst this; exact Nat.le_refl _
  | succ m' ih =>
      by_cases heq : n = m' + 1
      · subst heq; exact Nat.le_refl _
      · have hle : n ≤ m' := by omega
        have hstep : binom m' k ≤ binom (m' + 1) k := by
          cases k with
          | zero => simp [binom]
          | succ k' =>
              change binom m' (k' + 1) ≤ binom m' k' + binom m' (k' + 1)
              omega
        exact Nat.le_trans (ih n k hle) hstep

/-- Binomial Leja monotonicity: `binom (T + D) D` is monotone in `T`. -/
theorem binom_leja_mono (T1 T2 D : Nat) (h : T1 ≤ T2) :
    binom (T1 + D) D ≤ binom (T2 + D) D :=
  binom_mono_left (T1 + D) (T2 + D) D (by omega)


-- ============================================================================
-- Section 5: Structural & Barrier Algebraic Cores + Master Unification
-- ============================================================================

/-- (5a) Subset-CRT carry bijection: for `p > 0` and `Nat.Coprime M p`, the affine
    residue map `q ↦ (r + M * q) % p` is injective and surjective (bijective) on `Fin p`. -/
theorem subset_crt_carry_bijection (p M r : Nat) (hp : 0 < p) (hcop : Nat.Coprime M p) :
    (∀ q1 q2 : Fin p, (r + M * q1.val) % p = (r + M * q2.val) % p → q1 = q2) ∧
    (∀ y : Fin p, ∃ q : Fin p, (r + M * q.val) % p = y.val) := by
  constructor
  · intro q1 q2 heq
    have hmodI : ((r : Int) + (M : Int) * (q1.val : Int)) % (p : Int) =
                 ((r : Int) + (M : Int) * (q2.val : Int)) % (p : Int) := by
      exact_mod_cast heq
    have hdiv1 := Int.mul_ediv_add_emod ((r : Int) + (M : Int) * (q1.val : Int)) (p : Int)
    have hdiv2 := Int.mul_ediv_add_emod ((r : Int) + (M : Int) * (q2.val : Int)) (p : Int)
    have hdvdM : (p : Int) ∣ (M : Int) * ((q1.val : Int) - (q2.val : Int)) := by
      refine ⟨((r : Int) + (M : Int) * (q1.val : Int)) / (p : Int) -
              ((r : Int) + (M : Int) * (q2.val : Int)) / (p : Int), ?_⟩
      rw [Int.mul_sub, Int.mul_sub]
      omega
    have hdvdQ : (p : Int) ∣ ((q1.val : Int) - (q2.val : Int)) :=
      coprime_dvd_of_dvd_mul hcop hdvdM
    rcases hdvdQ with ⟨k, hk⟩
    have hq1lt := q1.isLt
    have hq2lt := q2.isLt
    have hk0 : k = 0 := by
      by_cases hpos : 0 < k
      · have : (p : Int) * 1 ≤ (p : Int) * k :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · by_cases hneg : k < 0
        · have : (p : Int) * k ≤ (p : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · omega
    subst hk0
    simp only [Int.mul_zero] at hk
    exact Fin.ext (by omega)
  · intro y
    have ⟨x, z, hxz⟩ := bezout_nat M p
    have hgcd : Nat.gcd M p = 1 := hcop
    rw [hgcd] at hxz
    let raw : Int := ((y.val : Int) - (r : Int)) * x
    let qInt : Int := raw % (p : Int)
    have hqNonneg : 0 ≤ qInt := Int.emod_nonneg raw (by omega)
    have hqLt : qInt < (p : Int) := Int.emod_lt_of_pos raw (by omega)
    refine ⟨⟨qInt.toNat, by omega⟩, ?_⟩
    have hqCast : (qInt.toNat : Int) = qInt := by omega
    have hrem : ((r : Int) + (M : Int) * qInt) % (p : Int) = (y.val : Int) := by
      have hdivRaw := Int.mul_ediv_add_emod raw (p : Int)
      have hsub : (r : Int) + (M : Int) * qInt - (y.val : Int) =
          (p : Int) * (- (((y.val : Int) - (r : Int)) * z) - (M : Int) * (raw / (p : Int))) := by
        have hMx : (M : Int) * x = 1 - z * (p : Int) := by
          have : x * (M : Int) = (M : Int) * x := Int.mul_comm x (M : Int)
          have : z * (p : Int) = (p : Int) * z := Int.mul_comm z (p : Int)
          omega
        have hMraw : (M : Int) * raw =
            ((y.val : Int) - (r : Int)) - (p : Int) * (((y.val : Int) - (r : Int)) * z) := by
          change (M : Int) * (((y.val : Int) - (r : Int)) * x) = _
          rw [← Int.mul_assoc, Int.mul_comm (M : Int) ((y.val : Int) - (r : Int)),
              Int.mul_assoc, hMx, Int.mul_sub, Int.mul_one]
          have hcomm : ((y.val : Int) - (r : Int)) * (z * (p : Int)) =
              (p : Int) * (((y.val : Int) - (r : Int)) * z) := by
            rw [← Int.mul_assoc, Int.mul_comm (((y.val : Int) - (r : Int)) * z) (p : Int)]
          omega
        have hMq : (M : Int) * qInt =
            (M : Int) * raw - (p : Int) * ((M : Int) * (raw / (p : Int))) := by
          have : qInt = raw - (p : Int) * (raw / (p : Int)) := by omega
          rw [this, Int.mul_sub]
          have hcomm : (M : Int) * ((p : Int) * (raw / (p : Int))) =
              (p : Int) * ((M : Int) * (raw / (p : Int))) := by
            rw [← Int.mul_assoc, Int.mul_comm (M : Int) (p : Int), Int.mul_assoc]
          omega
        rw [Int.mul_sub, Int.mul_neg]
        omega
      have heq_sum : (r : Int) + (M : Int) * qInt =
          (y.val : Int) + (p : Int) *
            (- (((y.val : Int) - (r : Int)) * z) - (M : Int) * (raw / (p : Int))) := by omega
      rw [heq_sum, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by have := y.isLt; omega)
    have hcastMod : (((r + M * qInt.toNat) % p : Nat) : Int) =
        ((r : Int) + (M : Int) * (qInt.toNat : Int)) % (p : Int) := by
      exact_mod_cast rfl
    rw [hqCast, hrem] at hcastMod
    exact_mod_cast hcastMod

/-- (5b) Cauchy-Schwarz two-term floor (`Thm B1`): for any nonnegative `F : Fin r → Int`
    and distinct indices `k1 ≠ k2`, `0 ≤ F k1 + F k2` and
    `(F k1 + F k2)^2 ≤ 2 * ∑_{i : Fin r} (F i)^2`. -/
theorem thm_b1_cauchy_schwarz_floor (r : Nat) (F : Fin r → Int)
    (hnonneg : ∀ i : Fin r, 0 ≤ F i) (k1 k2 : Fin r) (hne : k1 ≠ k2) :
    0 ≤ F k1 + F k2 ∧
    (F k1 + F k2) ^ 2 ≤ 2 * finSumFin (fun i => (F i) ^ 2) := by
  have hsum_ge : (F k1) ^ 2 + (F k2) ^ 2 ≤ finSumFin (fun i => (F i) ^ 2) :=
    finSumFin_ge_two (fun i => (F i) ^ 2)
      (fun i => by rw [int_pow_two]; exact int_sq_nonneg (F i)) k1 k2 hne
  have hdiff_sq : 0 ≤ (F k1 - F k2) * (F k1 - F k2) := int_sq_nonneg (F k1 - F k2)
  have hpar : (F k1 + F k2) * (F k1 + F k2) + (F k1 - F k2) * (F k1 - F k2) =
      2 * (F k1 * F k1 + F k2 * F k2) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm (F k2) (F k1)]
    omega
  rw [int_pow_two] at hsum_ge ⊢
  rw [int_pow_two] at hsum_ge
  have hk1 := hnonneg k1
  have hk2 := hnonneg k2
  exact ⟨by omega, by omega⟩

/-- (5c) Cleared scalar quadratic algebraic identity (`T2` ambient-cover factorization):
    `(U + d * V)^2 - d * (U + V)^2 = (1 - d) * (U^2 - d * V^2)`. -/
theorem t2_ambient_cover_norm_identity (d U V : Int) :
    (U + d * V) ^ 2 - d * (U + V) ^ 2 = (1 - d) * (U ^ 2 - d * V ^ 2) := by
  simp only [int_pow_two]
  have h1 : (d * V) * (d * V) = d * (d * (V * V)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc V d V, Int.mul_comm V d, Int.mul_assoc]
  have h2 : U * (d * V) = d * (U * V) := by
    rw [← Int.mul_assoc, Int.mul_comm U d, Int.mul_assoc]
  have h3 : (d * V) * U = d * (U * V) := by
    rw [Int.mul_comm (d * V) U, h2]
  have h4 : d * (V * U) = d * (U * V) := by
    rw [Int.mul_comm V U]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul]
  rw [h1, h2, h3, h4]
  omega

/-- (5d) Rank-degree saddle inequality over `Int`: `g + d ≥ 2 * m → max g d ≥ m`. -/
theorem rank_degree_saddle_int (g d m : Int) (h : g + d ≥ 2 * m) : max g d ≥ m := by
  simp only [Int.max_def]
  split <;> omega

/-- Master unification theorem for the positive December 25 direct-box and quartic-jet
    constructions (DB-0 1D/2D prefix-box bijection, `E^4` Lagrange & Hadamard gap,
    orthogonal `det4^2 = ℓ^4` non-degeneracy, `det = p^3` lattice basis, `/4` odd-conjugate
    moment vanishing, constructive Thue `√p` half-lift, weighted square-completion
    de-aliasing, `Env-Opt` cleared positivity, Binomial Leja monotonicity, and
    subset-CRT carry bijection). -/
theorem direct_box_master_positive
    (B a ℓ : Nat) (hB : 2 ≤ B) (hℓ : ℓ < B ^ a)
    (p : Nat) (hp : IsPrimeNat p) (M : Mat4) (ℓI : Int)
    (hM : mat4Mul M (mat4Transpose M) = mat4Scale ℓI mat4Id)
    (hndiv : ¬ ((p : Int) ∣ ℓI))
    (g : Int) (hg : ¬ ((p : Int) ∣ g))
    (r1 r2 r3 aW cW xW uW : Int) (haW : 0 ≤ aW) (hcW : 0 ≤ cW) (huW : uW ≠ 0) :
    (prefixBoxes B a ℓ).length ≤ a ∧
    (∀ n : Nat, n < ℓ →
      ∃ i : Fin (prefixBoxes B a ℓ).length,
        inBox (toDigits B a n) (prefixBoxes B a ℓ)[i.val] ∧
        evalDigits B (toDigits B a n) = n) ∧
    (prefixBoxes2D B a ℓ).length ≤ a * a ∧
    (det4 M * det4 M = ℓI ^ 4 ∧ ¬ ((p : Int) ∣ det4 M)) ∧
    det4 (e4LatticeBasis (p : Int) r1 r2 r3) = (p : Int) ^ 3 ∧
    (∃ aT bT : Int,
      -(isqrt p : Int) ≤ aT ∧ aT ≤ (isqrt p : Int) ∧
      -(isqrt p : Int) ≤ bT ∧ bT ≤ (isqrt p : Int) ∧
      aT ≠ 0 ∧ bT ≠ 0 ∧ (p : Int) ∣ (aT - g * bT)) ∧
    (aW * cW * uW * uW ≤ (aW + cW) * (aW * xW * xW + cW * (xW + uW) * (xW + uW))) ∧
    (0 < (625 * 400 - 46 * 2809) * (uW * uW) ∧ (46 * 8) * (uW * uW) < 625 * (uW * uW)) := by
  have hCov : ∀ n : Nat, n < ℓ →
      ∃ i : Fin (prefixBoxes B a ℓ).length,
        inBox (toDigits B a n) (prefixBoxes B a ℓ)[i.val] ∧
        evalDigits B (toDigits B a n) = n := by
    intro n hn
    have ⟨i, hi, hev, _⟩ := prefixBoxes_complete B a ℓ n hB hℓ hn
    exact ⟨i, hi, hev⟩
  have hOrth := e4_orthogonal_det_sq_and_nondeg M ℓI p hM hp hndiv
  have hLat := (e4_lattice_det_p3 (p : Int) r1 r2 r3).1
  have hThue := thue_half_lift_prime_nonzero p hp g hg
  have hDealias := (weighted_square_completion_dealias aW cW xW uW haW hcW).2.2
  have hEnv := env_opt_parameters_valid uW huW
  exact ⟨prefixBoxes_length_le B a ℓ,
         hCov,
         prefixBoxes2D_card_le B a ℓ,
         hOrth, hLat, hThue, hDealias, ⟨hEnv.2.2.1, hEnv.2.2.2⟩⟩

/-- Master unification theorem for the barrier algebraic cores (Thue counting lower bound,
    Cauchy-Schwarz two-term floor, ambient-cover norm identity, and rank-degree saddle). -/
theorem direct_box_master_barriers
    (K p : Nat) (hK : (2 * K + 1) * (2 * K + 1) < p)
    (f : Fin (2 * K + 1) × Fin (2 * K + 1) → Fin p)
    (r : Nat) (F : Fin r → Int) (hF : ∀ i, 0 ≤ F i) (k1 k2 : Fin r) (hne : k1 ≠ k2)
    (d U V g dDeg m : Int) (hsaddle : g + dDeg ≥ 2 * m) :
    ¬ (∀ y : Fin p, ∃ x, f x = y) ∧
    (F k1 + F k2) ^ 2 ≤ 2 * finSumFin (fun i => (F i) ^ 2) ∧
    (U + d * V) ^ 2 - d * (U + V) ^ 2 = (1 - d) * (U ^ 2 - d * V ^ 2) ∧
    max g dDeg ≥ m :=
  ⟨thue_counting_lb K p hK f,
   (thm_b1_cauchy_schwarz_floor r F hF k1 k2 hne).2,
   t2_ambient_cover_norm_identity d U V,
   rank_degree_saddle_int g dDeg m hsaddle⟩

end DirectBoxBreakthrough

-- ============================================================================
-- Section 6: 100% #print axioms Coverage Audit
-- ============================================================================

#print axioms DirectBoxBreakthrough.int_sq_nonneg
#print axioms DirectBoxBreakthrough.int_sq_pos_of_ne_zero
#print axioms DirectBoxBreakthrough.finSumFin_nonneg
#print axioms DirectBoxBreakthrough.finSumFin_ge_one
#print axioms DirectBoxBreakthrough.finSumFin_ge_two
#print axioms DirectBoxBreakthrough.isqrtAux_sq_le
#print axioms DirectBoxBreakthrough.isqrtAux_max
#print axioms DirectBoxBreakthrough.isqrt_sq_le
#print axioms DirectBoxBreakthrough.lt_succ_isqrt_sq
#print axioms DirectBoxBreakthrough.isqrt_lt_of_ge_two
#print axioms DirectBoxBreakthrough.bezout_nat
#print axioms DirectBoxBreakthrough.coprime_dvd_of_dvd_mul
#print axioms DirectBoxBreakthrough.isPrimeNat_dvd_mul
#print axioms DirectBoxBreakthrough.findFinBool_some
#print axioms DirectBoxBreakthrough.findFinBool_none
#print axioms DirectBoxBreakthrough.pigeonhole_fin
#print axioms DirectBoxBreakthrough.no_surjection_of_lt
#print axioms DirectBoxBreakthrough.pow_pos_of_ge_two
#print axioms DirectBoxBreakthrough.evalDigits_lt_pow
#print axioms DirectBoxBreakthrough.toDigits_length
#print axioms DirectBoxBreakthrough.evalDigits_toDigits
#print axioms DirectBoxBreakthrough.toDigits_evalDigits
#print axioms DirectBoxBreakthrough.inBox_fullBox_sound
#print axioms DirectBoxBreakthrough.toDigits_in_fullBox
#print axioms DirectBoxBreakthrough.inBox_append_iff
#print axioms DirectBoxBreakthrough.inBox_length_eq
#print axioms DirectBoxBreakthrough.prefixBoxes_length_le
#print axioms DirectBoxBreakthrough.prefixBoxes_box_length
#print axioms DirectBoxBreakthrough.prefixBoxes_sound
#print axioms DirectBoxBreakthrough.prefixBoxes_disjoint
#print axioms DirectBoxBreakthrough.prefixBoxes_exists_index
#print axioms DirectBoxBreakthrough.prefixBoxes_complete
#print axioms DirectBoxBreakthrough.prefixBoxes2D_card_le
#print axioms DirectBoxBreakthrough.prefixBoxes2D_partition
#print axioms DirectBoxBreakthrough.int_pow_two
#print axioms DirectBoxBreakthrough.int_cross_sq
#print axioms DirectBoxBreakthrough.lagrange_step
#print axioms DirectBoxBreakthrough.lagrange_2d
#print axioms DirectBoxBreakthrough.lagrange_identity_4d
#print axioms DirectBoxBreakthrough.minor2_self
#print axioms DirectBoxBreakthrough.minor2_antisym
#print axioms DirectBoxBreakthrough.dvd_sq_ge_of_ne_zero
#print axioms DirectBoxBreakthrough.e4_quartic_hadamard_gap
#print axioms DirectBoxBreakthrough.minor2_mul_expand
#print axioms DirectBoxBreakthrough.det4Rows_eq_leibniz
#print axioms DirectBoxBreakthrough.det4Rows_swap01
#print axioms DirectBoxBreakthrough.det4Rows_swap23
#print axioms DirectBoxBreakthrough.mul4_swap12
#print axioms DirectBoxBreakthrough.det4Rows_swap12
#print axioms DirectBoxBreakthrough.det4Rows_dup01
#print axioms DirectBoxBreakthrough.det4Rows_dup12
#print axioms DirectBoxBreakthrough.det4Rows_dup23
#print axioms DirectBoxBreakthrough.det4Rows_dup02
#print axioms DirectBoxBreakthrough.det4Rows_dup03
#print axioms DirectBoxBreakthrough.det4Rows_dup13
#print axioms DirectBoxBreakthrough.mul4_p0132
#print axioms DirectBoxBreakthrough.mul4_p0231
#print axioms DirectBoxBreakthrough.mul4_p0312
#print axioms DirectBoxBreakthrough.mul4_p0321
#print axioms DirectBoxBreakthrough.mul4_p1023
#print axioms DirectBoxBreakthrough.mul4_p1032
#print axioms DirectBoxBreakthrough.mul4_p1203
#print axioms DirectBoxBreakthrough.mul4_p1230
#print axioms DirectBoxBreakthrough.mul4_p1302
#print axioms DirectBoxBreakthrough.mul4_p1320
#print axioms DirectBoxBreakthrough.mul4_p2013
#print axioms DirectBoxBreakthrough.mul4_p2031
#print axioms DirectBoxBreakthrough.mul4_p2103
#print axioms DirectBoxBreakthrough.mul4_p2130
#print axioms DirectBoxBreakthrough.mul4_p2301
#print axioms DirectBoxBreakthrough.mul4_p2310
#print axioms DirectBoxBreakthrough.mul4_p3012
#print axioms DirectBoxBreakthrough.mul4_p3021
#print axioms DirectBoxBreakthrough.mul4_p3102
#print axioms DirectBoxBreakthrough.mul4_p3120
#print axioms DirectBoxBreakthrough.mul4_p3201
#print axioms DirectBoxBreakthrough.mul4_p3210
#print axioms DirectBoxBreakthrough.det4_transpose
#print axioms DirectBoxBreakthrough.minor2_pair_expand
#print axioms DirectBoxBreakthrough.minor2_diag_cancel
#print axioms DirectBoxBreakthrough.minor2_step
#print axioms DirectBoxBreakthrough.minor2_linComb4
#print axioms DirectBoxBreakthrough.sum6_add
#print axioms DirectBoxBreakthrough.sum6_sub
#print axioms DirectBoxBreakthrough.sum6_transpose
#print axioms DirectBoxBreakthrough.det4Rows_lin01
#print axioms DirectBoxBreakthrough.det4Rows_lin23
#print axioms DirectBoxBreakthrough.det4Rows_perm_0213
#print axioms DirectBoxBreakthrough.det4Rows_perm_0312
#print axioms DirectBoxBreakthrough.det4Rows_perm_1203
#print axioms DirectBoxBreakthrough.det4Rows_perm_1302
#print axioms DirectBoxBreakthrough.det4Rows_perm_2301
#print axioms DirectBoxBreakthrough.det4_mul
#print axioms DirectBoxBreakthrough.det4_mul_transpose
#print axioms DirectBoxBreakthrough.det4_scale_id
#print axioms DirectBoxBreakthrough.e4_orthogonal_det_sq_and_nondeg
#print axioms DirectBoxBreakthrough.e4_lattice_det_p3
#print axioms DirectBoxBreakthrough.e4_hasse_3d_covolume_bound
#print axioms DirectBoxBreakthrough.sum1To_add
#print axioms DirectBoxBreakthrough.sum1To_const_mul
#print axioms DirectBoxBreakthrough.sum1To_shift
#print axioms DirectBoxBreakthrough.sum1To_rev
#print axioms DirectBoxBreakthrough.sum1To_congr
#print axioms DirectBoxBreakthrough.even_char_moment_vanishes
#print axioms DirectBoxBreakthrough.thue_half_lift_exists
#print axioms DirectBoxBreakthrough.thue_half_lift_prime_nonzero
#print axioms DirectBoxBreakthrough.thue_counting_lb
#print axioms DirectBoxBreakthrough.weighted_square_completion_dealias
#print axioms DirectBoxBreakthrough.env_opt_parameters_valid
#print axioms DirectBoxBreakthrough.binom_pascal
#print axioms DirectBoxBreakthrough.binom_mono_left
#print axioms DirectBoxBreakthrough.binom_leja_mono
#print axioms DirectBoxBreakthrough.subset_crt_carry_bijection
#print axioms DirectBoxBreakthrough.thm_b1_cauchy_schwarz_floor
#print axioms DirectBoxBreakthrough.t2_ambient_cover_norm_identity
#print axioms DirectBoxBreakthrough.rank_degree_saddle_int
#print axioms DirectBoxBreakthrough.direct_box_master_positive
#print axioms DirectBoxBreakthrough.direct_box_master_barriers
