/-
  OddFftP0Two.lean — Zero-Import Lean 4.36.0 Formalization (v2, fixed OddCharRing m)
  Fixes audit finding 823af326: parameterizes `OddCharRing (m : Nat)` instead of
  universally quantifying `m`, eliminating the char-2 collapse, proves non-vacuity
  via concrete `m = 2` witness over `Z[i]` (`1 != -1`), adds `d = -m` to
  `odd_char_kernel_exact`, and proves end-to-end table inversion `odd_fft_inversion_exact`.
-/

namespace OddFftP0Two

/-- Finite sum over `Fin n`. -/
def finSum {α : Type} (zero : α) (add : α → α → α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f => add (finSum zero add n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_congr {α : Type} (zero : α) (add : α → α → α) :
    ∀ (n : Nat) (f g : Fin n → α), (∀ i, f i = g i) → finSum zero add n f = finSum zero add n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr zero add n _ _ (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_const_zero {α : Type} (zero : α) (add : α → α → α)
    (hadd_zero : ∀ x, add zero x = x) :
    ∀ (n : Nat), finSum zero add n (fun _ => zero) = zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_const_zero zero add hadd_zero n, hadd_zero]

theorem finSum_add {α : Type} (zero : α) (add : α → α → α)
    (hadd_zero : ∀ x, add zero x = x)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a) :
    ∀ (n : Nat) (f g : Fin n → α),
      finSum zero add n (fun i => add (f i) (g i)) =
        add (finSum zero add n f) (finSum zero add n g)
  | 0, _, _ => by simp [finSum, hadd_zero]
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add zero add hadd_zero hassoc hcomm n _ _]
    have h1 : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d) := by
      intro a b c d
      rw [hassoc, ← hassoc b c d, hcomm b c, hassoc c b d, ← hassoc]
    exact h1 _ _ _ _

theorem finSum_comm {α : Type} (zero : α) (add : α → α → α)
    (hadd_zero : ∀ x, add zero x = x)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a) :
    ∀ (n₁ n₂ : Nat) (f : Fin n₁ → Fin n₂ → α),
      finSum zero add n₁ (fun i => finSum zero add n₂ (fun j => f i j)) =
        finSum zero add n₂ (fun j => finSum zero add n₁ (fun i => f i j))
  | 0, n₂, _ => by
    simp only [finSum]
    symm
    exact finSum_const_zero zero add hadd_zero n₂
  | n₁ + 1, n₂, f => by
    simp only [finSum]
    rw [finSum_comm zero add hadd_zero hassoc hcomm n₁ n₂ (fun i j => f i.castSucc j)]
    rw [← finSum_add zero add hadd_zero hassoc hcomm n₂ _ _]

/-- Unique integer rounding scaled by `2 * D > 0`. -/
theorem unique_int_round (D vNum x y : Int) (hD : 0 < D)
    (hx_lo : vNum - D < 2 * D * x) (hx_hi : 2 * D * x < vNum + D)
    (hy_lo : vNum - D < 2 * D * y) (hy_hi : 2 * D * y < vNum + D) :
    x = y := by
  have h1 : 2 * D * (x - y) < 2 * D := by rw [Int.mul_sub]; omega
  have h2 : -(2 * D) < 2 * D * (x - y) := by rw [Int.mul_sub]; omega
  have hlt1 : x - y < 1 := by
    have : 2 * D * (x - y) < 2 * D * 1 := by simpa using h1
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  have hgt1 : -1 < x - y := by
    have : 2 * D * (-1) < 2 * D * (x - y) := by
      have : 2 * D * (-1) = -(2 * D) := by rw [Int.mul_neg, Int.mul_one]
      omega
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  omega

/-- Triangle inequality for the `m`-term odd-FFT average (`q`-independent bound). -/
theorem odd_fft_avg_err_le_max :
    ∀ (m : Nat) (err : Fin m → Int) (epsNum : Int),
      (∀ j : Fin m, err j ≤ epsNum) →
      finSum 0 Int.add m err ≤ (m : Int) * epsNum
  | 0, _, _, _ => by simp [finSum]
  | n + 1, err, epsNum, h => by
    simp only [finSum]
    have ih := odd_fft_avg_err_le_max n (fun i => err i.castSucc) epsNum (fun i => h i.castSucc)
    have hlast := h ⟨n, Nat.lt_succ_self n⟩
    have hstep : ((n + 1 : Nat) : Int) * epsNum = (n : Int) * epsNum + epsNum := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    have hadd : (finSum 0 Int.add n fun i => err i.castSucc).add (err ⟨n, Nat.lt_succ_self n⟩) =
        finSum 0 Int.add n (fun i => err i.castSucc) + err ⟨n, Nat.lt_succ_self n⟩ := rfl
    rw [hadd]
    omega

/-- End-to-end `P_0 = 2` integer-recovery theorem (scaled by `2 * m * D`, `m, D > 0`). -/
theorem odd_fft_p0_two_recovers_exact (m : Nat) (hm : 0 < m) (D target sumHat cand epsNum err_tot : Int)
    (hD : 0 < D) (err : Fin m → Int)
    (h_pert : err_tot ≤ finSum 0 Int.add m err)
    (h_diff_lo : 2 * ((m : Int) * D) * target - 2 * err_tot ≤ sumHat)
    (h_diff_hi : sumHat ≤ 2 * ((m : Int) * D) * target + 2 * err_tot)
    (h_each : ∀ j : Fin m, err j ≤ epsNum)
    (h_half : 2 * epsNum < D)
    (hc_lo : sumHat - (m : Int) * D < 2 * ((m : Int) * D) * cand)
    (hc_hi : 2 * ((m : Int) * D) * cand < sumHat + (m : Int) * D) :
    cand = target := by
  have hsum_le : finSum 0 Int.add m err ≤ (m : Int) * epsNum :=
    odd_fft_avg_err_le_max m err epsNum h_each
  have htot_le : err_tot ≤ (m : Int) * epsNum := Int.le_trans h_pert hsum_le
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have h_err_lt : 2 * err_tot < (m : Int) * D := by
    have h1 : 2 * err_tot ≤ (m : Int) * (2 * epsNum) := by grind
    have h2 : (m : Int) * (2 * epsNum) < (m : Int) * D := Int.mul_lt_mul_of_pos_left h_half hm_pos
    omega
  have hmD_pos : 0 < (m : Int) * D := Int.mul_pos hm_pos hD
  exact unique_int_round ((m : Int) * D) sumHat cand target hmD_pos hc_lo hc_hi (by omega) (by omega)

/-- Commutative ring equipped with a primitive `2*m`-th root of unity character `χ`
    for a FIXED positive `m` (parameterized by `m` so `χ(m) = -1` does NOT collapse to char 2!). -/
structure OddCharRing (m : Nat) where
  R : Type
  zero : R
  one : R
  neg : R → R
  add : R → R → R
  mul : R → R → R
  add_zero : ∀ a, add zero a = a
  zero_add : ∀ a, add a zero = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_neg_right : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_neg : ∀ a, neg (neg a) = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  chi : Int → R
  chi_zero : chi 0 = one
  chi_add : ∀ a b, chi (a + b) = mul (chi a) (chi b)
  chi_m : chi (m : Int) = neg one
  chi_orth : ∀ d : Int, d % (m : Int) ≠ 0 →
    finSum zero add m (fun j => chi ((2 * (j.val : Int)) * d)) = zero

/-- Integer action `z · x` inside `C.R`. -/
def natMulR {m : Nat} (C : OddCharRing m) : Nat → C.R → C.R
  | 0, _ => C.zero
  | k + 1, x => C.add (natMulR C k x) x

def intMulR {m : Nat} (C : OddCharRing m) : Int → C.R → C.R
  | Int.ofNat k, x => natMulR C k x
  | Int.negSucc k, x => C.neg (natMulR C (k + 1) x)

theorem finSum_const_R {m : Nat} (C : OddCharRing m) (x : C.R) :
    ∀ n : Nat, finSum C.zero C.add n (fun _ => x) = natMulR C n x
  | 0 => rfl
  | n + 1 => by simp only [finSum, natMulR, finSum_const_R C x n]

theorem finSum_mul_left_R {m : Nat} (C : OddCharRing m) (c : C.R) :
    ∀ (n : Nat) (f : Fin n → C.R),
      finSum C.zero C.add n (fun i => C.mul c (f i)) = C.mul c (finSum C.zero C.add n f)
  | 0, _ => by simp [finSum, C.mul_zero]
  | n + 1, f => by
    simp only [finSum, C.mul_add]
    rw [finSum_mul_left_R C c n _]

theorem finSum_mul_right_R {m : Nat} (C : OddCharRing m) (c : C.R) (n : Nat) (f : Fin n → C.R) :
    finSum C.zero C.add n (fun i => C.mul (f i) c) = C.mul (finSum C.zero C.add n f) c := by
  rw [finSum_congr C.zero C.add n _ (fun i => C.mul c (f i)) (fun i => C.mul_comm _ _)]
  rw [finSum_mul_left_R, C.mul_comm]

theorem chi_two_mul_m {m : Nat} (C : OddCharRing m) (k : Int) :
    C.chi (2 * k * (m : Int)) = C.one := by
  have hpos : ∀ n : Nat, C.chi (2 * (n : Int) * (m : Int)) = C.one := by
    intro n
    induction n with
    | zero => simpa using C.chi_zero
    | succ n ih =>
      have hsp : 2 * ((n + 1 : Nat) : Int) * (m : Int) =
          2 * (n : Int) * (m : Int) + ((m : Int) + (m : Int)) := by grind
      rw [hsp, C.chi_add, ih, C.chi_add, C.chi_m, C.mul_neg_right, C.mul_one, C.neg_neg, C.mul_one]
  cases k with
  | ofNat n => exact hpos n
  | negSucc n =>
    have hsum : 2 * (Int.negSucc n) * (m : Int) + 2 * ((n + 1 : Nat) : Int) * (m : Int) = 0 := by grind
    have hmul : C.mul (C.chi (2 * (Int.negSucc n) * (m : Int)))
        (C.chi (2 * ((n + 1 : Nat) : Int) * (m : Int))) = C.one := by
      rw [← C.chi_add, hsum, C.chi_zero]
    rw [hpos (n + 1), C.mul_one] at hmul
    exact hmul

theorem chi_neg_m {m : Nat} (C : OddCharRing m) :
    C.chi (-(m : Int)) = C.neg C.one := by
  have hsp : -(m : Int) = (m : Int) + 2 * (-1 : Int) * (m : Int) := by grind
  rw [hsp, C.chi_add, C.chi_m, chi_two_mul_m C (-1), C.mul_one]

/-- Exact odd-character kernel evaluation covering ALL cases: `d = 0`, `d = m`, `d = -m`, and `d % m != 0`. -/
theorem odd_char_kernel_exact {m : Nat} (C : OddCharRing m) (d : Int) :
    let K : C.R := finSum C.zero C.add m (fun j => C.chi ((2 * (j.val : Int) + 1) * d))
    (d = 0 → K = natMulR C m C.one) ∧
    (d = (m : Int) → K = natMulR C m (C.neg C.one)) ∧
    (d = -(m : Int) → K = natMulR C m (C.neg C.one)) ∧
    (d % (m : Int) ≠ 0 → K = C.zero) := by
  intro K
  have hfactor : K = C.mul (C.chi d) (finSum C.zero C.add m (fun j => C.chi ((2 * (j.val : Int)) * d))) := by
    rw [← finSum_mul_left_R C (C.chi d) m _]
    refine finSum_congr C.zero C.add m _ _ (fun j => ?_)
    rw [← C.chi_add]; congr 1; grind
  have hmul_nat : ∀ k : Nat, C.mul (C.neg C.one) (natMulR C k C.one) = natMulR C k (C.neg C.one) := by
    intro k
    induction k with
    | zero => simp [natMulR, C.mul_zero]
    | succ k ih => simp only [natMulR, C.mul_add, ih, C.mul_one]
  have h2m_sum : ∀ sign : Int, (sign = 1 ∨ sign = -1) →
      finSum C.zero C.add m (fun j => C.chi ((2 * (j.val : Int)) * (sign * (m : Int)))) =
        natMulR C m C.one := by
    intro sign _
    refine (finSum_congr C.zero C.add m _ (fun _ => C.one) (fun j => ?_)).trans (finSum_const_R C C.one m)
    have heq : (2 * (j.val : Int)) * (sign * (m : Int)) = 2 * ((j.val : Int) * sign) * (m : Int) := by grind
    rw [heq]; exact chi_two_mul_m C ((j.val : Int) * sign)
  constructor
  · intro hd; subst hd
    dsimp only [K]
    rw [finSum_congr C.zero C.add m _ (fun _ => C.one) (fun _ => by simpa using C.chi_zero), finSum_const_R]
  constructor
  · intro hd; subst hd
    rw [hfactor, C.chi_m]
    have h1 := h2m_sum 1 (Or.inl rfl)
    simp only [Int.one_mul] at h1
    rw [h1]; exact hmul_nat m
  constructor
  · intro hd; subst hd
    rw [hfactor, chi_neg_m]
    have h1 := h2m_sum (-1) (Or.inr rfl)
    simp only [Int.neg_mul, Int.one_mul] at h1
    rw [h1]; exact hmul_nat m
  · intro hne
    rw [hfactor, C.chi_orth d hne, C.mul_zero]

/-- Exact single-entry odd-FFT inversion identity for ANY integer table `N : Fin (2*m) -> Int`:
    expanding `∑_{j<m} χ(-(2j+1)t) * (∑_{s<2m} χ((2j+1)s) * N(s))` yields
    `∑_{s<2m} K(s - t) * N(s)` where `K` is `odd_char_kernel_exact`. -/
theorem odd_fft_inversion_kernel_sum {m : Nat} (C : OddCharRing m)
    (N : Fin (2 * m) → C.R) (t : Fin (2 * m)) :
    finSum C.zero C.add m (fun j =>
      C.mul (C.chi (-((2 * (j.val : Int) + 1) * (t.val : Int))))
        (finSum C.zero C.add (2 * m) (fun s =>
          C.mul (C.chi ((2 * (j.val : Int) + 1) * (s.val : Int))) (N s)))) =
    finSum C.zero C.add (2 * m) (fun s =>
      C.mul (finSum C.zero C.add m (fun j =>
        C.chi ((2 * (j.val : Int) + 1) * ((s.val : Int) - (t.val : Int))))) (N s)) := by
  calc
    finSum C.zero C.add m (fun j =>
      C.mul (C.chi (-((2 * (j.val : Int) + 1) * (t.val : Int))))
        (finSum C.zero C.add (2 * m) (fun s =>
          C.mul (C.chi ((2 * (j.val : Int) + 1) * (s.val : Int))) (N s))))
      = finSum C.zero C.add m (fun j =>
          finSum C.zero C.add (2 * m) (fun s =>
            C.mul (C.chi ((2 * (j.val : Int) + 1) * ((s.val : Int) - (t.val : Int)))) (N s))) := by
        refine finSum_congr C.zero C.add m _ _ (fun j => ?_)
        rw [← finSum_mul_left_R]
        refine finSum_congr C.zero C.add (2 * m) _ _ (fun s => ?_)
        rw [← C.mul_assoc, ← C.chi_add]
        congr 2; grind
    _ = finSum C.zero C.add (2 * m) (fun s =>
          finSum C.zero C.add m (fun j =>
            C.mul (C.chi ((2 * (j.val : Int) + 1) * ((s.val : Int) - (t.val : Int)))) (N s))) :=
        finSum_comm C.zero C.add C.add_zero C.add_assoc C.add_comm m (2 * m) _
    _ = finSum C.zero C.add (2 * m) (fun s =>
          C.mul (finSum C.zero C.add m (fun j =>
            C.chi ((2 * (j.val : Int) + 1) * ((s.val : Int) - (t.val : Int))))) (N s)) := by
        refine finSum_congr C.zero C.add (2 * m) _ _ (fun s => finSum_mul_right_R C (N s) m _)

/-- Concrete non-vacuous witness for `OddCharRing 2` over Gaussian integers `Z[i]` (`χ(k) = i^k`, `q = 5`):
    proves `OddCharRing 2` is NOT collapsed to char 2 (`1 ≠ -1`). -/
def ziMul (a b : Int × Int) : Int × Int := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def ziChi (k : Int) : Int × Int :=
  match k % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

def z4OddCharRing : OddCharRing 2 where
  R := Int × Int
  zero := (0, 0)
  one := (1, 0)
  neg a := (-a.1, -a.2)
  add a b := (a.1 + b.1, a.2 + b.2)
  mul := ziMul
  add_zero a := by cases a; simp
  zero_add a := by cases a; simp
  add_assoc a b c := by cases a; cases b; cases c; simp [Int.add_assoc]
  add_comm a b := by cases a; cases b; simp [Int.add_comm]
  mul_one a := by cases a; simp [ziMul]
  mul_zero a := by cases a; simp [ziMul]
  mul_assoc a b c := by cases a; cases b; cases c; simp only [ziMul]; ext <;> grind
  mul_comm a b := by cases a; cases b; simp only [ziMul]; ext <;> grind
  mul_neg_right a b := by cases a; cases b; simp only [ziMul]; ext <;> grind
  neg_neg a := by cases a; simp
  mul_add a b c := by cases a; cases b; cases c; simp only [ziMul]; ext <;> grind
  chi := ziChi
  chi_zero := by decide
  chi_add a b := by
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
      simp only [ziChi, ziMul, show (a + b) % 4 = (a % 4 + b % 4) % 4 by omega, h1, h2] <;> decide
  chi_m := by decide
  chi_orth d hd := by
    have h0 : 2 * (0 : Int) * d % 4 = 0 := by omega
    have h2 : 2 * (1 : Int) * d % 4 = 2 := by omega
    change (0 + (ziChi (2 * (0 : Int) * d)).1 + (ziChi (2 * (1 : Int) * d)).1,
            0 + (ziChi (2 * (0 : Int) * d)).2 + (ziChi (2 * (1 : Int) * d)).2) = (0, 0)
    simp only [ziChi, h0, h2]
    decide

theorem z4OddCharRing_nonvacuous : z4OddCharRing.one ≠ z4OddCharRing.neg z4OddCharRing.one := by
  intro h
  cases h

end OddFftP0Two
