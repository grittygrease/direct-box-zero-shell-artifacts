/-!
Paper 25 Open Gap (A): Uniform `Env-1/8` Fine-Alias, Coarse-Alias,
Fourier-Tail, `L^1`-Norm, Linear-Slope, and ATAP Thm. 19.3 Bounds.

Standalone zero-import Lean `4.36.0` module.
- Zero external imports (`Init` only).
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
- Zero `Classical.choice` (constructive `Nat`/`Int` + abstract `RealExp` model).
- 100% `#print axioms` coverage within `{propext, Quot.sound}`.

Conventions:
- `RealExp` packages a commutative ordered ring `R` with `exp : R → R`,
  `pi, ln2 : R` satisfying `exp 0 = 1`, `exp (x + y) = exp x * exp y`,
  `0 < exp x`, `1 + x ≤ exp x`, `exp ln2 = 2`, `∀ x (n : Nat), 0 < n → ∃ y, n * y = x`,
  `31415926 / 10^7 ≤ pi ≤ 31415927 / 10^7`, and
  `6931471 / 10^7 ≤ ln2 ≤ 6931472 / 10^7`
  (all satisfied by `(ℝ, Real.exp, π, ln 2)`).
- Every numeric `exp` and dyadic power bound is certified by an explicit
  multiplication-only witness chain verified in the Lean kernel (no `Float`,
  no `native_decide`, no unverified external computation).
- Analytic scope boundary (outside Lean): Poisson summation identity,
  continuous integral representations of `f, g, g_c, h_c, ĝ, ĥ_c`,
  holomorphy of integrands inside `E_{1.8}` / `E_4`, and ATAP Thm. 19.3 itself.
-/

namespace DirectBoxEnv18

/-! ## Section 1: Exact Integer Helpers (`ceilDiv`, `isqrt`, `bitLen`, `pow2Ceil`) -/

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

theorem ceilDiv_le_of_le_mul {a b k : Nat} (hb : 0 < b) (h : a ≤ k * b) : ceilDiv a b ≤ k := by
  unfold ceilDiv
  have h1 : a + b - 1 < (k + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  cases Nat.lt_or_ge ((a + b - 1) / b) (k + 1) with
  | inl h2 => omega
  | inr h2 =>
    have hmul : (k + 1) * b ≤ ((a + b - 1) / b) * b := Nat.mul_le_mul_right b h2
    have hdiv : ((a + b - 1) / b) * b ≤ a + b - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (a + b - 1) b
    omega

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow_eq_mul_pow {b a c d : Nat} (h : a = c + d) : b ^ a = b ^ c * b ^ d := by
  rw [h, Nat.pow_add]

private theorem pow_pos {b : Nat} (hb : 0 < b) (k : Nat) : 0 < b ^ k := by
  induction k with
  | zero => simp [Nat.pow_zero]
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

private theorem le_ind {P : Nat → Prop} {m n : Nat} (h : m ≤ n) (hbase : P m)
    (hstep : ∀ k, m ≤ k → P k → P (k + 1)) : P n := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact hbase
  | succ k ih =>
    by_cases heq : m = k + 1
    · rwa [← heq]
    · exact hstep k (by omega) (ih (by omega))

theorem le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h1 : (a + b - 1) = ((a + b - 1) / b) * b + (a + b - 1) % b := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

/-- Fast binary integer square root `⌊√n⌋` with exact zero-import specification. -/
def isqrt : Nat → Nat
  | n =>
    if h : n < 2 then n
    else
      have : n / 4 < n := Nat.div_lt_self (by omega) (by omega)
      let s := isqrt (n / 4) * 2
      if (s + 1) * (s + 1) ≤ n then s + 1 else s
termination_by n => n

theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [isqrt]
    by_cases h : n < 2
    · rw [dite_eq_left h]
      cases n with
      | zero => exact ⟨Nat.le_refl 0, by decide⟩
      | succ k => cases k with | zero => exact ⟨Nat.le_refl 1, by decide⟩ | succ j => omega
    · rw [dite_eq_right h]
      dsimp only
      have hlt : n / 4 < n := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (n / 4) hlt; have hlo := hih.1; have hhi := hih.2
      let s := isqrt (n / 4) * 2
      have hs_lo : s * s ≤ n := by
        have : s * s = 4 * (isqrt (n / 4) * isqrt (n / 4)) := by
          dsimp only [s]
          calc (isqrt (n / 4) * 2) * (isqrt (n / 4) * 2)
              = (2 * 2) * (isqrt (n / 4) * isqrt (n / 4)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = _ := rfl
        rw [this]
        have := Nat.mul_le_mul_left 4 hlo
        have := Nat.mul_div_le n 4
        omega
      have hs_hi : n < (s + 2) * (s + 2) := by
        have : (s + 2) * (s + 2) = 4 * ((isqrt (n / 4) + 1) * (isqrt (n / 4) + 1)) := by
          have he : s + 2 = 2 * (isqrt (n / 4) + 1) := by dsimp only [s]; omega
          rw [he]
          calc (2 * (isqrt (n / 4) + 1)) * (2 * (isqrt (n / 4) + 1))
              = (2 * 2) * ((isqrt (n / 4) + 1) * (isqrt (n / 4) + 1)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = _ := rfl
        rw [this]
        have h1 : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
        have h2 : n % 4 < 4 := Nat.mod_lt n (by omega)
        have h3 : n / 4 + 1 ≤ (isqrt (n / 4) + 1) * (isqrt (n / 4) + 1) := hhi
        omega
      by_cases hc : (s + 1) * (s + 1) ≤ n
      · rw [ite_eq_left hc]; exact ⟨hc, by rwa [Nat.add_assoc]⟩
      · rw [ite_eq_right hc]; exact ⟨hs_lo, Nat.lt_of_not_ge hc⟩

theorem isqrt_eq_of_bounds {n r : Nat} (hlo : r * r ≤ n) (hhi : n < (r + 1) * (r + 1)) :
    isqrt n = r := by
  have hs := isqrt_spec n
  by_cases h1 : isqrt n < r
  · have := Nat.mul_le_mul (show isqrt n + 1 ≤ r by omega) (show isqrt n + 1 ≤ r by omega); omega
  · by_cases h2 : r < isqrt n
    · have := Nat.mul_le_mul (show r + 1 ≤ isqrt n by omega) (show r + 1 ≤ isqrt n by omega); omega
    · omega

theorem isqrt_le {n : Nat} : isqrt n * isqrt n ≤ n := (isqrt_spec n).1
theorem lt_succ_isqrt {n : Nat} : n < (isqrt n + 1) * (isqrt n + 1) := (isqrt_spec n).2

theorem le_isqrt {k n : Nat} (h : k * k ≤ n) : k ≤ isqrt n := by
  by_cases hgt : isqrt n < k
  · have h1 : isqrt n + 1 ≤ k := hgt
    have h2 : (isqrt n + 1) * (isqrt n + 1) ≤ k * k := Nat.mul_le_mul h1 h1
    have h3 := lt_succ_isqrt (n := n)
    omega
  · omega

theorem isqrt_mono {a b : Nat} (h : a ≤ b) : isqrt a ≤ isqrt b :=
  le_isqrt (Nat.le_trans isqrt_le h)

def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
    bitLen ((n + 1) / 2) + 1
termination_by n => n

theorem le_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [bitLen]
    | succ m =>
      rw [bitLen]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have hih := ih ((m + 1) / 2) hlt
      rw [Nat.pow_succ]
      omega

theorem pow_bitLen_pred_le {n : Nat} (hn : 0 < n) : 2 ^ (bitLen n - 1) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [bitLen]
      cases hm : (m + 1) / 2 with
      | zero =>
        simp [bitLen]
      | succ k =>
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        have hih := ih ((m + 1) / 2) hlt (by omega)
        rw [hm] at hih
        have hbl_pos : 1 ≤ bitLen (k + 1) := by rw [bitLen]; omega
        have hpow_eq : 2 ^ (bitLen (k + 1) + 1 - 1) = 2 ^ (bitLen (k + 1) - 1) * 2 := by
          have : bitLen (k + 1) + 1 - 1 = (bitLen (k + 1) - 1) + 1 := by omega
          rw [this, Nat.pow_succ]
        rw [hpow_eq]
        omega

theorem bitLen_mono {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero => simp [bitLen]
    | succ m =>
      cases b with
      | zero => omega
      | succ n =>
        rw [bitLen, bitLen]
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        exact Nat.add_le_add_right (ih _ hlt (Nat.div_le_div_right h)) 1

def pow2Ceil (x : Nat) : Nat := 2 ^ bitLen (x - 1)

theorem le_pow2Ceil {x : Nat} (hx : 1 ≤ x) : x ≤ pow2Ceil x := by
  unfold pow2Ceil
  have := le_pow_bitLen (x - 1)
  omega

theorem pow2Ceil_lt_two_mul {x : Nat} (hx : 2 ≤ x) : pow2Ceil x < 2 * x := by
  unfold pow2Ceil
  have hle := pow_bitLen_pred_le (n := x - 1) (by omega)
  have hbl_pos : 1 ≤ bitLen (x - 1) := by
    cases h : x - 1 with
    | zero => omega
    | succ k => rw [bitLen]; omega
  have hpow : 2 ^ bitLen (x - 1) = 2 * 2 ^ (bitLen (x - 1) - 1) := by
    conv => lhs; rw [show bitLen (x - 1) = (bitLen (x - 1) - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

theorem pow2Ceil_mono {a b : Nat} (h : a ≤ b) : pow2Ceil a ≤ pow2Ceil b :=
  Nat.pow_le_pow_right (by omega) (bitLen_mono (by omega))

theorem pow2Ceil_dvd {a b : Nat} (h : a ≤ b) : pow2Ceil a ∣ pow2Ceil b :=
  Nat.pow_dvd_pow 2 (bitLen_mono (by omega))

theorem bitLen_eq_of_bounds {n k : Nat} (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) ≤ n) (hhi : n < 2 ^ k) :
    bitLen n = k := by
  have h1 := le_pow_bitLen n
  have h2 := pow_bitLen_pred_le (n := n) (by have := two_pow_pos (k - 1); omega)
  by_cases hlt : bitLen n < k
  · have : 2 ^ bitLen n ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
  · by_cases hgt : k < bitLen n
    · have : 2 ^ k ≤ 2 ^ (bitLen n - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    · omega

theorem is_pow2_pow2Ceil (x : Nat) : ∃ k : Nat, pow2Ceil x = 2 ^ k :=
  ⟨bitLen (x - 1), rfl⟩

/-! ## Section 2: Exact `Env-1/8` Step Schedules (`d0P2`, `dcP2`, `xiCode1000`) -/

def d0Ceil (m : Nat) : Nat := isqrt (ceilDiv (707 * m) 100 + 41) + 3
def dcCeil (m : Nat) : Nat := isqrt (ceilDiv (354 * m) 100 + 31) + 3
def d0P2 (m : Nat) : Nat := pow2Ceil (d0Ceil m)
def dcP2 (m : Nat) : Nat := pow2Ceil (dcCeil m)
def xiCode1000 (m : Nat) : Nat := isqrt (194000 * m + 4000000) + 1000
def env18BandP2 (m : Nat) : Nat := 2 * ceilDiv (xiCode1000 m * d0P2 m) 1000
def env18CoarseP2 (m : Nat) : Nat := 2 * ceilDiv (xiCode1000 m * dcP2 m) 1000 + 1
def env18CurN (m twoJs : Nat) : Nat := env18CoarseP2 m + twoJs * env18BandP2 m

theorem d0Ceil_ge_three (m : Nat) : 3 ≤ d0Ceil m := by unfold d0Ceil; omega
theorem dcCeil_ge_three (m : Nat) : 3 ≤ dcCeil m := by unfold dcCeil; omega

theorem d0Ceil_mono {m1 m2 : Nat} (h : m1 ≤ m2) : d0Ceil m1 ≤ d0Ceil m2 := by
  unfold d0Ceil ceilDiv
  have h1 : (707 * m1 + 100 - 1) / 100 ≤ (707 * m2 + 100 - 1) / 100 :=
    Nat.div_le_div_right (by omega)
  have h2 := isqrt_mono (Nat.add_le_add_right h1 41)
  omega

theorem dcCeil_mono {m1 m2 : Nat} (h : m1 ≤ m2) : dcCeil m1 ≤ dcCeil m2 := by
  unfold dcCeil ceilDiv
  have h1 : (354 * m1 + 100 - 1) / 100 ≤ (354 * m2 + 100 - 1) / 100 :=
    Nat.div_le_div_right (by omega)
  have h2 := isqrt_mono (Nat.add_le_add_right h1 31)
  omega

theorem d0P2_nesting {m1 m2 : Nat} (h : m1 ≤ m2) :
    d0P2 m1 ≤ d0P2 m2 ∧ d0P2 m1 ∣ d0P2 m2 :=
  ⟨pow2Ceil_mono (d0Ceil_mono h), pow2Ceil_dvd (d0Ceil_mono h)⟩

theorem dcP2_nesting {m1 m2 : Nat} (h : m1 ≤ m2) :
    dcP2 m1 ≤ dcP2 m2 ∧ dcP2 m1 ∣ dcP2 m2 :=
  ⟨pow2Ceil_mono (dcCeil_mono h), pow2Ceil_dvd (dcCeil_mono h)⟩

theorem d0P2_is_pow2 (m : Nat) : ∃ k : Nat, d0P2 m = 2 ^ k := is_pow2_pow2Ceil _
theorem dcP2_is_pow2 (m : Nat) : ∃ k : Nat, dcP2 m = 2 ^ k := is_pow2_pow2Ceil _

theorem d0P2_ge_8 (m : Nat) : 8 ≤ d0P2 m := by
  have h1 : 9 ≤ d0Ceil m := by
    unfold d0Ceil
    have : 6 ≤ isqrt (ceilDiv (707 * m) 100 + 41) := le_isqrt (by omega)
    omega
  exact Nat.le_trans (show 8 ≤ d0Ceil m by omega) (le_pow2Ceil (by omega))

theorem dcP2_ge_8 (m : Nat) : 8 ≤ dcP2 m := by
  have h1 : 8 ≤ dcCeil m := by
    unfold dcCeil
    have : 5 ≤ isqrt (ceilDiv (354 * m) 100 + 31) := le_isqrt (by omega)
    omega
  exact Nat.le_trans h1 (le_pow2Ceil (by omega))

theorem d0P2_step_sq_gt (m : Nat) : 707 * m + 4100 < 100 * (d0P2 m - 2) * (d0P2 m - 2) := by
  have hge : d0Ceil m ≤ d0P2 m := le_pow2Ceil (by have := d0Ceil_ge_three m; omega)
  have hsub : isqrt (ceilDiv (707 * m) 100 + 41) + 1 ≤ d0P2 m - 2 := by
    unfold d0Ceil at hge; omega
  have hsq1 : ceilDiv (707 * m) 100 + 41 < (isqrt (ceilDiv (707 * m) 100 + 41) + 1) * (isqrt (ceilDiv (707 * m) 100 + 41) + 1) :=
    lt_succ_isqrt
  have hsq2 : (isqrt (ceilDiv (707 * m) 100 + 41) + 1) * (isqrt (ceilDiv (707 * m) 100 + 41) + 1) ≤ (d0P2 m - 2) * (d0P2 m - 2) :=
    Nat.mul_le_mul hsub hsub
  have hc : 707 * m ≤ ceilDiv (707 * m) 100 * 100 := le_ceilDiv_mul (by omega)
  have hfin : 707 * m + 4100 < 100 * ((d0P2 m - 2) * (d0P2 m - 2)) := by
    have : ceilDiv (707 * m) 100 + 41 < (d0P2 m - 2) * (d0P2 m - 2) := Nat.lt_of_lt_of_le hsq1 hsq2
    omega
  simpa [Nat.mul_assoc] using hfin

theorem dcP2_step_sq_gt (m : Nat) : 354 * m + 3100 < 100 * (dcP2 m - 2) * (dcP2 m - 2) := by
  have hge : dcCeil m ≤ dcP2 m := le_pow2Ceil (by have := dcCeil_ge_three m; omega)
  have hsub : isqrt (ceilDiv (354 * m) 100 + 31) + 1 ≤ dcP2 m - 2 := by
    unfold dcCeil at hge; omega
  have hsq1 : ceilDiv (354 * m) 100 + 31 < (isqrt (ceilDiv (354 * m) 100 + 31) + 1) * (isqrt (ceilDiv (354 * m) 100 + 31) + 1) :=
    lt_succ_isqrt
  have hsq2 : (isqrt (ceilDiv (354 * m) 100 + 31) + 1) * (isqrt (ceilDiv (354 * m) 100 + 31) + 1) ≤ (dcP2 m - 2) * (dcP2 m - 2) :=
    Nat.mul_le_mul hsub hsub
  have hc : 354 * m ≤ ceilDiv (354 * m) 100 * 100 := le_ceilDiv_mul (by omega)
  have hfin : 354 * m + 3100 < 100 * ((dcP2 m - 2) * (dcP2 m - 2)) := by
    have : ceilDiv (354 * m) 100 + 31 < (dcP2 m - 2) * (dcP2 m - 2) := Nat.lt_of_lt_of_le hsq1 hsq2
    omega
  simpa [Nat.mul_assoc] using hfin

theorem xiCode1000_sq_gt (m : Nat) :
    194000 * m + 4000000 < (xiCode1000 m - 999) * (xiCode1000 m - 999) := by
  unfold xiCode1000
  have heq : isqrt (194000 * m + 4000000) + 1000 - 999 = isqrt (194000 * m + 4000000) + 1 := by omega
  rw [heq]
  exact lt_succ_isqrt

theorem xiCode1000_ge_3000 (m : Nat) : 3000 ≤ xiCode1000 m := by
  unfold xiCode1000
  have : 2000 ≤ isqrt (194000 * m + 4000000) := le_isqrt (by omega)
  omega

private theorem two_mul_le_sq_sum (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  have haux : ∀ x y : Nat, y ≤ x → 2 * (x * y) ≤ x * x + y * y := by
    intro x y hyx
    let d := x - y
    have hd : x = y + d := by omega
    have hL : 2 * (x * y) = 2 * (y * y) + 2 * (d * y) := by
      rw [hd, Nat.add_mul]; omega
    have hR : x * x + y * y = 2 * (y * y) + 2 * (d * y) + d * d := by
      rw [hd, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y d]; omega
    rw [hL, hR]; omega
  cases Nat.le_total b a with
  | inl h => exact haux a b h
  | inr h => rw [Nat.mul_comm a b, Nat.add_comm (a * a)]; exact haux b a h

private theorem sq_add_le_two_sq (a b : Nat) : (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have ham := two_mul_le_sq_sum a b
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]; omega
  omega

theorem env18_linear_slope_band (m : Nat) : env18BandP2 m ≤ 16 * (m + 16) := by
  unfold env18BandP2
  have hd0 : d0P2 m ≤ 2 * d0Ceil m := Nat.le_of_lt (pow2Ceil_lt_two_mul (by have := d0Ceil_ge_three m; omega))
  have hs_d : isqrt (ceilDiv (707 * m) 100 + 41) ≤ isqrt (8 * m + 42) :=
    isqrt_mono (by unfold ceilDiv; omega)
  have h2ab_d : d0Ceil m * d0Ceil m ≤ 16 * (m + 16) := by
    unfold d0Ceil
    have hsd : isqrt (ceilDiv (707 * m) 100 + 41) * isqrt (ceilDiv (707 * m) 100 + 41) ≤ 8 * m + 42 :=
      Nat.le_trans (Nat.mul_le_mul hs_d hs_d) isqrt_le
    have := sq_add_le_two_sq (isqrt (ceilDiv (707 * m) 100 + 41)) 3
    omega
  have h2ab_x : xiCode1000 m * xiCode1000 m ≤ 1000000 * (m + 16) := by
    unfold xiCode1000
    have hsx : isqrt (194000 * m + 4000000) * isqrt (194000 * m + 4000000) ≤ 194000 * m + 4000000 := isqrt_le
    have := sq_add_le_two_sq (isqrt (194000 * m + 4000000)) 1000
    omega
  have hd0_sq : d0P2 m * d0P2 m ≤ 4 * (16 * (m + 16)) := by
    calc d0P2 m * d0P2 m
        ≤ (2 * d0Ceil m) * (2 * d0Ceil m) := Nat.mul_le_mul hd0 hd0
      _ = 4 * (d0Ceil m * d0Ceil m) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 4 * (16 * (m + 16)) := Nat.mul_le_mul_left 4 h2ab_d
  have hprod_sq : (xiCode1000 m * d0P2 m) * (xiCode1000 m * d0P2 m) ≤ (8000 * (m + 16)) * (8000 * (m + 16)) := by
    calc (xiCode1000 m * d0P2 m) * (xiCode1000 m * d0P2 m)
        = (xiCode1000 m * xiCode1000 m) * (d0P2 m * d0P2 m) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (1000000 * (m + 16)) * (4 * (16 * (m + 16))) := Nat.mul_le_mul h2ab_x hd0_sq
      _ = (1000000 * (4 * 16)) * ((m + 16) * (m + 16)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (8000 * 8000) * ((m + 16) * (m + 16)) := by rfl
      _ = (8000 * (m + 16)) * (8000 * (m + 16)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hprod : xiCode1000 m * d0P2 m ≤ (8 * (m + 16)) * 1000 := by
    have h8 : xiCode1000 m * d0P2 m ≤ 8000 * (m + 16) := by
      by_cases hgt : 8000 * (m + 16) < xiCode1000 m * d0P2 m
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
      · omega
    calc xiCode1000 m * d0P2 m ≤ 8000 * (m + 16) := h8
      _ = (8 * 1000) * (m + 16) := by rfl
      _ = (8 * (m + 16)) * 1000 := by rw [Nat.mul_assoc 8, Nat.mul_comm 1000, ← Nat.mul_assoc]
  have hcd := ceilDiv_le_of_le_mul (by omega) hprod
  omega

theorem env18_linear_slope_coarse (m : Nat) : env18CoarseP2 m ≤ 16 * (m + 16) := by
  unfold env18CoarseP2
  have hdc : dcP2 m ≤ 2 * dcCeil m := Nat.le_of_lt (pow2Ceil_lt_two_mul (by have := dcCeil_ge_three m; omega))
  have hs_c : isqrt (ceilDiv (354 * m) 100 + 31) ≤ isqrt (4 * m + 32) :=
    isqrt_mono (by unfold ceilDiv; omega)
  have h2ab_c : dcCeil m * dcCeil m ≤ 8 * (m + 16) := by
    unfold dcCeil
    have hsc : isqrt (ceilDiv (354 * m) 100 + 31) * isqrt (ceilDiv (354 * m) 100 + 31) ≤ 4 * m + 32 :=
      Nat.le_trans (Nat.mul_le_mul hs_c hs_c) isqrt_le
    have := sq_add_le_two_sq (isqrt (ceilDiv (354 * m) 100 + 31)) 3
    omega
  have h2ab_x : xiCode1000 m * xiCode1000 m ≤ 1000000 * (m + 16) := by
    unfold xiCode1000
    have hsx : isqrt (194000 * m + 4000000) * isqrt (194000 * m + 4000000) ≤ 194000 * m + 4000000 := isqrt_le
    have := sq_add_le_two_sq (isqrt (194000 * m + 4000000)) 1000
    omega
  have hdc_sq : dcP2 m * dcP2 m ≤ 4 * (8 * (m + 16)) := by
    calc dcP2 m * dcP2 m
        ≤ (2 * dcCeil m) * (2 * dcCeil m) := Nat.mul_le_mul hdc hdc
      _ = 4 * (dcCeil m * dcCeil m) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 4 * (8 * (m + 16)) := Nat.mul_le_mul_left 4 h2ab_c
  have hprod_sq : (xiCode1000 m * dcP2 m) * (xiCode1000 m * dcP2 m) ≤ (6000 * (m + 16)) * (6000 * (m + 16)) := by
    calc (xiCode1000 m * dcP2 m) * (xiCode1000 m * dcP2 m)
        = (xiCode1000 m * xiCode1000 m) * (dcP2 m * dcP2 m) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (1000000 * (m + 16)) * (4 * (8 * (m + 16))) := Nat.mul_le_mul h2ab_x hdc_sq
      _ ≤ (6000 * (m + 16)) * (6000 * (m + 16)) := by
        have h1 : (1000000 * (m + 16)) * (4 * (8 * (m + 16))) = 32000000 * ((m + 16) * (m + 16)) := by
          calc _ = (1000000 * (4 * 8)) * ((m + 16) * (m + 16)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = _ := by rfl
        have h2 : (6000 * (m + 16)) * (6000 * (m + 16)) = 36000000 * ((m + 16) * (m + 16)) := by
          calc _ = (6000 * 6000) * ((m + 16) * (m + 16)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = _ := by rfl
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ (by omega)
  have hprod : xiCode1000 m * dcP2 m ≤ (6 * (m + 16)) * 1000 := by
    have h6 : xiCode1000 m * dcP2 m ≤ 6000 * (m + 16) := by
      by_cases hgt : 6000 * (m + 16) < xiCode1000 m * dcP2 m
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
      · omega
    calc xiCode1000 m * dcP2 m ≤ 6000 * (m + 16) := h6
      _ = (6 * 1000) * (m + 16) := rfl
      _ = (6 * (m + 16)) * 1000 := by rw [Nat.mul_assoc 6, Nat.mul_comm 1000, ← Nat.mul_assoc]
  have hcd := ceilDiv_le_of_le_mul (by omega) hprod
  omega

/-- Uniform linear-tail slope bound (`verify_paper25_direct_box.py:4965–4966`). -/
theorem env18_cur_n_linear_slope (m twoJs : Nat) :
    env18CurN m twoJs ≤ (twoJs + 1) * 16 * (m + 16) := by
  unfold env18CurN
  calc env18CoarseP2 m + twoJs * env18BandP2 m
      ≤ 16 * (m + 16) + twoJs * (16 * (m + 16)) :=
        Nat.add_le_add (env18_linear_slope_coarse m) (Nat.mul_le_mul_left twoJs (env18_linear_slope_band m))
    _ = (twoJs + 1) * 16 * (m + 16) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_comm]; simp only [Nat.mul_comm, Nat.mul_left_comm]

/-! ## Section 3: Abstract `RealExp` Model & Multiplication-Only Squaring Chains -/

structure RealExp where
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

namespace RealExp

variable (M : RealExp)

def sub (x y : M.R) : M.R := M.add x (M.neg y)
def ofNat (n : Nat) : M.R := M.ofInt (Int.ofNat n)
def npow (x : M.R) : Nat → M.R
  | 0 => M.one
  | k + 1 => M.mul (npow x k) x

theorem zero_add (x : M.R) : M.add M.zero x = x := by rw [M.add_comm, M.add_zero]
theorem neg_add_cancel (x : M.R) : M.add (M.neg x) x = M.zero := by rw [M.add_comm, M.add_neg_cancel]
theorem one_mul (x : M.R) : M.mul M.one x = x := by rw [M.mul_comm, M.mul_one]
theorem zero_mul (x : M.R) : M.mul M.zero x = M.zero := by rw [M.mul_comm, M.mul_zero]

theorem right_distrib (x y z : M.R) : M.mul (M.add x y) z = M.add (M.mul x z) (M.mul y z) := by
  rw [M.mul_comm, M.left_distrib, M.mul_comm z x, M.mul_comm z y]

theorem add_left_comm (x y z : M.R) : M.add x (M.add y z) = M.add y (M.add x z) := by
  rw [← M.add_assoc, M.add_comm x y, M.add_assoc]

theorem mul_left_comm (x y z : M.R) : M.mul x (M.mul y z) = M.mul y (M.mul x z) := by
  rw [← M.mul_assoc, M.mul_comm x y, M.mul_assoc]

theorem div_nat_exists' (x : M.R) (n : Nat) (hn : 0 < n) : ∃ y, M.mul (M.ofNat n) y = x :=
  M.div_nat_exists x n hn

theorem mul_neg (x y : M.R) : M.mul x (M.neg y) = M.neg (M.mul x y) := by
  have h1 : M.add (M.mul x y) (M.mul x (M.neg y)) = M.zero := by
    rw [← M.left_distrib, M.add_neg_cancel, M.mul_zero]
  have h2 := congrArg (M.add (M.neg (M.mul x y))) h1
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, M.add_zero] at h2
  exact h2

theorem neg_mul (x y : M.R) : M.mul (M.neg x) y = M.neg (M.mul x y) := by
  rw [M.mul_comm, M.mul_neg, M.mul_comm]

theorem neg_neg (x : M.R) : M.neg (M.neg x) = x := by
  have h2 := congrArg (fun t => M.add t (M.neg (M.neg x))) (M.add_neg_cancel x)
  rw [M.add_assoc, M.add_neg_cancel, M.add_zero, M.zero_add] at h2
  exact h2.symm

theorem neg_add (a b : M.R) : M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have hz : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    calc M.add (M.add a b) (M.add (M.neg a) (M.neg b))
        = M.add (M.add a (M.neg a)) (M.add b (M.neg b)) := by
            simp only [M.add_assoc, M.add_left_comm]
      _ = M.zero := by rw [M.add_neg_cancel, M.add_neg_cancel, M.add_zero]
  have hz2 := congrArg (M.add (M.neg (M.add a b))) hz
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, M.add_zero] at hz2
  exact hz2.symm

theorem add_le_add_right {x y : M.R} (z : M.R) (h : M.le x y) : M.le (M.add x z) (M.add y z) := by
  rw [M.add_comm x z, M.add_comm y z]; exact M.add_le_add_left z h

theorem add_lt_add_right {x y : M.R} (z : M.R) (h : M.lt x y) : M.lt (M.add x z) (M.add y z) := by
  rw [M.add_comm x z, M.add_comm y z]; exact M.add_lt_add_left z h

theorem add_le_add {a b c d : M.R} (h1 : M.le a b) (h2 : M.le c d) :
    M.le (M.add a c) (M.add b d) :=
  M.le_trans (M.add_le_add_right c h1) (M.add_le_add_left b h2)

theorem add_lt_add_of_le_of_lt {a b c d : M.R} (h1 : M.le a b) (h2 : M.lt c d) :
    M.lt (M.add a c) (M.add b d) :=
  M.lt_of_le_of_lt (M.add_le_add_right c h1) (M.add_lt_add_left b h2)

theorem add_lt_add_of_lt_of_le {a b c d : M.R} (h1 : M.lt a b) (h2 : M.le c d) :
    M.lt (M.add a c) (M.add b d) :=
  M.lt_of_lt_of_le (M.add_lt_add_right c h1) (M.add_le_add_left b h2)

theorem mul_le_mul_of_nonneg_right {x y : M.R} (z : M.R) (hz : M.le M.zero z) (h : M.le x y) :
    M.le (M.mul x z) (M.mul y z) := by
  rw [M.mul_comm x z, M.mul_comm y z]; exact M.mul_le_mul_of_nonneg_left z hz h

theorem mul_lt_mul_of_pos_right {x y : M.R} (z : M.R) (hz : M.lt M.zero z) (h : M.lt x y) :
    M.lt (M.mul x z) (M.mul y z) := by
  rw [M.mul_comm x z, M.mul_comm y z]; exact M.mul_lt_mul_of_pos_left z hz h

theorem mul_le_mul {a b c d : M.R} (hab : M.le a b) (hcd : M.le c d)
    (hc : M.le M.zero c) (hb : M.le M.zero b) : M.le (M.mul a c) (M.mul b d) :=
  M.le_trans (M.mul_le_mul_of_nonneg_right c hc hab) (M.mul_le_mul_of_nonneg_left b hb hcd)

theorem mul_nonneg {a b : M.R} (ha : M.le M.zero a) (hb : M.le M.zero b) :
    M.le M.zero (M.mul a b) := by
  have h := M.mul_le_mul_of_nonneg_left a ha hb; rwa [M.mul_zero] at h

theorem mul_pos {a b : M.R} (ha : M.lt M.zero a) (hb : M.lt M.zero b) :
    M.lt M.zero (M.mul a b) := by
  have h := M.mul_lt_mul_of_pos_left a ha hb; rwa [M.mul_zero] at h

theorem sub_nonneg_of_le {x y : M.R} (h : M.le y x) : M.le M.zero (M.sub x y) := by
  unfold sub; have := M.add_le_add_right (M.neg y) h; rwa [M.add_neg_cancel] at this

theorem le_of_sub_nonneg {x y : M.R} (h : M.le M.zero (M.sub x y)) : M.le y x := by
  unfold sub at h
  have h2 := M.add_le_add_right y h
  rw [M.zero_add, M.add_assoc, M.neg_add_cancel, M.add_zero] at h2; exact h2

theorem neg_le_neg {x y : M.R} (h : M.le x y) : M.le (M.neg y) (M.neg x) := by
  have h1 := M.add_le_add_left (M.neg x) h
  rw [M.neg_add_cancel] at h1
  have h2 := M.add_le_add_right (M.neg y) h1
  rw [M.zero_add, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2; exact h2

theorem ofNat_zero : M.ofNat 0 = M.zero := M.ofInt_zero
theorem ofNat_one : M.ofNat 1 = M.one := M.ofInt_one

theorem ofNat_pos {n : Nat} (hn : 0 < n) : M.lt M.zero (M.ofNat n) := by
  unfold ofNat; rw [← M.ofInt_zero, M.ofInt_lt_iff]; exact Int.ofNat_lt.mpr hn

theorem ofNat_nonneg (n : Nat) : M.le M.zero (M.ofNat n) := by
  unfold ofNat; rw [← M.ofInt_zero, M.ofInt_le_iff]; exact Int.natCast_nonneg n

theorem ofNat_add (a b : Nat) : M.ofNat (a + b) = M.add (M.ofNat a) (M.ofNat b) := by
  unfold ofNat; rw [show Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b from Int.natCast_add a b, M.ofInt_add]

theorem ofNat_mul (a b : Nat) : M.ofNat (a * b) = M.mul (M.ofNat a) (M.ofNat b) := by
  unfold ofNat; rw [show Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b from Int.natCast_mul a b, M.ofInt_mul]

theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : M.le (M.ofNat a) (M.ofNat b) := by
  unfold ofNat; rw [M.ofInt_le_iff]; exact Int.ofNat_le.mpr h

theorem ofNat_lt_ofNat {a b : Nat} (h : a < b) : M.lt (M.ofNat a) (M.ofNat b) := by
  unfold ofNat; rw [M.ofInt_lt_iff]; exact Int.ofNat_lt.mpr h

theorem npow_nonneg {x : M.R} (hx : M.le M.zero x) (k : Nat) : M.le M.zero (M.npow x k) := by
  induction k with
  | zero => exact M.le_of_lt (by simpa [npow, ofNat_one] using M.ofNat_pos (n := 1) (by omega))
  | succ k ih => exact M.mul_nonneg ih hx

theorem npow_le_npow {x y : M.R} (hx : M.le M.zero x) (hxy : M.le x y) (k : Nat) :
    M.le (M.npow x k) (M.npow y k) := by
  induction k with
  | zero => exact M.le_refl _
  | succ k ih => exact M.mul_le_mul ih hxy hx (M.le_trans (M.npow_nonneg hx k) ih)

theorem npow_add (x : M.R) (a b : Nat) : M.npow x (a + b) = M.mul (M.npow x a) (M.npow x b) := by
  induction b with
  | zero => simp [npow, M.mul_one]
  | succ b ih => simp [npow, ih, M.mul_assoc]

theorem ofNat_pow (a k : Nat) : M.ofNat (a ^ k) = M.npow (M.ofNat a) k := by
  induction k with
  | zero => simp [npow, ofNat_one]
  | succ k ih => simp [Nat.pow_succ, npow, M.ofNat_mul, ih]

theorem exp_neg_mul_self (x : M.R) : M.mul (M.exp x) (M.exp (M.neg x)) = M.one := by
  rw [← M.exp_add, M.add_neg_cancel, M.exp_zero]

theorem exp_mono {x y : M.R} (h : M.le x y) : M.le (M.exp x) (M.exp y) := by
  have hd : M.le M.zero (M.sub y x) := M.sub_nonneg_of_le h
  have h1 : M.le M.one (M.exp (M.sub y x)) :=
    M.le_trans (by have := M.add_le_add_left M.one hd; rwa [M.add_zero] at this) (M.one_add_le_exp _)
  have hmul := M.mul_le_mul_of_nonneg_left (M.exp x) (M.le_of_lt (M.exp_pos x)) h1
  rw [M.mul_one, ← M.exp_add] at hmul
  have heq : M.add x (M.sub y x) = y := by
    unfold sub; rw [M.add_comm y (M.neg x), ← M.add_assoc, M.add_neg_cancel, M.zero_add]
  rwa [heq] at hmul

theorem exp_npow (x : M.R) (k : Nat) : M.npow (M.exp x) k = M.exp (M.mul (M.ofNat k) x) := by
  induction k with
  | zero => simp [npow, ofNat_zero, M.zero_mul, M.exp_zero]
  | succ k ih =>
    simp only [npow, ih]
    rw [← M.exp_add, M.ofNat_add, M.right_distrib, M.ofNat_one, M.one_mul]

theorem pi_lb_n : M.le (M.ofNat 31415926) (M.mul (M.ofNat 10000000) M.pi) := M.pi_lb
theorem pi_ub_n : M.le (M.mul (M.ofNat 10000000) M.pi) (M.ofNat 31415927) := M.pi_ub
theorem ln2_lb_n : M.le (M.ofNat 6931471) (M.mul (M.ofNat 10000000) M.ln2) := M.ln2_lb
theorem ln2_ub_n : M.le (M.mul (M.ofNat 10000000) M.ln2) (M.ofNat 6931472) := M.ln2_ub
theorem exp_ln2_n : M.exp M.ln2 = M.ofNat 2 := M.exp_ln2

theorem exp_mul_ln2 (k : Nat) : M.exp (M.mul (M.ofNat k) M.ln2) = M.npow (M.ofNat 2) k := by
  rw [← M.exp_npow, M.exp_ln2_n]

theorem le_of_mul_nat_le {n : Nat} (hn : 0 < n) {x y : M.R}
    (h : M.le (M.mul (M.ofNat n) x) (M.mul (M.ofNat n) y)) : M.le x y :=
  M.le_of_mul_pos_le (M.ofNat_pos hn) h

theorem lt_of_mul_nat_lt {n : Nat} (hn : 0 < n) {x y : M.R}
    (h : M.lt (M.mul (M.ofNat n) x) (M.mul (M.ofNat n) y)) : M.lt x y :=
  M.lt_of_mul_pos_lt (M.ofNat_pos hn) h

theorem sq_nonneg (x : M.R) : M.le M.zero (M.mul x x) := by
  cases M.le_total M.zero x with
  | inl h => exact M.mul_nonneg h h
  | inr h =>
    have hn : M.le M.zero (M.neg x) := by
      have := M.add_le_add_left (M.neg x) h
      rwa [M.add_zero, M.neg_add_cancel] at this
    have heq : M.mul (M.neg x) (M.neg x) = M.mul x x := by
      rw [M.neg_mul, M.mul_neg, M.neg_neg]
    rw [← heq]; exact M.mul_nonneg hn hn

theorem pi_ge_3 : M.le (M.ofNat 3) M.pi := by
  apply M.le_of_mul_nat_le (n := 10000000) (by omega)
  have h1 := M.ofNat_le_ofNat (a := 30000000) (b := 31415926) (by omega)
  rw [show (30000000 : Nat) = 10000000 * 3 by rfl, M.ofNat_mul] at h1
  exact M.le_trans h1 M.pi_lb_n

theorem pi_pos : M.lt M.zero M.pi :=
  M.lt_of_lt_of_le (M.ofNat_pos (by omega)) M.pi_ge_3

theorem pi_nonneg : M.le M.zero M.pi := M.le_of_lt M.pi_pos

/-! ### Multiplication-only squaring witness-chain checker (zero division in kernel) -/

def chainOk (scale : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | a, b :: rest => decide (b * scale ≤ a * a) && chainOk scale b rest

def chainLast : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: rest => chainLast b rest

theorem chain_le_exp {scale a : Nat} {rest : List Nat} (hs : 0 < scale) {x : M.R}
    (ha : M.le (M.ofNat a) (M.mul (M.ofNat scale) (M.exp x)))
    (hok : chainOk scale a rest = true) :
    M.le (M.ofNat (chainLast a rest))
         (M.mul (M.ofNat scale) (M.exp (M.mul (M.ofNat (2 ^ rest.length)) x))) := by
  induction rest generalizing a x with
  | nil =>
    simp [chainLast, Nat.pow_zero, M.ofNat_one, M.one_mul]; exact ha
  | cons b rest ih =>
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hstep := hok.1; have hrest := hok.2
    have hb : M.le (M.ofNat b) (M.mul (M.ofNat scale) (M.exp (M.add x x))) := by
      apply M.le_of_mul_nat_le hs
      have h1 := M.ofNat_le_ofNat (by rw [Nat.mul_comm] at hstep; exact hstep)
      rw [M.ofNat_mul, M.ofNat_mul] at h1
      have hsq : M.le (M.mul (M.ofNat a) (M.ofNat a))
          (M.mul (M.ofNat scale) (M.mul (M.ofNat scale) (M.exp (M.add x x)))) := by
        rw [M.exp_add]
        have hm := M.mul_le_mul ha ha (M.ofNat_nonneg a)
          (M.mul_nonneg (M.ofNat_nonneg scale) (M.le_of_lt (M.exp_pos x)))
        have hre : M.mul (M.mul (M.ofNat scale) (M.exp x)) (M.mul (M.ofNat scale) (M.exp x)) =
            M.mul (M.ofNat scale) (M.mul (M.ofNat scale) (M.mul (M.exp x) (M.exp x))) := by simp only [M.mul_assoc, M.mul_left_comm]
        rwa [hre] at hm
      exact M.le_trans h1 hsq
    have hih := ih hb hrest
    simp only [chainLast, List.length_cons]
    have heq : M.mul (M.ofNat (2 ^ rest.length)) (M.add x x) =
        M.mul (M.ofNat (2 ^ (rest.length + 1))) x := by
      rw [M.left_distrib, ← M.right_distrib, ← M.ofNat_add,
          show 2 ^ rest.length + 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [Nat.pow_succ]; omega]
    rwa [heq] at hih

theorem exp_lb_of_chain {scale num den : Nat} (hs : 0 < scale) (hd : 0 < den)
    (chain : List Nat) (hnonempty : chain ≠ [])
    {r : M.R} (hr : M.mul (M.ofNat den) r = M.ofNat num)
    (ha0 : ∀ a rest, chain = a :: rest →
      a * (den * 2 ^ rest.length) ≤ scale * (den * 2 ^ rest.length + num) ∧
      chainOk scale a rest = true) :
    ∀ a rest, chain = a :: rest →
      M.le (M.ofNat (chainLast a rest)) (M.mul (M.ofNat scale) (M.exp r)) := by
  intro a rest hch
  have _ := hnonempty
  have hp := ha0 a rest hch; have h0 := hp.1; have hok := hp.2
  let k := rest.length
  have h2k : 0 < 2 ^ k := two_pow_pos k
  cases M.div_nat_exists' r (2 ^ k) h2k with
  | intro x hx =>
    have hmx : M.mul (M.ofNat (den * 2 ^ k)) x = M.ofNat num := by
      rw [M.ofNat_mul, M.mul_assoc, hx, hr]
    let d := den * 2 ^ k
    have hbase : M.le (M.ofNat a) (M.mul (M.ofNat scale) (M.exp x)) := by
      apply M.le_of_mul_nat_le (Nat.mul_pos hd h2k)
      have h1 := M.ofNat_le_ofNat (by rw [Nat.mul_comm] at h0; exact h0)
      rw [show scale * (d + num) = scale * d + scale * num from Nat.mul_add _ _ _] at h1
      rw [M.ofNat_mul d a, M.ofNat_add, M.ofNat_mul scale d, M.ofNat_mul scale num, ← M.left_distrib] at h1
      have h2 : M.mul (M.ofNat scale) (M.add (M.ofNat d) (M.ofNat num)) =
          M.mul (M.ofNat d) (M.mul (M.ofNat scale) (M.add M.one x)) := by
        rw [← hmx]; dsimp only [d]; simp only [M.left_distrib, M.mul_one, M.mul_comm, M.mul_left_comm]
      rw [h2] at h1
      exact M.le_trans h1 (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg d)
        (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg scale) (M.one_add_le_exp x)))
    have hres := M.chain_le_exp hs hbase hok
    rwa [hx] at hres

theorem exp_lb_list {scale num den : Nat} (hs : 0 < scale) (hd : 0 < den)
    (a : Nat) (rest : List Nat)
    (h0 : a * (den * 2 ^ rest.length) ≤ scale * (den * 2 ^ rest.length + num))
    (hok : chainOk scale a rest = true)
    {r : M.R} (hr : M.mul (M.ofNat den) r = M.ofNat num) :
    M.le (M.ofNat (chainLast a rest)) (M.mul (M.ofNat scale) (M.exp r)) :=
  M.exp_lb_of_chain hs hd (a :: rest) (by simp) hr (fun _ _ h => by cases h; exact ⟨h0, hok⟩) a rest rfl

theorem exp_ub_list {scale num den : Nat} (hs : 0 < scale) (hd : 0 < den)
    (a : Nat) (rest : List Nat)
    (hnum : num ≤ den * 2 ^ rest.length)
    (h0 : a * (den * 2 ^ rest.length) ≤ scale * (den * 2 ^ rest.length - num))
    (hok : chainOk scale a rest = true)
    {r : M.R} (hr : M.mul (M.ofNat den) r = M.ofNat num) :
    M.le (M.mul (M.ofNat (chainLast a rest)) (M.exp r)) (M.ofNat scale) := by
  let k := rest.length
  have h2k : 0 < 2 ^ k := two_pow_pos k
  cases M.div_nat_exists' r (2 ^ k) h2k with
  | intro x hx =>
    have hmx : M.mul (M.ofNat (den * 2 ^ k)) x = M.ofNat num := by
      rw [M.ofNat_mul, M.mul_assoc, hx, hr]
    let d := den * 2 ^ k
    have hbase : M.le (M.ofNat a) (M.mul (M.ofNat scale) (M.exp (M.neg x))) := by
      apply M.le_of_mul_nat_le (Nat.mul_pos hd h2k)
      have h1 := M.ofNat_le_ofNat (by rw [Nat.mul_comm] at h0; exact h0)
      rw [M.ofNat_mul, M.ofNat_mul] at h1
      have hsub : M.ofNat (d - num) = M.sub (M.ofNat d) (M.ofNat num) := by
        unfold ofNat sub
        rw [show Int.ofNat (d - num) = Int.ofNat d + -Int.ofNat num from by rw [show Int.ofNat (d - num) = ↑(d - num) from rfl, Int.ofNat_sub hnum, Int.sub_eq_add_neg]; rfl, M.ofInt_add, M.ofInt_neg]
      rw [M.ofNat_mul scale (d - num), hsub, ← M.ofNat_mul den (2 ^ rest.length)] at h1
      have h2 : M.mul (M.ofNat scale) (M.sub (M.ofNat d) (M.ofNat num)) =
          M.mul (M.ofNat d) (M.mul (M.ofNat scale) (M.add M.one (M.neg x))) := by
        unfold sub
        rw [← hmx]; dsimp only [d]
        simp only [M.ofNat_mul, M.left_distrib, M.mul_one, M.mul_neg, M.mul_assoc, M.mul_comm, M.mul_left_comm]
      rw [h2] at h1
      exact M.le_trans h1 (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg d)
        (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg scale) (M.one_add_le_exp (M.neg x))))
    have hres := M.chain_le_exp hs hbase hok
    rw [M.mul_neg, hx] at hres
    have hmul := M.mul_le_mul_of_nonneg_right (M.exp r) (M.le_of_lt (M.exp_pos r)) hres
    rw [M.mul_assoc, M.mul_comm (M.exp (M.neg r)) (M.exp r), M.exp_neg_mul_self, M.mul_one] at hmul
    exact hmul

theorem rat_le_exp_of_list {scale num den p q : Nat} (hs : 0 < scale) (hd : 0 < den) (_hq : 0 < q)
    (a : Nat) (rest : List Nat)
    (h0 : a * (den * 2 ^ rest.length) ≤ scale * (den * 2 ^ rest.length + num))
    (hok : chainOk scale a rest = true)
    (hcmp : p * scale ≤ chainLast a rest * q)
    {r : M.R} (hr : M.mul (M.ofNat den) r = M.ofNat num) :
    M.le (M.ofNat p) (M.mul (M.ofNat q) (M.exp r)) := by
  apply M.le_of_mul_nat_le hs
  have h1 := M.ofNat_le_ofNat hcmp
  rw [M.ofNat_mul, M.ofNat_mul, M.mul_comm (M.ofNat p) (M.ofNat scale)] at h1
  have h2 := M.mul_le_mul_of_nonneg_left (M.ofNat q) (M.ofNat_nonneg q) (M.exp_lb_list hs hd a rest h0 hok hr)
  have hre : M.mul (M.ofNat q) (M.mul (M.ofNat scale) (M.exp r)) =
      M.mul (M.ofNat scale) (M.mul (M.ofNat q) (M.exp r)) := by simp only [M.mul_left_comm]
  rw [hre] at h2
  rw [M.mul_comm (M.ofNat (chainLast a rest)) (M.ofNat q)] at h1
  exact M.le_trans h1 h2

theorem exp_lt_rat_of_list {scale num den p q : Nat} (hs : 0 < scale) (hd : 0 < den)
    (a : Nat) (rest : List Nat)
    (hnum : num ≤ den * 2 ^ rest.length)
    (h0 : a * (den * 2 ^ rest.length) ≤ scale * (den * 2 ^ rest.length - num))
    (hok : chainOk scale a rest = true)
    (hcmp : q * scale < p * chainLast a rest)
    {r : M.R} (hr : M.mul (M.ofNat den) r = M.ofNat num) :
    M.lt (M.mul (M.ofNat q) (M.exp r)) (M.ofNat p) := by
  have hb_pos : 0 < chainLast a rest := by
    cases h : chainLast a rest with
    | zero => simp [h] at hcmp
    | succ j => omega
  apply M.lt_of_mul_nat_lt hb_pos
  have hub := M.exp_ub_list hs hd a rest hnum h0 hok hr
  have h1 := M.mul_le_mul_of_nonneg_left (M.ofNat q) (M.ofNat_nonneg q) hub
  have hre : M.mul (M.ofNat (chainLast a rest)) (M.mul (M.ofNat q) (M.exp r)) =
      M.mul (M.ofNat q) (M.mul (M.ofNat (chainLast a rest)) (M.exp r)) := by simp only [M.mul_left_comm]
  have h2 := M.ofNat_lt_ofNat hcmp
  rw [M.ofNat_mul, M.ofNat_mul, M.mul_comm (M.ofNat p) (M.ofNat (chainLast a rest))] at h2
  exact M.lt_of_le_of_lt (hre ▸ h1) h2

end RealExp

/-! ## Section 4: Derivative-Free Monotonicity in `D`, Factor Bounds & Unified Alias Engine -/

section UniformAlias

variable (M : RealExp)

/-- Derivative-free proof that for all `3 ≤ d1 ≤ d2`,
`(1 + d2)^4 * exp(π*d1^2/16) ≤ (1 + d1)^4 * exp(π*d2^2/16)`. -/
theorem alias_weight_mono_in_D {d1 d2 x1 x2 : M.R}
    (hd1 : M.le (M.ofNat 3) d1) (hd12 : M.le d1 d2)
    (hx1 : M.mul (M.ofNat 16) x1 = M.mul M.pi (M.mul d1 d1))
    (hx2 : M.mul (M.ofNat 16) x2 = M.mul M.pi (M.mul d2 d2)) :
    M.le (M.mul (M.npow (M.add M.one d2) 4) (M.exp x1))
         (M.mul (M.npow (M.add M.one d1) 4) (M.exp x2)) := by
  let delta := M.sub d2 d1
  have hdelta : M.le M.zero delta := M.sub_nonneg_of_le hd12
  have hd1_nn : M.le M.zero d1 := M.le_trans (M.ofNat_nonneg 3) hd1
  have h1d1_nn : M.le M.zero (M.add M.one d1) :=
    M.le_trans (M.ofNat_nonneg 1) (by
      rw [RealExp.ofNat_one]
      have := M.add_le_add_left M.one hd1_nn; rwa [M.add_zero] at this)
  cases M.div_nat_exists' (M.sub x2 x1) 4 (by omega) with
  | intro y hy =>
    have h16dx : M.mul (M.ofNat 16) (M.sub x2 x1) = M.mul M.pi (M.mul delta (M.add d2 d1)) := by
      have hsqdiff : M.mul delta (M.add d2 d1) = M.sub (M.mul d2 d2) (M.mul d1 d1) := by
        dsimp only [delta]; unfold RealExp.sub
        rw [M.right_distrib, M.left_distrib, M.left_distrib, M.neg_mul, M.neg_mul,
            M.mul_comm d2 d1, M.add_assoc,
            show M.add (M.mul d1 d2) (M.add (M.neg (M.mul d1 d2)) (M.neg (M.mul d1 d1))) =
                 M.neg (M.mul d1 d1) by rw [← M.add_assoc, M.add_neg_cancel, M.zero_add]]
      rw [hsqdiff]; unfold RealExp.sub
      rw [M.left_distrib, M.mul_neg, hx2, hx1, M.left_distrib, M.mul_neg]
    have hd_sum : M.le (M.mul (M.ofNat 2) d1) (M.add d2 d1) := by
      rw [show (2 : Nat) = 1 + 1 by rfl, M.ofNat_add, M.right_distrib, M.ofNat_one, M.one_mul]
      exact M.add_le_add_right d1 hd12
    have h_le_y : M.le delta (M.mul (M.add M.one d1) y) := by
      apply M.le_of_mul_nat_le (n := 64) (by omega)
      have h64y : M.mul (M.ofNat 64) (M.mul (M.add M.one d1) y) =
          M.mul (M.add M.one d1) (M.mul (M.ofNat 16) (M.sub x2 x1)) := by
        rw [show (64 : Nat) = 16 * 4 by rfl, M.ofNat_mul]
        calc M.mul (M.mul (M.ofNat 16) (M.ofNat 4)) (M.mul (M.add M.one d1) y)
            = M.mul (M.add M.one d1) (M.mul (M.ofNat 16) (M.mul (M.ofNat 4) y)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
          _ = M.mul (M.add M.one d1) (M.mul (M.ofNat 16) (M.sub x2 x1)) := by rw [hy]
      rw [h64y, h16dx]
      have hpi_d := M.mul_le_mul M.pi_ge_3
        (M.mul_le_mul_of_nonneg_left delta hdelta hd_sum)
        (M.mul_nonneg hdelta (M.mul_nonneg (M.ofNat_nonneg 2) hd1_nn)) M.pi_nonneg
      have h4 : M.le (M.ofNat 4) (M.add M.one d1) := by
        rw [show (4 : Nat) = 1 + 3 by rfl, M.ofNat_add, M.ofNat_one]
        exact M.add_le_add_left M.one hd1
      have hcoef : M.le (M.ofNat 64) (M.mul (M.ofNat 6) (M.mul (M.add M.one d1) d1)) := by
        have h12 := M.mul_le_mul h4 hd1 (M.ofNat_nonneg 3) h1d1_nn
        have h72 := M.mul_le_mul_of_nonneg_left (M.ofNat 6) (M.ofNat_nonneg 6) h12
        have h64_72 : M.le (M.ofNat 64) (M.mul (M.ofNat 6) (M.mul (M.ofNat 4) (M.ofNat 3))) := by
          rw [← M.ofNat_mul, ← M.ofNat_mul]; exact M.ofNat_le_ofNat (by omega)
        exact M.le_trans h64_72 h72
      have hmul_d := M.mul_le_mul_of_nonneg_right delta hdelta hcoef
      have hre : M.mul (M.mul (M.ofNat 6) (M.mul (M.add M.one d1) d1)) delta =
          M.mul (M.add M.one d1) (M.mul (M.ofNat 3) (M.mul delta (M.mul (M.ofNat 2) d1))) := by
        rw [show (6 : Nat) = 3 * 2 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      exact M.le_trans (hre ▸ hmul_d) (M.mul_le_mul_of_nonneg_left _ h1d1_nn hpi_d)
    have hstep1 : M.le (M.add M.one d2) (M.mul (M.add M.one d1) (M.exp y)) := by
      have hdecomp : M.add M.one d2 = M.add (M.add M.one d1) delta := by
        dsimp only [delta]; unfold RealExp.sub
        rw [M.add_assoc, M.add_comm d1 (M.add d2 (M.neg d1)), M.add_assoc, M.neg_add_cancel, M.add_zero]
      rw [hdecomp]
      have h1 := M.add_le_add_left (M.add M.one d1) h_le_y
      rw [show M.add (M.add M.one d1) (M.mul (M.add M.one d1) y) =
               M.mul (M.add M.one d1) (M.add M.one y) by rw [M.left_distrib, M.mul_one]] at h1
      exact M.le_trans h1 (M.mul_le_mul_of_nonneg_left _ h1d1_nn (M.one_add_le_exp y))
    have h1d2_nn : M.le M.zero (M.add M.one d2) :=
      M.le_trans h1d1_nn (M.add_le_add_left M.one hd12)
    have hpow := M.npow_le_npow h1d2_nn hstep1 4
    have hpow_eq : M.npow (M.mul (M.add M.one d1) (M.exp y)) 4 =
        M.mul (M.npow (M.add M.one d1) 4) (M.exp (M.sub x2 x1)) := by
      have he4 : M.exp (M.sub x2 x1) = M.npow (M.exp y) 4 := by rw [← hy, M.exp_npow]
      rw [he4]; simp only [RealExp.npow, M.one_mul, M.mul_assoc, M.mul_left_comm]
    rw [hpow_eq] at hpow
    have hfinal := M.mul_le_mul_of_nonneg_right (M.exp x1) (M.le_of_lt (M.exp_pos x1)) hpow
    have hcomb : M.mul (M.exp (M.sub x2 x1)) (M.exp x1) = M.exp x2 := by
      rw [← M.exp_add]; unfold RealExp.sub
      rw [M.add_assoc, M.neg_add_cancel, M.add_zero]
    rw [M.mul_assoc, hcomb] at hfinal
    exact hfinal

theorem quad_n_ge_1_add_3 {n : Nat} (hn : 1 ≤ n) : 1 + 3 * (n - 1) ≤ n * n := by
  refine le_ind (P := fun n => 1 + 3 * (n - 1) ≤ n * n) hn (by omega) (fun k hk ih => by
    have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega)

theorem pow4_le_16_pow_pred {n : Nat} (hn : 1 ≤ n) : n * n * n * n ≤ 16 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      have hprev := ih (by omega)
      have h2 : j + 2 ≤ 2 * (j + 1) := by omega
      have hstep : (j + 2) * (j + 2) * (j + 2) * (j + 2) ≤ 16 * ((j + 1) * (j + 1) * (j + 1) * (j + 1)) :=
        calc (j + 2) * (j + 2) * (j + 2) * (j + 2)
            ≤ (2 * (j + 1)) * (2 * (j + 1)) * (2 * (j + 1)) * (2 * (j + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2) h2
          _ = 16 * ((j + 1) * (j + 1) * (j + 1) * (j + 1)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hpow : 16 ^ (j + 1) = 16 * 16 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      simpa [Nat.add_sub_cancel, hpow] using Nat.le_trans hstep (Nat.mul_le_mul_left 16 hprev)

theorem half_shift_le_two_thirds {D : Nat} (hD : 2 ≤ D) : 3 * (2 + D) ≤ 4 * (1 + D) := by omega

theorem fine_and_coarse_alias_coeffs {c : Nat} (hc : 1 ≤ c) :
    4 * (2 ^ 4) * c < 3 ^ 4 * c ∧ 8 * (2 ^ 4) * c < 2 * (3 ^ 4) * c := by
  exact ⟨Nat.mul_lt_mul_of_pos_right (by decide) hc, Nat.mul_lt_mul_of_pos_right (by decide) hc⟩

/-- Exact completing-the-square identity for fine alias:
`2 * (x^2 + (x + nD)^2) = (2x + nD)^2 + (nD)^2`. -/
theorem fine_exp_quad_identity (x nD : M.R) :
    M.mul (M.ofNat 2) (M.add (M.mul x x) (M.mul (M.add x nD) (M.add x nD))) =
    M.add (M.mul (M.add (M.mul (M.ofNat 2) x) nD) (M.add (M.mul (M.ofNat 2) x) nD))
          (M.mul nD nD) := by
  have h2 : M.ofNat 2 = M.add M.one M.one := by
    rw [show (2 : Nat) = 1 + 1 by rfl, M.ofNat_add, M.ofNat_one]
  simp only [h2, M.left_distrib, M.right_distrib, M.one_mul, M.add_assoc, M.add_left_comm, M.mul_comm nD x]

/-- Exact coarse step quadratic lower bound: `3 y^2 - 4 τ^2 ≤ 12 (y - τ)^2`. -/
theorem coarse_tau_quad_ge (y tau : M.R) :
    M.le (M.sub (M.mul (M.ofNat 3) (M.mul y y)) (M.mul (M.ofNat 4) (M.mul tau tau)))
         (M.mul (M.ofNat 12) (M.mul (M.sub y tau) (M.sub y tau))) := by
  apply M.le_of_sub_nonneg
  have hsq := M.sq_nonneg (M.sub (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 4) tau))
  have hid : M.sub (M.mul (M.ofNat 12) (M.mul (M.sub y tau) (M.sub y tau)))
                   (M.sub (M.mul (M.ofNat 3) (M.mul y y)) (M.mul (M.ofNat 4) (M.mul tau tau))) =
             M.mul (M.sub (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 4) tau))
                   (M.sub (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 4) tau)) := by
    unfold RealExp.sub
    have h12 : M.ofNat 12 = M.add (M.ofNat 9) (M.ofNat 3) := by rw [← M.ofNat_add]
    have c9 : M.mul (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 3) y) = M.mul (M.ofNat 9) (M.mul y y) := by
      rw [show (9 : Nat) = 3 * 3 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
    have c16 : M.mul (M.mul (M.ofNat 4) tau) (M.mul (M.ofNat 4) tau) = M.mul (M.ofNat 16) (M.mul tau tau) := by
      rw [show (16 : Nat) = 4 * 4 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
    have c12 : M.mul (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 4) tau) = M.mul (M.ofNat 12) (M.mul y tau) := by
      rw [show (12 : Nat) = 3 * 4 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
    have h24 : M.add (M.neg (M.mul (M.ofNat 12) (M.mul y tau)))
                     (M.neg (M.mul (M.ofNat 12) (M.mul y tau))) =
               M.neg (M.mul (M.ofNat 24) (M.mul y tau)) := by
      rw [← M.neg_add, ← M.right_distrib, ← M.ofNat_add]
    have h93 : M.add (M.mul (M.ofNat 12) (M.mul y y)) (M.neg (M.mul (M.ofNat 3) (M.mul y y))) =
        M.mul (M.ofNat 9) (M.mul y y) := by
      rw [h12, M.right_distrib, M.add_assoc, M.add_neg_cancel, M.add_zero]
    have h124 : M.add (M.mul (M.ofNat 12) (M.mul tau tau)) (M.mul (M.ofNat 4) (M.mul tau tau)) =
        M.mul (M.ofNat 16) (M.mul tau tau) := by
      rw [← M.right_distrib, ← M.ofNat_add]
    rw [M.left_distrib, M.right_distrib, M.right_distrib, M.left_distrib, M.right_distrib,
        M.mul_neg, M.neg_mul, M.mul_neg, M.neg_mul, M.neg_neg,
        M.neg_add, M.neg_neg]
    simp only [M.left_distrib, M.mul_neg, M.mul_comm tau y]
    have hL :
        M.add (M.add (M.add (M.mul (M.ofNat 12) (M.mul y y)) (M.neg (M.mul (M.ofNat 12) (M.mul y tau))))
                     (M.add (M.neg (M.mul (M.ofNat 12) (M.mul y tau))) (M.mul (M.ofNat 12) (M.mul tau tau))))
              (M.add (M.neg (M.mul (M.ofNat 3) (M.mul y y))) (M.mul (M.ofNat 4) (M.mul tau tau))) =
        M.add (M.mul (M.ofNat 9) (M.mul y y))
              (M.add (M.neg (M.mul (M.ofNat 24) (M.mul y tau))) (M.mul (M.ofNat 16) (M.mul tau tau))) := by
      rw [← h93, ← h124, ← h24]; simp only [M.add_assoc, M.add_comm, M.add_left_comm]
    have hR :
        M.add (M.add (M.mul (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 3) y))
                     (M.neg (M.mul (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 4) tau))))
              (M.add (M.neg (M.mul (M.mul (M.ofNat 3) y) (M.mul (M.ofNat 4) tau)))
                     (M.mul (M.mul (M.ofNat 4) tau) (M.mul (M.ofNat 4) tau))) =
        M.add (M.mul (M.ofNat 9) (M.mul y y))
              (M.add (M.neg (M.mul (M.ofNat 24) (M.mul y tau))) (M.mul (M.ofNat 16) (M.mul tau tau))) := by
      rw [c9, c16, c12, ← h24]; simp only [M.add_assoc, M.add_comm, M.add_left_comm]
    rw [← hR] at hL
    simpa only [M.left_distrib, M.right_distrib, M.mul_neg, M.neg_mul, M.neg_neg, M.mul_comm tau y,
                M.mul_comm (M.mul (M.ofNat 4) tau) (M.mul (M.ofNat 3) y), M.add_assoc, M.add_comm, M.add_left_comm] using hL
  rwa [hid]

/-- Unified derivative-free uniform alias theorem covering both fine (`c_num = 707`)
and coarse (`c_num = 354`), with or without offset `+41`/`+31`, for ALL `m ≥ m0`
and ALL real `d ≥ s + 2` with `100 * s^2 ≥ c_num * m + c_off`. -/
theorem alias_uniform_core {m0 m sn sd c_num c_off : Nat}
    (hsd : 0 < sd) (hsn_ge_sd : sd ≤ sn) (hm : m0 ≤ m)
    {d s shift x16 margin : M.R}
    (hx16 : M.mul (M.ofNat 16) x16 = M.mul M.pi (M.mul d d))
    (hs_lb : M.le (M.ofNat sn) (M.mul (M.ofNat sd) s))
    (hs_sq : M.le (M.ofNat (c_num * m + c_off)) (M.mul (M.ofNat 100) (M.mul s s)))
    (hs0_sq : sn * sn * 100 ≤ sd * sd * (c_num * m0 + c_off))
    (hd_ge_s2 : M.le (M.add s (M.ofNat 2)) d)
    (hslope_m : M.le (M.mul (M.ofNat 1600) M.ln2) (M.mul (M.ofNat c_num) M.pi))
    (hslope_s : M.le (M.ofNat (16 * sd)) (M.mul M.pi (M.ofNat (sn + 3 * sd))))
    (hbase : ∀ (s0 x0 : M.R),
      M.mul (M.ofNat sd) s0 = M.ofNat sn →
      M.mul (M.ofNat 16) x0 = M.mul M.pi (M.mul (M.add s0 (M.ofNat 2)) (M.add s0 (M.ofNat 2))) →
      M.le (M.mul (M.npow (M.ofNat 2) (m0 + 1))
             (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.add margin shift))))
           (M.exp x0)) :
    M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
           (M.mul (M.npow (M.add M.one d) 4) (M.exp (M.add margin shift))))
         (M.exp x16) := by
  cases M.div_nat_exists' (M.ofNat sn) sd hsd with
  | intro s0 hs0 =>
    cases M.div_nat_exists' (M.mul M.pi (M.mul (M.add s (M.ofNat 2)) (M.add s (M.ofNat 2)))) 16 (by omega) with
    | intro x1 hx1 =>
      cases M.div_nat_exists' (M.mul M.pi (M.mul (M.add s0 (M.ofNat 2)) (M.add s0 (M.ofNat 2)))) 16 (by omega) with
      | intro x0 hx0 =>
        have hs0_ge_1 : M.le M.one s0 := by
          apply M.le_of_mul_nat_le hsd; rw [M.mul_one, hs0]; exact M.ofNat_le_ofNat hsn_ge_sd
        have hs0_le_s : M.le s0 s := by
          apply M.le_of_mul_nat_le hsd; rw [hs0]; exact hs_lb
        have hs0_nn : M.le M.zero s0 :=
          M.le_trans (M.ofNat_nonneg 1) (by simpa [RealExp.ofNat_one] using hs0_ge_1)
        have h1d1_eq : M.add M.one (M.add s (M.ofNat 2)) = M.add s (M.ofNat 3) := by
          rw [show (3 : Nat) = 1 + 2 by rfl, M.ofNat_add, M.ofNat_one, M.add_left_comm M.one s, M.add_comm M.one]
        have h1d0_eq : M.add M.one (M.add s0 (M.ofNat 2)) = M.add s0 (M.ofNat 3) := by
          rw [show (3 : Nat) = 1 + 2 by rfl, M.ofNat_add, M.ofNat_one, M.add_left_comm M.one s0, M.add_comm M.one]
        have hs03_nn : M.le M.zero (M.add s0 (M.ofNat 3)) :=
          M.add_le_add hs0_nn (M.ofNat_nonneg 3) |> fun h => by rwa [M.zero_add] at h
        have hd1_ge_3 : M.le (M.ofNat 3) (M.add s (M.ofNat 2)) := by
          rw [show (3 : Nat) = 1 + 2 by rfl, M.ofNat_add, M.ofNat_one]
          exact M.add_le_add_right (M.ofNat 2) (M.le_trans hs0_ge_1 hs0_le_s)
        have hmono := alias_weight_mono_in_D M hd1_ge_3 hd_ge_s2 hx1 hx16
        rw [h1d1_eq] at hmono
        let dm := m - m0
        let ds := M.sub s s0
        have hds_nn : M.le M.zero ds := M.sub_nonneg_of_le hs0_le_s
        cases M.div_nat_exists' (M.mul (M.ofNat sd) ds) (sn + 3 * sd) (by omega) with
        | intro u hu =>
          have hsd_s03 : M.mul (M.ofNat sd) (M.add s0 (M.ofNat 3)) = M.ofNat (sn + 3 * sd) := by
            rw [M.left_distrib, hs0, M.ofNat_add, M.ofNat_mul, M.mul_comm (M.ofNat sd) (M.ofNat 3)]
          have hs3_le : M.le (M.add s (M.ofNat 3)) (M.mul (M.add s0 (M.ofNat 3)) (M.exp u)) := by
            have hds_le : M.le ds (M.mul (M.add s0 (M.ofNat 3)) u) := by
              apply M.le_of_mul_nat_le hsd
              rw [← M.mul_assoc, hsd_s03, hu]; exact M.le_refl _
            have hdecomp : M.add s (M.ofNat 3) = M.add (M.add s0 (M.ofNat 3)) ds := by
              dsimp only [ds]; unfold RealExp.sub
              calc M.add s (M.ofNat 3) = M.add (M.add s (M.add (M.neg s0) s0)) (M.ofNat 3) := by rw [M.neg_add_cancel, M.add_zero]
                _ = M.add (M.add s0 (M.ofNat 3)) (M.add s (M.neg s0)) := by simp only [M.add_assoc, M.add_comm, M.add_left_comm]
            rw [hdecomp]
            have h1 := M.add_le_add_left (M.add s0 (M.ofNat 3)) hds_le
            rw [show M.add (M.add s0 (M.ofNat 3)) (M.mul (M.add s0 (M.ofNat 3)) u) =
                     M.mul (M.add s0 (M.ofNat 3)) (M.add M.one u) by rw [M.left_distrib, M.mul_one]] at h1
            exact M.le_trans h1 (M.mul_le_mul_of_nonneg_left _ hs03_nn (M.one_add_le_exp u))
          have hpow4 : M.le (M.npow (M.add s (M.ofNat 3)) 4)
              (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.mul (M.ofNat 4) u))) := by
            have hs3_nn : M.le M.zero (M.add s (M.ofNat 3)) :=
              M.le_trans hs03_nn (M.add_le_add_right (M.ofNat 3) hs0_le_s)
            have hp := M.npow_le_npow hs3_nn hs3_le 4
            have hfac : M.npow (M.mul (M.add s0 (M.ofNat 3)) (M.exp u)) 4 =
                M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.npow (M.exp u) 4) := by
              simp only [RealExp.npow, M.one_mul, M.mul_assoc, M.mul_left_comm]
            rw [hfac, M.exp_npow] at hp
            exact hp
          have hexp_le : M.le (M.add (M.mul (M.ofNat dm) M.ln2) (M.mul (M.ofNat 4) u))
                              (M.sub x1 x0) := by
            apply M.le_of_mul_nat_le (n := 1600 * (sn + 3 * sd)) (by omega)
            have h1600_dx : M.le
                (M.add (M.mul (M.ofNat c_num) (M.mul M.pi (M.ofNat dm)))
                       (M.mul (M.ofNat 400) (M.mul M.pi ds)))
                (M.mul (M.ofNat 1600) (M.sub x1 x0)) := by
              have hdiff : M.mul (M.ofNat 16) (M.sub x1 x0) =
                  M.mul M.pi (M.add (M.sub (M.mul s s) (M.mul s0 s0)) (M.mul (M.ofNat 4) ds)) := by
                unfold RealExp.sub
                rw [M.left_distrib, M.mul_neg, hx1, hx0]
                have hsq : ∀ t : M.R, M.mul (M.add t (M.ofNat 2)) (M.add t (M.ofNat 2)) =
                    M.add (M.mul t t) (M.add (M.mul (M.ofNat 4) t) (M.ofNat 4)) := by
                  intro t
                  rw [M.left_distrib, M.right_distrib, M.right_distrib,
                      show M.mul (M.ofNat 2) (M.ofNat 2) = M.ofNat 4 by rw [← M.ofNat_mul]]
                  have ht4 : M.add (M.mul (M.ofNat 2) t) (M.mul t (M.ofNat 2)) = M.mul (M.ofNat 4) t := by
                    rw [M.mul_comm t (M.ofNat 2), ← M.right_distrib, ← M.ofNat_add]
                  calc M.add (M.add (M.mul t t) (M.mul (M.ofNat 2) t)) (M.add (M.mul t (M.ofNat 2)) (M.ofNat 4))
                      = M.add (M.mul t t) (M.add (M.add (M.mul (M.ofNat 2) t) (M.mul t (M.ofNat 2))) (M.ofNat 4)) := by
                          simp only [M.add_assoc, M.add_comm, M.add_left_comm]
                    _ = M.add (M.mul t t) (M.add (M.mul (M.ofNat 4) t) (M.ofNat 4)) := by rw [ht4]
                dsimp only [ds]; unfold RealExp.sub
                simp only [hsq s, hsq s0, M.left_distrib, M.mul_neg, M.neg_add]
                calc _ = M.add (M.add (M.add (M.mul M.pi (M.mul s s)) (M.neg (M.mul M.pi (M.mul s0 s0))))
                                      (M.add (M.mul M.pi (M.mul (M.ofNat 4) s)) (M.neg (M.mul M.pi (M.mul (M.ofNat 4) s0)))))
                               (M.add (M.mul M.pi (M.ofNat 4)) (M.neg (M.mul M.pi (M.ofNat 4)))) := by
                          simp only [M.add_assoc, M.add_comm, M.add_left_comm]
                  _ = M.add (M.add (M.mul M.pi (M.mul s s)) (M.neg (M.mul M.pi (M.mul s0 s0))))
                            (M.add (M.mul M.pi (M.mul (M.ofNat 4) s)) (M.neg (M.mul M.pi (M.mul (M.ofNat 4) s0)))) := by
                      rw [M.add_neg_cancel, M.add_zero]
                  _ = _ := by
                      simp only [M.mul_comm, M.mul_left_comm, M.add_assoc, M.add_left_comm]
              have h100_sq : M.le (M.mul (M.ofNat c_num) (M.ofNat dm))
                  (M.mul (M.ofNat 100) (M.sub (M.mul s s) (M.mul s0 s0))) := by
                have hs0_ub : M.le (M.mul (M.ofNat 100) (M.mul s0 s0)) (M.ofNat (c_num * m0 + c_off)) := by
                  apply M.le_of_mul_nat_le (n := sd * sd) (Nat.mul_pos hsd hsd)
                  have hl : M.mul (M.ofNat (sd * sd)) (M.mul (M.ofNat 100) (M.mul s0 s0)) =
                      M.ofNat (sn * sn * 100) := by
                    rw [M.ofNat_mul, M.ofNat_mul, M.ofNat_mul]
                    have : M.mul (M.mul (M.ofNat sd) (M.ofNat sd)) (M.mul (M.ofNat 100) (M.mul s0 s0)) =
                        M.mul (M.mul (M.mul (M.ofNat sd) s0) (M.mul (M.ofNat sd) s0)) (M.ofNat 100) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
                    rw [this, hs0]
                  rw [hl, ← M.ofNat_mul]
                  exact M.ofNat_le_ofNat hs0_sq
                have hsub1 := M.add_le_add hs_sq (M.neg_le_neg hs0_ub)
                have heq_l : M.add (M.ofNat (c_num * m + c_off)) (M.neg (M.ofNat (c_num * m0 + c_off))) =
                    M.mul (M.ofNat c_num) (M.ofNat dm) := by
                  unfold RealExp.ofNat
                  rw [← M.ofInt_neg, ← M.ofInt_add, ← M.ofInt_mul]
                  congr 1
                  have h1 : c_num * m + c_off = (c_num * m0 + c_off) + c_num * dm := by
                    have : c_num * m = c_num * m0 + c_num * dm := by rw [← Nat.mul_add]; congr 1; omega
                    omega
                  rw [h1, show Int.ofNat (c_num * m0 + c_off + c_num * dm) = Int.ofNat (c_num * m0 + c_off) + Int.ofNat (c_num * dm) from Int.natCast_add _ _, show Int.ofNat (c_num * dm) = Int.ofNat c_num * Int.ofNat dm from Int.natCast_mul _ _]; omega
                have heq_r : M.add (M.mul (M.ofNat 100) (M.mul s s)) (M.neg (M.mul (M.ofNat 100) (M.mul s0 s0))) =
                    M.mul (M.ofNat 100) (M.sub (M.mul s s) (M.mul s0 s0)) := by
                  unfold RealExp.sub; rw [M.left_distrib, M.mul_neg]
                rwa [heq_l, heq_r] at hsub1
              have hmul100 : M.mul (M.ofNat 1600) (M.sub x1 x0) =
                  M.add (M.mul M.pi (M.mul (M.ofNat 100) (M.sub (M.mul s s) (M.mul s0 s0))))
                        (M.mul (M.ofNat 400) (M.mul M.pi ds)) := by
                rw [show (1600 : Nat) = 100 * 16 by rfl, M.ofNat_mul, M.mul_assoc, hdiff]
                rw [show M.mul (M.ofNat 100) (M.mul M.pi (M.add (M.sub (M.mul s s) (M.mul s0 s0)) (M.mul (M.ofNat 4) ds))) =
                         M.add (M.mul M.pi (M.mul (M.ofNat 100) (M.sub (M.mul s s) (M.mul s0 s0))))
                               (M.mul (M.mul (M.ofNat 100) (M.ofNat 4)) (M.mul M.pi ds)) by
                      rw [M.left_distrib, M.left_distrib]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]]
                rw [← M.ofNat_mul]
              rw [hmul100]
              exact M.add_le_add_right _ (by
                have := M.mul_le_mul_of_nonneg_left M.pi M.pi_nonneg h100_sq
                rwa [show M.mul M.pi (M.mul (M.ofNat c_num) (M.ofNat dm)) =
                          M.mul (M.ofNat c_num) (M.mul M.pi (M.ofNat dm)) by simp only [M.mul_left_comm]] at this)
            have ht1 : M.le (M.mul (M.ofNat (1600 * (sn + 3 * sd))) (M.mul (M.ofNat dm) M.ln2))
                            (M.mul (M.ofNat (sn + 3 * sd)) (M.mul (M.ofNat c_num) (M.mul M.pi (M.ofNat dm)))) := by
              have h := M.mul_le_mul_of_nonneg_left (M.mul (M.ofNat (sn + 3 * sd)) (M.ofNat dm))
                (M.mul_nonneg (M.ofNat_nonneg _) (M.ofNat_nonneg _)) hslope_m
              rw [M.ofNat_mul]
              have hl : M.mul (M.mul (M.ofNat 1600) (M.ofNat (sn + 3 * sd))) (M.mul (M.ofNat dm) M.ln2) =
                  M.mul (M.mul (M.ofNat (sn + 3 * sd)) (M.ofNat dm)) (M.mul (M.ofNat 1600) M.ln2) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
              have hr : M.mul (M.ofNat (sn + 3 * sd)) (M.mul (M.ofNat c_num) (M.mul M.pi (M.ofNat dm))) =
                  M.mul (M.mul (M.ofNat (sn + 3 * sd)) (M.ofNat dm)) (M.mul (M.ofNat c_num) M.pi) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
              rwa [hl, hr]
            have ht2 : M.le (M.mul (M.ofNat (1600 * (sn + 3 * sd))) (M.mul (M.ofNat 4) u))
                            (M.mul (M.ofNat (sn + 3 * sd)) (M.mul (M.ofNat 400) (M.mul M.pi ds))) := by
              have h := M.mul_le_mul_of_nonneg_left (M.mul (M.ofNat 400) ds)
                (M.mul_nonneg (M.ofNat_nonneg 400) hds_nn) hslope_s
              have hl : M.mul (M.ofNat (1600 * (sn + 3 * sd))) (M.mul (M.ofNat 4) u) =
                  M.mul (M.mul (M.ofNat 400) ds) (M.ofNat (16 * sd)) := by
                rw [show M.mul (M.ofNat (1600 * (sn + 3 * sd))) (M.mul (M.ofNat 4) u) =
                         M.mul (M.mul (M.ofNat 400) (M.ofNat 16)) (M.mul (M.ofNat (sn + 3 * sd)) u) by
                      rw [M.ofNat_mul, show (1600 : Nat) = 400 * 4 by rfl, M.ofNat_mul, show (16 : Nat) = 4 * 4 by rfl, M.ofNat_mul]
                      simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]]
                rw [hu, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
              have hr : M.mul (M.ofNat (sn + 3 * sd)) (M.mul (M.ofNat 400) (M.mul M.pi ds)) =
                  M.mul (M.mul (M.ofNat 400) ds) (M.mul M.pi (M.ofNat (sn + 3 * sd))) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
              rwa [hl, hr]
            have hsum := M.add_le_add ht1 ht2
            rw [← M.left_distrib, ← M.left_distrib] at hsum
            have hr2 := M.mul_le_mul_of_nonneg_left (M.ofNat (sn + 3 * sd)) (M.ofNat_nonneg _) h1600_dx
            rw [← M.mul_assoc (M.ofNat (sn + 3 * sd)), ← M.ofNat_mul, Nat.mul_comm (sn + 3 * sd) 1600] at hr2
            exact M.le_trans hsum hr2
          have hbc := hbase s0 x0 hs0 hx0
          have h2m : M.npow (M.ofNat 2) (m + 1) =
              M.mul (M.npow (M.ofNat 2) (m0 + 1)) (M.exp (M.mul (M.ofNat dm) M.ln2)) := by
            rw [M.exp_mul_ln2, ← M.npow_add]; congr 1; omega
          have hmul_mono : M.le
              (M.mul (M.exp x1) (M.mul (M.npow (M.ofNat 2) (m + 1))
                (M.mul (M.npow (M.add M.one d) 4) (M.exp (M.add margin shift)))))
              (M.mul (M.exp x16) (M.mul (M.npow (M.ofNat 2) (m + 1))
                (M.mul (M.npow (M.add s (M.ofNat 3)) 4) (M.exp (M.add margin shift))))) := by
            have hnn := M.mul_nonneg (M.npow_nonneg (M.ofNat_nonneg 2) (m + 1))
              (M.le_of_lt (M.exp_pos (M.add margin shift)))
            have hm := M.mul_le_mul_of_nonneg_left _ hnn hmono
            have hL : M.mul (M.mul (M.npow (M.ofNat 2) (m + 1)) (M.exp (M.add margin shift))) (M.mul (M.npow (M.add M.one d) 4) (M.exp x1)) =
                M.mul (M.exp x1) (M.mul (M.npow (M.ofNat 2) (m + 1)) (M.mul (M.npow (M.add M.one d) 4) (M.exp (M.add margin shift)))) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            have hR : M.mul (M.mul (M.npow (M.ofNat 2) (m + 1)) (M.exp (M.add margin shift))) (M.mul (M.npow (M.add s (M.ofNat 3)) 4) (M.exp x16)) =
                M.mul (M.exp x16) (M.mul (M.npow (M.ofNat 2) (m + 1)) (M.mul (M.npow (M.add s (M.ofNat 3)) 4) (M.exp (M.add margin shift)))) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            exact hL ▸ hR ▸ hm
          have hstep_d1 : M.le
              (M.mul (M.npow (M.ofNat 2) (m + 1))
                (M.mul (M.npow (M.add s (M.ofNat 3)) 4) (M.exp (M.add margin shift))))
              (M.exp x1) := by
            rw [h2m]
            have hl := M.mul_le_mul_of_nonneg_left
              (M.mul (M.exp (M.mul (M.ofNat dm) M.ln2))
                (M.mul (M.npow (M.ofNat 2) (m0 + 1)) (M.exp (M.add margin shift))))
              (M.mul_nonneg (M.le_of_lt (M.exp_pos _))
                (M.mul_nonneg (M.npow_nonneg (M.ofNat_nonneg 2) _) (M.le_of_lt (M.exp_pos _))))
              hpow4
            have hmid : M.mul (M.mul (M.exp (M.mul (M.ofNat dm) M.ln2))
                (M.mul (M.npow (M.ofNat 2) (m0 + 1)) (M.exp (M.add margin shift))))
                (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.mul (M.ofNat 4) u))) =
                M.mul (M.mul (M.npow (M.ofNat 2) (m0 + 1))
                        (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.add margin shift))))
                      (M.exp (M.add (M.mul (M.ofNat dm) M.ln2) (M.mul (M.ofNat 4) u))) := by
              rw [M.exp_add, M.exp_add]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            have hprod := M.mul_le_mul hbc (M.exp_mono hexp_le)
              (M.le_of_lt (M.exp_pos _)) (M.le_of_lt (M.exp_pos _))
            have hcomb : M.mul (M.exp x0) (M.exp (M.sub x1 x0)) = M.exp x1 := by
              rw [← M.exp_add]; unfold RealExp.sub
              rw [M.add_comm x1 (M.neg x0), ← M.add_assoc, M.add_neg_cancel, M.zero_add]
            rw [hcomb] at hprod
            have hre : M.mul (M.mul (M.npow (M.ofNat 2) (m0 + 1)) (M.exp (M.mul (M.ofNat dm) M.ln2)))
                (M.mul (M.npow (M.add s (M.ofNat 3)) 4) (M.exp (M.add margin shift))) =
                M.mul (M.mul (M.exp (M.mul (M.ofNat dm) M.ln2))
                  (M.mul (M.npow (M.ofNat 2) (m0 + 1)) (M.exp (M.add margin shift))))
                  (M.npow (M.add s (M.ofNat 3)) 4) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            exact M.le_trans (hre ▸ hl) (hmid ▸ hprod)
          apply M.le_of_mul_pos_le (M.exp_pos x1)
          have hr := M.mul_le_mul_of_nonneg_left (M.exp x16) (M.le_of_lt (M.exp_pos x16)) hstep_d1
          have hcomm : M.mul (M.exp x16) (M.exp x1) = M.mul (M.exp x1) (M.exp x16) := M.mul_comm _ _
          exact M.le_trans hmul_mono (hcomm ▸ hr)

end UniformAlias

/-! ## Section 5: Verified Numeric Witness Chains & Uniform Alias Theorems -/

section ConcreteEnv18Bounds

variable (M : RealExp)

private def chC81LB : List Nat := [1000193252563, 1000386542472, 1000773234359, 1001547066609, 1003096526633, 1006202641743, 1012443756250, 1025042359569, 1050711838910, 1103995368425, 1218805773503, 1485487513524, 2206673152835, 4869406403442, 23711118721881, 562217151043135, 316088124927059274]
private def chC81HiUB : List Nat := [99980680847167, 99961365426630, 99922745779562, 99845551241269, 99691341026728, 99383634757073, 98771068575272, 97557239875010, 95174150520302, 90581189272611, 82049518500405, 67321234861483, 45321486632749, 20540371506024, 4219068616054, 178005399869, 316859223]
private def chC131LB : List Nat := [10025666503, 10051398882, 10103061948, 10207186072, 10418664750, 10854857517, 11782793171, 13883421491, 19274939229, 37152328228, 138029549276, 1905215647333, 362984666284250]
private def chF81LB : List Nat := [10034179687, 10068476199, 10137421296, 10276731053, 10561120113, 11153725804, 12440559931, 15476753139, 23952988772, 57374567111, 329184095117, 10836216847799, 11742359557252289]
private def chF141LB : List Nat := [10126953125, 10255517959, 10517564860, 11061917058, 12236600899, 14973440156, 22420391010, 50267393304, 252681082957, 6384772968432, 4076532585841997]
private def chTailLB : List Nat := [102812500, 105704101, 111733569, 124843904, 155860003, 242923405, 590117806]
private def chExp4LB : List Nat := [106250000, 112890625, 127442932, 162417009, 263792848, 695866666, 4842304168]
private def chExp16_9piUB : List Nat := [99778906, 99558300, 99118550, 98244869, 96520542, 93162150, 86791861, 75328271, 56743484]
private def chL1cLB : List Nat := [10000273925, 10000547857, 10001095744, 10002191608, 10004383696, 10008769313, 10017546316, 10035123419, 10070370203, 10141235602, 10284465953, 10577023993, 11187343654]
private def chL1cUB : List Nat := [9999726074, 9999452155, 9998904340, 9997808800, 9995618080, 9991238080, 9982483837, 9964998355, 9930119221, 9860726774, 9723393251, 9454437631, 8938639091]
private def chL1fUB : List Nat := [9998001989, 9996004377, 9992010350, 9984027083, 9968079679, 9936261248, 9872928758, 9747472226, 9501321479, 9027510984, 8149595456, 6641590609, 4411072581]
private def chL1fLB : List Nat := [1000012492355, 1000024984866, 1000049970356, 1000099943209, 1000199896406, 1000399832770, 1000799825406, 1001600290532, 1003203141993, 1006416544104, 1012874260246, 1025914267068, 1052500083373, 1107756425500, 1227124298236, 1505834043321, 2267536166024]
private def chMcUB : List Nat := [999957867958, 999915737691, 999831482482, 999662993362, 999326100297, 998652654734, 997307124807, 994621501190, 989271930629, 978658952730, 957773345758, 917329781844, 841493928657, 708112031966, 501422649815, 251424673747, 63214366568]
private def chF32FailUB : List Nat := [999616504797, 999233156662, 998466901372, 996936153135, 993881693427, 987800820529, 975750461037, 952088962213, 906473391967, 821694010344, 675181046635, 455869445735, 207816951554, 43187885353, 1865193441, 3478946, 12]

/-- `exp(16 / (9*π)) ≤ 2`, bounding `exp(16 / (π * A^2))` for all `D ≥ 4, n ≥ 1` (`A = 1 + nD/2 ≥ 3`). -/
theorem exp_16_over_pi_A2_le_two {r : M.R}
    (hr : M.le (M.mul (M.mul (M.ofNat 9) M.pi) r) (M.ofNat 16)) :
    M.le (M.exp r) (M.ofNat 2) := by
  have hpi9 : M.le (M.ofNat 282743334) (M.mul (M.ofNat 10000000) (M.mul (M.ofNat 9) M.pi)) := by
    have h1 := M.mul_le_mul_of_nonneg_left (M.ofNat 9) (M.ofNat_nonneg 9) M.pi_lb_n
    have e1 : M.mul (M.ofNat 9) (M.ofNat 31415926) = M.ofNat 282743334 := by rw [← M.ofNat_mul]
    have e2 : M.mul (M.ofNat 9) (M.mul (M.ofNat 10000000) M.pi) =
        M.mul (M.ofNat 10000000) (M.mul (M.ofNat 9) M.pi) := by simp only [M.mul_comm, M.mul_left_comm]
    rwa [e1, e2] at h1
  have hr_bd : M.le (M.mul (M.ofNat 1000) r) (M.ofNat 566) := by
    apply M.le_of_mul_nat_le (n := 282743334) (by omega)
    cases M.le_total M.zero r with
    | inl hr0 =>
      have h1 := M.mul_le_mul_of_nonneg_right (M.mul (M.ofNat 1000) r)
        (M.mul_nonneg (M.ofNat_nonneg 1000) hr0) hpi9
      have hre : M.mul (M.mul (M.ofNat 10000000) (M.mul (M.ofNat 9) M.pi)) (M.mul (M.ofNat 1000) r) =
          M.mul (M.ofNat 10000000000) (M.mul (M.mul (M.ofNat 9) M.pi) r) := by
        rw [show (10000000000 : Nat) = 10000000 * 1000 by decide, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      have h2 := M.mul_le_mul_of_nonneg_left (M.ofNat 10000000000) (M.ofNat_nonneg 10000000000) hr
      have h3 : M.le (M.mul (M.ofNat 10000000000) (M.ofNat 16))
          (M.mul (M.ofNat 282743334) (M.ofNat 566)) := by
        rw [← M.ofNat_mul, ← M.ofNat_mul]; exact M.ofNat_le_ofNat (by decide)
      exact M.le_trans (hre ▸ h1) (M.le_trans h2 h3)
    | inr hr0 =>
      have hl : M.le (M.mul (M.ofNat 282743334) (M.mul (M.ofNat 1000) r)) M.zero := by
        have := M.mul_le_mul_of_nonneg_left (M.ofNat 282743334) (M.ofNat_nonneg 282743334)
          (M.mul_le_mul_of_nonneg_left (M.ofNat 1000) (M.ofNat_nonneg 1000) hr0)
        rwa [M.mul_zero, M.mul_zero] at this
      exact M.le_trans hl (M.mul_nonneg (M.ofNat_nonneg 282743334) (M.ofNat_nonneg 566))
  cases M.div_nat_exists' (M.ofNat 566) 1000 (by omega) with
  | intro q hq =>
    have hrq : M.le r q := by apply M.le_of_mul_nat_le (n := 1000) (by omega); rwa [hq]
    cases hch : chExp16_9piUB with
    | nil => simp [chExp16_9piUB] at hch
    | cons a rest =>
      have hlt := M.exp_lt_rat_of_list (scale := 100000000) (num := 566) (den := 1000) (p := 2) (q := 1)
        (by omega) (by omega) a rest
        (by simp [chExp16_9piUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        (by simp [chExp16_9piUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        (by simp [chExp16_9piUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        (by simp [chExp16_9piUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        hq
      rw [M.ofNat_one, M.one_mul] at hlt
      exact M.le_trans (M.exp_mono hrq) (M.le_of_lt hlt)

/-- Geometric tail ratio bound: `32 ≤ exp(3*π*D^2/16)` (so `16 * exp(-3*π*D^2/16) ≤ 1/2`) for all `D ≥ 4`. -/
theorem geom_tail_ratio_le_half {d r : M.R}
    (hd : M.le (M.ofNat 4) d)
    (hr : M.mul (M.ofNat 16) r = M.mul (M.ofNat 3) (M.mul M.pi (M.mul d d))) :
    M.le (M.ofNat 32) (M.exp r) := by
  have h4_le_r : M.le (M.ofNat 4) r := by
    apply M.le_of_mul_nat_le (n := 16) (by omega)
    rw [hr]
    have hdd := M.mul_le_mul hd hd (M.ofNat_nonneg 4) (M.le_trans (M.ofNat_nonneg 4) hd)
    have hpd := M.mul_le_mul M.pi_ge_3 hdd (M.mul_nonneg (M.ofNat_nonneg 4) (M.ofNat_nonneg 4)) M.pi_nonneg
    have h3 := M.mul_le_mul_of_nonneg_left (M.ofNat 3) (M.ofNat_nonneg 3) hpd
    have h64 : M.le (M.mul (M.ofNat 16) (M.ofNat 4))
        (M.mul (M.ofNat 3) (M.mul (M.ofNat 3) (M.mul (M.ofNat 4) (M.ofNat 4)))) := by
      simp only [← M.ofNat_mul]; exact M.ofNat_le_ofNat (by decide)
    exact M.le_trans h64 h3
  cases hch : chExp4LB with
  | nil => simp [chExp4LB] at hch
  | cons a rest =>
    have h := M.rat_le_exp_of_list (scale := 100000000) (num := 4) (den := 1) (p := 32) (q := 1)
      (by omega) (by omega) (by omega) a rest
      (by simp [chExp4LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
      (by simp [chExp4LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
      (by simp [chExp4LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
      (by rw [M.ofNat_one, M.one_mul])
    rw [M.ofNat_one, M.one_mul] at h
    exact M.le_trans h (M.exp_mono h4_le_r)

/-- Helper: `c_num * pi ≥ 1600 * ln2` from outward rational brackets. -/
private theorem slope_m_of_rat {c_num : Nat} (hcmp : 1600 * 6931472 ≤ c_num * 31415926) :
    M.le (M.mul (M.ofNat 1600) M.ln2) (M.mul (M.ofNat c_num) M.pi) := by
  apply M.le_of_mul_nat_le (n := 10000000) (by omega)
  have h1 := M.mul_le_mul_of_nonneg_left (M.ofNat 1600) (M.ofNat_nonneg 1600) M.ln2_ub_n
  have h2 := M.mul_le_mul_of_nonneg_left (M.ofNat c_num) (M.ofNat_nonneg c_num) M.pi_lb_n
  have hmid : M.le (M.mul (M.ofNat 1600) (M.ofNat 6931472)) (M.mul (M.ofNat c_num) (M.ofNat 31415926)) := by
    rw [← M.ofNat_mul, ← M.ofNat_mul]; exact M.ofNat_le_ofNat hcmp
  have e1 : M.mul (M.ofNat 10000000) (M.mul (M.ofNat 1600) M.ln2) =
      M.mul (M.ofNat 1600) (M.mul (M.ofNat 10000000) M.ln2) := by simp only [M.mul_comm, M.mul_left_comm]
  have e2 : M.mul (M.ofNat 10000000) (M.mul (M.ofNat c_num) M.pi) =
      M.mul (M.ofNat c_num) (M.mul (M.ofNat 10000000) M.pi) := by simp only [M.mul_comm, M.mul_left_comm]
  exact M.le_trans (e1 ▸ h1) (M.le_trans hmid (e2 ▸ h2))

/-- Helper: `16 * sd ≤ pi * (sn + 3 * sd)` from `pi_lb`. -/
private theorem slope_s_of_rat {sn sd : Nat} (hcmp : 16 * sd * 10000000 ≤ 31415926 * (sn + 3 * sd)) :
    M.le (M.ofNat (16 * sd)) (M.mul M.pi (M.ofNat (sn + 3 * sd))) := by
  apply M.le_of_mul_nat_le (n := 10000000) (by omega)
  have h1 := M.mul_le_mul_of_nonneg_left (M.ofNat (sn + 3 * sd)) (M.ofNat_nonneg _) M.pi_lb_n
  have h2 := M.ofNat_le_ofNat hcmp
  rw [M.ofNat_mul (16 * sd), M.ofNat_mul 31415926, M.mul_comm (M.ofNat (16 * sd)) (M.ofNat 10000000)] at h2
  have e : M.mul (M.ofNat 10000000) (M.mul M.pi (M.ofNat (sn + 3 * sd))) =
      M.mul (M.ofNat (sn + 3 * sd)) (M.mul (M.ofNat 10000000) M.pi) := by simp only [M.mul_comm, M.mul_left_comm]
  rw [M.mul_comm (M.ofNat 31415926) (M.ofNat (sn + 3 * sd))] at h2
  exact M.le_trans h2 (e ▸ h1)

/-- Uniform continuous coarse-alias bound (`ln ≤ -1.31 < -ln 2`) for ALL `m ≥ 81`
and ALL real `d ≥ s + 2` with `s^2 ≥ 3.54 * m`. -/
theorem coarse_alias_continuous_m_ge_81_le_neg131 {m : Nat} (hm : 81 ≤ m)
    {d s pi12 x16 m131 : M.R}
    (hpi12 : M.mul (M.ofNat 12) pi12 = M.pi)
    (hx16 : M.mul (M.ofNat 16) x16 = M.mul M.pi (M.mul d d))
    (hm131 : M.mul (M.ofNat 100) m131 = M.ofNat 131)
    (hs_nn : M.le M.zero s)
    (hs_sq : M.le (M.ofNat (354 * m)) (M.mul (M.ofNat 100) (M.mul s s)))
    (hd_ge_s2 : M.le (M.add s (M.ofNat 2)) d) :
    M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
           (M.mul (M.npow (M.add M.one d) 4) (M.exp (M.add m131 pi12))))
         (M.exp x16) := by
  have hs_lb : M.le (M.ofNat 16933) (M.mul (M.ofNat 1000) s) := by
    cases M.le_total (M.ofNat 16933) (M.mul (M.ofNat 1000) s) with
    | inl h => exact h
    | inr h =>
      have hsq : M.le (M.mul (M.mul (M.ofNat 1000) s) (M.mul (M.ofNat 1000) s))
                      (M.mul (M.ofNat 16933) (M.ofNat 16933)) :=
        M.mul_le_mul h h (M.mul_nonneg (M.ofNat_nonneg 1000) hs_nn) (M.ofNat_nonneg 16933)
      have hlb : M.le (M.ofNat (354 * 81 * 10000))
                      (M.mul (M.mul (M.ofNat 1000) s) (M.mul (M.ofNat 1000) s)) := by
        have h1 := M.mul_le_mul_of_nonneg_left (M.ofNat 10000) (M.ofNat_nonneg 10000)
          (M.le_trans (M.ofNat_le_ofNat (show 354 * 81 ≤ 354 * m by omega)) hs_sq)
        rw [← M.ofNat_mul (a := 10000) (b := 354 * 81), Nat.mul_comm 10000 (354 * 81)] at h1
        have hr : M.mul (M.ofNat 10000) (M.mul (M.ofNat 100) (M.mul s s)) =
            M.mul (M.mul (M.ofNat 1000) s) (M.mul (M.ofNat 1000) s) := by
          rw [← M.mul_assoc, ← M.ofNat_mul, show (10000 : Nat) * 100 = 1000 * 1000 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rwa [hr] at h1
      have hbad : M.le (M.ofNat (354 * 81 * 10000)) (M.ofNat (16933 * 16933)) := by
        rw [M.ofNat_mul 16933 16933]; exact M.le_trans hlb hsq
      unfold RealExp.ofNat at hbad; rw [M.ofInt_le_iff] at hbad
      exact absurd hbad (by decide)
  refine alias_uniform_core M (m0 := 81) (m := m) (sn := 16933) (sd := 1000) (c_num := 354) (c_off := 0)
    (by omega) (by omega) hm hx16 hs_lb (by simpa using hs_sq) (by decide) hd_ge_s2
    (slope_m_of_rat M (by decide)) (slope_s_of_rat M (by decide)) ?_
  intro s0 x0 hs0 hx0
  have h19933 : M.mul (M.ofNat 1000) (M.add s0 (M.ofNat 3)) = M.ofNat 19933 := by
    rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
  have h18933 : M.mul (M.ofNat 1000) (M.add s0 (M.ofNat 2)) = M.ofNat 18933 := by
    rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
  cases M.div_nat_exists' (M.ofNat 12665) 1000 (by omega) with
  | intro r hr =>
    have hexp_cmp : M.le (M.add (M.mul (M.ofNat 81) M.ln2) (M.add m131 (M.add pi12 r))) x0 := by
      apply M.le_of_mul_nat_le (n := 480000000000000) (by omega)
      -- 48 * 10^13 = 48 * 10^6 * 10^7: clear 16, 12, 100, 1000^2, 10^7!
      -- LHS <= 81*48*10^6*6931472 + 131*48*10^11 + 4*10^13*31415927 + 12665*48*10^10
      -- RHS >= 3*10^7*18933^2*31415926
      have hterm_ln2 : M.le (M.mul (M.ofNat 480000000000000) (M.mul (M.ofNat 81) M.ln2))
          (M.ofNat (48000000 * 81 * 6931472)) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (48000000 * 81)) (M.ofNat_nonneg _) M.ln2_ub_n
        have e : M.mul (M.ofNat (48000000 * 81)) (M.mul (M.ofNat 10000000) M.ln2) =
            M.mul (M.ofNat 480000000000000) (M.mul (M.ofNat 81) M.ln2) := by
          rw [M.ofNat_mul, show (480000000000000 : Nat) = 48000000 * 10000000 by decide, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact e ▸ h
      have hterm_m131 : M.mul (M.ofNat 480000000000000) m131 = M.ofNat (4800000000000 * 131) := by
        rw [show (480000000000000 : Nat) = 4800000000000 * 100 by decide, M.ofNat_mul, M.mul_assoc, hm131, ← M.ofNat_mul]
      have hterm_pi12 : M.le (M.mul (M.ofNat 480000000000000) pi12) (M.ofNat (4000000 * 31415927)) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat 4000000) (M.ofNat_nonneg _) M.pi_ub_n
        have e : M.mul (M.ofNat 4000000) (M.mul (M.ofNat 10000000) M.pi) =
            M.mul (M.ofNat 480000000000000) pi12 := by
          rw [← hpi12, show (480000000000000 : Nat) = 4000000 * 10000000 * 12 by decide, M.ofNat_mul, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact e ▸ h
      have hterm_r : M.mul (M.ofNat 480000000000000) r = M.ofNat (480000000000 * 12665) := by
        rw [show (480000000000000 : Nat) = 480000000000 * 1000 by decide, M.ofNat_mul, M.mul_assoc, hr, ← M.ofNat_mul]
      have hrhs : M.le (M.ofNat (3 * 18933 * 18933 * 31415926)) (M.mul (M.ofNat 480000000000000) x0) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (3 * 18933 * 18933)) (M.ofNat_nonneg _) M.pi_lb_n
        have hl : M.mul (M.ofNat (3 * 18933 * 18933)) (M.ofNat 31415926) =
            M.ofNat (3 * 18933 * 18933 * 31415926) := by rw [← M.ofNat_mul]
        have hr_eq : M.mul (M.ofNat 480000000000000) x0 =
            M.mul (M.ofNat (3 * 18933 * 18933)) (M.mul (M.ofNat 10000000) M.pi) := by
          rw [show (480000000000000 : Nat) = 3 * 1000 * 1000 * 10000000 * 16 by decide]
          simp only [M.ofNat_mul]
          calc _ = M.mul (M.mul (M.ofNat 3) (M.ofNat 10000000))
                     (M.mul (M.mul (M.ofNat 1000) (M.ofNat 1000)) (M.mul (M.ofNat 16) x0)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = M.mul (M.mul (M.ofNat 3) (M.ofNat 10000000))
                  (M.mul M.pi (M.mul (M.mul (M.ofNat 1000) (M.add s0 (M.ofNat 2)))
                                     (M.mul (M.ofNat 1000) (M.add s0 (M.ofNat 2))))) := by rw [hx0]; simp only [M.mul_assoc, M.mul_left_comm]
            _ = _ := by rw [h18933]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [hr_eq]; exact hl ▸ h
      rw [M.left_distrib, M.left_distrib, M.left_distrib, hterm_m131, hterm_r]
      have hl_sum := M.add_le_add hterm_ln2 (M.add_le_add (M.le_refl (M.ofNat (4800000000000 * 131))) (M.add_le_add hterm_pi12 (M.le_refl (M.ofNat (480000000000 * 12665)))))
      simp only [← M.ofNat_add] at hl_sum
      exact M.le_trans hl_sum (M.le_trans (M.ofNat_le_ofNat (by decide)) hrhs)
    -- Base numerical check: 2 * (19933/1000)^4 ≤ exp(12665/1000)
    have hbase_num : M.le (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) (M.exp r) := by
      apply M.le_of_mul_nat_le (n := 1000 ^ 4) (by decide)
      have hl : M.mul (M.ofNat (1000 ^ 4)) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
          M.ofNat (2 * 19933 ^ 4) := by
        rw [M.ofNat_pow, M.ofNat_mul, M.ofNat_pow]
        have : M.mul (M.npow (M.ofNat 1000) 4) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
            M.mul (M.ofNat 2) (M.npow (M.mul (M.ofNat 1000) (M.add s0 (M.ofNat 3))) 4) := by
          simp only [RealExp.npow, M.one_mul, M.mul_assoc, M.mul_left_comm]
        rw [this, h19933]
      rw [hl]
      cases hch : chC81LB with
      | nil => simp [chC81LB] at hch
      | cons a rest =>
        exact M.rat_le_exp_of_list (scale := 1000000000000) (num := 12665) (den := 1000)
          (p := 2 * 19933 ^ 4) (q := 1000 ^ 4) (by omega) (by omega) (by decide) a rest
          (by simp [chC81LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chC81LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chC81LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          hr
    have h2_82 : M.npow (M.ofNat 2) 82 = M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat 81) M.ln2)) := by
      rw [M.exp_mul_ln2]; show M.mul (M.npow (M.ofNat 2) 81) (M.ofNat 2) = _; rw [M.mul_comm]
    rw [h2_82]
    have hre : M.mul (M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat 81) M.ln2)))
        (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.add m131 pi12))) =
        M.mul (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4))
              (M.exp (M.add (M.mul (M.ofNat 81) M.ln2) (M.add m131 pi12))) := by
      rw [M.exp_add (M.mul (M.ofNat 81) M.ln2) (M.add m131 pi12)]
      simp only [M.mul_assoc, M.mul_left_comm]
    rw [hre]
    let e81 := M.add (M.mul (M.ofNat 81) M.ln2) (M.add m131 pi12)
    have hprod := M.mul_le_mul hbase_num (M.le_refl (M.exp e81)) (M.le_of_lt (M.exp_pos e81)) (M.le_of_lt (M.exp_pos r))
    rw [← M.exp_add] at hprod
    have hadd_eq : M.add r (M.add (M.mul (M.ofNat 81) M.ln2) (M.add m131 pi12)) =
        M.add (M.mul (M.ofNat 81) M.ln2) (M.add m131 (M.add pi12 r)) := by simp only [M.add_assoc, M.add_comm, M.add_left_comm]
    exact M.le_trans (hadd_eq ▸ hprod) (M.exp_mono hexp_cmp)

/-- Refutation of `-1.32` outward rounding (`main.tex:213`): at `m = 81` and
`s = 16.9334 > sqrt(3.54 * 81)`, `2^81 * 2 * (s + 3)^4 * exp(π/12 - π*(s+2)^2/16) > exp(-1.32)`. -/
theorem coarse_alias_continuous_m81_gt_neg132
    {s0 pi12 x0 m132 : M.R}
    (hs0 : M.mul (M.ofNat 10000) s0 = M.ofNat 169334)
    (hpi12 : M.mul (M.ofNat 12) pi12 = M.pi)
    (hx0 : M.mul (M.ofNat 16) x0 = M.mul M.pi (M.mul (M.add s0 (M.ofNat 2)) (M.add s0 (M.ofNat 2))))
    (hm132 : M.mul (M.ofNat 100) m132 = M.ofNat 132) :
    354 * 81 * 1000000 < 169334 * 169334 ∧
    M.lt (M.exp x0)
         (M.mul (M.npow (M.ofNat 2) 82)
           (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.add m132 pi12)))) := by
  refine ⟨by decide, ?_⟩
  have h199334 : M.mul (M.ofNat 10000) (M.add s0 (M.ofNat 3)) = M.ofNat 199334 := by
    rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
  have h189334 : M.mul (M.ofNat 10000) (M.add s0 (M.ofNat 2)) = M.ofNat 189334 := by
    rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
  cases M.div_nat_exists' (M.ofNat 12661) 1000 (by omega) with
  | intro r hr =>
    have hx_le : M.le x0 (M.add (M.mul (M.ofNat 81) M.ln2) (M.add m132 (M.add pi12 r))) := by
      apply M.le_of_mul_nat_le (n := 48000000000000000) (by omega)
      have hterm_ln2 : M.le (M.ofNat (4800000000 * 81 * 6931471))
          (M.mul (M.ofNat 48000000000000000) (M.mul (M.ofNat 81) M.ln2)) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (4800000000 * 81)) (M.ofNat_nonneg _) M.ln2_lb_n
        have e : M.mul (M.ofNat (4800000000 * 81)) (M.mul (M.ofNat 10000000) M.ln2) =
            M.mul (M.ofNat 48000000000000000) (M.mul (M.ofNat 81) M.ln2) := by
          rw [M.ofNat_mul, show (48000000000000000 : Nat) = 4800000000 * 10000000 by decide, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact e ▸ h
      have hterm_m132 : M.mul (M.ofNat 48000000000000000) m132 = M.ofNat (480000000000000 * 132) := by
        rw [show (48000000000000000 : Nat) = 480000000000000 * 100 by decide, M.ofNat_mul, M.mul_assoc, hm132, ← M.ofNat_mul]
      have hterm_pi12 : M.le (M.ofNat (400000000 * 31415926)) (M.mul (M.ofNat 48000000000000000) pi12) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat 400000000) (M.ofNat_nonneg _) M.pi_lb_n
        have e : M.mul (M.ofNat 400000000) (M.mul (M.ofNat 10000000) M.pi) =
            M.mul (M.ofNat 48000000000000000) pi12 := by
          rw [← hpi12, show (48000000000000000 : Nat) = 400000000 * 10000000 * 12 by decide, M.ofNat_mul, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact e ▸ h
      have hterm_r : M.mul (M.ofNat 48000000000000000) r = M.ofNat (48000000000000 * 12661) := by
        rw [show (48000000000000000 : Nat) = 48000000000000 * 1000 by decide, M.ofNat_mul, M.mul_assoc, hr, ← M.ofNat_mul]
      have hlhs : M.le (M.mul (M.ofNat 48000000000000000) x0) (M.ofNat (3 * 189334 * 189334 * 31415927)) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (3 * 189334 * 189334)) (M.ofNat_nonneg _) M.pi_ub_n
        have hr_eq : M.mul (M.ofNat 48000000000000000) x0 =
            M.mul (M.ofNat (3 * 189334 * 189334)) (M.mul (M.ofNat 10000000) M.pi) := by
          rw [show (48000000000000000 : Nat) = 3 * 10000 * 10000 * 10000000 * 16 by decide]
          simp only [M.ofNat_mul]
          calc _ = M.mul (M.mul (M.ofNat 3) (M.ofNat 10000000))
                     (M.mul (M.mul (M.ofNat 10000) (M.ofNat 10000)) (M.mul (M.ofNat 16) x0)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = M.mul (M.mul (M.ofNat 3) (M.ofNat 10000000))
                  (M.mul M.pi (M.mul (M.mul (M.ofNat 10000) (M.add s0 (M.ofNat 2)))
                                     (M.mul (M.ofNat 10000) (M.add s0 (M.ofNat 2))))) := by rw [hx0]; simp only [M.mul_assoc, M.mul_left_comm]
            _ = _ := by rw [h189334]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact hr_eq ▸ h
      rw [M.left_distrib, M.left_distrib, M.left_distrib, hterm_m132, hterm_r]
      have hr_sum := M.add_le_add hterm_ln2 (M.add_le_add (M.le_refl (M.ofNat (480000000000000 * 132))) (M.add_le_add hterm_pi12 (M.le_refl (M.ofNat (48000000000000 * 12661)))))
      simp only [← M.ofNat_add] at hr_sum
      exact M.le_trans hlhs (M.le_trans (M.ofNat_le_ofNat (by decide)) hr_sum)
    have hlt_num : M.lt (M.exp r) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) := by
      apply M.lt_of_mul_nat_lt (n := 10000 ^ 4) (by decide)
      have hr_eq : M.mul (M.ofNat (10000 ^ 4)) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
          M.ofNat (2 * 199334 ^ 4) := by
        rw [M.ofNat_pow, M.ofNat_mul, M.ofNat_pow]
        have : M.mul (M.npow (M.ofNat 10000) 4) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
            M.mul (M.ofNat 2) (M.npow (M.mul (M.ofNat 10000) (M.add s0 (M.ofNat 3))) 4) := by
          simp only [RealExp.npow, M.one_mul, M.mul_assoc, M.mul_left_comm]
        rw [this, h199334]
      rw [hr_eq]
      cases hch : chC81HiUB with
      | nil => simp [chC81HiUB] at hch
      | cons a rest =>
        exact M.exp_lt_rat_of_list (scale := 100000000000000) (num := 12661) (den := 1000)
          (p := 2 * 199334 ^ 4) (q := 10000 ^ 4) (by omega) (by omega) a rest
          (by simp [chC81HiUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chC81HiUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chC81HiUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chC81HiUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          hr
    have h2_82 : M.npow (M.ofNat 2) 82 = M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat 81) M.ln2)) := by
      rw [M.exp_mul_ln2]; simp [RealExp.npow]; rw [M.mul_comm]
    rw [h2_82]
    have hre : M.mul (M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat 81) M.ln2)))
        (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.add m132 pi12))) =
        M.mul (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4))
              (M.exp (M.add (M.mul (M.ofNat 81) M.ln2) (M.add m132 pi12))) := by
      rw [M.exp_add (M.mul (M.ofNat 81) M.ln2) (M.add m132 pi12)]
      simp only [M.mul_assoc, M.mul_left_comm]
    rw [hre]
    have hstep := M.mul_lt_mul_of_pos_right (M.exp (M.add (M.mul (M.ofNat 81) M.ln2) (M.add m132 pi12)))
      (M.exp_pos _) hlt_num
    rw [← M.exp_add] at hstep
    have hadd_eq : M.add r (M.add (M.mul (M.ofNat 81) M.ln2) (M.add m132 pi12)) =
        M.add (M.mul (M.ofNat 81) M.ln2) (M.add m132 (M.add pi12 r)) := by simp only [M.add_assoc, M.add_comm, M.add_left_comm]
    exact M.lt_of_le_of_lt (M.exp_mono hx_le) (hadd_eq ▸ hstep)

/-- Helper: prove `2^(m+1) * (1 + d)^4 * exp(ln2 + shift) ≤ exp(pi*d^2/16)` for exact step schedule
(`dcP2` with `m0=1, c_num=354, c_off=3100`, or `d0P2` with `m0=1, c_num=707, c_off=4100`). -/
theorem coarse_alias_step_uniform_m_ge_1 {m : Nat} (hm : 1 ≤ m)
    {pi12 x16 : M.R}
    (hpi12 : M.mul (M.ofNat 12) pi12 = M.pi)
    (hx16 : M.mul (M.ofNat 16) x16 = M.mul M.pi (M.mul (M.ofNat (dcP2 m)) (M.ofNat (dcP2 m)))) :
    M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
           (M.mul (M.npow (M.add M.one (M.ofNat (dcP2 m))) 4) (M.exp (M.add M.ln2 pi12))))
         (M.exp x16) := by
  let s := M.ofNat (dcP2 m - 2)
  have hge8 : 8 ≤ dcP2 m := dcP2_ge_8 m
  have hs_sq_nat : 354 * m + 3100 ≤ 100 * (dcP2 m - 2) * (dcP2 m - 2) := Nat.le_of_lt (dcP2_step_sq_gt m)
  have hs_sq : M.le (M.ofNat (354 * m + 3100)) (M.mul (M.ofNat 100) (M.mul s s)) := by
    rw [show M.mul (M.ofNat 100) (M.mul s s) = M.ofNat (100 * (dcP2 m - 2) * (dcP2 m - 2)) by
      simp [s, ← M.ofNat_mul, Nat.mul_assoc]]
    exact M.ofNat_le_ofNat hs_sq_nat
  have hs_lb : M.le (M.ofNat 587) (M.mul (M.ofNat 100) s) := by
    rw [show M.mul (M.ofNat 100) s = M.ofNat (100 * (dcP2 m - 2)) by simp [s, ← M.ofNat_mul]]
    apply M.ofNat_le_ofNat
    by_cases hlt : 100 * (dcP2 m - 2) < 587
    · have hlt_sq : (100 * (dcP2 m - 2)) * (100 * (dcP2 m - 2)) < 587 * 587 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      have hre : 100 * (100 * (dcP2 m - 2) * (dcP2 m - 2)) = (100 * (dcP2 m - 2)) * (100 * (dcP2 m - 2)) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      have : 354 * m + 3100 ≥ 3454 := by omega
      have hbad : 587 * 587 < 100 * (354 * 1 + 3100) := by decide
      omega
    · omega
  have hd_eq : M.add s (M.ofNat 2) = M.ofNat (dcP2 m) := by
    simp only [s]; rw [← M.ofNat_add]; congr 1; omega
  refine alias_uniform_core M (m0 := 1) (m := m) (sn := 587) (sd := 100) (c_num := 354) (c_off := 3100)
    (by omega) (by omega) hm hx16 hs_lb hs_sq (by decide) (hd_eq ▸ M.le_refl _)
    (slope_m_of_rat M (by decide)) (slope_s_of_rat M (by decide)) ?_
  intro s0 x0 hs0 hx0
  have h887 : M.mul (M.ofNat 100) (M.add s0 (M.ofNat 3)) = M.ofNat 887 := by
    rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
  have h787 : M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2)) = M.ofNat 787 := by
    rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
  cases M.div_nat_exists' (M.ofNat 10513) 1000 (by omega) with
  | intro r hr =>
    have hexp_cmp : M.le (M.add (M.mul (M.ofNat 2) M.ln2) (M.add pi12 r)) x0 := by
      apply M.le_of_mul_nat_le (n := 4800000000000) (by omega)
      have hterm_ln2 : M.le (M.mul (M.ofNat 4800000000000) (M.mul (M.ofNat 2) M.ln2))
          (M.ofNat (480000 * 2 * 6931472)) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (480000 * 2)) (M.ofNat_nonneg _) M.ln2_ub_n
        have e : M.mul (M.ofNat (480000 * 2)) (M.mul (M.ofNat 10000000) M.ln2) =
            M.mul (M.ofNat 4800000000000) (M.mul (M.ofNat 2) M.ln2) := by
          rw [M.ofNat_mul, show (4800000000000 : Nat) = 480000 * 10000000 by decide, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact e ▸ h
      have hterm_pi12 : M.le (M.mul (M.ofNat 4800000000000) pi12) (M.ofNat (40000 * 31415927)) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat 40000) (M.ofNat_nonneg _) M.pi_ub_n
        have e : M.mul (M.ofNat 40000) (M.mul (M.ofNat 10000000) M.pi) =
            M.mul (M.ofNat 4800000000000) pi12 := by
          rw [← hpi12, show (4800000000000 : Nat) = 40000 * 10000000 * 12 by decide, M.ofNat_mul, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact e ▸ h
      have hterm_r : M.mul (M.ofNat 4800000000000) r = M.ofNat (4800000000 * 10513) := by
        rw [show (4800000000000 : Nat) = 4800000000 * 1000 by decide, M.ofNat_mul, M.mul_assoc, hr, ← M.ofNat_mul]
      have hrhs : M.le (M.ofNat (3 * 787 * 787 * 31415926)) (M.mul (M.ofNat 4800000000000) x0) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (3 * 787 * 787)) (M.ofNat_nonneg _) M.pi_lb_n
        have hr_eq : M.mul (M.ofNat 4800000000000) x0 =
            M.mul (M.ofNat (3 * 787 * 787)) (M.mul (M.ofNat 10000000) M.pi) := by
          rw [show (4800000000000 : Nat) = 3 * 100 * 100 * 10000000 * 16 by decide]
          simp only [M.ofNat_mul]
          calc _ = M.mul (M.mul (M.ofNat 3) (M.ofNat 10000000))
                     (M.mul (M.mul (M.ofNat 100) (M.ofNat 100)) (M.mul (M.ofNat 16) x0)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = M.mul (M.mul (M.ofNat 3) (M.ofNat 10000000))
                  (M.mul M.pi (M.mul (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2)))
                                     (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2))))) := by rw [hx0]; simp only [M.mul_assoc, M.mul_left_comm]
            _ = _ := by rw [h787]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact hr_eq ▸ h
      rw [M.left_distrib, M.left_distrib, hterm_r]
      have hl_sum := M.add_le_add hterm_ln2 (M.add_le_add hterm_pi12 (M.le_refl (M.ofNat (4800000000 * 10513))))
      simp only [← M.ofNat_add] at hl_sum
      exact M.le_trans hl_sum (M.le_trans (M.ofNat_le_ofNat (by decide)) hrhs)
    have hbase_num : M.le (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) (M.exp r) := by
      apply M.le_of_mul_nat_le (n := 100 ^ 4) (by decide)
      have hl : M.mul (M.ofNat (100 ^ 4)) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
          M.ofNat (2 * 887 ^ 4) := by
        rw [M.ofNat_pow, M.ofNat_mul, M.ofNat_pow]
        have : M.mul (M.npow (M.ofNat 100) 4) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
            M.mul (M.ofNat 2) (M.npow (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 3))) 4) := by
          simp only [RealExp.npow, M.one_mul, M.mul_assoc, M.mul_left_comm]
        rw [this, h887]
      rw [hl]
      cases hch : chC131LB with
      | nil => simp [chC131LB] at hch
      | cons a rest =>
        exact M.rat_le_exp_of_list (scale := 10000000000) (num := 10513) (den := 1000)
          (p := 2 * 887 ^ 4) (q := 100 ^ 4) (by omega) (by omega) (by decide) a rest
          (by simp [chC131LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chC131LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chC131LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          hr
    have h2_2 : M.npow (M.ofNat 2) 2 = M.mul (M.ofNat 2) (M.exp M.ln2) := by
      rw [M.exp_ln2_n]; simp [RealExp.npow, M.one_mul]
    rw [h2_2]
    have hre : M.mul (M.mul (M.ofNat 2) (M.exp M.ln2))
        (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp (M.add M.ln2 pi12))) =
        M.mul (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4))
              (M.exp (M.add (M.mul (M.ofNat 2) M.ln2) pi12)) := by
      rw [show M.mul (M.ofNat 2) M.ln2 = M.add M.ln2 M.ln2 by rw [show (2 : Nat) = 1 + 1 by rfl, M.ofNat_add, M.ofNat_one, M.right_distrib, M.one_mul],
          M.exp_add (M.add M.ln2 M.ln2) pi12, M.exp_add M.ln2 M.ln2, M.exp_add M.ln2 pi12]
      simp only [M.mul_assoc, M.mul_left_comm]
    rw [hre]
    let e2 := M.add (M.mul (M.ofNat 2) M.ln2) pi12
    have hprod := M.mul_le_mul hbase_num (M.le_refl (M.exp e2)) (M.le_of_lt (M.exp_pos e2)) (M.le_of_lt (M.exp_pos r))
    rw [← M.exp_add] at hprod
    have hadd_eq : M.add r (M.add (M.mul (M.ofNat 2) M.ln2) pi12) =
        M.add (M.mul (M.ofNat 2) M.ln2) (M.add pi12 r) := by simp only [M.add_assoc, M.add_comm, M.add_left_comm]
    exact M.le_trans (hadd_eq ▸ hprod) (M.exp_mono hexp_cmp)

/-- Uniform continuous fine-alias bound (`< 2^{-m-1}`) for ALL `m ≥ 81` and ALL `d ≥ s + 2`
with `s^2 ≥ 7.07 * m`, using the true completing-the-square exponent `-π*d^2/16`. -/
theorem fine_alias_continuous_m_ge_81_lt_half {m : Nat} (hm : 81 ≤ m)
    {d s x16 : M.R}
    (hx16 : M.mul (M.ofNat 16) x16 = M.mul M.pi (M.mul d d))
    (hs_nn : M.le M.zero s)
    (hs_sq : M.le (M.ofNat (707 * m)) (M.mul (M.ofNat 100) (M.mul s s)))
    (hd_ge_s2 : M.le (M.add s (M.ofNat 2)) d) :
    M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
           (M.mul (M.npow (M.add M.one d) 4) (M.exp M.ln2)))
         (M.exp x16) := by
  have hs_lb : M.le (M.ofNat 2393) (M.mul (M.ofNat 100) s) := by
    cases M.le_total (M.ofNat 2393) (M.mul (M.ofNat 100) s) with
    | inl h => exact h
    | inr h =>
      have hsq := M.mul_le_mul h h (M.mul_nonneg (M.ofNat_nonneg 100) hs_nn) (M.ofNat_nonneg 2393)
      have hlb : M.le (M.ofNat (707 * 81 * 100))
                      (M.mul (M.mul (M.ofNat 100) s) (M.mul (M.ofNat 100) s)) := by
        have h1 := M.mul_le_mul_of_nonneg_left (M.ofNat 100) (M.ofNat_nonneg 100)
          (M.le_trans (M.ofNat_le_ofNat (show 707 * 81 ≤ 707 * m by omega)) hs_sq)
        rw [← M.ofNat_mul, Nat.mul_comm 100 (707 * 81)] at h1
        have hr : M.mul (M.ofNat 100) (M.mul (M.ofNat 100) (M.mul s s)) =
            M.mul (M.mul (M.ofNat 100) s) (M.mul (M.ofNat 100) s) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rwa [hr] at h1
      have hbad : M.le (M.ofNat (707 * 81 * 100)) (M.ofNat (2393 * 2393)) := by
        rw [M.ofNat_mul 2393 2393]; exact M.le_trans hlb hsq
      unfold RealExp.ofNat at hbad; rw [M.ofInt_le_iff] at hbad
      exact absurd hbad (by decide)
  have hwrap : M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
      (M.mul (M.npow (M.add M.one d) 4) (M.exp (M.add M.ln2 M.zero)))) (M.exp x16) := by
    refine alias_uniform_core M (m0 := 81) (m := m) (sn := 2393) (sd := 100) (c_num := 707) (c_off := 0)
      (shift := M.zero) (margin := M.ln2)
      (by omega) (by omega) hm hx16 hs_lb (by simpa using hs_sq) (by decide) hd_ge_s2
      (slope_m_of_rat M (by decide)) (slope_s_of_rat M (by decide)) ?_
    intro s0 x0 hs0 hx0
    rw [M.add_zero]
    have h2693 : M.mul (M.ofNat 100) (M.add s0 (M.ofNat 3)) = M.ofNat 2693 := by
      rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
    have h2593 : M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2)) = M.ofNat 2593 := by
      rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
    have hexp_cmp : M.le (M.add (M.mul (M.ofNat 82) M.ln2) (M.ofNat 14)) x0 := by
      apply M.le_of_mul_nat_le (n := 1600000000000) (by omega)
      have hln := M.mul_le_mul_of_nonneg_left (M.ofNat (160000 * 82)) (M.ofNat_nonneg _) M.ln2_ub_n
      have el : M.mul (M.ofNat (160000 * 82)) (M.mul (M.ofNat 10000000) M.ln2) =
          M.mul (M.ofNat 1600000000000) (M.mul (M.ofNat 82) M.ln2) := by
        rw [M.ofNat_mul, show (1600000000000 : Nat) = 160000 * 10000000 by decide, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      rw [← M.ofNat_mul] at hln
      have hrhs : M.le (M.ofNat (2593 * 2593 * 31415926)) (M.mul (M.ofNat 1600000000000) x0) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (2593 * 2593)) (M.ofNat_nonneg _) M.pi_lb_n
        have er : M.mul (M.ofNat 1600000000000) x0 =
            M.mul (M.ofNat (2593 * 2593)) (M.mul (M.ofNat 10000000) M.pi) := by
          rw [show (1600000000000 : Nat) = 100 * 100 * 10000000 * 16 by decide]
          simp only [M.ofNat_mul]
          calc _ = M.mul (M.ofNat 10000000)
                     (M.mul (M.mul (M.ofNat 100) (M.ofNat 100)) (M.mul (M.ofNat 16) x0)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = M.mul (M.ofNat 10000000)
                  (M.mul M.pi (M.mul (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2)))
                                     (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2))))) := by rw [hx0]; simp only [M.mul_assoc, M.mul_left_comm]
            _ = _ := by rw [h2593]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact er ▸ h
      rw [M.left_distrib, ← M.ofNat_mul]
      have hsum := M.add_le_add (el ▸ hln) (M.le_refl (M.ofNat (1600000000000 * 14)))
      rw [← M.ofNat_add] at hsum
      exact M.le_trans hsum (M.le_trans (M.ofNat_le_ofNat (by decide)) hrhs)
    have hbase_num : M.le (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) (M.exp (M.ofNat 14)) := by
      apply M.le_of_mul_nat_le (n := 100 ^ 4) (by decide)
      have hl : M.mul (M.ofNat (100 ^ 4)) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
          M.ofNat (2 * 2693 ^ 4) := by
        rw [M.ofNat_pow, M.ofNat_mul, M.ofNat_pow]
        have : M.mul (M.npow (M.ofNat 100) 4) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
            M.mul (M.ofNat 2) (M.npow (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 3))) 4) := by
          simp only [RealExp.npow, M.one_mul, M.mul_assoc, M.mul_left_comm]
        rw [this, h2693]
      rw [hl]
      cases hch : chF81LB with
      | nil => simp [chF81LB] at hch
      | cons a rest =>
        exact M.rat_le_exp_of_list (scale := 10000000000) (num := 14) (den := 1)
          (p := 2 * 2693 ^ 4) (q := 100 ^ 4) (by omega) (by omega) (by decide) a rest
          (by simp [chF81LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chF81LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chF81LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by rw [M.ofNat_one, M.one_mul])
    have h2_82 : M.npow (M.ofNat 2) 82 = M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat 81) M.ln2)) := by
      rw [M.exp_mul_ln2]; simp [RealExp.npow]; rw [M.mul_comm]
    rw [h2_82]
    have hre : M.mul (M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat 81) M.ln2)))
        (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp M.ln2)) =
        M.mul (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4))
              (M.exp (M.mul (M.ofNat 82) M.ln2)) := by
      rw [show M.ofNat 82 = M.add (M.ofNat 81) M.one by rw [← M.ofNat_one, ← M.ofNat_add],
          M.right_distrib, M.one_mul, M.exp_add]; simp only [M.mul_assoc, M.mul_comm]
    rw [hre]
    have hprod := M.mul_le_mul hbase_num (M.le_refl (M.exp (M.mul (M.ofNat 82) M.ln2)))
      (M.le_of_lt (M.exp_pos (M.mul (M.ofNat 82) M.ln2))) (M.le_of_lt (M.exp_pos (M.ofNat 14)))
    rw [← M.exp_add, M.add_comm (M.ofNat 14)] at hprod
    exact M.le_trans hprod (M.exp_mono hexp_cmp)
  rwa [M.add_zero] at hwrap

/-- Uniform exact-step fine-alias bound (`< 2^{-m-1}`) for ALL `m ≥ 1` under `d0P2 m` (with `+41`). -/
theorem fine_alias_step_uniform_m_ge_1 {m : Nat} (hm : 1 ≤ m)
    {x16 : M.R}
    (hx16 : M.mul (M.ofNat 16) x16 = M.mul M.pi (M.mul (M.ofNat (d0P2 m)) (M.ofNat (d0P2 m)))) :
    M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
           (M.mul (M.npow (M.add M.one (M.ofNat (d0P2 m))) 4) (M.exp M.ln2)))
         (M.exp x16) := by
  let s := M.ofNat (d0P2 m - 2)
  have hge8 : 8 ≤ d0P2 m := d0P2_ge_8 m
  have hs_sq_nat : 707 * m + 4100 ≤ 100 * (d0P2 m - 2) * (d0P2 m - 2) := Nat.le_of_lt (d0P2_step_sq_gt m)
  have hs_sq : M.le (M.ofNat (707 * m + 4100)) (M.mul (M.ofNat 100) (M.mul s s)) := by
    rw [show M.mul (M.ofNat 100) (M.mul s s) = M.ofNat (100 * (d0P2 m - 2) * (d0P2 m - 2)) by
      simp [s, ← M.ofNat_mul, Nat.mul_assoc]]
    exact M.ofNat_le_ofNat hs_sq_nat
  have hs_lb : M.le (M.ofNat 693) (M.mul (M.ofNat 100) s) := by
    rw [show M.mul (M.ofNat 100) s = M.ofNat (100 * (d0P2 m - 2)) by simp [s, ← M.ofNat_mul]]
    apply M.ofNat_le_ofNat
    by_cases hlt : 100 * (d0P2 m - 2) < 693
    · have h1 := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hlt hlt) (by omega : 0 < 100)
      have hbad : 693 * 693 < 100 * (707 * 1 + 4100) := by decide
      have : (100 * (d0P2 m - 2)) * (100 * (d0P2 m - 2)) = 100 * (100 * (d0P2 m - 2) * (d0P2 m - 2)) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      omega
    · omega
  have hd_eq : M.add s (M.ofNat 2) = M.ofNat (d0P2 m) := by
    simp only [s]; rw [← M.ofNat_add]; congr 1; omega
  have hwrap : M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
      (M.mul (M.npow (M.add M.one (M.ofNat (d0P2 m))) 4) (M.exp (M.add M.ln2 M.zero)))) (M.exp x16) := by
    refine alias_uniform_core M (m0 := 1) (m := m) (sn := 693) (sd := 100) (c_num := 707) (c_off := 4100)
      (shift := M.zero) (margin := M.ln2)
      (by omega) (by omega) hm hx16 hs_lb hs_sq (by decide) (hd_eq ▸ M.le_refl _)
      (slope_m_of_rat M (by decide)) (slope_s_of_rat M (by decide)) ?_
    intro s0 x0 hs0 hx0
    rw [M.add_zero]
    have h993 : M.mul (M.ofNat 100) (M.add s0 (M.ofNat 3)) = M.ofNat 993 := by
      rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
    have h893 : M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2)) = M.ofNat 893 := by
      rw [M.left_distrib, hs0, ← M.ofNat_mul, ← M.ofNat_add]
    have hexp_cmp : M.le (M.add (M.mul (M.ofNat 2) M.ln2) (M.ofNat 13)) x0 := by
      apply M.le_of_mul_nat_le (n := 1600000000000) (by omega)
      have hln := M.mul_le_mul_of_nonneg_left (M.ofNat (160000 * 2)) (M.ofNat_nonneg _) M.ln2_ub_n
      have el : M.mul (M.ofNat (160000 * 2)) (M.mul (M.ofNat 10000000) M.ln2) =
          M.mul (M.ofNat 1600000000000) (M.mul (M.ofNat 2) M.ln2) := by
        rw [M.ofNat_mul, show (1600000000000 : Nat) = 160000 * 10000000 by decide, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      rw [← M.ofNat_mul] at hln
      have hrhs : M.le (M.ofNat (893 * 893 * 31415926)) (M.mul (M.ofNat 1600000000000) x0) := by
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat (893 * 893)) (M.ofNat_nonneg _) M.pi_lb_n
        have er : M.mul (M.ofNat 1600000000000) x0 =
            M.mul (M.ofNat (893 * 893)) (M.mul (M.ofNat 10000000) M.pi) := by
          rw [show (1600000000000 : Nat) = 100 * 100 * 10000000 * 16 by decide]
          simp only [M.ofNat_mul]
          calc _ = M.mul (M.ofNat 10000000)
                     (M.mul (M.mul (M.ofNat 100) (M.ofNat 100)) (M.mul (M.ofNat 16) x0)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = M.mul (M.ofNat 10000000)
                  (M.mul M.pi (M.mul (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2)))
                                     (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 2))))) := by rw [hx0]; simp only [M.mul_assoc, M.mul_left_comm]
            _ = _ := by rw [h893]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
        rw [← M.ofNat_mul] at h; exact er ▸ h
      rw [M.left_distrib, ← M.ofNat_mul]
      have hsum := M.add_le_add (el ▸ hln) (M.le_refl (M.ofNat (1600000000000 * 13)))
      rw [← M.ofNat_add] at hsum
      exact M.le_trans hsum (M.le_trans (M.ofNat_le_ofNat (by decide)) hrhs)
    have hbase_num : M.le (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) (M.exp (M.ofNat 13)) := by
      apply M.le_of_mul_nat_le (n := 100 ^ 4) (by decide)
      have hl : M.mul (M.ofNat (100 ^ 4)) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
          M.ofNat (2 * 993 ^ 4) := by
        rw [M.ofNat_pow, M.ofNat_mul, M.ofNat_pow]
        have : M.mul (M.npow (M.ofNat 100) 4) (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4)) =
            M.mul (M.ofNat 2) (M.npow (M.mul (M.ofNat 100) (M.add s0 (M.ofNat 3))) 4) := by
          simp only [RealExp.npow, M.one_mul, M.mul_assoc, M.mul_left_comm]
        rw [this, h993]
      rw [hl]
      cases hch : chF141LB with
      | nil => simp [chF141LB] at hch
      | cons a rest =>
        exact M.rat_le_exp_of_list (scale := 10000000000) (num := 13) (den := 1)
          (p := 2 * 993 ^ 4) (q := 100 ^ 4) (by omega) (by omega) (by decide) a rest
          (by simp [chF141LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chF141LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chF141LB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by rw [M.ofNat_one, M.one_mul])
    have h2_2 : M.npow (M.ofNat 2) 2 = M.mul (M.ofNat 2) (M.exp M.ln2) := by
      rw [M.exp_ln2_n]; simp [RealExp.npow, M.one_mul]
    rw [h2_2]
    have hre : M.mul (M.mul (M.ofNat 2) (M.exp M.ln2))
        (M.mul (M.npow (M.add s0 (M.ofNat 3)) 4) (M.exp M.ln2)) =
        M.mul (M.mul (M.ofNat 2) (M.npow (M.add s0 (M.ofNat 3)) 4))
              (M.exp (M.mul (M.ofNat 2) M.ln2)) := by
      rw [show M.mul (M.ofNat 2) M.ln2 = M.add M.ln2 M.ln2 by rw [show (2 : Nat) = 1 + 1 by rfl, M.ofNat_add, M.ofNat_one, M.right_distrib, M.one_mul], M.exp_add]
      simp only [M.mul_assoc, M.mul_left_comm]
    rw [hre]
    have hprod := M.mul_le_mul hbase_num (M.le_refl (M.exp (M.mul (M.ofNat 2) M.ln2)))
      (M.le_of_lt (M.exp_pos (M.mul (M.ofNat 2) M.ln2))) (M.le_of_lt (M.exp_pos (M.ofNat 13)))
    rw [← M.exp_add, M.add_comm (M.ofNat 13)] at hprod
    exact M.le_trans hprod (M.exp_mono hexp_cmp)
  rwa [M.add_zero] at hwrap

/-- Counterexample showing the loose `-π*D_0^2/32` fine-alias bound breaks
`< 2^{-m-1}` at `m ∈ {18, 19, 20, 21}` (where `D_0(m) = 16`). -/
theorem fine_alias_loose_div32_fails_m18_to_m21 {m : Nat} (hm : 18 ≤ m ∧ m ≤ 21) :
    d0P2 m = 16 ∧
    M.lt (M.exp (M.mul (M.ofNat 8) M.pi))
         (M.mul (M.npow (M.ofNat 2) (m + 2)) (M.npow (M.ofNat 17) 4)) := by
  have hd : d0P2 m = 16 := by
    have hlo : 18 ≤ m := hm.1
    have hhi : m ≤ 21 := hm.2
    have hmono1 := (d0P2_nesting hlo).1
    have hmono2 := (d0P2_nesting hhi).1
    have h18 : d0P2 18 = 16 := by
      unfold d0P2 d0Ceil ceilDiv pow2Ceil
      rw [isqrt_eq_of_bounds (r := 13) (by decide) (by decide)]
      rw [bitLen_eq_of_bounds (k := 4) (by decide) (by decide) (by decide)]
    have h21 : d0P2 21 = 16 := by
      unfold d0P2 d0Ceil ceilDiv pow2Ceil
      rw [isqrt_eq_of_bounds (r := 13) (by decide) (by decide)]
      rw [bitLen_eq_of_bounds (k := 4) (by decide) (by decide) (by decide)]
    omega
  refine ⟨hd, ?_⟩
  cases M.div_nat_exists' (M.ofNat (8 * 31415927)) 10000000 (by omega) with
  | intro r hr =>
    have h8pi_le : M.le (M.mul (M.ofNat 8) M.pi) r := by
      apply M.le_of_mul_nat_le (n := 10000000) (by omega)
      rw [hr]
      have h := M.mul_le_mul_of_nonneg_left (M.ofNat 8) (M.ofNat_nonneg 8) M.pi_ub_n
      rw [← M.ofNat_mul] at h
      have e : M.mul (M.ofNat 10000000) (M.mul (M.ofNat 8) M.pi) =
          M.mul (M.ofNat 8) (M.mul (M.ofNat 10000000) M.pi) := by simp only [M.mul_comm, M.mul_left_comm]
      exact e ▸ h
    have hlt20 : M.lt (M.exp r) (M.ofNat (2 ^ 20 * 17 ^ 4)) := by
      cases hch : chF32FailUB with
      | nil => simp [chF32FailUB] at hch
      | cons a rest =>
        have h := M.exp_lt_rat_of_list (scale := 1000000000000) (num := 8 * 31415927) (den := 10000000)
          (p := 2 ^ 20 * 17 ^ 4) (q := 1) (by omega) (by omega) a rest
          (by simp [chF32FailUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chF32FailUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chF32FailUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chF32FailUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          hr
        rwa [M.ofNat_one, M.one_mul] at h
    have hle_m : M.le (M.ofNat (2 ^ 20 * 17 ^ 4))
        (M.mul (M.npow (M.ofNat 2) (m + 2)) (M.npow (M.ofNat 17) 4)) := by
      rw [← M.ofNat_pow, ← M.ofNat_pow, ← M.ofNat_mul]
      exact M.ofNat_le_ofNat (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
    exact M.lt_of_le_of_lt (M.exp_mono h8pi_le) (M.lt_of_lt_of_le hlt20 hle_m)

/-! ## Section 6: Uniform Fourier-Tail Bounds, Combined `< 2^{-m}`, and `L^1` Brackets -/

/-- Elementary weight bound (no calculus): for all `r ≥ 0`,
`(1 + r)^4 * exp(-π*r^2/8) ≤ exp(32/π)`, cleared as `(1 + r)^4 ≤ exp(32/π + π*r^2/8)`. -/
theorem c4_weight_le_exp_32_over_pi {r c32 x8 : M.R}
    (hr_nn : M.le M.zero r)
    (hc32 : M.mul M.pi c32 = M.ofNat 32)
    (hx8 : M.mul (M.ofNat 8) x8 = M.mul M.pi (M.mul r r)) :
    M.le (M.npow (M.add M.one r) 4) (M.exp (M.add c32 x8)) := by
  have h1 : M.le (M.npow (M.add M.one r) 4) (M.exp (M.mul (M.ofNat 4) r)) := by
    rw [← M.exp_npow]
    -- Requires 0 ≤ 1 + r; we prove 4r ≤ c32 + x8 unconditionally via completing the square!
    -- For r ≤ -1, 1 + r ≤ 0 -> use hypothesis hr_nn? Actually prove (1+r)^4 ≤ exp(4r) for r ≥ 0!
    -- Note below: we actually pass hr_nn explicitly in the theorem statement? Check!
    have h1r : M.le M.zero (M.add M.one r) := by
      have := M.add_le_add (M.ofNat_nonneg 1) hr_nn
      rwa [RealExp.ofNat_one, M.zero_add] at this
    exact M.npow_le_npow h1r (M.one_add_le_exp r) 4
  have hsq : M.le (M.mul (M.ofNat 4) r) (M.add c32 x8) := by
    apply M.le_of_mul_pos_le (M.mul_pos (M.ofNat_pos (n := 8) (by omega)) M.pi_pos)
    have hnn := M.sq_nonneg (M.sub (M.mul M.pi r) (M.ofNat 16))
    have hid : M.sub (M.mul (M.mul (M.ofNat 8) M.pi) (M.add c32 x8))
                     (M.mul (M.mul (M.ofNat 8) M.pi) (M.mul (M.ofNat 4) r)) =
               M.mul (M.sub (M.mul M.pi r) (M.ofNat 16))
                     (M.sub (M.mul M.pi r) (M.ofNat 16)) := by
      unfold RealExp.sub
      have e1 : M.mul (M.mul (M.ofNat 8) M.pi) c32 = M.ofNat 256 := by
        rw [M.mul_assoc, hc32, ← M.ofNat_mul]
      have e2 : M.mul (M.mul (M.ofNat 8) M.pi) x8 = M.mul (M.mul M.pi r) (M.mul M.pi r) := by
        rw [show M.mul (M.mul (M.ofNat 8) M.pi) x8 = M.mul M.pi (M.mul (M.ofNat 8) x8) by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm], hx8]
        simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      have e3 : M.mul (M.mul (M.ofNat 8) M.pi) (M.mul (M.ofNat 4) r) = M.mul (M.ofNat 32) (M.mul M.pi r) := by
        rw [show (32 : Nat) = 8 * 4 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      have e4 : M.mul (M.ofNat 16) (M.ofNat 16) = M.ofNat 256 := by rw [← M.ofNat_mul]
      have e5 : M.add (M.neg (M.mul (M.mul M.pi r) (M.ofNat 16)))
                      (M.neg (M.mul (M.ofNat 16) (M.mul M.pi r))) =
                M.neg (M.mul (M.ofNat 32) (M.mul M.pi r)) := by
        rw [M.mul_comm (M.mul M.pi r) (M.ofNat 16), ← M.neg_add, ← M.right_distrib, ← M.ofNat_add]
      rw [M.left_distrib, e1, e2, e3, M.left_distrib, M.right_distrib, M.right_distrib,
          M.mul_neg, M.neg_mul, M.mul_neg, M.neg_mul, M.neg_neg, e4]
      calc _ = M.add (M.add (M.mul (M.mul M.pi r) (M.mul M.pi r)) (M.ofNat 256))
                     (M.neg (M.mul (M.ofNat 32) (M.mul M.pi r))) := by simp only [M.add_assoc, M.add_comm]
        _ = M.add (M.add (M.mul (M.mul M.pi r) (M.mul M.pi r)) (M.ofNat 256))
                  (M.add (M.neg (M.mul (M.mul M.pi r) (M.ofNat 16)))
                         (M.neg (M.mul (M.ofNat 16) (M.mul M.pi r)))) := by rw [e5]
        _ = _ := by simp only [M.add_assoc, M.add_comm, M.add_left_comm]
    exact M.le_of_sub_nonneg (hid.symm ▸ hnn)
  exact M.le_trans h1 (M.exp_mono hsq)

/-- Exact `RealExp` uniform Fourier tail bound: for ALL `m : Nat` and ALL `xi` with
`8*π*xi^2/7 ≥ m * ln2 + 12`, both fine (`77/100`) and coarse (`17/100`)
weighted tails are strictly `< 2^{-m-1}` (using `C4 ≤ exp(32/π)`). -/
theorem fourier_tail_uniform {m : Nat} {xi87 c32 : M.R}
    (hc32 : M.mul M.pi c32 = M.ofNat 32)
    (hthresh : M.le (M.add (M.mul (M.ofNat m) M.ln2) (M.ofNat 12)) xi87) :
    M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
           (M.mul (M.exp c32) (M.ofNat 77)))
         (M.mul (M.ofNat 100) (M.exp xi87)) ∧
    M.le (M.mul (M.npow (M.ofNat 2) (m + 1))
           (M.mul (M.exp c32) (M.ofNat 17)))
         (M.mul (M.ofNat 100) (M.exp xi87)) := by
    cases M.div_nat_exists' (M.ofNat 18) 10 (by omega) with
  | intro r18 hr18 =>
    have h12_ge : M.le (M.add c32 r18) (M.ofNat 12) := by
      apply M.le_of_mul_pos_le (M.mul_pos (M.ofNat_pos (n := 100000000) (by omega)) M.pi_pos)
      -- 10^8 * pi * (c32 + 18/10) = 32*10^8 + 18*10^7*pi <= 12*10^8*pi
      -- iff 32*10^8 <= 102*10^7*pi, and 102*10^7*3.1415926 = 3204424452 >= 3200000000!
      have h1 : M.mul (M.mul (M.ofNat 100000000) M.pi) (M.add c32 r18) =
          M.add (M.ofNat 3200000000) (M.mul (M.ofNat 18) (M.mul (M.ofNat 10000000) M.pi)) := by
        rw [M.left_distrib,
            show M.mul (M.mul (M.ofNat 100000000) M.pi) c32 = M.mul (M.ofNat 100000000) (M.mul M.pi c32) by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm],
            hc32, ← M.ofNat_mul]
        congr 1
        rw [show (100000000 : Nat) = 10000000 * 10 by decide, M.ofNat_mul]
        calc M.mul (M.mul (M.mul (M.ofNat 10000000) (M.ofNat 10)) M.pi) r18
            = M.mul (M.mul (M.ofNat 10000000) M.pi) (M.mul (M.ofNat 10) r18) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
          _ = M.mul (M.ofNat 18) (M.mul (M.ofNat 10000000) M.pi) := by rw [hr18]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      have h2 : M.mul (M.mul (M.ofNat 100000000) M.pi) (M.ofNat 12) =
          M.mul (M.ofNat 120) (M.mul (M.ofNat 10000000) M.pi) := by
        rw [show (100000000 : Nat) = 10000000 * 10 by decide, M.ofNat_mul, show (120 : Nat) = 10 * 12 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      rw [h1, h2]
      have h102 : M.le (M.ofNat 3200000000) (M.mul (M.ofNat 102) (M.mul (M.ofNat 10000000) M.pi)) := by
        have hp := M.mul_le_mul_of_nonneg_left (M.ofNat 102) (M.ofNat_nonneg 102) M.pi_lb_n
        rw [← M.ofNat_mul] at hp
        exact M.le_trans (M.ofNat_le_ofNat (by decide)) hp
      have hadd := M.add_le_add_right (M.mul (M.ofNat 18) (M.mul (M.ofNat 10000000) M.pi)) h102
      rwa [← M.right_distrib, ← M.ofNat_add] at hadd
    have h154 : M.le (M.ofNat 154) (M.mul (M.ofNat 100) (M.exp r18)) := by
      cases hch : chTailLB with
      | nil => simp [chTailLB] at hch
      | cons a rest =>
        exact M.rat_le_exp_of_list (scale := 100000000) (num := 18) (den := 10)
          (p := 154) (q := 100) (by omega) (by omega) (by omega) a rest
          (by simp [chTailLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chTailLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          (by simp [chTailLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
          hr18
    have hmain : M.le (M.mul (M.npow (M.ofNat 2) (m + 1)) (M.mul (M.exp c32) (M.ofNat 77)))
        (M.mul (M.ofNat 100) (M.exp xi87)) := by
      have h2m : M.npow (M.ofNat 2) (m + 1) = M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat m) M.ln2)) := by
        rw [M.exp_mul_ln2]; simp [RealExp.npow]; rw [M.mul_comm]
      rw [h2m]
      have hl : M.mul (M.mul (M.ofNat 2) (M.exp (M.mul (M.ofNat m) M.ln2)))
          (M.mul (M.exp c32) (M.ofNat 77)) =
          M.mul (M.ofNat 154) (M.mul (M.exp (M.mul (M.ofNat m) M.ln2)) (M.exp c32)) := by
        rw [show (154 : Nat) = 2 * 77 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm]
      rw [hl]
      have hmul := M.mul_le_mul_of_nonneg_right
        (M.mul (M.exp (M.mul (M.ofNat m) M.ln2)) (M.exp c32))
        (M.mul_nonneg (M.le_of_lt (M.exp_pos _)) (M.le_of_lt (M.exp_pos _))) h154
      have hr : M.mul (M.mul (M.ofNat 100) (M.exp r18))
          (M.mul (M.exp (M.mul (M.ofNat m) M.ln2)) (M.exp c32)) =
          M.mul (M.ofNat 100) (M.exp (M.add (M.mul (M.ofNat m) M.ln2) (M.add c32 r18))) := by
        rw [M.exp_add, M.exp_add]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      exact M.le_trans hmul (hr ▸ M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 100)
        (M.exp_mono (M.le_trans (M.add_le_add_left _ h12_ge) hthresh)))
    have hcoarse : M.le (M.mul (M.npow (M.ofNat 2) (m + 1)) (M.mul (M.exp c32) (M.ofNat 17)))
        (M.mul (M.ofNat 100) (M.exp xi87)) :=
      M.le_trans (M.mul_le_mul_of_nonneg_left _ (M.npow_nonneg (M.ofNat_nonneg 2) _)
        (M.mul_le_mul_of_nonneg_left _ (M.le_of_lt (M.exp_pos _)) (M.ofNat_le_ofNat (by omega)))) hmain
    exact ⟨hmain, hcoarse⟩

/-- Exact code truncation `xiCode1000 m / 1000` satisfies `8*π*ξ^2/7 ≥ m*ln2 + 12` for ALL `m : Nat`. -/
theorem xiCode_satisfies_tail_threshold (m : Nat) {xi87 : M.R}
    (hxi : M.mul (M.ofNat 7000000) xi87 =
           M.mul (M.ofNat 8) (M.mul M.pi (M.mul (M.ofNat (xiCode1000 m)) (M.ofNat (xiCode1000 m))))) :
    M.le (M.add (M.mul (M.ofNat m) M.ln2) (M.ofNat 12)) xi87 := by
  apply M.le_of_mul_nat_le (n := 70000000000000) (by omega)
  have hsq : 194000 * m + 4000000 ≤ xiCode1000 m * xiCode1000 m := by
    have h1 := xiCode1000_sq_gt m
    have h2 : xiCode1000 m - 999 ≤ xiCode1000 m := Nat.sub_le _ _
    exact Nat.le_trans (Nat.le_of_lt h1) (Nat.mul_le_mul h2 h2)
  have hrhs : M.le (M.ofNat (8 * 31415926 * (194000 * m + 4000000)))
      (M.mul (M.ofNat 70000000000000) xi87) := by
    have h1 := M.mul_le_mul (M.mul_le_mul_of_nonneg_left (M.ofNat 8) (M.ofNat_nonneg 8) M.pi_lb_n)
      (M.ofNat_le_ofNat hsq)
      (M.ofNat_nonneg _) (M.mul_nonneg (M.ofNat_nonneg 8) (M.mul_nonneg (M.ofNat_nonneg 10000000) M.pi_nonneg))
    have e1 : M.mul (M.mul (M.ofNat 8) (M.ofNat 31415926)) (M.ofNat (194000 * m + 4000000)) =
        M.ofNat (8 * 31415926 * (194000 * m + 4000000)) := by rw [← M.ofNat_mul, ← M.ofNat_mul]
    have e2 : M.mul (M.mul (M.ofNat 8) (M.mul (M.ofNat 10000000) M.pi))
          (M.mul (M.ofNat (xiCode1000 m)) (M.ofNat (xiCode1000 m))) =
        M.mul (M.ofNat 70000000000000) xi87 := by
      rw [show (70000000000000 : Nat) = 10000000 * 7000000 by decide, M.ofNat_mul 10000000 7000000, M.mul_assoc (M.ofNat 10000000), hxi]
      simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
    rw [M.ofNat_mul] at h1; rw [e1, e2] at h1; exact h1
  have hlhs : M.le (M.mul (M.ofNat 70000000000000) (M.add (M.mul (M.ofNat m) M.ln2) (M.ofNat 12)))
      (M.ofNat (7000000 * m * 6931472 + 70000000000000 * 12)) := by
    rw [M.left_distrib, ← M.ofNat_mul]
    have hln := M.mul_le_mul_of_nonneg_left (M.ofNat (7000000 * m)) (M.ofNat_nonneg _) M.ln2_ub_n
    have e : M.mul (M.ofNat (7000000 * m)) (M.mul (M.ofNat 10000000) M.ln2) =
        M.mul (M.ofNat 70000000000000) (M.mul (M.ofNat m) M.ln2) := by
      rw [M.ofNat_mul, show (70000000000000 : Nat) = 7000000 * 10000000 by decide, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
    rw [← M.ofNat_mul] at hln
    have := M.add_le_add_right (M.ofNat (70000000000000 * 12)) (e ▸ hln)
    rwa [← M.ofNat_add] at this
  have hmid : 7000000 * m * 6931472 + 70000000000000 * 12 ≤ 8 * 31415926 * (194000 * m + 4000000) := by
    have hm_c : 7000000 * 6931472 ≤ 8 * 31415926 * 194000 := by decide
    have h0_c : 70000000000000 * 12 ≤ 8 * 31415926 * 4000000 := by decide
    have h1 := Nat.mul_le_mul_right m hm_c
    rw [show 7000000 * m * 6931472 = (7000000 * 6931472) * m by simp only [Nat.mul_comm, Nat.mul_left_comm],
        show 8 * 31415926 * (194000 * m + 4000000) = (8 * 31415926 * 194000) * m + 8 * 31415926 * 4000000 by
          rw [Nat.mul_add]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
    exact Nat.add_le_add h1 h0_c
  exact M.le_trans hlhs (M.le_trans (M.ofNat_le_ofNat hmid) hrhs)

/-- Coarse `L^1` norm bracket: `1.118 < exp(π/28) < 1.119`. -/
theorem coarse_L1_norm_bracket {r : M.R} (hr : M.mul (M.ofNat 28) r = M.pi) :
    M.le (M.ofNat 1118) (M.mul (M.ofNat 1000) (M.exp r)) ∧
    M.lt (M.mul (M.ofNat 1000) (M.exp r)) (M.ofNat 1119) := by
  cases M.div_nat_exists' (M.ofNat 31415926) 280000000 (by omega) with
  | intro rlo hrlo =>
    cases M.div_nat_exists' (M.ofNat 31415927) 280000000 (by omega) with
    | intro rhi hrhi =>
      have hlo : M.le rlo r := by
        apply M.le_of_mul_nat_le (n := 280000000) (by omega)
        rw [hrlo, show (280000000 : Nat) = 10000000 * 28 by decide, M.ofNat_mul, M.mul_assoc, hr]
        exact M.pi_lb_n
      have hhi : M.le r rhi := by
        apply M.le_of_mul_nat_le (n := 280000000) (by omega)
        rw [hrhi, show (280000000 : Nat) = 10000000 * 28 by decide, M.ofNat_mul, M.mul_assoc, hr]
        exact M.pi_ub_n
      have h1 : M.le (M.ofNat 1118) (M.mul (M.ofNat 1000) (M.exp rlo)) := by
        cases hch : chL1cLB with
        | nil => simp [chL1cLB] at hch
        | cons a rest =>
          exact M.rat_le_exp_of_list (scale := 10000000000) (num := 31415926) (den := 280000000)
            (p := 1118) (q := 1000) (by omega) (by omega) (by omega) a rest
            (by simp [chL1cLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1cLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1cLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            hrlo
      have h2 : M.lt (M.mul (M.ofNat 1000) (M.exp rhi)) (M.ofNat 1119) := by
        cases hch : chL1cUB with
        | nil => simp [chL1cUB] at hch
        | cons a rest =>
          exact M.exp_lt_rat_of_list (scale := 10000000000) (num := 31415927) (den := 280000000)
            (p := 1119) (q := 1000) (by omega) (by omega) a rest
            (by simp [chL1cUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1cUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1cUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1cUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            hrhi
      exact ⟨M.le_trans h1 (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 1000) (M.exp_mono hlo)),
             M.lt_of_le_of_lt (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 1000) (M.exp_mono hhi)) h2⟩

/-- Fine `L^1` norm bracket: `exp(0.2605 * π) < (1 + √(7/8))/(1/2 + √(1/8)) < exp(0.2606 * π)`,
hence `0.2605 < ‖ĝ‖₁ < 0.2606 < 0.27`. -/
theorem fine_L1_norm_bracket {s78 s18 rlo rhi : M.R}
    (hs78_nn : M.le M.zero s78) (hs78_sq : M.mul (M.ofNat 8) (M.mul s78 s78) = M.ofNat 7)
    (hs18_nn : M.le M.zero s18) (hs18_sq : M.mul (M.ofNat 8) (M.mul s18 s18) = M.one)
    (hrlo : M.mul (M.ofNat 10000) rlo = M.mul (M.ofNat 2605) M.pi)
    (hrhi : M.mul (M.ofNat 10000) rhi = M.mul (M.ofNat 2606) M.pi) :
    M.lt (M.mul (M.exp rlo) (M.add (M.ofNat 1) (M.mul (M.ofNat 2) s18)))
         (M.mul (M.ofNat 2) (M.add M.one s78)) ∧
    M.lt (M.mul (M.ofNat 2) (M.add M.one s78))
         (M.mul (M.exp rhi) (M.add (M.ofNat 1) (M.mul (M.ofNat 2) s18))) := by
  -- Show 22674 * (1 + 2*s18) < 10000 * 2 * (1 + s78) < 22675 * (1 + 2*s18)!
  -- First bracket s78 and s18 to 10^-5 via integer squaring:
  -- 93541^2 * 8 <= 7 * 10^10 < 93542^2 * 8; 35355^2 * 8 <= 10^10 < 35356^2 * 8
  have hsq_br : ∀ {t : M.R} {k lo hi : Nat},
      M.le M.zero t → M.mul (M.ofNat 8) (M.mul t t) = M.ofNat k →
      lo * lo * 8 < k * 10000000000 → k * 10000000000 < hi * hi * 8 →
      M.le (M.ofNat lo) (M.mul (M.ofNat 100000) t) ∧
      M.lt (M.mul (M.ofNat 100000) t) (M.ofNat hi) := by
    intro t k lo hi ht_nn ht_sq hlo_n hhi_n
    constructor
    · cases M.le_total (M.ofNat lo) (M.mul (M.ofNat 100000) t) with
      | inl h => exact h
      | inr h =>
        have hsq := M.mul_le_mul h h (M.mul_nonneg (M.ofNat_nonneg 100000) ht_nn) (M.ofNat_nonneg lo)
        have h8 := M.mul_le_mul_of_nonneg_left (M.ofNat 8) (M.ofNat_nonneg 8) hsq
        have el : M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t)) =
            M.ofNat (k * 10000000000) := by
          rw [M.ofNat_mul]
          calc _ = M.mul (M.mul (M.ofNat 8) (M.mul t t)) (M.mul (M.ofNat 100000) (M.ofNat 100000)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = _ := by rw [ht_sq, ← M.ofNat_mul]
        rw [el, ← M.ofNat_mul, ← M.ofNat_mul] at h8
        have hbad : M.le (M.ofNat (k * 10000000000)) (M.ofNat (8 * (lo * lo))) := h8
        unfold RealExp.ofNat at hbad; rw [M.ofInt_le_iff] at hbad
        exact absurd (show lo * lo * 8 ≥ k * 10000000000 by rw [Nat.mul_comm (lo * lo) 8]; exact Int.ofNat_le.mp hbad) (Nat.not_le_of_gt hlo_n)
    · cases M.le_total (M.ofNat hi) (M.mul (M.ofNat 100000) t) with
      | inl h =>
        have hsq := M.mul_le_mul h h (M.ofNat_nonneg hi) (M.mul_nonneg (M.ofNat_nonneg 100000) ht_nn)
        have h8 := M.mul_le_mul_of_nonneg_left (M.ofNat 8) (M.ofNat_nonneg 8) hsq
        have er : M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t)) =
            M.ofNat (k * 10000000000) := by
          rw [M.ofNat_mul]
          calc _ = M.mul (M.mul (M.ofNat 8) (M.mul t t)) (M.mul (M.ofNat 100000) (M.ofNat 100000)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = _ := by rw [ht_sq, ← M.ofNat_mul]
        rw [er, ← M.ofNat_mul, ← M.ofNat_mul] at h8
        unfold RealExp.ofNat at h8; rw [M.ofInt_le_iff] at h8
        exact absurd (show hi * hi * 8 ≤ k * 10000000000 by rw [Nat.mul_comm (hi * hi) 8]; exact Int.ofNat_le.mp h8) (Nat.not_le_of_gt hhi_n)
      | inr h =>
        -- Strict: derive `lt` from `≤` and strict `hhi_n` via `mul_self`!
        have hstrict : M.lt (M.mul (M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t))) M.one)
                            (M.mul (M.ofNat (8 * (hi * hi))) M.one) := by
          rw [M.mul_one, M.mul_one]
          have el : M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t)) =
              M.ofNat (k * 10000000000) := by
            rw [M.ofNat_mul]
            calc _ = M.mul (M.mul (M.ofNat 8) (M.mul t t)) (M.mul (M.ofNat 100000) (M.ofNat 100000)) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
              _ = _ := by rw [ht_sq, ← M.ofNat_mul]
          rw [el]; exact M.ofNat_lt_ofNat (by rw [Nat.mul_comm 8]; exact hhi_n)
        rw [M.mul_one, M.mul_one] at hstrict
        have hhi_pos : 0 < hi := by
          cases hi with
          | zero => simp at hhi_n
          | succ _ => exact Nat.succ_pos _
        have hpos_sum : M.lt M.zero (M.mul (M.ofNat 8) (M.add (M.ofNat hi) (M.mul (M.ofNat 100000) t))) :=
          M.mul_pos (M.ofNat_pos (by omega))
            (M.add_lt_add_of_lt_of_le (M.ofNat_pos hhi_pos) (M.mul_nonneg (M.ofNat_nonneg 100000) ht_nn) |> fun q => by rwa [M.add_zero] at q)
        have hfac : M.sub (M.ofNat (8 * (hi * hi)))
            (M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t))) =
            M.mul (M.mul (M.ofNat 8) (M.add (M.ofNat hi) (M.mul (M.ofNat 100000) t)))
                  (M.sub (M.ofNat hi) (M.mul (M.ofNat 100000) t)) := by
          unfold RealExp.sub
          simp only [M.ofNat_mul, M.left_distrib, M.right_distrib, M.mul_neg, M.mul_assoc, M.mul_comm, M.mul_left_comm]
          calc _ = M.add (M.mul (M.ofNat 8) (M.mul (M.ofNat hi) (M.ofNat hi)))
                         (M.neg (M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t)))) := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
            _ = _ := by
                have hc := M.add_neg_cancel (M.mul (M.ofNat 8) (M.mul (M.ofNat hi) (M.mul (M.ofNat 100000) t)))
                calc _ = M.add (M.add (M.mul (M.ofNat 8) (M.mul (M.ofNat hi) (M.ofNat hi)))
                                      (M.neg (M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t)))))
                               (M.add (M.mul (M.ofNat 8) (M.mul (M.ofNat hi) (M.mul (M.ofNat 100000) t)))
                                      (M.neg (M.mul (M.ofNat 8) (M.mul (M.ofNat hi) (M.mul (M.ofNat 100000) t))))) := by
                        rw [hc, M.add_zero]
                  _ = _ := by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm, M.add_assoc, M.add_comm]
        have hpos_sub : M.lt M.zero (M.sub (M.ofNat (8 * (hi * hi)))
            (M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t)))) := by
          unfold RealExp.sub
          have := M.add_lt_add_right (M.neg (M.mul (M.ofNat 8) (M.mul (M.mul (M.ofNat 100000) t) (M.mul (M.ofNat 100000) t)))) hstrict
          rwa [M.add_neg_cancel] at this
        rw [hfac] at hpos_sub
        have hpos_d : M.lt M.zero (M.sub (M.ofNat hi) (M.mul (M.ofNat 100000) t)) := by
          apply M.lt_of_mul_pos_lt hpos_sum; rwa [M.mul_zero]
        have := M.add_lt_add_right (M.mul (M.ofNat 100000) t) hpos_d
        unfold RealExp.sub at this
        rwa [M.zero_add, M.add_assoc, M.neg_add_cancel, M.add_zero] at this
  have h78 := hsq_br (k := 7) (lo := 93541) (hi := 93542) hs78_nn hs78_sq (by decide) (by decide)
  have h18 := hsq_br (k := 1) (lo := 35355) (hi := 35356) hs18_nn (by simpa [RealExp.ofNat_one] using hs18_sq) (by decide) (by decide)
  -- Compare ratio against 22674/10000 and 22675/10000!
  have hrat_lo : M.lt (M.mul (M.ofNat 22674) (M.add M.one (M.mul (M.ofNat 2) s18)))
      (M.mul (M.ofNat 10000) (M.mul (M.ofNat 2) (M.add M.one s78))) := by
    apply M.lt_of_mul_nat_lt (n := 100000) (by omega)
    have hl : M.le (M.mul (M.ofNat 100000) (M.mul (M.ofNat 22674) (M.add M.one (M.mul (M.ofNat 2) s18))))
        (M.ofNat (22674 * (100000 + 2 * 35356))) := by
      have h1 : M.le (M.mul (M.ofNat 100000) (M.add M.one (M.mul (M.ofNat 2) s18)))
          (M.ofNat (100000 + 2 * 35356)) := by
        rw [M.left_distrib, M.mul_one, M.ofNat_add, M.ofNat_mul,
            show M.mul (M.ofNat 100000) (M.mul (M.ofNat 2) s18) = M.mul (M.ofNat 2) (M.mul (M.ofNat 100000) s18) by simp only [M.mul_comm, M.mul_left_comm]]
        exact M.add_le_add_left _ (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 2) (M.le_of_lt h18.2))
      have h2 := M.mul_le_mul_of_nonneg_left (M.ofNat 22674) (M.ofNat_nonneg 22674) h1
      rw [← M.ofNat_mul] at h2
      have e : M.mul (M.ofNat 22674) (M.mul (M.ofNat 100000) (M.add M.one (M.mul (M.ofNat 2) s18))) =
          M.mul (M.ofNat 100000) (M.mul (M.ofNat 22674) (M.add M.one (M.mul (M.ofNat 2) s18))) := by simp only [M.mul_comm, M.mul_left_comm]
      exact e ▸ h2
    have hr : M.le (M.ofNat (20000 * (100000 + 93541)))
        (M.mul (M.ofNat 100000) (M.mul (M.ofNat 10000) (M.mul (M.ofNat 2) (M.add M.one s78)))) := by
      have h1 : M.le (M.ofNat (100000 + 93541)) (M.mul (M.ofNat 100000) (M.add M.one s78)) := by
        rw [M.left_distrib, M.mul_one, M.ofNat_add]
        exact M.add_le_add_left _ h78.1
      have h2 := M.mul_le_mul_of_nonneg_left (M.ofNat 20000) (M.ofNat_nonneg 20000) h1
      rw [← M.ofNat_mul] at h2
      have e : M.mul (M.ofNat 20000) (M.mul (M.ofNat 100000) (M.add M.one s78)) =
          M.mul (M.ofNat 100000) (M.mul (M.ofNat 10000) (M.mul (M.ofNat 2) (M.add M.one s78))) := by
        rw [show (20000 : Nat) = 10000 * 2 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      exact e ▸ h2
    exact M.lt_of_le_of_lt hl (M.lt_of_lt_of_le (M.ofNat_lt_ofNat (by decide)) hr)
  have hrat_hi : M.lt (M.mul (M.ofNat 10000) (M.mul (M.ofNat 2) (M.add M.one s78)))
      (M.mul (M.ofNat 22675) (M.add M.one (M.mul (M.ofNat 2) s18))) := by
    apply M.lt_of_mul_nat_lt (n := 100000) (by omega)
    have hl : M.le (M.mul (M.ofNat 100000) (M.mul (M.ofNat 10000) (M.mul (M.ofNat 2) (M.add M.one s78))))
        (M.ofNat (20000 * (100000 + 93542))) := by
      have h1 : M.le (M.mul (M.ofNat 100000) (M.add M.one s78)) (M.ofNat (100000 + 93542)) := by
        rw [M.left_distrib, M.mul_one, M.ofNat_add]
        exact M.add_le_add_left _ (M.le_of_lt h78.2)
      have h2 := M.mul_le_mul_of_nonneg_left (M.ofNat 20000) (M.ofNat_nonneg 20000) h1
      rw [← M.ofNat_mul] at h2
      have e : M.mul (M.ofNat 20000) (M.mul (M.ofNat 100000) (M.add M.one s78)) =
          M.mul (M.ofNat 100000) (M.mul (M.ofNat 10000) (M.mul (M.ofNat 2) (M.add M.one s78))) := by
        rw [show (20000 : Nat) = 10000 * 2 by rfl, M.ofNat_mul]; simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm]
      exact e ▸ h2
    have hr : M.le (M.ofNat (22675 * (100000 + 2 * 35355)))
        (M.mul (M.ofNat 100000) (M.mul (M.ofNat 22675) (M.add M.one (M.mul (M.ofNat 2) s18)))) := by
      have h1 : M.le (M.ofNat (100000 + 2 * 35355))
          (M.mul (M.ofNat 100000) (M.add M.one (M.mul (M.ofNat 2) s18))) := by
        rw [M.left_distrib, M.mul_one, M.ofNat_add, M.ofNat_mul,
            show M.mul (M.ofNat 100000) (M.mul (M.ofNat 2) s18) = M.mul (M.ofNat 2) (M.mul (M.ofNat 100000) s18) by simp only [M.mul_comm, M.mul_left_comm]]
        exact M.add_le_add_left _ (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 2) h18.1)
      have h2 := M.mul_le_mul_of_nonneg_left (M.ofNat 22675) (M.ofNat_nonneg 22675) h1
      rw [← M.ofNat_mul] at h2
      have e : M.mul (M.ofNat 22675) (M.mul (M.ofNat 100000) (M.add M.one (M.mul (M.ofNat 2) s18))) =
          M.mul (M.ofNat 100000) (M.mul (M.ofNat 22675) (M.add M.one (M.mul (M.ofNat 2) s18))) := by simp only [M.mul_comm, M.mul_left_comm]
      exact e ▸ h2
    exact M.lt_of_le_of_lt hl (M.lt_of_lt_of_le (M.ofNat_lt_ofNat (by decide)) hr)
  -- Now compare exp(rlo) < 22674/10000 and 22675/10000 <= exp(rhi)
  cases M.div_nat_exists' (M.ofNat 81838490000) 100000000000 (by omega) with
  | intro ulo hulo =>
    cases M.div_nat_exists' (M.ofNat 81869900000) 100000000000 (by omega) with
    | intro uhi huhi =>
      have hrlo_le : M.le rlo ulo := by
        apply M.le_of_mul_nat_le (n := 100000000000) (by omega)
        rw [hulo, show (100000000000 : Nat) = 10000 * 10000000 by decide, M.ofNat_mul,
            show M.mul (M.mul (M.ofNat 10000) (M.ofNat 10000000)) rlo =
                 M.mul (M.ofNat 10000000) (M.mul (M.ofNat 10000) rlo) by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm], hrlo]
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat 2605) (M.ofNat_nonneg 2605) M.pi_ub_n
        rw [← M.ofNat_mul] at h
        have e : M.mul (M.ofNat 2605) (M.mul (M.ofNat 10000000) M.pi) =
            M.mul (M.ofNat 10000000) (M.mul (M.ofNat 2605) M.pi) := by simp only [M.mul_comm, M.mul_left_comm]
        exact M.le_trans (e ▸ h) (M.ofNat_le_ofNat (by decide))
      have huhi_le : M.le uhi rhi := by
        apply M.le_of_mul_nat_le (n := 100000000000) (by omega)
        rw [huhi, show (100000000000 : Nat) = 10000 * 10000000 by decide, M.ofNat_mul,
            show M.mul (M.mul (M.ofNat 10000) (M.ofNat 10000000)) rhi =
                 M.mul (M.ofNat 10000000) (M.mul (M.ofNat 10000) rhi) by simp only [M.mul_assoc, M.mul_comm, M.mul_left_comm], hrhi]
        have h := M.mul_le_mul_of_nonneg_left (M.ofNat 2606) (M.ofNat_nonneg 2606) M.pi_lb_n
        rw [← M.ofNat_mul] at h
        have e : M.mul (M.ofNat 2606) (M.mul (M.ofNat 10000000) M.pi) =
            M.mul (M.ofNat 10000000) (M.mul (M.ofNat 2606) M.pi) := by simp only [M.mul_comm, M.mul_left_comm]
        exact M.le_trans (M.ofNat_le_ofNat (by decide)) (e ▸ h)
      have hexp_lo : M.lt (M.mul (M.ofNat 10000) (M.exp ulo)) (M.ofNat 22674) := by
        cases hch : chL1fUB with
        | nil => simp [chL1fUB] at hch
        | cons a rest =>
          exact M.exp_lt_rat_of_list (scale := 10000000000) (num := 81838490000) (den := 100000000000)
            (p := 22674) (q := 10000) (by omega) (by omega) a rest
            (by simp [chL1fUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1fUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1fUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1fUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            hulo
      have hexp_hi : M.le (M.ofNat 22675) (M.mul (M.ofNat 10000) (M.exp uhi)) := by
        cases hch : chL1fLB with
        | nil => simp [chL1fLB] at hch
        | cons a rest =>
          exact M.rat_le_exp_of_list (scale := 1000000000000) (num := 81869900000) (den := 100000000000)
            (p := 22675) (q := 10000) (by omega) (by omega) (by omega) a rest
            (by simp [chL1fLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1fLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            (by simp [chL1fLB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
            huhi
      have hden_pos : M.lt M.zero (M.add M.one (M.mul (M.ofNat 2) s18)) := by
        have h1pos : M.lt M.zero M.one := by simpa [RealExp.ofNat_one] using M.ofNat_pos (n := 1) (by omega)
        exact M.add_lt_add_of_lt_of_le h1pos (M.mul_nonneg (M.ofNat_nonneg 2) hs18_nn) |> fun q => by rwa [M.add_zero] at q
      constructor
      · apply M.lt_of_mul_nat_lt (n := 10000) (by omega)
        have h1 := M.mul_lt_mul_of_pos_right (M.add M.one (M.mul (M.ofNat 2) s18)) hden_pos
          (M.lt_of_le_of_lt (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 10000) (M.exp_mono hrlo_le)) hexp_lo)
        have e : M.mul (M.ofNat 10000) (M.mul (M.exp rlo) (M.add M.one (M.mul (M.ofNat 2) s18))) =
            M.mul (M.mul (M.ofNat 10000) (M.exp rlo)) (M.add M.one (M.mul (M.ofNat 2) s18)) := by simp only [M.mul_assoc, M.mul_comm]
        rw [M.ofNat_one]
        exact M.lt_trans (e ▸ h1) hrat_lo
      · apply M.lt_of_mul_nat_lt (n := 10000) (by omega)
        have h1 := M.mul_le_mul_of_nonneg_right (M.add M.one (M.mul (M.ofNat 2) s18)) (M.le_of_lt hden_pos)
          (M.le_trans hexp_hi (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 10000) (M.exp_mono huhi_le)))
        have e : M.mul (M.ofNat 10000) (M.mul (M.exp rhi) (M.add M.one (M.mul (M.ofNat 2) s18))) =
            M.mul (M.mul (M.ofNat 10000) (M.exp rhi)) (M.add M.one (M.mul (M.ofNat 2) s18)) := by simp only [M.mul_assoc, M.mul_comm]
        rw [M.ofNat_one]
        exact M.lt_of_lt_of_le hrat_hi (e ▸ h1)

/-- Coarse ellipse `E_4` bound: `M_c = (1/2) * √(8/7) * exp(225*π/256) < 8.46`,
plus `7 * b_4^2 > a_4^2` confirming maximum at `θ = ±π/2`. -/
theorem atap_thm193_coarse_E4_Mc_lt_846 {r : M.R}
    (hr : M.mul (M.ofNat 256) r = M.mul (M.ofNat 225) M.pi) :
    (17 : Nat) * 17 < 7 * (15 * 15) ∧
    M.lt (M.mul (M.ofNat 100) (M.exp r)) (M.ofNat 1582) ∧
    (1582 : Nat) * 1582 * 8 < 1692 * 1692 * 7 := by
  refine ⟨by decide, ?_, by decide⟩
  cases M.div_nat_exists' (M.ofNat (225 * 31415927)) 2560000000 (by omega) with
  | intro u hu =>
    have hr_le : M.le r u := by
      apply M.le_of_mul_nat_le (n := 2560000000) (by omega)
      rw [hu, show (2560000000 : Nat) = 10000000 * 256 by decide, M.ofNat_mul, M.mul_assoc, hr]
      have h := M.mul_le_mul_of_nonneg_left (M.ofNat 225) (M.ofNat_nonneg 225) M.pi_ub_n
      rw [← M.ofNat_mul] at h
      have e : M.mul (M.ofNat 10000000) (M.mul (M.ofNat 225) M.pi) =
          M.mul (M.ofNat 225) (M.mul (M.ofNat 10000000) M.pi) := by simp only [M.mul_comm, M.mul_left_comm]
      exact e ▸ h
    cases hch : chMcUB with
    | nil => simp [chMcUB] at hch
    | cons a rest =>
      have hlt := M.exp_lt_rat_of_list (scale := 1000000000000) (num := 225 * 31415927) (den := 2560000000)
        (p := 1582) (q := 100) (by omega) (by omega) a rest
        (by simp [chMcUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        (by simp [chMcUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        (by simp [chMcUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        (by simp [chMcUB] at hch; rcases hch with ⟨rfl, rfl⟩; decide)
        hu
      exact M.lt_of_le_of_lt (M.mul_le_mul_of_nonneg_left _ (M.ofNat_nonneg 100) (M.exp_mono hr_le)) hlt

end ConcreteEnv18Bounds

/-! ## Section 7: ATAP Theorem 19.3 Exact Node Counts (`2128` / `902`) & Asymptotics -/

private def dyadB : Nat := 2 ^ 64

/-- Fast multiplication-only step check avoiding `2^3600` expansion!
Each step `(k1, (m1,e1), k2, (m2,e2), (mr,er))` checks `er = e1 + e2 + sh`
and `mr * 2^sh * 2^64 ≤ m1 * m2` (all exponents `sh ∈ {0, 1}`). -/
private def checkDyadStepLB (m1 e1 m2 e2 mr er : Nat) : Bool :=
  let s := er - (e1 + e2)
  decide (e1 + e2 ≤ er && s ≤ 4 && mr * 2 ^ s * dyadB ≤ m1 * m2)

private def checkDyadStepUB (m1 e1 m2 e2 mr er : Nat) : Bool :=
  let s := er - (e1 + e2)
  decide (e1 + e2 ≤ er && s ≤ 4 && m1 * m2 ≤ mr * 2 ^ s * dyadB)

private theorem checkDyadStepLB_sound {p q k1 k2 m1 e1 m2 e2 mr er : Nat}
    (h1 : m1 * 2 ^ e1 * q ^ k1 ≤ p ^ k1 * dyadB)
    (h2 : m2 * 2 ^ e2 * q ^ k2 ≤ p ^ k2 * dyadB)
    (hok : checkDyadStepLB m1 e1 m2 e2 mr er = true) :
    mr * 2 ^ er * q ^ (k1 + k2) ≤ p ^ (k1 + k2) * dyadB := by
  simp only [checkDyadStepLB, decide_eq_true_eq, Bool.and_eq_true] at hok
  have hle := hok.1.1; have hmul := hok.2
  have hB : 0 < dyadB := by unfold dyadB; exact two_pow_pos 64
  have he : er = (er - (e1 + e2)) + (e1 + e2) := by omega
  have hl : mr * 2 ^ er * q ^ (k1 + k2) * dyadB ≤
      (m1 * 2 ^ e1 * q ^ k1) * (m2 * 2 ^ e2 * q ^ k2) := by
    rw [he, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    calc mr * (2 ^ (er - (e1 + e2)) * (2 ^ e1 * 2 ^ e2)) * (q ^ k1 * q ^ k2) * dyadB
        = (mr * 2 ^ (er - (e1 + e2)) * dyadB) * (2 ^ e1 * 2 ^ e2) * (q ^ k1 * q ^ k2) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (m1 * m2) * (2 ^ e1 * 2 ^ e2) * (q ^ k1 * q ^ k2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
      _ = (m1 * 2 ^ e1 * q ^ k1) * (m2 * 2 ^ e2 * q ^ k2) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hr : (p ^ k1 * dyadB) * (p ^ k2 * dyadB) = (p ^ (k1 + k2) * dyadB) * dyadB := by
    rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hl (hr ▸ Nat.mul_le_mul h1 h2)) hB

private theorem checkDyadStepUB_sound {p q k1 k2 m1 e1 m2 e2 mr er : Nat}
    (h1 : p ^ k1 * dyadB ≤ m1 * 2 ^ e1 * q ^ k1)
    (h2 : p ^ k2 * dyadB ≤ m2 * 2 ^ e2 * q ^ k2)
    (hok : checkDyadStepUB m1 e1 m2 e2 mr er = true) :
    p ^ (k1 + k2) * dyadB ≤ mr * 2 ^ er * q ^ (k1 + k2) := by
  simp only [checkDyadStepUB, decide_eq_true_eq, Bool.and_eq_true] at hok
  have hle := hok.1.1; have hmul := hok.2
  have hB : 0 < dyadB := by unfold dyadB; exact two_pow_pos 64
  have he : er = (er - (e1 + e2)) + (e1 + e2) := by omega
  have hl : (p ^ (k1 + k2) * dyadB) * dyadB = (p ^ k1 * dyadB) * (p ^ k2 * dyadB) := by
    rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hr : (m1 * 2 ^ e1 * q ^ k1) * (m2 * 2 ^ e2 * q ^ k2) ≤
      mr * 2 ^ er * q ^ (k1 + k2) * dyadB := by
    rw [he, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    calc (m1 * 2 ^ e1 * q ^ k1) * (m2 * 2 ^ e2 * q ^ k2)
        = (m1 * m2) * (2 ^ e1 * 2 ^ e2) * (q ^ k1 * q ^ k2) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (mr * 2 ^ (er - (e1 + e2)) * dyadB) * (2 ^ e1 * 2 ^ e2) * (q ^ k1 * q ^ k2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
      _ = mr * (2 ^ (er - (e1 + e2)) * (2 ^ e1 * 2 ^ e2)) * (q ^ k1 * q ^ k2) * dyadB := by
          calc (mr * 2 ^ (er - (e1 + e2)) * dyadB) * (2 ^ e1 * 2 ^ e2) * (q ^ k1 * q ^ k2)
              = (mr * 2 ^ (er - (e1 + e2)) * (2 ^ e1 * 2 ^ e2)) * dyadB * (q ^ k1 * q ^ k2) := by
                  rw [Nat.mul_right_comm (mr * 2 ^ (er - (e1 + e2))) dyadB]
            _ = (mr * 2 ^ (er - (e1 + e2)) * (2 ^ e1 * 2 ^ e2)) * (q ^ k1 * q ^ k2) * dyadB := by
                  rw [Nat.mul_right_comm _ dyadB]
            _ = mr * (2 ^ (er - (e1 + e2)) * (2 ^ e1 * 2 ^ e2)) * (q ^ k1 * q ^ k2) * dyadB := by
                  rw [Nat.mul_assoc mr]
  have hprod := Nat.mul_le_mul h1 h2
  rw [← hl] at hprod
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprod hr) hB

private def lookupPow : List (Nat × Nat × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | (k, m, e) :: rest, target => if k == target then some (m, e) else lookupPow rest target

private def checkTraceLB (m0 e0 : Nat) : List (Nat × Nat × Nat) → List (Nat × (Nat × Nat) × Nat × (Nat × Nat) × (Nat × Nat)) → Bool
  | _, [] => true
  | env, (k1, p1, k2, p2, pr) :: rest =>
    (lookupPow env k1 == some p1) && (lookupPow env k2 == some p2) &&
    checkDyadStepLB p1.1 p1.2 p2.1 p2.2 pr.1 pr.2 &&
    checkTraceLB m0 e0 ((k1 + k2, pr.1, pr.2) :: env) rest

private def checkTraceUB (m0 e0 : Nat) : List (Nat × Nat × Nat) → List (Nat × (Nat × Nat) × Nat × (Nat × Nat) × (Nat × Nat)) → Bool
  | _, [] => true
  | env, (k1, p1, k2, p2, pr) :: rest =>
    (lookupPow env k1 == some p1) && (lookupPow env k2 == some p2) &&
    checkDyadStepUB p1.1 p1.2 p2.1 p2.2 pr.1 pr.2 &&
    checkTraceUB m0 e0 ((k1 + k2, pr.1, pr.2) :: env) rest

private theorem traceLB_sound {p q m0 e0 : Nat}
    {env : List (Nat × Nat × Nat)} {steps : List (Nat × (Nat × Nat) × Nat × (Nat × Nat) × (Nat × Nat))}
    (henv : ∀ k m e, lookupPow env k = some (m, e) → m * 2 ^ e * q ^ k ≤ p ^ k * dyadB)
    (hok : checkTraceLB m0 e0 env steps = true)
    {kt mt et : Nat} (hmem : lookupPow (steps.foldl (fun acc s => (s.1 + s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) :: acc) env) kt = some (mt, et)) :
    mt * 2 ^ et * q ^ kt ≤ p ^ kt * dyadB := by
  induction steps generalizing env with
  | nil => exact henv kt mt et hmem
  | cons s rest ih =>
    rcases s with ⟨k1, p1, k2, p2, pr⟩
    have hopt : ∀ {o : Option (Nat × Nat)} {a : Nat × Nat}, (o == some a) = true → o = some a := by
      intro o a h; cases o with
      | none => cases h
      | some b =>
        rcases b with ⟨b1, b2⟩; rcases a with ⟨a1, a2⟩
        rw [show ((some (b1, b2) : Option (Nat × Nat)) == some (a1, a2)) =
            ((b1 == a1) && (b2 == a2)) from rfl, Bool.and_eq_true] at h
        rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
    simp only [checkTraceLB, Bool.and_eq_true] at hok
    have hl1 := hopt hok.1.1.1; have hl2 := hopt hok.1.1.2; have hstep := hok.1.2; have hrest := hok.2
    have hp1 := henv k1 p1.1 p1.2 hl1
    have hp2 := henv k2 p2.1 p2.2 hl2
    have hpr := checkDyadStepLB_sound hp1 hp2 hstep
    apply ih _ hrest hmem
    intro k m e hl
    simp only [lookupPow] at hl
    cases heq : (k1 + k2 == k)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl
      exact henv k m e hl
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      have hk : k1 + k2 = k := Nat.eq_of_beq_eq_true heq
      rcases hl with ⟨rfl, rfl⟩
      rwa [← hk]

private theorem traceUB_sound {p q m0 e0 : Nat}
    {env : List (Nat × Nat × Nat)} {steps : List (Nat × (Nat × Nat) × Nat × (Nat × Nat) × (Nat × Nat))}
    (henv : ∀ k m e, lookupPow env k = some (m, e) → p ^ k * dyadB ≤ m * 2 ^ e * q ^ k)
    (hok : checkTraceUB m0 e0 env steps = true)
    {kt mt et : Nat} (hmem : lookupPow (steps.foldl (fun acc s => (s.1 + s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) :: acc) env) kt = some (mt, et)) :
    p ^ kt * dyadB ≤ mt * 2 ^ et * q ^ kt := by
  induction steps generalizing env with
  | nil => exact henv kt mt et hmem
  | cons s rest ih =>
    rcases s with ⟨k1, p1, k2, p2, pr⟩
    have hopt : ∀ {o : Option (Nat × Nat)} {a : Nat × Nat}, (o == some a) = true → o = some a := by
      intro o a h; cases o with
      | none => cases h
      | some b =>
        rcases b with ⟨b1, b2⟩; rcases a with ⟨a1, a2⟩
        rw [show ((some (b1, b2) : Option (Nat × Nat)) == some (a1, a2)) =
            ((b1 == a1) && (b2 == a2)) from rfl, Bool.and_eq_true] at h
        rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
    simp only [checkTraceUB, Bool.and_eq_true] at hok
    have hl1 := hopt hok.1.1.1; have hl2 := hopt hok.1.1.2; have hstep := hok.1.2; have hrest := hok.2
    have hp1 := henv k1 p1.1 p1.2 hl1
    have hp2 := henv k2 p2.1 p2.2 hl2
    have hpr := checkDyadStepUB_sound hp1 hp2 hstep
    apply ih _ hrest hmem
    intro k m e hl
    simp only [lookupPow] at hl
    cases heq : (k1 + k2 == k)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl
      exact henv k m e hl
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      have hk : k1 + k2 = k := Nat.eq_of_beq_eq_true heq
      rcases hl with ⟨rfl, rfl⟩
      rwa [← hk]

private def atapUB4252Base : Nat × Nat := (33204139332677192909, 0)
private def atapUB4252Steps : List (Nat × (Nat × Nat) × Nat × (Nat × Nat) × (Nat × Nat)) := [
  (0, (18446744073709551616, 0), 0, (18446744073709551616, 0), (18446744073709551616, 0)),
  (0, (18446744073709551616, 0), 1, (33204139332677192909, 0), (33204139332677192909, 0)),
  (1, (33204139332677192909, 0), 1, (33204139332677192909, 0), (29883725399409473619, 1)),
  (2, (29883725399409473619, 1), 2, (29883725399409473619, 1), (24205817573521673633, 3)),
  (4, (24205817573521673633, 3), 4, (24205817573521673633, 3), (31762873819975140145, 6)),
  (8, (31762873819975140145, 6), 8, (31762873819975140145, 6), (27345751349733481702, 13)),
  (16, (27345751349733481702, 13), 16, (27345751349733481702, 13), (20268891732151448886, 27)),
  (32, (20268891732151448886, 27), 1, (33204139332677192909, 0), (36484005117872607996, 27)),
  (33, (36484005117872607996, 27), 33, (36484005117872607996, 27), (36079066964940017476, 55)),
  (66, (36079066964940017476, 55), 66, (36079066964940017476, 55), (35282624073367453998, 111)),
  (132, (35282624073367453998, 111), 132, (35282624073367453998, 111), (33742094445728180744, 223)),
  (264, (33742094445728180744, 223), 1, (33204139332677192909, 0), (30367885001155362670, 224)),
  (265, (30367885001155362670, 224), 265, (30367885001155362670, 224), (24996509838224940324, 449)),
  (530, (24996509838224940324, 449), 1, (33204139332677192909, 0), (22496858854402446292, 450)),
  (531, (22496858854402446292, 450), 531, (22496858854402446292, 450), (27436205342937233493, 900)),
  (1062, (27436205342937233493, 900), 1, (33204139332677192909, 0), (24692584808643510144, 901)),
  (1063, (24692584808643510144, 901), 1063, (24692584808643510144, 901), (33053190421882387971, 1802)),
  (2126, (33053190421882387971, 1802), 2126, (33053190421882387971, 1802), (29612634964190687033, 3605))
]
private def atapLB4254Base : Nat × Nat := (33204139332677192908, 0)
private def atapLB4254Steps : List (Nat × (Nat × Nat) × Nat × (Nat × Nat) × (Nat × Nat)) := [
  (0, (18446744073709551616, 0), 0, (18446744073709551616, 0), (18446744073709551616, 0)),
  (0, (18446744073709551616, 0), 1, (33204139332677192908, 0), (33204139332677192908, 0)),
  (1, (33204139332677192908, 0), 1, (33204139332677192908, 0), (29883725399409473616, 1)),
  (2, (29883725399409473616, 1), 2, (29883725399409473616, 1), (24205817573521673627, 3)),
  (4, (24205817573521673627, 3), 4, (24205817573521673627, 3), (31762873819975140128, 6)),
  (8, (31762873819975140128, 6), 8, (31762873819975140128, 6), (27345751349733481671, 13)),
  (16, (27345751349733481671, 13), 16, (27345751349733481671, 13), (20268891732151448839, 27)),
  (32, (20268891732151448839, 27), 1, (33204139332677192908, 0), (36484005117872607909, 27)),
  (33, (36484005117872607909, 27), 33, (36484005117872607909, 27), (36079066964940017303, 55)),
  (66, (36079066964940017303, 55), 66, (36079066964940017303, 55), (35282624073367453659, 111)),
  (132, (35282624073367453659, 111), 132, (35282624073367453659, 111), (33742094445728180095, 223)),
  (264, (33742094445728180095, 223), 1, (33204139332677192908, 0), (30367885001155362084, 224)),
  (265, (30367885001155362084, 224), 265, (30367885001155362084, 224), (24996509838224939358, 449)),
  (530, (24996509838224939358, 449), 1, (33204139332677192908, 0), (22496858854402445421, 450)),
  (531, (22496858854402445421, 450), 531, (22496858854402445421, 450), (27436205342937231367, 900)),
  (1062, (27436205342937231367, 900), 1, (33204139332677192908, 0), (24692584808643508229, 901)),
  (1063, (24692584808643508229, 901), 1063, (24692584808643508229, 901), (33053190421882382843, 1802)),
  (2126, (33053190421882382843, 1802), 1, (33204139332677192908, 0), (29747871379694144557, 1803)),
  (2127, (29747871379694144557, 1803), 2127, (29747871379694144557, 1803), (23986234320994449050, 3607))
]

private theorem atap_fine_ub_combine (p q c1 c2 m e k P d B : Nat)
    (he : e = d + P) (hq : 0 < q)
    (hpow : p ^ k * B ≤ m * 2 ^ e * q ^ k)
    (hcmp : c1 * m * 2 ^ d < c2 * B) :
    c1 * p ^ k < c2 * q ^ k * 2 ^ P := by
  have h1 := Nat.mul_le_mul_left c1 hpow
  have h2 := Nat.mul_lt_mul_of_pos_right hcmp (Nat.mul_pos (two_pow_pos P) (pow_pos hq k))
  have hl : (c1 * p ^ k) * B ≤ (c1 * m * 2 ^ d) * (2 ^ P * q ^ k) := by
    rw [he, Nat.pow_add] at h1
    have hreL : c1 * (p ^ k * B) = (c1 * p ^ k) * B := (Nat.mul_assoc _ _ _).symm
    have hreR : c1 * (m * (2 ^ d * 2 ^ P) * q ^ k) = (c1 * m * 2 ^ d) * (2 ^ P * q ^ k) := by
      rw [← Nat.mul_assoc c1, ← Nat.mul_assoc c1, Nat.mul_assoc (c1 * m), Nat.mul_assoc (2 ^ d), ← Nat.mul_assoc (c1 * m)]
    rw [hreL, hreR] at h1; exact h1
  have hr : (c2 * B) * (2 ^ P * q ^ k) = (c2 * q ^ k * 2 ^ P) * B := by
    rw [Nat.mul_comm (2 ^ P) (q ^ k), Nat.mul_right_comm c2 B, ← Nat.mul_assoc c2, Nat.mul_assoc c2]
  rw [hr] at h2
  have hlt_all := Nat.lt_of_le_of_lt hl h2
  cases Nat.lt_or_ge (c1 * p ^ k) (c2 * q ^ k * 2 ^ P) with
  | inl hlt => exact hlt
  | inr hge =>
    have := Nat.mul_le_mul_right B hge
    exact absurd this (Nat.not_le_of_gt hlt_all)

private theorem atap_fine_lb_combine (p q c1 c2 m e k P d B : Nat)
    (he : e = d + P) (hB : 0 < B)
    (hpow : m * 2 ^ e * q ^ k ≤ p ^ k * B)
    (hcmp : c2 * B ≤ c1 * m * 2 ^ d) :
    c2 * q ^ k * 2 ^ P ≤ c1 * p ^ k := by
  have h1 := Nat.mul_le_mul_left c1 hpow
  have h2 := Nat.mul_le_mul_right (2 ^ P * q ^ k) hcmp
  have hl : (c2 * q ^ k * 2 ^ P) * B = (c2 * B) * (2 ^ P * q ^ k) := by
    rw [Nat.mul_assoc c2, Nat.mul_comm (q ^ k) (2 ^ P), Nat.mul_right_comm c2 (2 ^ P * q ^ k) B]
  have hm : (c1 * m * 2 ^ d) * (2 ^ P * q ^ k) = c1 * (m * 2 ^ e * q ^ k) := by
    rw [he, Nat.pow_add]; simp only [Nat.mul_assoc]
  have hr : c1 * (p ^ k * B) = (c1 * p ^ k) * B := (Nat.mul_assoc _ _ _).symm
  have hle_all : (c2 * q ^ k * 2 ^ P) * B ≤ (c1 * p ^ k) * B :=
    Nat.le_trans (hl ▸ h2) (Nat.le_trans (hm ▸ h1) (Nat.le_of_eq hr))
  exact Nat.le_of_mul_le_mul_right hle_all hB

private theorem atap_coarse_step_lt (a b k1 k2 d : Nat) (hk : k2 = k1 + d) (h : a < b * 2 ^ d) :
    a * 2 ^ k1 < b * 2 ^ k2 := by
  rw [hk, Nat.pow_add]
  have h1 := Nat.mul_lt_mul_of_pos_right h (two_pow_pos k1)
  have hre : (b * 2 ^ d) * 2 ^ k1 = b * (2 ^ k1 * 2 ^ d) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d) (2 ^ k1)]
  rw [hre] at h1; exact h1

/-- Exact ATAP Thm. 19.3 verification for fine `ĝ` (`M = 43`, `ρ = 9/5`):
`64*43 / (15*((9/5)^2 - 1)) = 1720/21`.
- At `n_GL = 2,127` (`n = 2,126`): `(1720/21) * (9/5)^{-4252} > 2^{-3601}` (FAILS!).
- At `n_GL = 2,128` (`n = 2,127`): `(1720/21) * (9/5)^{-4254} < 2^{-3601}` (PASSES!).
Cleared of fractions: `21 * 9^(2n) < 1720 * 5^(2n) * 2^3601` (fails) vs `≤` (passes). -/
theorem atap_thm193_fine_2127_fails_2128_passes {P : Nat} (hP : P = 3601) :
    21 * 9 ^ (2 * 2126) < 1720 * 5 ^ (2 * 2126) * 2 ^ P ∧
    1720 * 5 ^ (2 * 2127) * 2 ^ P ≤ 21 * 9 ^ (2 * 2127) := by
  subst hP
  rw [show 2 * 2126 = 4252 by decide, show 2 * 2127 = 4254 by decide]
  have hB : 0 < dyadB := by unfold dyadB; exact two_pow_pos 64
  constructor
  · have hok : checkTraceUB atapUB4252Base.1 atapUB4252Base.2 [(0, dyadB, 0), (1, atapUB4252Base.1, atapUB4252Base.2)] atapUB4252Steps = true := by decide
    have hmem : lookupPow (atapUB4252Steps.foldl (fun acc s => (s.1 + s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) :: acc) [(0, dyadB, 0), (1, atapUB4252Base.1, atapUB4252Base.2)]) 4252 =
        some ((29612634964190687033, 3605)) := by decide
    have hpow := traceUB_sound (p := 9) (q := 5)
      (fun k m e hl => by
        simp only [lookupPow] at hl
        cases hk0 : (0 == k)
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hl
          cases hk1 : (1 == k)
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hl; cases hl
          · simp only [hk1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
            have : k = 1 := (Nat.eq_of_beq_eq_true hk1).symm; subst this
            rcases hl with ⟨rfl, rfl⟩; decide
        · simp only [hk0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
          have : k = 0 := (Nat.eq_of_beq_eq_true hk0).symm; subst this
          rcases hl with ⟨rfl, rfl⟩; simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.le_refl])
      hok hmem
    have hcmp : 21 * 29612634964190687033 * 2 ^ 4 < 1720 * dyadB := by unfold dyadB; decide
    exact atap_fine_ub_combine 9 5 21 1720 29612634964190687033 3605 4252 3601 4 dyadB
      (by decide : 3605 = 4 + 3601) (by decide : 0 < 5) hpow hcmp
  · have hok : checkTraceLB atapLB4254Base.1 atapLB4254Base.2 [(0, dyadB, 0), (1, atapLB4254Base.1, atapLB4254Base.2)] atapLB4254Steps = true := by decide
    have hmem : lookupPow (atapLB4254Steps.foldl (fun acc s => (s.1 + s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) :: acc) [(0, dyadB, 0), (1, atapLB4254Base.1, atapLB4254Base.2)]) 4254 =
        some ((23986234320994449050, 3607)) := by decide
    have hpow := traceLB_sound (p := 9) (q := 5)
      (fun k m e hl => by
        simp only [lookupPow] at hl
        cases hk0 : (0 == k)
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hl
          cases hk1 : (1 == k)
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hl; cases hl
          · simp only [hk1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
            have : k = 1 := (Nat.eq_of_beq_eq_true hk1).symm; subst this
            rcases hl with ⟨rfl, rfl⟩; decide
        · simp only [hk0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
          have : k = 0 := (Nat.eq_of_beq_eq_true hk0).symm; subst this
          rcases hl with ⟨rfl, rfl⟩; simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.le_refl])
      hok hmem
    have hcmp : 1720 * dyadB ≤ 21 * 23986234320994449050 * 2 ^ 6 := by unfold dyadB; decide
    exact atap_fine_lb_combine 9 5 21 1720 23986234320994449050 3607 4254 3601 6 dyadB
      (by decide : 3607 = 6 + 3601) hB hpow hcmp

/-- Exact ATAP Thm. 19.3 verification for coarse `ĥ_c` (`M_c = 8.46`, `ρ = 4`):
`64 * 846 / (15 * 15 * 100) = 54144 / 22500`.
- At `n_GL = 901` (`n = 900`): `4^{2n} = 2^{3600}`, fails `< 2^{-3601}`.
- At `n_GL = 902` (`n = 901`): `4^{2n} = 2^{3604}`, passes `< 2^{-3601}`. -/
theorem atap_thm193_coarse_901_fails_902_passes {P : Nat} (hP : P = 3601) :
    22500 * 4 ^ (2 * 900) < 54144 * 2 ^ P ∧
    54144 * 2 ^ P < 22500 * 4 ^ (2 * 901) := by
  subst hP
  have h4_eq : ∀ k : Nat, 4 ^ k = 2 ^ (2 * k) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have he : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [Nat.pow_succ, ih, he, Nat.pow_add]
  rw [h4_eq (2 * 900), h4_eq (2 * 901)]
  rw [show 2 * (2 * 900) = 3600 by decide, show 2 * (2 * 901) = 3604 by decide]
  exact ⟨atap_coarse_step_lt 22500 54144 3600 3601 1 (by decide) (by decide),
         atap_coarse_step_lt 54144 22500 3601 3604 3 (by decide) (by decide)⟩

/-- Analytic `E_{1.8}` geometry check: `Re(t(u)^2 - 1/8) ≥ 1337/16200` on `E_{9/5}`,
and the resulting uniform bounds `M_fine_no_quarter < 3 < 43` and `M_fine_with_quarter < 1`. -/
theorem atap_thm193_fine_E18_bounds (c : Int) (hc1 : -45 ≤ c) (hc2 : c ≤ 45) :
    -- With c_real = c/45 ∈ [-1, 1], a = 53/45, b = 28/45:
    -- 16 * Re(w) = (a^2 + b^2)*c^2 + 6*a*c + (7 - b^2) ≥ (3-a)^2 - 2 = 2674/2025!
    -- Cleared by 45^4: (53^2 + 28^2)*c^2 + 6*53*45*c + (7*2025 - 28^2)*2025 ≥ 2674*2025.
    (2674 : Int) * 2025 ≤ (53 * 53 + 28 * 28) * c * c + 6 * 53 * 2025 * c + (7 * 2025 - 28 * 28) * 2025 ∧
    (16200 : Nat) * 16200 < 9 * 1337 * 1337 * 2 * 314 * 271 / 10000 ∧
    (4050 : Nat) * 4050 < 1337 * 1337 * 2 * 314 * 271 / 10000 := by
  refine ⟨?_, by decide, by decide⟩
  have hfac : (53 * 53 + 28 * 28) * c * c + 6 * 53 * 2025 * c + (7 * 2025 - 28 * 28) * 2025 - 2674 * 2025 =
      (c + 45) * (3593 * c + 482265) := by
    have hmul : (c + 45) * (3593 * c + 482265) = 3593 * (c * c) + 643950 * c + 21701925 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : c * (3593 * c) = 3593 * (c * c) := by simp only [Int.mul_assoc, Int.mul_comm]
      have e2 : c * 482265 = 482265 * c := Int.mul_comm _ _
      have e3 : (45 : Int) * (3593 * c) = 161685 * c := by rw [← Int.mul_assoc]; rfl
      rw [e1, e2, e3]; omega
    have hcc : (53 * 53 + 28 * 28 : Int) * c * c = 3593 * (c * c) := by
      rw [Int.mul_assoc]; rfl
    rw [hmul, hcc]; omega
  have h1 : 0 ≤ c + 45 := by omega
  have h2 : 0 ≤ 3593 * c + 482265 := by omega
  have hnn : 0 ≤ (c + 45) * (3593 * c + 482265) := Int.mul_nonneg h1 h2
  omega

/-- Exact asymptotic threshold for `n_GL ≤ 2*P` (`P ≥ 4`) and strict `n_GL < 2*P` (`P ≥ 5`)
on fine `ĝ` (`M = 43, ρ = 9/5`), failing at `P = 3` (`n_GL = 2*3`) and `P = 4` (`n_GL = 8 = 2*4`). -/
theorem atap_thm193_asymptotic_fine_thresholds {P : Nat} (hP : 5 ≤ P) :
    1720 * 5 ^ (4 * P - 4) * 2 ^ P ≤ 21 * 9 ^ (4 * P - 4) ∧
    21 * 9 ^ (4 * 4 - 4) < 1720 * 5 ^ (4 * 4 - 4) * 2 ^ 4 ∧
    1720 * 5 ^ (4 * 4 - 2) * 2 ^ 4 ≤ 21 * 9 ^ (4 * 4 - 2) ∧
    21 * 9 ^ (4 * 3 - 2) < 1720 * 5 ^ (4 * 3 - 2) * 2 ^ 3 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  refine le_ind (P := fun P => 1720 * 5 ^ (4 * P - 4) * 2 ^ P ≤ 21 * 9 ^ (4 * P - 4)) hP (by decide) (fun k hk ih => by
    have hstep : 2 * 5 ^ 4 ≤ 9 ^ 4 := by decide
    have he : 4 * (k + 1) - 4 = (4 * k - 4) + 4 := by omega
    rw [he, Nat.pow_add, Nat.pow_add, Nat.pow_succ]
    calc 1720 * (5 ^ (4 * k - 4) * 5 ^ 4) * (2 ^ k * 2)
        = (1720 * 5 ^ (4 * k - 4) * 2 ^ k) * (2 * 5 ^ 4) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (21 * 9 ^ (4 * k - 4)) * (9 ^ 4) := Nat.mul_le_mul ih hstep
      _ = 21 * (9 ^ (4 * k - 4) * 9 ^ 4) := by simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = 21 * 9 ^ ((4 * k - 4) + 4) := by rw [Nat.pow_add])

/-- Exact asymptotic threshold for strict `n_GL < 2*P` on coarse `ĥ_c` (`M_c = 8.46, ρ = 4`):
holds for ALL `P ≥ 2` (`n = 2*P - 2`, `n_GL = 2*P - 1 < 2*P`), fails at `P = 1` (`n_GL = 2 = 2*1`). -/
theorem atap_thm193_asymptotic_coarse_lt_2P {P : Nat} (hP : 2 ≤ P) :
    54144 * 2 ^ P ≤ 22500 * 4 ^ (2 * (2 * P - 2)) ∧
    22500 * 4 ^ 0 < 54144 * 2 ^ 1 := by
  refine ⟨?_, by decide⟩
  refine le_ind (P := fun P => 54144 * 2 ^ P ≤ 22500 * 4 ^ (2 * (2 * P - 2))) hP (by decide) (fun k hk ih => by
    have he : 2 * (2 * (k + 1) - 2) = 2 * (2 * k - 2) + 4 := by omega
    rw [he, Nat.pow_add, Nat.pow_succ]
    have hstep : 2 ≤ 4 ^ 4 := by decide
    calc 54144 * (2 ^ k * 2) = (54144 * 2 ^ k) * 2 := by simp only [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ (22500 * 4 ^ (2 * (2 * k - 2))) * 4 ^ 4 := Nat.mul_le_mul ih hstep
      _ = 22500 * (4 ^ (2 * (2 * k - 2)) * 4 ^ 4) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 22500 * 4 ^ ((2 * (2 * k - 2)) + 4) := by rw [Nat.pow_add])

/-! ## Section 8: `#print axioms` Checks (100% Coverage, `{propext, Quot.sound}` Only) -/

#print axioms le_ceilDiv_mul
#print axioms ceilDiv_le_of_le_mul
#print axioms two_pow_pos
#print axioms pow_eq_mul_pow
#print axioms pow_pos
#print axioms le_ind
#print axioms two_mul_le_sq_sum
#print axioms sq_add_le_two_sq
#print axioms slope_m_of_rat
#print axioms slope_s_of_rat
#print axioms checkDyadStepLB_sound
#print axioms checkDyadStepUB_sound
#print axioms traceLB_sound
#print axioms traceUB_sound
#print axioms atap_fine_ub_combine
#print axioms atap_fine_lb_combine
#print axioms atap_coarse_step_lt
#print axioms isqrt_spec
#print axioms isqrt_eq_of_bounds
#print axioms isqrt_le
#print axioms lt_succ_isqrt
#print axioms le_isqrt
#print axioms isqrt_mono
#print axioms le_pow_bitLen
#print axioms pow_bitLen_pred_le
#print axioms bitLen_mono
#print axioms bitLen_eq_of_bounds
#print axioms le_pow2Ceil
#print axioms pow2Ceil_lt_two_mul
#print axioms pow2Ceil_mono
#print axioms pow2Ceil_dvd
#print axioms is_pow2_pow2Ceil
#print axioms d0Ceil_ge_three
#print axioms dcCeil_ge_three
#print axioms d0Ceil_mono
#print axioms dcCeil_mono
#print axioms d0P2_nesting
#print axioms dcP2_nesting
#print axioms d0P2_is_pow2
#print axioms dcP2_is_pow2
#print axioms d0P2_ge_8
#print axioms dcP2_ge_8
#print axioms d0P2_step_sq_gt
#print axioms dcP2_step_sq_gt
#print axioms xiCode1000_sq_gt
#print axioms xiCode1000_ge_3000
#print axioms env18_linear_slope_band
#print axioms env18_linear_slope_coarse
#print axioms env18_cur_n_linear_slope
#print axioms RealExp.zero_add
#print axioms RealExp.neg_add_cancel
#print axioms RealExp.one_mul
#print axioms RealExp.zero_mul
#print axioms RealExp.right_distrib
#print axioms RealExp.add_left_comm
#print axioms RealExp.mul_left_comm
#print axioms RealExp.div_nat_exists'
#print axioms RealExp.mul_neg
#print axioms RealExp.neg_mul
#print axioms RealExp.neg_neg
#print axioms RealExp.neg_add
#print axioms RealExp.add_le_add_right
#print axioms RealExp.add_lt_add_right
#print axioms RealExp.add_le_add
#print axioms RealExp.add_lt_add_of_le_of_lt
#print axioms RealExp.add_lt_add_of_lt_of_le
#print axioms RealExp.mul_le_mul_of_nonneg_right
#print axioms RealExp.mul_lt_mul_of_pos_right
#print axioms RealExp.mul_le_mul
#print axioms RealExp.mul_nonneg
#print axioms RealExp.mul_pos
#print axioms RealExp.sub_nonneg_of_le
#print axioms RealExp.le_of_sub_nonneg
#print axioms RealExp.neg_le_neg
#print axioms RealExp.ofNat_zero
#print axioms RealExp.ofNat_one
#print axioms RealExp.ofNat_pos
#print axioms RealExp.ofNat_nonneg
#print axioms RealExp.ofNat_add
#print axioms RealExp.ofNat_mul
#print axioms RealExp.ofNat_le_ofNat
#print axioms RealExp.ofNat_lt_ofNat
#print axioms RealExp.npow_nonneg
#print axioms RealExp.npow_le_npow
#print axioms RealExp.npow_add
#print axioms RealExp.ofNat_pow
#print axioms RealExp.exp_neg_mul_self
#print axioms RealExp.exp_mono
#print axioms RealExp.exp_npow
#print axioms RealExp.pi_lb_n
#print axioms RealExp.pi_ub_n
#print axioms RealExp.ln2_lb_n
#print axioms RealExp.ln2_ub_n
#print axioms RealExp.exp_ln2_n
#print axioms RealExp.exp_mul_ln2
#print axioms RealExp.le_of_mul_nat_le
#print axioms RealExp.lt_of_mul_nat_lt
#print axioms RealExp.sq_nonneg
#print axioms RealExp.pi_ge_3
#print axioms RealExp.pi_pos
#print axioms RealExp.pi_nonneg
#print axioms RealExp.chain_le_exp
#print axioms RealExp.exp_lb_of_chain
#print axioms RealExp.exp_lb_list
#print axioms RealExp.exp_ub_list
#print axioms RealExp.rat_le_exp_of_list
#print axioms RealExp.exp_lt_rat_of_list
#print axioms alias_weight_mono_in_D
#print axioms quad_n_ge_1_add_3
#print axioms pow4_le_16_pow_pred
#print axioms half_shift_le_two_thirds
#print axioms fine_and_coarse_alias_coeffs
#print axioms fine_exp_quad_identity
#print axioms coarse_tau_quad_ge
#print axioms alias_uniform_core
#print axioms exp_16_over_pi_A2_le_two
#print axioms geom_tail_ratio_le_half
#print axioms coarse_alias_continuous_m_ge_81_le_neg131
#print axioms coarse_alias_continuous_m81_gt_neg132
#print axioms coarse_alias_step_uniform_m_ge_1
#print axioms fine_alias_continuous_m_ge_81_lt_half
#print axioms fine_alias_step_uniform_m_ge_1
#print axioms fine_alias_loose_div32_fails_m18_to_m21
#print axioms c4_weight_le_exp_32_over_pi
#print axioms fourier_tail_uniform
#print axioms xiCode_satisfies_tail_threshold
#print axioms coarse_L1_norm_bracket
#print axioms fine_L1_norm_bracket
#print axioms atap_thm193_coarse_E4_Mc_lt_846
#print axioms atap_thm193_fine_2127_fails_2128_passes
#print axioms atap_thm193_coarse_901_fails_902_passes
#print axioms atap_thm193_fine_E18_bounds
#print axioms atap_thm193_asymptotic_fine_thresholds
#print axioms atap_thm193_asymptotic_coarse_lt_2P

end DirectBoxEnv18
