import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import AntPrimeWeil.SieveKernelCert

/-!
# Bitwise Correctness of the `N = 2^22` Prime-Sum Certificate

Imports the zero-import pure-kernel `rfl` certificate `AntPrimeWeil.SieveKernelCert`
and proves universally via `Nat.testBit` that
`∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p ≤ 612219909155`.
-/

namespace AntPrimeWeil

/-! ### Part 1: Bitwise correctness of `combMask`, `compMask`, and `survMask` -/

private theorem shiftLeft_one_eq_pow (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
  simp [Nat.shiftLeft_eq]

private theorem geomSum_mul_sub_one (p k : ℕ) :
    (∑ t ∈ Finset.range k, 2 ^ (t * p)) * (2 ^ p - 1) = 2 ^ (k * p) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ 2 ^ (k * p) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hmul : 2 ^ (k * p) * (2 ^ p - 1) = 2 ^ ((k + 1) * p) - 2 ^ (k * p) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
      congr 2; ring
    have hle : 2 ^ (k * p) ≤ 2 ^ ((k + 1) * p) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [hmul]
    omega

private theorem geomDiv_eq_sum (p k : ℕ) (hp : 0 < p) :
    (Nat.shiftLeft 1 (k * p) - 1) / (Nat.shiftLeft 1 p - 1) =
      ∑ t ∈ Finset.range k, 2 ^ (t * p) := by
  rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 1 < 2 ^ p := Nat.one_lt_pow hp.ne' (by norm_num)
    omega
  rw [← geomSum_mul_sub_one p k, Nat.mul_div_cancel _ hpos]

private theorem geomSum_lt_pow (p k : ℕ) (hp : 0 < p) :
    ∑ t ∈ Finset.range k, 2 ^ (t * p) < 2 ^ (k * p) := by
  have hpos : 0 < 2 ^ p - 1 := by
    have : 1 < 2 ^ p := Nat.one_lt_pow hp.ne' (by norm_num)
    omega
  have hmul : (∑ t ∈ Finset.range k, 2 ^ (t * p)) * (2 ^ p - 1) = 2 ^ (k * p) - 1 :=
    geomSum_mul_sub_one p k
  have hle : ∑ t ∈ Finset.range k, 2 ^ (t * p) ≤
      (∑ t ∈ Finset.range k, 2 ^ (t * p)) * (2 ^ p - 1) :=
    Nat.le_mul_of_pos_right _ hpos
  have h1 : 1 ≤ 2 ^ (k * p) := Nat.one_le_two_pow
  omega

private theorem testBit_pow_add_of_lt {a b j : ℕ} (ha : a < 2 ^ b) :
    (a + 2 ^ b).testBit j = if j = b then true else a.testBit j := by
  rw [Nat.add_comm]
  by_cases hj : j < b
  · have hne : j ≠ b := hj.ne
    simp only [hne, ite_false]
    rw [Nat.testBit_two_pow_add_gt hj]
  · by_cases heq : j = b
    · subst heq
      simp only [ite_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (2 ^ j + a) / 2 ^ j = 1 := by
        have hmul : 2 ^ j + a = 2 ^ j * 1 + a := by ring
        rw [hmul, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt ha]
      rw [hdiv]
      simp
    · have hgt : b < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hj) (Ne.symm heq)
      simp only [heq, ite_false]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hlt1 : a < 2 ^ j := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hgt.le)
      have hlt2 : 2 ^ b + a < 2 ^ j := by
        have h2 : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
        have hle : 2 ^ (b + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hgt
        omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private theorem testBit_geomSum (p k j : ℕ) (hp : 0 < p) :
    (∑ t ∈ Finset.range k, 2 ^ (t * p)).testBit j = decide (j < k * p ∧ j % p = 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rw [testBit_pow_add_of_lt (geomSum_lt_pow p k hp)]
    by_cases hj : j = k * p
    · subst hj
      simp only [ite_true]
      symm
      exact decide_eq_true ⟨by nlinarith, Nat.mul_mod_left k p⟩
    · simp only [hj, ite_false, ih]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hlt, hmod⟩
        exact ⟨lt_of_lt_of_le hlt (by nlinarith), hmod⟩
      · rintro ⟨hlt, hmod⟩
        refine ⟨?_, hmod⟩
        have hne : j / p ≠ k := by
          intro heq
          apply hj
          have := Nat.div_add_mod j p
          rw [heq, hmod, add_zero, mul_comm] at this
          exact this.symm
        have hle : j / p ≤ k := by
          have := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
          omega
        have hltq : j / p < k := lt_of_le_of_ne hle hne
        have := Nat.div_add_mod j p
        rw [hmod, add_zero] at this
        nlinarith

private theorem combMask_testBit {p j : ℕ} (hodd : p % 2 = 1) (hp3 : 3 ≤ p)
    (hpmax : p ≤ 1567) (hj : j < N21) :
    (combMask p).testBit j = decide (p ∣ (2 * j + 1) ∧ p < 2 * j + 1) := by
  unfold combMask
  simp only []
  set j0 := (3 * p - 1) / 2
  set k := (N21 - 1 - j0) / p + 1
  have hp_pos : 0 < p := by omega
  have hj0_eq : 2 * j0 + 1 = 3 * p := by omega
  have hj0_lt : j0 < N21 := by unfold N21; omega
  have hk_hi : N21 ≤ j0 + k * p := by
    have h1 := Nat.div_add_mod (N21 - 1 - j0) p
    have h2 := Nat.mod_lt (N21 - 1 - j0) hp_pos
    change j0 + ((N21 - 1 - j0) / p + 1) * p ≥ N21
    rw [Nat.add_mul, one_mul, Nat.mul_comm _ p]; omega
  rw [geomDiv_eq_sum p k hp_pos, Nat.shiftLeft_eq', Nat.testBit_shiftLeft]
  by_cases hge : j0 ≤ j
  · rw [decide_eq_true hge, Bool.true_and]
    rw [testBit_geomSum p k (j - j0) hp_pos]
    rw [decide_eq_decide]
    have hlt_kp : j - j0 < k * p := by omega
    constructor
    · rintro ⟨_, hmod⟩
      have hdvd : p ∣ j - j0 := Nat.dvd_of_mod_eq_zero hmod
      have hsum : 2 * j + 1 = 3 * p + 2 * (j - j0) := by omega
      rw [hsum]
      exact ⟨Nat.dvd_add (Nat.dvd_mul_left p 3) (Nat.dvd_trans hdvd (Nat.dvd_mul_left _ 2)), by omega⟩
    · rintro ⟨hdvd, hlt⟩
      refine ⟨hlt_kp, ?_⟩
      have h2j : 2 * (j - j0) = (2 * j + 1) - 3 * p := by omega
      have hge3 : 3 * p ≤ 2 * j + 1 := by
        obtain ⟨m, hm⟩ := hdvd
        have hm_odd : m % 2 = 1 := by
          have : (2 * j + 1) % 2 = 1 := by omega
          rw [hm, Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this
          exact this
        have hm_ge : 3 ≤ m := by
          have : 1 < m := by nlinarith
          omega
        nlinarith
      have hdvd_diff : p ∣ (2 * j + 1) - 3 * p :=
        Nat.dvd_sub hdvd (dvd_mul_left p 3)
      rw [← h2j] at hdvd_diff
      have hcop : Nat.Coprime p 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
      exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hdvd_diff)
  · rw [decide_eq_false hge, Bool.false_and]
    have hlt : j < j0 := Nat.lt_of_not_le hge
    symm
    apply decide_eq_false
    rintro ⟨hdvd, hpl⟩
    obtain ⟨m, hm⟩ := hdvd
    have hm_odd : m % 2 = 1 := by
      have : (2 * j + 1) % 2 = 1 := by omega
      rw [hm, Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this
      exact this
    have hm_ge : 3 ≤ m := by
      have : 1 < m := by nlinarith
      omega
    nlinarith

private theorem chunkMask_testBit {ps : List ℕ}
    (hps : ∀ p ∈ ps, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567) {j : ℕ} (hj : j < N21) :
    (chunkMask ps).testBit j = decide (∃ p ∈ ps, p ∣ (2 * j + 1) ∧ p < 2 * j + 1) := by
  induction ps with
  | nil => simp [chunkMask]
  | cons p ps ih =>
    simp only [chunkMask, Nat.lor_eq, Nat.testBit_or]
    have ⟨ho, h3, hm⟩ := hps p (by simp)
    rw [combMask_testBit ho h3 hm hj, ih (fun q hq => hps q (by simp [hq]))]
    apply Bool.eq_iff_iff.mpr
    simp [Bool.or_eq_true, decide_eq_true_eq]

private theorem ps1_ok : ∀ p ∈ ps1, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide
private theorem ps2_ok : ∀ p ∈ ps2, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide
private theorem ps3_ok : ∀ p ∈ ps3, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide
private theorem ps4_ok : ∀ p ∈ ps4, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide
private theorem ps5_ok : ∀ p ∈ ps5, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide
private theorem ps6_ok : ∀ p ∈ ps6, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide
private theorem ps7_ok : ∀ p ∈ ps7, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide
private theorem ps8_ok : ∀ p ∈ ps8, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567 := by decide

private theorem combMask_lt_pow (p : ℕ) (hodd : p % 2 = 1) (hp3 : 3 ≤ p) (hpmax : p ≤ 1567) :
    combMask p < 2 ^ N21 := by
  unfold combMask
  simp only []
  set j0 := (3 * p - 1) / 2
  set k := (N21 - 1 - j0) / p + 1
  have hp_pos : 0 < p := by omega
  have hj0_lt : j0 < N21 := by unfold N21; omega
  rw [geomDiv_eq_sum p k hp_pos, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  have hk_pos : 0 < k := Nat.succ_pos _
  have htop : ∑ t ∈ Finset.range k, 2 ^ (t * p) < 2 ^ ((k - 1) * p + 1) := by
    have hsplit : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_succ]
    have hprev := geomSum_lt_pow p (k - 1) hp_pos
    have h2 : 2 ^ ((k - 1) * p) + 2 ^ ((k - 1) * p) = 2 ^ ((k - 1) * p + 1) := by
      rw [pow_succ]; ring
    omega
  have hexp : (k - 1) * p + 1 + j0 ≤ N21 := by
    have hsub : k - 1 = (N21 - 1 - j0) / p := by omega
    rw [hsub]
    have hle := Nat.div_mul_le_self (N21 - 1 - j0) p
    omega
  calc (∑ t ∈ Finset.range k, 2 ^ (t * p)) * 2 ^ j0
      < 2 ^ ((k - 1) * p + 1) * 2 ^ j0 := Nat.mul_lt_mul_of_pos_right htop (Nat.two_pow_pos j0)
    _ = 2 ^ ((k - 1) * p + 1 + j0) := by rw [← pow_add]
    _ ≤ 2 ^ N21 := Nat.pow_le_pow_right (by norm_num) hexp

private theorem lor_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Nat.lor a b < 2 ^ n := by
  rw [Nat.lor_eq]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have h1 : a.testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi))
  have h2 : b.testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hi))
  rw [Nat.testBit_or, h1, h2]
  rfl

private theorem chunkMask_lt {ps : List ℕ}
    (hps : ∀ p ∈ ps, p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 1567) :
    chunkMask ps < 2 ^ N21 := by
  induction ps with
  | nil => simp [chunkMask, Nat.two_pow_pos N21]
  | cons p ps ih =>
    simp only [chunkMask]
    have ⟨ho, h3, hm⟩ := hps p (by simp)
    exact lor_lt_two_pow (combMask_lt_pow p ho h3 hm) (ih (fun q hq => hps q (by simp [hq])))

private theorem compMask_lt : compMask < 2 ^ N21 := by
  unfold compMask
  refine lor_lt_two_pow ?_ ?_
  · exact Nat.one_lt_pow (by unfold N21; omega) (by norm_num)
  · refine lor_lt_two_pow ?_ ?_ <;> refine lor_lt_two_pow ?_ ?_
    · exact lor_lt_two_pow (chunkMask_lt ps1_ok) (chunkMask_lt ps2_ok)
    · exact lor_lt_two_pow (chunkMask_lt ps3_ok) (chunkMask_lt ps4_ok)
    · exact lor_lt_two_pow (chunkMask_lt ps5_ok) (chunkMask_lt ps6_ok)
    · exact lor_lt_two_pow (chunkMask_lt ps7_ok) (chunkMask_lt ps8_ok)

private theorem allOnes21_lt : allOnes21 < 2 ^ N21 := by
  unfold allOnes21
  rw [shiftLeft_one_eq_pow]
  exact Nat.sub_lt (Nat.two_pow_pos N21) (by norm_num)

private theorem allOnes21_testBit {j : ℕ} (hj : j < N21) : allOnes21.testBit j = true := by
  unfold allOnes21
  rw [shiftLeft_one_eq_pow, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

theorem survMask_lt : survMask < 2 ^ N21 :=
  Nat.xor_lt_two_pow allOnes21_lt compMask_lt

/-- Every odd prime `p` with `p < 2^22` survives in `survMask`. -/
theorem survMask_testBit_of_prime {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) (hlt : p < 2 ^ 22) :
    survMask.testBit ((p - 1) / 2) = true := by
  set j := (p - 1) / 2
  have hj : j < N21 := by unfold N21; omega
  have hp_eq : 2 * j + 1 = p := by omega
  have hj_pos : 0 < j := by
    have := hp.two_le
    omega
  have hcomp_false : compMask.testBit j = false := by
    have hchunk : ∀ ps, (∀ q ∈ ps, q % 2 = 1 ∧ 3 ≤ q ∧ q ≤ 1567) →
        (chunkMask ps).testBit j = false := by
      intro ps hps
      rw [chunkMask_testBit hps hj]
      apply decide_eq_false
      rintro ⟨q, hq, hdvd, hqlt⟩
      have ⟨_, hq3, _⟩ := hps q hq
      rw [hp_eq] at hdvd hqlt
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself <;> omega
    unfold compMask
    have hbit1 : (1 : ℕ).testBit j = false := by
      cases h : (1 : ℕ).testBit j with
      | false => rfl
      | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hj_pos.ne'
    simp only [Nat.lor_eq, Nat.testBit_or, hbit1, Bool.false_or,
      hchunk ps1 ps1_ok, hchunk ps2 ps2_ok, hchunk ps3 ps3_ok, hchunk ps4 ps4_ok,
      hchunk ps5 ps5_ok, hchunk ps6 ps6_ok, hchunk ps7 ps7_ok, hchunk ps8 ps8_ok]
  unfold survMask
  rw [Nat.xor_eq, Nat.testBit_xor, allOnes21_testBit hj, hcomp_false]
  rfl

/-! ### Part 2: Universal correctness of `buildMasksDown` and `swarPair21` -/

/-- Characterization of an alternating mask of block width `s = 2^k` on `[0, N21)`. -/
def IsEvenMask (k m : ℕ) : Prop :=
  (∀ j, m.testBit j = decide (j < N21 ∧ (j / 2 ^ k) % 2 = 0)) ∧ m < 2 ^ (N21 - 2 ^ k)

private theorem testBit_evenMask_step' {k : ℕ} (hk1 : 1 ≤ k) (hk20 : k ≤ 20) {m : ℕ}
    (hm : IsEvenMask k m) :
    IsEvenMask (k - 1) (Nat.xor m (Nat.shiftLeft m (2 ^ (k - 1)))) := by
  have hk_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hs'_pos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
  have hk_le : 2 ^ k ≤ N21 := by
    unfold N21
    calc 2 ^ k ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hk20
      _ ≤ 2097152 := by norm_num
  have ⟨hbits, hmlt⟩ := hm
  constructor
  · intro j
    rw [Nat.xor_eq, Nat.testBit_xor, Nat.shiftLeft_eq', Nat.testBit_shiftLeft, hbits j]
    by_cases hlt : j < N21
    · by_cases hge : 2 ^ (k - 1) ≤ j
      · rw [hbits (j - 2 ^ (k - 1))]
        simp only [hge, true_and, hlt,
          show j - 2 ^ (k - 1) < N21 by omega]
        have hq : (j - 2 ^ (k - 1)) / 2 ^ (k - 1) = j / 2 ^ (k - 1) - 1 := by
          have := Nat.div_add_mod j (2 ^ (k - 1))
          have hmod := Nat.mod_lt j hs'_pos
          have hq_pos : 1 ≤ j / 2 ^ (k - 1) := Nat.div_pos hge hs'_pos
          have hsub : j - 2 ^ (k - 1) = 2 ^ (k - 1) * (j / 2 ^ (k - 1) - 1) + j % 2 ^ (k - 1) := by
            have hmul : 2 ^ (k - 1) * (j / 2 ^ (k - 1) - 1) + 2 ^ (k - 1) =
                2 ^ (k - 1) * (j / 2 ^ (k - 1)) := by
              obtain ⟨r, hr⟩ : ∃ r, j / 2 ^ (k - 1) = r + 1 :=
                ⟨j / 2 ^ (k - 1) - 1, by omega⟩
              rw [hr, Nat.add_sub_cancel]
              ring
            omega
          rw [hsub, Nat.mul_add_div hs'_pos, Nat.div_eq_of_lt hmod, add_zero]
        have hq_pos : 1 ≤ j / 2 ^ (k - 1) := Nat.div_pos hge hs'_pos
        have hdiv_eq : ∀ n, n / 2 ^ k = (n / 2 ^ (k - 1)) / 2 := by
          intro n
          rw [hk_eq, Nat.mul_comm, Nat.div_div_eq_div_mul]
        rw [hdiv_eq j, hdiv_eq (j - 2 ^ (k - 1)), hq]
        set q := j / 2 ^ (k - 1)
        by_cases h0 : q % 4 = 0
        · simp [show (q / 2) % 2 = 0 by omega, show ((q - 1) / 2) % 2 = 1 by omega,
            show q % 2 = 0 by omega]
        · by_cases h1 : q % 4 = 1
          · simp [show (q / 2) % 2 = 0 by omega, show ((q - 1) / 2) % 2 = 0 by omega,
              show q % 2 = 1 by omega]
          · by_cases h2 : q % 4 = 2
            · simp [show (q / 2) % 2 = 1 by omega, show ((q - 1) / 2) % 2 = 0 by omega,
                show q % 2 = 0 by omega]
            · simp [show (q / 2) % 2 = 1 by omega, show ((q - 1) / 2) % 2 = 1 by omega,
                show q % 2 = 1 by omega]
      · have hjl : j < 2 ^ (k - 1) := Nat.lt_of_not_le hge
        simp [hge, hlt, Nat.div_eq_of_lt hjl,
          Nat.div_eq_of_lt (show j < 2 ^ k by omega)]
    · simp only [hlt, false_and, decide_false, Bool.false_xor]
      by_cases hge : 2 ^ (k - 1) ≤ j
      · simp only [hge]
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmlt
          (Nat.pow_le_pow_right (by norm_num) (show N21 - 2 ^ k ≤ j - 2 ^ (k - 1) by omega)))
      · simp [hge]
  · have h1 : m < 2 ^ (N21 - 2 ^ (k - 1)) :=
      lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : Nat.shiftLeft m (2 ^ (k - 1)) < 2 ^ (N21 - 2 ^ (k - 1)) := by
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      calc m * 2 ^ (2 ^ (k - 1))
          < 2 ^ (N21 - 2 ^ k) * 2 ^ (2 ^ (k - 1)) :=
            Nat.mul_lt_mul_of_pos_right hmlt (Nat.two_pow_pos _)
        _ = 2 ^ (N21 - 2 ^ k + 2 ^ (k - 1)) := by rw [← pow_add]
        _ = 2 ^ (N21 - 2 ^ (k - 1)) := by congr 1; omega
    exact Nat.xor_lt_two_pow h1 h2

private theorem buildMasksDown_append_spec :
    ∀ fuel m s acc,
      fuel ≤ 21 →
      s = (if fuel = 0 then 0 else 2 ^ (fuel - 1)) →
      (1 ≤ fuel → IsEvenMask (fuel - 1) m) →
      ∃ pre,
        buildMasksDown fuel s m acc = pre ++ acc ∧
        pre.length = fuel ∧
        ∀ i (hi : i < pre.length),
          let t := pre[i]'hi
          t.1 = i ∧ t.2.1 = 2 ^ i ∧ IsEvenMask i t.2.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m s acc _ _ _
    refine ⟨[], by simp [buildMasksDown], rfl, ?_⟩
    intro i hi
    simp at hi
  | succ n ih =>
    intro m s acc hle hs hm
    have hs_eq : s = 2 ^ n := by
      simpa using hs
    have hm_n : IsEvenMask n m := by
      have := hm (by omega)
      simpa using this
    have hnextS : s / 2 = (if n = 0 then 0 else 2 ^ (n - 1)) := by
      rw [hs_eq]
      by_cases hn : n = 0
      · subst hn
        norm_num
      · rw [ite_eq_right hn]
        have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [hpow]
        exact Nat.mul_div_left _ (by norm_num : 0 < 2)
    have hnextM : 1 ≤ n → IsEvenMask (n - 1) (Nat.xor m (Nat.shiftLeft m (s / 2))) := by
      intro hn1
      have hpow : s / 2 = 2 ^ (n - 1) := by
        rw [hs_eq]
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_left _ (by norm_num : 0 < 2)
      rw [hpow]
      exact testBit_evenMask_step' hn1 (by omega) hm_n
    have hstep : buildMasksDown (n + 1) s m acc =
        buildMasksDown n (s / 2) (Nat.xor m (Nat.shiftLeft m (s / 2))) ((n, s, m) :: acc) := rfl
    rw [hstep]
    obtain ⟨pre, hpre_eq, hpre_len, hpre_spec⟩ :=
      ih (Nat.xor m (Nat.shiftLeft m (s / 2))) (s / 2) ((n, s, m) :: acc)
        (by omega) hnextS hnextM
    refine ⟨pre ++ [(n, s, m)], ?_, ?_, ?_⟩
    · rw [hpre_eq, List.append_assoc]; rfl
    · simp [hpre_len]
    · intro i hi
      rw [List.length_append, hpre_len, List.length_singleton] at hi
      by_cases hlt : i < pre.length
      · rw [List.getElem_append_left hlt]
        exact hpre_spec i hlt
      · have hge : pre.length ≤ i := Nat.le_of_not_lt hlt
        have heq : i = pre.length := by omega
        subst heq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp [hpre_len, hs_eq, hm_n]

/-- Lane `i` of width `w` bits in `x`. -/
private def laneVal (x w i : ℕ) : ℕ := (x / 2 ^ (i * w)) % 2 ^ w

private theorem laneVal_land_evenMask {x k i : ℕ} (hk : k ≤ 20) {m : ℕ}
    (hm : IsEvenMask k m) (hi : i < 2 ^ (20 - k)) :
    laneVal (Nat.land x m) (2 ^ (k + 1)) i = laneVal x (2 ^ k) (2 * i) := by
  unfold laneVal
  have hs_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2s : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.land_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases hb1 : b < 2 ^ k
  · have hb2 : b < 2 ^ (k + 1) := by omega
    have hidx1 : b + i * 2 ^ (k + 1) = 2 ^ k * (2 * i) + b := by rw [h2s]; ring
    have hidx2 : b + 2 * i * 2 ^ k = 2 ^ k * (2 * i) + b := by ring
    rw [hidx1, hidx2]
    have hq : (2 ^ k * (2 * i) + b) / 2 ^ k = 2 * i := by
      rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hb1, add_zero]
    have hbit : m.testBit (2 ^ k * (2 * i) + b) = true := by
      rw [hm.1]
      apply decide_eq_true
      refine ⟨?_, ?_⟩
      · have h2i1 : 2 * i + 1 < 2 * 2 ^ (20 - k) := by omega
        have hmul : 2 ^ k * (2 * 2 ^ (20 - k)) = N21 := by
          rw [show 2 * 2 ^ (20 - k) = 2 ^ (21 - k) by
            rw [show 21 - k = (20 - k) + 1 by omega, pow_succ]; ring]
          rw [← pow_add, show k + (21 - k) = 21 by omega]
          rfl
        calc 2 ^ k * (2 * i) + b < 2 ^ k * (2 * i) + 2 ^ k := by omega
          _ = 2 ^ k * (2 * i + 1) := by ring
          _ < 2 ^ k * (2 * 2 ^ (20 - k)) :=
              Nat.mul_lt_mul_of_pos_left h2i1 (Nat.two_pow_pos k)
          _ = N21 := hmul
      rw [hq]
      omega
    simp [hb1, hb2, hbit]
  · by_cases hb2 : b < 2 ^ (k + 1)
    · have hidx1 : b + i * 2 ^ (k + 1) = 2 ^ k * (2 * i + 1) + (b - 2 ^ k) := by
        have hbge : 2 ^ k ≤ b := Nat.le_of_not_lt hb1
        have hb_eq : b = 2 ^ k + (b - 2 ^ k) := by omega
        calc b + i * 2 ^ (k + 1)
            = (2 ^ k + (b - 2 ^ k)) + i * (2 * 2 ^ k) := by conv_lhs => rw [hb_eq, h2s]
          _ = 2 ^ k * (2 * i + 1) + (b - 2 ^ k) := by ring
      have hidx2 : b + 2 * i * 2 ^ k = 2 ^ k * (2 * i) + b := by ring
      rw [hidx1, hidx2]
      have hb2' : b < 2 * 2 ^ k := by
        rw [← h2s]
        exact hb2
      have hq : (2 ^ k * (2 * i + 1) + (b - 2 ^ k)) / 2 ^ k = 2 * i + 1 := by
        rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega : b - 2 ^ k < 2 ^ k), add_zero]
      have hbit : m.testBit (2 ^ k * (2 * i + 1) + (b - 2 ^ k)) = false := by
        rw [hm.1]
        apply decide_eq_false
        rintro ⟨_, hev⟩
        rw [hq] at hev
        omega
      simp [hb1, hb2, hbit]
    · simp [hb1, hb2]

private theorem laneVal_shiftRight_land_evenMask {x k i : ℕ} (hk : k ≤ 20) {m : ℕ}
    (hm : IsEvenMask k m) (hi : i < 2 ^ (20 - k)) :
    laneVal (Nat.land (Nat.shiftRight x (2 ^ k)) m) (2 ^ (k + 1)) i =
      laneVal x (2 ^ k) (2 * i + 1) := by
  rw [laneVal_land_evenMask hk hm hi]
  unfold laneVal
  rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

private theorem laneVal_add_of_no_carry {a b w : ℕ} :
    ∀ n,
      (∀ i < n, laneVal a w i + laneVal b w i < 2 ^ w) →
      ∀ i < n, laneVal (a + b) w i = laneVal a w i + laneVal b w i := by
  intro n
  induction n generalizing a b with
  | zero => intro _ _ hi; omega
  | succ n ih =>
    intro h i hi
    have h0 : a % 2 ^ w + b % 2 ^ w < 2 ^ w := by
      have := h 0 (by omega)
      simpa [laneVal] using this
    by_cases hi0 : i = 0
    · subst hi0
      simp only [laneVal, zero_mul, pow_zero, Nat.div_one]
      rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
    · have hdiv : (a + b) / 2 ^ w = a / 2 ^ w + b / 2 ^ w := by
        have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
        have ha := Nat.div_add_mod a (2 ^ w)
        have hb := Nat.div_add_mod b (2 ^ w)
        have hsum : a + b = 2 ^ w * (a / 2 ^ w + b / 2 ^ w) + (a % 2 ^ w + b % 2 ^ w) := by
          linarith
        rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt h0, add_zero]
      have hshift : ∀ z j, laneVal z w (j + 1) = laneVal (z / 2 ^ w) w j := by
        intro z j
        unfold laneVal
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        congr 3; ring
      have hprev := ih (a := a / 2 ^ w) (b := b / 2 ^ w)
        (fun j hj => by
          rw [← hshift a j, ← hshift b j]
          exact h (j + 1) (by omega))
        (i - 1) (by omega)
      rw [show i = (i - 1) + 1 by omega, hshift (a + b), hdiv, hprev, ← hshift a, ← hshift b]

private theorem two_mul_sq_lt_four_pow {s : ℕ} (hs : 1 ≤ s) : s * (2 * s - 1) < 2 ^ (2 * s) := by
  have h2s : ∀ t : ℕ, 1 ≤ t → 2 * t ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro ht
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0; norm_num
      · have hle := ih hpos
        have hp : 2 ≤ 2 ^ t := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hpos
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
        rw [hpow]
        omega
  have h1 : s < 2 ^ s := Nat.lt_two_pow_self
  have h2 : 2 * s - 1 < 2 ^ s := by
    have := h2s s hs
    omega
  calc s * (2 * s - 1) < s * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_left h2 (by omega)
    _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos s)
    _ = 2 ^ (2 * s) := by rw [← pow_add]; congr 1; ring

private theorem two_mul_lt_four_pow {s : ℕ} (hs : 1 ≤ s) : 2 * s < 2 ^ (2 * s) := by
  have h1 : s < 2 ^ s := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  calc 2 * s < 2 * 2 ^ s := Nat.mul_lt_mul_of_pos_left h1 (by norm_num)
    _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (2 * s) := by rw [← pow_add]; congr 1; ring

private theorem sq_lt_four_pow {s : ℕ} (hs : 1 ≤ s) : s * s < 2 ^ (2 * s) := by
  have h1 : s < 2 ^ s := Nat.lt_two_pow_self
  have h3 : s * s < s * 2 ^ s := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h4 : s * 2 ^ s < 2 ^ s * 2 ^ s :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos s)
  calc s * s < 2 ^ s * 2 ^ s := lt_trans h3 h4
    _ = 2 ^ (2 * s) := by rw [← pow_add]; congr 1; ring

private theorem land_evenMask_lt {x k : ℕ} (hm : IsEvenMask k m) (_hk : k ≤ 20) :
    Nat.land x m < 2 ^ N21 := by
  have hle : N21 - 2 ^ k ≤ N21 := by
    have := Nat.two_pow_pos k
    omega
  have hm_lt : m < 2 ^ N21 :=
    lt_of_lt_of_le hm.2 (Nat.pow_le_pow_right (by norm_num) hle)
  rw [Nat.land_eq]
  exact Nat.and_lt_two_pow x hm_lt

private theorem laneVal_add_pair_lt (q : ℕ) :
    ∀ n a b, a < 2 ^ (n * q) → b < 2 ^ (n * q) →
      (∀ i < n, laneVal a q i + laneVal b q i < 2 ^ q) → a + b < 2 ^ (n * q) := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb _
    rw [Nat.zero_mul, pow_zero] at ha hb ⊢
    omega
  | succ n ih =>
    intro a b ha hb hn
    have h0 : a % 2 ^ q + b % 2 ^ q < 2 ^ q := by
      simpa [laneVal] using hn 0 (by omega)
    have hda : a / 2 ^ q < 2 ^ (n * q) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← pow_add,
        show n * q + q = (n + 1) * q by ring]
      exact ha
    have hdb : b / 2 ^ q < 2 ^ (n * q) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← pow_add,
        show n * q + q = (n + 1) * q by ring]
      exact hb
    have hstep : ∀ z j, laneVal (z / 2 ^ q) q j = laneVal z q (j + 1) := by
      intro z j
      unfold laneVal
      rw [Nat.div_div_eq_div_mul, ← pow_add, show q + j * q = (j + 1) * q by ring]
    have hdiv : a / 2 ^ q + b / 2 ^ q < 2 ^ (n * q) := by
      refine ih (a / 2 ^ q) (b / 2 ^ q) hda hdb ?_
      intro i hi
      rw [hstep a i, hstep b i]
      exact hn (i + 1) (by omega)
    have h1 := Nat.div_add_mod a (2 ^ q)
    have h2 := Nat.div_add_mod b (2 ^ q)
    have hsum : a + b = 2 ^ q * (a / 2 ^ q + b / 2 ^ q) + (a % 2 ^ q + b % 2 ^ q) := by
      rw [Nat.mul_add]
      omega
    have hmulS : 2 ^ q * (a / 2 ^ q + b / 2 ^ q) + 2 ^ q ≤ 2 ^ q * 2 ^ (n * q) := by
      calc 2 ^ q * (a / 2 ^ q + b / 2 ^ q) + 2 ^ q
          = 2 ^ q * (a / 2 ^ q + b / 2 ^ q + 1) := by ring
        _ ≤ 2 ^ q * 2 ^ (n * q) := Nat.mul_le_mul_left _ hdiv
    rw [show (n + 1) * q = q + n * q by ring, pow_add]
    omega

private theorem swarPairAux_spec (x : ℕ) (_hx : x < 2 ^ N21) :
    ∀ ms k c w,
      ms.length = 21 - k →
      k ≤ 21 →
      (∀ i (hi : i < ms.length),
        (ms[i]'hi).1 = k + i ∧ (ms[i]'hi).2.1 = 2 ^ (k + i) ∧ IsEvenMask (k + i) (ms[i]'hi).2.2) →
      c < 2 ^ N21 →
      w < 2 ^ N21 →
      (∀ i < 2 ^ (21 - k), laneVal c (2 ^ k) i ≤ 2 ^ k) →
      (∀ i < 2 ^ (21 - k), laneVal w (2 ^ k) i ≤ 2 ^ k * (2 ^ k - 1) / 2) →
      (∑ i ∈ Finset.range (2 ^ (21 - k)), laneVal c (2 ^ k) i =
        ∑ j ∈ Finset.range N21, (x.testBit j).toNat) →
      (∑ i ∈ Finset.range (2 ^ (21 - k)),
          (laneVal w (2 ^ k) i + i * 2 ^ k * laneVal c (2 ^ k) i) =
        ∑ j ∈ Finset.range N21, if x.testBit j then j else 0) →
      swarPairAux ms (c, w) =
        (∑ j ∈ Finset.range N21, (x.testBit j).toNat,
         ∑ j ∈ Finset.range N21, if x.testBit j then j else 0) := by
  intro ms
  induction ms with
  | nil =>
    intro k c w hlen hk _ hc hw _ _ hsumC hsumW
    have hk21 : k = 21 := by simp at hlen; omega
    subst hk21
    have hc_eq : laneVal c (2 ^ 21) 0 = c := by
      unfold laneVal
      simpa [show 2 ^ 21 = N21 by rfl] using Nat.mod_eq_of_lt hc
    have hw_eq : laneVal w (2 ^ 21) 0 = w := by
      unfold laneVal
      simpa [show 2 ^ 21 = N21 by rfl] using Nat.mod_eq_of_lt hw
    simp only [swarPairAux]
    simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton, zero_mul,
      add_zero] at hsumC hsumW
    rw [hc_eq] at hsumC
    rw [hw_eq] at hsumW
    rw [hsumC, hsumW]
  | cons t rest ih =>
    intro k c w hlen hk hms hc hw hbc hbw hsumC hsumW
    have hk20 : k ≤ 20 := by simp at hlen; omega
    have ⟨ht1, ht2, htm⟩ := hms 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at ht1 ht2 htm
    rcases t with ⟨tk, ts, tm⟩
    simp only at ht1 ht2 htm
    subst tk
    subst ts
    set s := 2 ^ k
    set loC := Nat.land c tm
    set hiC := Nat.land (Nat.shiftRight c s) tm
    set loW := Nat.land w tm
    set hiW := Nat.land (Nat.shiftRight w s) tm
    set c' := loC + hiC
    set w' := loW + hiW + Nat.shiftLeft hiC k
    have hs_pos : 1 ≤ s := Nat.one_le_two_pow
    have h2s : 2 ^ (k + 1) = 2 * s := by rw [pow_succ]; ring
    have hloC_lane : ∀ i < 2 ^ (20 - k), laneVal loC (2 ^ (k + 1)) i = laneVal c s (2 * i) :=
      fun i hi => laneVal_land_evenMask hk20 htm hi
    have hhiC_lane : ∀ i < 2 ^ (20 - k), laneVal hiC (2 ^ (k + 1)) i = laneVal c s (2 * i + 1) :=
      fun i hi => laneVal_shiftRight_land_evenMask hk20 htm hi
    have hloW_lane : ∀ i < 2 ^ (20 - k), laneVal loW (2 ^ (k + 1)) i = laneVal w s (2 * i) :=
      fun i hi => laneVal_land_evenMask hk20 htm hi
    have hhiW_lane : ∀ i < 2 ^ (20 - k), laneVal hiW (2 ^ (k + 1)) i = laneVal w s (2 * i + 1) :=
      fun i hi => laneVal_shiftRight_land_evenMask hk20 htm hi
    have hnum_eq : 2 ^ (21 - k) = 2 * 2 ^ (20 - k) := by
      rw [show 21 - k = (20 - k) + 1 by omega, pow_succ]; ring
    have hhiC_lt : hiC < 2 ^ (N21 - s) := by
      -- Since tm < 2^(N21 - s), hiC ≤ tm < 2^(N21 - s)
      exact Nat.and_lt_two_pow _ htm.2
    have hsh_lt : Nat.shiftLeft hiC k < 2 ^ N21 := by
      -- Wait: s = 2^k, and k ≤ s, so 2^k ≤ 2^s; even better, k < 2^k = s!
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      have hk_lt_s : k < s := by
        show k < 2 ^ k
        exact Nat.lt_two_pow_self
      have hs_le : s ≤ N21 := by
        show 2 ^ k ≤ N21
        unfold N21
        calc 2 ^ k ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hk20
          _ ≤ 2097152 := by norm_num
      calc hiC * 2 ^ k
          < 2 ^ (N21 - s) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hhiC_lt (Nat.two_pow_pos k)
        _ = 2 ^ (N21 - s + k) := by rw [← pow_add]
        _ ≤ 2 ^ N21 := by
            apply Nat.pow_le_pow_right (by norm_num)
            calc N21 - s + k ≤ N21 - s + s := Nat.add_le_add_left hk_lt_s.le _
              _ = N21 := Nat.sub_add_cancel hs_le
    have hsh_lane : ∀ i < 2 ^ (20 - k),
        laneVal (Nat.shiftLeft hiC k) (2 ^ (k + 1)) i = s * laneVal hiC (2 ^ (k + 1)) i := by
      intro i hi
      unfold laneVal
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      have hmul_eq : hiC * 2 ^ k = s * hiC := by ring
      rw [hmul_eq]
      have hdiv_s : ∀ q, q = 2 ^ (k + 1) →
          (s * hiC / 2 ^ (i * q)) % 2 ^ q = s * ((hiC / 2 ^ (i * q)) % 2 ^ q) := by
        intro q hq
        have hb_hi : laneVal hiC (2 ^ (k + 1)) i ≤ s := by
          rw [hhiC_lane i hi]
          exact hbc (2 * i + 1) (by omega)
        have hlt_lane : s * ((hiC / 2 ^ (i * q)) % 2 ^ q) < 2 ^ q := by
          have hb_hi' : (hiC / 2 ^ (i * 2 ^ (k + 1))) % 2 ^ (2 ^ (k + 1)) ≤ s := by
            simpa [laneVal] using hb_hi
          rw [hq, h2s]
          rw [h2s] at hb_hi'
          have hss : s * s ≤ s * (2 * s - 1) :=
            Nat.mul_le_mul_left s (by omega)
          have hlt := two_mul_sq_lt_four_pow hs_pos
          exact lt_of_le_of_lt (Nat.mul_le_mul_left s hb_hi') (lt_of_le_of_lt hss hlt)
        -- Decompose hiC = lo + (hiC / 2^(i*q) % 2^q) * 2^(i*q) + hi * 2^((i+1)*q)
        have hd_pos : 0 < 2 ^ (i * q) := Nat.two_pow_pos _
        have hq_pos : 0 < 2 ^ q := Nat.two_pow_pos _
        set B := 2 ^ (i * q)
        set Q := 2 ^ q
        set lo := hiC % B
        set mid := (hiC / B) % Q
        set hiPart := (hiC / B) / Q
        have hdecomp : hiC = lo + mid * B + hiPart * (Q * B) := by
          have h1 := Nat.div_add_mod hiC B
          have h2 := Nat.div_add_mod (hiC / B) Q
          have h1' : hiC = B * (hiC / B) + lo := h1.symm
          have h2' : hiC / B = Q * hiPart + mid := h2.symm
          calc hiC = B * (hiC / B) + lo := h1'
            _ = B * (Q * hiPart + mid) + lo := by rw [h2']
            _ = lo + mid * B + hiPart * (Q * B) := by ring
        have hmid_lt : s * mid < Q := by simpa [Q, mid] using hlt_lane
        have hlo_lt : s * lo < B := by
          by_cases hi0 : i = 0
          · subst hi0
            have hlo0 : lo = 0 := by
              simp [lo, B, Nat.mod_one]
            rw [hlo0, mul_zero]
            simp [B]
          · have hlo_bound : lo < 2 ^ (i * q - s) := by
              have hsub_eq : i * q = (i * q - s) + s := by
                have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
                have hge : s ≤ i * q := by
                  rw [hq, h2s]
                  calc s ≤ 2 * s := by omega
                    _ = 1 * (2 * s) := by ring
                    _ ≤ i * (2 * s) := Nat.mul_le_mul_right _ hi1
                omega
              have hlo_eq : lo = lo % 2 ^ (i * q - s) := by
                apply Nat.eq_of_testBit_eq
                intro b
                conv_rhs => rw [Nat.testBit_mod_two_pow]
                by_cases hb : b < i * q - s
                · rw [decide_eq_true hb, Bool.true_and]
                · rw [decide_eq_false hb, Bool.false_and]
                  rw [show lo = hiC % 2 ^ (i * q) from rfl, Nat.testBit_mod_two_pow]
                  by_cases hb2 : b < i * q
                  · rw [decide_eq_true hb2, Bool.true_and]
                    rw [show hiC = Nat.land (Nat.shiftRight c s) tm from rfl,
                      Nat.land_eq, Nat.testBit_and,
                      show tm.testBit b = decide (b < N21 ∧ (b / s) % 2 = 0) from htm.1 b]
                    have hq_b : b / s = 2 * i - 1 := by
                      have hb' : ¬ b < i * (2 * s) - s := by rwa [hq, h2s] at hb
                      have hb2' : b < i * (2 * s) := by rwa [hq, h2s] at hb2
                      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
                      have hqs : s ≤ i * (2 * s) := by
                        calc s ≤ 2 * s := by omega
                          _ = 1 * (2 * s) := by ring
                          _ ≤ i * (2 * s) := Nat.mul_le_mul_right _ hi1
                      have hident : i * (2 * s) - s = (2 * i - 1) * s := by
                        have hsub : (2 * i - 1) * s = 2 * i * s - 1 * s :=
                          Nat.sub_mul (2 * i) 1 s
                        rw [hsub, one_mul]
                        congr 1
                        ring
                      have h1 : (2 * i - 1) * s ≤ b := by
                        rw [← hident]
                        exact Nat.le_of_not_lt hb'
                      have h2 : b < (2 * i - 1) * s + s := by
                        rw [← hident, Nat.sub_add_cancel hqs]
                        exact hb2'
                      have hb_eq : b = (2 * i - 1) * s + (b - (2 * i - 1) * s) := by omega
                      rw [hb_eq, Nat.mul_comm (2 * i - 1) s, Nat.mul_add_div hs_pos,
                        Nat.mul_comm s (2 * i - 1),
                        Nat.div_eq_of_lt (Nat.sub_lt_left_of_lt_add h1 h2), add_zero]
                    have hodd : ¬ ((b / s) % 2 = 0) := by rw [hq_b]; omega
                    simp [hodd]
                  · rw [decide_eq_false hb2, Bool.false_and]
              rw [hlo_eq]
              exact Nat.mod_lt lo (Nat.two_pow_pos _)
            calc s * lo < 2 ^ k * 2 ^ (i * q - s) := by
                  exact Nat.mul_lt_mul_of_pos_left hlo_bound (Nat.two_pow_pos k)
              _ = 2 ^ (i * q - s + k) := by rw [← pow_add]; congr 1; omega
              _ ≤ 2 ^ (i * q) := by
                  apply Nat.pow_le_pow_right (by norm_num)
                  have hks : k ≤ s := by
                    show k ≤ 2 ^ k
                    exact Nat.le_of_lt Nat.lt_two_pow_self
                  have hqs : s ≤ i * q := by
                    rw [hq, h2s]
                    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
                    calc s ≤ 2 * s := by omega
                      _ = 1 * (2 * s) := by ring
                      _ ≤ i * (2 * s) := Nat.mul_le_mul_right _ hi1
                  omega
        have hsum : s * hiC = s * lo + (s * mid) * B + (s * hiPart) * (Q * B) := by
          rw [hdecomp]; ring
        rw [hsum]
        have hstep1 : (s * lo + (s * mid) * B + (s * hiPart) * (Q * B)) / B =
            s * mid + (s * hiPart) * Q := by
          have : s * lo + (s * mid) * B + (s * hiPart) * (Q * B) =
              B * (s * mid + (s * hiPart) * Q) + s * lo := by ring
          rw [this, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hlo_lt, add_zero]
        rw [hstep1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]
      exact hdiv_s (2 ^ (k + 1)) rfl
    have hnoC : ∀ i < 2 ^ (20 - k),
        laneVal loC (2 ^ (k + 1)) i + laneVal hiC (2 ^ (k + 1)) i < 2 ^ (2 ^ (k + 1)) := by
      intro i hi
      rw [hloC_lane i hi, hhiC_lane i hi, h2s]
      have h1 := hbc (2 * i) (by omega)
      have h2 := hbc (2 * i + 1) (by omega)
      have h3 := two_mul_lt_four_pow hs_pos
      omega
    have hnoW1 : ∀ i < 2 ^ (20 - k),
        laneVal loW (2 ^ (k + 1)) i + laneVal hiW (2 ^ (k + 1)) i < 2 ^ (2 ^ (k + 1)) := by
      intro i hi
      rw [hloW_lane i hi, hhiW_lane i hi, h2s]
      have h1 := hbw (2 * i) (by omega)
      have h2 := hbw (2 * i + 1) (by omega)
      have hhalf : s * (s - 1) / 2 + s * (s - 1) / 2 = s * (s - 1) := by
        have heven : 2 ∣ s * (s - 1) := (Nat.even_mul_pred_self s).two_dvd
        omega
      have hle : s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
      have hsq := sq_lt_four_pow hs_pos
      omega
    have hc'_lane : ∀ i < 2 ^ (20 - k),
        laneVal c' (2 ^ (k + 1)) i = laneVal c s (2 * i) + laneVal c s (2 * i + 1) := by
      intro i hi
      rw [laneVal_add_of_no_carry (2 ^ (20 - k)) hnoC i hi, hloC_lane i hi, hhiC_lane i hi]
    have hnoW2 : ∀ i < 2 ^ (20 - k),
        laneVal (loW + hiW) (2 ^ (k + 1)) i + laneVal (Nat.shiftLeft hiC k) (2 ^ (k + 1)) i <
          2 ^ (2 ^ (k + 1)) := by
      intro i hi
      rw [laneVal_add_of_no_carry (2 ^ (20 - k)) hnoW1 i hi, hloW_lane i hi, hhiW_lane i hi,
          hsh_lane i hi, hhiC_lane i hi, h2s]
      have h1 := hbw (2 * i) (by omega)
      have h2 := hbw (2 * i + 1) (by omega)
      have h3 := hbc (2 * i + 1) (by omega)
      have h4 := two_mul_sq_lt_four_pow hs_pos
      have hhalf : s * (s - 1) / 2 + s * (s - 1) / 2 = s * (s - 1) := by
        have heven : 2 ∣ s * (s - 1) := Nat.even_mul_pred_self s |>.two_dvd
        omega
      have h3' : s * laneVal c s (2 * i + 1) ≤ s * s := Nat.mul_le_mul_left s h3
      have hsum_eq : s * (s - 1) + s * s = s * (2 * s - 1) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      omega
    have hw'_lane : ∀ i < 2 ^ (20 - k),
        laneVal w' (2 ^ (k + 1)) i =
          laneVal w s (2 * i) + laneVal w s (2 * i + 1) + s * laneVal c s (2 * i + 1) := by
      intro i hi
      rw [laneVal_add_of_no_carry (2 ^ (20 - k)) hnoW2 i hi,
          laneVal_add_of_no_carry (2 ^ (20 - k)) hnoW1 i hi,
          hloW_lane i hi, hhiW_lane i hi, hsh_lane i hi, hhiC_lane i hi]
    have hc'_lt : c' < 2 ^ N21 := by
      have hlo_lt : loC < 2 ^ N21 := land_evenMask_lt htm hk20
      have hhi_lt : hiC < 2 ^ N21 := land_evenMask_lt htm hk20
      have hmul : 2 ^ (20 - k) * 2 ^ (k + 1) = N21 := by
        rw [← pow_add, show 20 - k + (k + 1) = 21 by omega]; rfl
      rw [← hmul] at hlo_lt hhi_lt ⊢
      exact laneVal_add_pair_lt (2 ^ (k + 1)) (2 ^ (20 - k)) loC hiC hlo_lt hhi_lt hnoC
    have hw'_lt : w' < 2 ^ N21 := by
      have hmul : 2 ^ (20 - k) * 2 ^ (k + 1) = N21 := by
        rw [← pow_add, show 20 - k + (k + 1) = 21 by omega]; rfl
      have h1 : loW + hiW < 2 ^ N21 := by
        rw [← hmul]
        exact laneVal_add_pair_lt (2 ^ (k + 1)) (2 ^ (20 - k)) loW hiW
          (by rw [hmul]; exact land_evenMask_lt htm hk20)
          (by rw [hmul]; exact land_evenMask_lt htm hk20) hnoW1
      rw [← hmul] at h1 hsh_lt ⊢
      exact laneVal_add_pair_lt (2 ^ (k + 1)) (2 ^ (20 - k))
        (loW + hiW) (Nat.shiftLeft hiC k) h1 hsh_lt hnoW2
    have hsum_pair : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.range (2 ^ (20 - k)), (f (2 * i) + f (2 * i + 1)) =
          ∑ j ∈ Finset.range (2 ^ (21 - k)), f j := by
      intro f
      rw [hnum_eq]
      clear hsumC hsumW hnoC hnoW1 hnoW2 hc'_lane hw'_lane hc'_lt hw'_lt
      induction (2 ^ (20 - k)) with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    simp only [swarPairAux, swarPairStep]
    refine ih (k + 1) c' w' (by simp at hlen; omega) (by omega) ?_ hc'_lt hw'_lt ?_ ?_ ?_ ?_
    · intro i hi
      have hthis := hms (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hthis
      refine ⟨?_, ?_, ?_⟩
      · rw [hthis.1]; omega
      · rw [hthis.2.1]; congr 1; omega
      · rw [show k + 1 + i = k + (i + 1) by omega]; exact hthis.2.2
    · intro i hi
      have hi' : i < 2 ^ (20 - k) := by rwa [show 21 - (k + 1) = 20 - k by omega] at hi
      rw [hc'_lane i hi', h2s]
      have h1 := hbc (2 * i) (by omega)
      have h2 := hbc (2 * i + 1) (by omega)
      omega
    · intro i hi
      have hi' : i < 2 ^ (20 - k) := by rwa [show 21 - (k + 1) = 20 - k by omega] at hi
      rw [hw'_lane i hi', h2s]
      have h1 := hbw (2 * i) (by omega)
      have h2 := hbw (2 * i + 1) (by omega)
      have h3 := hbc (2 * i + 1) (by omega)
      have h3' : s * laneVal c s (2 * i + 1) ≤ s * s := Nat.mul_le_mul_left s h3
      have hhalf : s * (s - 1) / 2 + s * (s - 1) / 2 = s * (s - 1) := by
        have heven : 2 ∣ s * (s - 1) := (Nat.even_mul_pred_self s).two_dvd
        omega
      have hsum_eq : s * (s - 1) + s * s = s * (2 * s - 1) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hR : 2 * s * (2 * s - 1) / 2 = s * (2 * s - 1) := by
        rw [show 2 * s * (2 * s - 1) = s * (2 * s - 1) * 2 by ring]
        exact Nat.mul_div_left _ (by norm_num : 0 < 2)
      rw [hR]
      omega
    · rw [show 21 - (k + 1) = 20 - k by omega]
      calc ∑ i ∈ Finset.range (2 ^ (20 - k)), laneVal c' (2 ^ (k + 1)) i
          = ∑ i ∈ Finset.range (2 ^ (20 - k)), (laneVal c s (2 * i) + laneVal c s (2 * i + 1)) :=
            Finset.sum_congr rfl (fun i hi => hc'_lane i (Finset.mem_range.mp hi))
        _ = ∑ j ∈ Finset.range (2 ^ (21 - k)), laneVal c s j := hsum_pair _
        _ = ∑ j ∈ Finset.range N21, (x.testBit j).toNat := hsumC
    · rw [show 21 - (k + 1) = 20 - k by omega]
      calc ∑ i ∈ Finset.range (2 ^ (20 - k)),
              (laneVal w' (2 ^ (k + 1)) i + i * 2 ^ (k + 1) * laneVal c' (2 ^ (k + 1)) i)
          = ∑ i ∈ Finset.range (2 ^ (20 - k)),
              ((laneVal w s (2 * i) + (2 * i) * s * laneVal c s (2 * i)) +
               (laneVal w s (2 * i + 1) + (2 * i + 1) * s * laneVal c s (2 * i + 1))) :=
            Finset.sum_congr rfl (fun i hi => by
              rw [hw'_lane i (Finset.mem_range.mp hi), hc'_lane i (Finset.mem_range.mp hi), h2s]
              ring)
        _ = ∑ j ∈ Finset.range (2 ^ (21 - k)), (laneVal w s j + j * s * laneVal c s j) :=
            hsum_pair (fun j => laneVal w s j + j * s * laneVal c s j)
        _ = ∑ j ∈ Finset.range N21, if x.testBit j then j else 0 := hsumW

theorem swarPair21_eq (x : ℕ) (hx : x < 2 ^ N21) :
    swarPair21 x =
      (∑ j ∈ Finset.range N21, (x.testBit j).toNat,
       ∑ j ∈ Finset.range N21, if x.testBit j then j else 0) := by
  have hinit : IsEvenMask 20 (Nat.shiftLeft 1 1048576 - 1) := by
    constructor
    · intro j
      rw [shiftLeft_one_eq_pow, Nat.testBit_two_pow_sub_one]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        have hjlt : j < 2 ^ 20 := by norm_num at h ⊢; omega
        exact ⟨by unfold N21; omega, by rw [Nat.div_eq_of_lt hjlt]⟩
      · rintro ⟨hlt, hev⟩
        unfold N21 at hlt
        by_contra hge
        have : j / 2 ^ 20 = 1 := by norm_num at *; omega
        rw [this] at hev; omega
    · rw [shiftLeft_one_eq_pow]
      have hpow : (1048576 : ℕ) = N21 - 2 ^ 20 := by unfold N21; norm_num
      rw [hpow]
      exact Nat.sub_lt (Nat.two_pow_pos (N21 - 2 ^ 20)) Nat.one_pos
  have hgo : ∀ m₀ : ℕ, IsEvenMask 20 m₀ →
      swarPairAux (buildMasksDown 21 1048576 m₀ []) (x, 0) =
        (∑ j ∈ Finset.range N21, (x.testBit j).toNat,
         ∑ j ∈ Finset.range N21, if x.testBit j then j else 0) := by
    intro m₀ hm₀
    obtain ⟨pre, hpre_eq, hpre_len, hpre_spec⟩ :=
      buildMasksDown_append_spec 21 m₀ 1048576 [] (by decide) (by decide) (fun _ => by simpa using hm₀)
    simp only [List.append_nil] at hpre_eq
    rw [hpre_eq]
    refine swarPairAux_spec x hx pre 0 x 0 (by omega) (by omega) ?_ hx (Nat.two_pow_pos N21) ?_ ?_ ?_ ?_
    · intro i hi
      simpa using hpre_spec i hi
    · intro i _
      unfold laneVal
      rw [pow_zero, pow_one, mul_one]
      have hlt := Nat.mod_lt (x / 2 ^ i) (by norm_num : 0 < 2)
      omega
    · intro i _
      unfold laneVal
      rw [pow_zero, pow_one, mul_one]
      simp
    · rw [Nat.sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold laneVal
      rw [pow_zero, pow_one, mul_one]
      have hlt := Nat.mod_lt (x / 2 ^ i) (by norm_num : 0 < 2)
      have h01 : (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases h01 with h | h <;> rw [h] <;> simp
    · rw [Nat.sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold laneVal
      rw [pow_zero, pow_one, mul_one]
      have hlt := Nat.mod_lt (x / 2 ^ i) (by norm_num : 0 < 2)
      have h01 : (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases h01 with h | h <;> rw [h] <;> simp
  exact hgo (Nat.shiftLeft 1 1048576 - 1) hinit

/-- **Kernel-certified upper bound on `∑_{p ≤ 2^22, p prime} p`**:
every prime `≤ 2^22` is either `2` or an odd survivor of `survMask`, whose exact sum is
`612,219,909,155`. -/
private theorem sum_primes_from_fn (M : ℕ) (hM : M = N21) (f : ℕ → ℕ × ℕ) (s : ℕ)
    (hf : f s = (∑ j ∈ Finset.range M, (s.testBit j).toNat,
                 ∑ j ∈ Finset.range M, if s.testBit j then j else 0))
    (heq : 2 + 2 * (f s).2 + (f s).1 = 612219909155)
    (hprime : ∀ p : ℕ, p.Prime → p % 2 = 1 → p < 2 ^ 22 → s.testBit ((p - 1) / 2) = true) :
    ∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p ≤ 612219909155 := by
  have heq' : 2 + 2 * (∑ j ∈ Finset.range N21, if s.testBit j then j else 0) +
      (∑ j ∈ Finset.range N21, (s.testBit j).toNat) = 612219909155 := by
    rw [← hM]
    have h2 : (f s).1 = ∑ j ∈ Finset.range M, (s.testBit j).toNat := congrArg Prod.fst hf
    have h3 : (f s).2 = ∑ j ∈ Finset.range M, if s.testBit j then j else 0 := congrArg Prod.snd hf
    rw [← h2, ← h3]; exact heq
  have hsum_eq :
      ∑ j ∈ (Finset.range N21).filter (fun j => s.testBit j), (2 * j + 1) =
        2 * (∑ j ∈ Finset.range N21, if s.testBit j then j else 0) +
          ∑ j ∈ Finset.range N21, (s.testBit j).toNat := by
    have hgen : ∀ (t : Finset ℕ), ∑ j ∈ t.filter (fun j => s.testBit j), (2 * j + 1) =
        2 * (∑ j ∈ t, if s.testBit j then j else 0) + ∑ j ∈ t, (s.testBit j).toNat := fun t => by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by cases s.testBit j <;> simp
    exact hgen (Finset.range N21)
  have hsurv_sum :
      2 + ∑ j ∈ (Finset.range N21).filter (fun j => s.testBit j), (2 * j + 1) = 612219909155 := by
    rw [hsum_eq, ← Nat.add_assoc]; exact heq'
  set oddSurv := ((Finset.range N21).filter (fun j => s.testBit j)).image (fun j => 2 * j + 1)
  have hsub : (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime ⊆ insert 2 oddSurv := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨_, hple⟩, hpr⟩
    by_cases h2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    · apply Finset.mem_insert.mpr; right
      have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left h2
      have hlt : p < 2 ^ 22 := lt_of_le_of_ne hple fun hp_eq => by
        rw [hp_eq] at hodd; exact absurd hodd (by norm_num)
      exact Finset.mem_image.mpr ⟨(p - 1) / 2,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold N21; omega), hprime p hpr hodd hlt⟩,
        by omega⟩
  have hsum_le : ∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p ≤ ∑ p ∈ insert 2 oddSurv, p :=
    Finset.sum_le_sum_of_subset hsub
  have h2_not_mem : (2 : ℕ) ∉ oddSurv := by
    simp only [oddSurv, Finset.mem_image]; rintro ⟨j, _, hj⟩; omega
  rw [Finset.sum_insert h2_not_mem] at hsum_le
  have hsum_img : ∑ p ∈ oddSurv, p =
      ∑ j ∈ (Finset.range N21).filter (fun j => s.testBit j), (2 * j + 1) := by
    exact Finset.sum_image (fun a _ b _ hab => by omega)
  rw [hsum_img] at hsum_le
  exact le_trans hsum_le (le_of_eq hsurv_sum)

theorem sum_primes_le_two_pow_22_le :
    ∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p ≤ 612219909155 :=
  sum_primes_from_fn N21 rfl swarPair21 survMask (swarPair21_eq survMask survMask_lt) cert_sieve_sum_eq
    (fun _ hp ho hl => survMask_testBit_of_prime hp ho hl)


end AntPrimeWeil
