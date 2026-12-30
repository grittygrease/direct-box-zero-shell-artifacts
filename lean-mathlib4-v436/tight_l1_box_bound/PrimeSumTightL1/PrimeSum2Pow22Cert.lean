import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import PrimeSumTightL1.PrimeSumLeafData

/-!
# Unconditional `sumPrimesLe (2^22) ≤ 612219909155` & Base-Point Margin

Proves unconditionally in Lean 4.36.0's kernel (zero `native_decide`, zero `sorry`,
zero axioms, default `maxHeartbeats = 200000` and `maxRecDepth = 512`):
1. `sumPrimesLe_2pow22_le`: `sumPrimesLe (2^22) ≤ 612219909155` via the 247-prime
   composite-exclusion bound (`p ≤ 1567`) evaluated by a 293-node collapsed
   Meissel-Lehmer / Legendre recursion.
2. `cert_lt_env_sub_jump`:
   `(612219909155 : ℝ) < sumPrimesEnv (2^22) - 0.4 * (2^22)^2 / (Real.log (2^22))^3`.
3. `sumPrimesLe_2pow22_lt_env_sub_jump`: unconditional combination of (1) and (2).
4. `Dusart2018Thm42`: isolated minimal analytic hypothesis (`|θ(x) - x| ≤ 0.2 x / (ln x)²`
   for `x ≥ 3594641`), with corrected published citation notes for Dusart (2018) / (1999).
-/

namespace PrimeSumTightL1.PrimeSum2Pow22Cert

open Finset Real Chebyshev
open PrimeSumTightL1.LeafData

/-- Real-valued sum of primes `q ≤ N` (matching `ExplicitPNT.sumPrimesLe`). -/
noncomputable def sumPrimesLe (N : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (q : ℝ)

/-- Upper-bound envelope `U(x) = (x² / (2 ln x)) * (1 + 1 / ln x)`. -/
noncomputable def sumPrimesEnv (x : ℝ) : ℝ :=
  (x ^ 2 / (2 * Real.log x)) * (1 + 1 / Real.log x)

lemma sumPrimesLe_eq_natCast (N : ℕ) : sumPrimesLe N = (sumPrimesLeNat N : ℝ) := by
  unfold sumPrimesLe sumPrimesLeNat
  simp [Nat.cast_sum]

/-- Minimal analytic-number-theory hypothesis: Dusart (2018), Theorem 4.2 (`k = 2`),
(*Ramanujan J.* 45(1), 227–251, §4): `|θ(x) - x| ≤ 0.2 * x / (ln x)²` for `x ≥ 3594641`.
Citation corrections relative to legacy `Dusart2018Bounds` docstrings:
- `theta_abs_sub_log1` (`0.006788`, `x ≥ 10544111`): Dusart (1999), *Math. Comp.* 68, p. 414.
- `pi_upper_1` (`1 + 1.2762 / ln x`, `x > 1`): Dusart (2018), Corollary 5.2.
- `pi_lower_88789` (`1 + 1 / ln x + 2 / (ln x)²`, `x ≥ 88789`): Dusart (2018), Corollary 5.3. -/
structure Dusart2018Thm42 : Prop where
  theta_abs_sub_log2 : ∀ x : ℝ, 3594641 ≤ x →
    |θ x - x| ≤ (0.2 : ℝ) * x / (Real.log x) ^ 2

def phiSum (M n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m M)).sum id

lemma sumPrimesLeNat_add_one_le (ps : List ℕ) (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    sumPrimesLeNat N + 1 ≤ ps.sum + phiSum ps.prod N := by
  unfold sumPrimesLeNat phiSum
  set S := (Finset.Icc 2 N).filter Nat.Prime
  set A := S.filter (fun q => q ∈ ps)
  set B := S.filter (fun q => q ∉ ps)
  have hsplit : S.sum id = A.sum id + B.sum id := by
    simpa [A, B] using (Finset.sum_filter_add_sum_filter_not S (fun q => q ∈ ps) id).symm
  have hA_le : A.sum id ≤ ps.sum := by
    have hsub : A ⊆ ps.toFinset := fun q hq => List.mem_toFinset.mpr (mem_filter.mp hq).2
    calc A.sum id ≤ ps.toFinset.sum id := Finset.sum_le_sum_of_subset hsub
      _ = ps.sum := by rw [List.sum_toFinset _ hnd]; simp
  have hB_le : B.sum id + 1 ≤ ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m ps.prod)).sum id := by
    have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m ps.prod) := by simp [hN]
    have h1_not : (1 : ℕ) ∉ B := by
      intro h; have := (mem_filter.mp (mem_filter.mp h).1).1; simp at this
    have hsub : insert 1 B ⊆ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m ps.prod) := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hqB
      · exact h1_mem
      · have hqS := (mem_filter.mp hqB).1
        have hqnot : q ∉ ps := (mem_filter.mp hqB).2
        have hq_rng := (mem_filter.mp hqS).1
        have hq_pr := (mem_filter.mp hqS).2
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp at hq_rng; omega, (mem_Icc.mp hq_rng).2⟩, ?_⟩
        exact coprime_list_prod_right fun p hpm =>
          (Nat.coprime_primes hq_pr (hp p hpm)).mpr (fun heq => hqnot (heq ▸ hpm))
    calc B.sum id + 1 = (insert 1 B).sum id := by rw [Finset.sum_insert h1_not]; simp; omega
      _ ≤ ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m ps.prod)).sum id :=
          Finset.sum_le_sum_of_subset hsub
  omega

lemma phiSum_mul_prime {M p n : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p M) :
    phiSum (p * M) n + p * phiSum M (n / p) = phiSum M n := by
  unfold phiSum
  set T := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m M)
  have hsplit : (T.filter (fun m => ¬ p ∣ m)).sum id + (T.filter (fun m => p ∣ m)).sum id = T.sum id := by
    have h := Finset.sum_filter_add_sum_filter_not T (fun m => ¬ p ∣ m) id
    have hf : T.filter (fun m => ¬ ¬ p ∣ m) = T.filter (fun m => p ∣ m) := by ext m; simp
    rw [hf] at h; exact h
  have hleft : T.filter (fun m => ¬ p ∣ m) = (Finset.Icc 1 n).filter (fun m => Nat.Coprime m (p * M)) := by
    ext m; simp only [T, mem_filter, Nat.coprime_mul_iff_right]
    constructor
    · intro ⟨⟨hm, hcM⟩, hnd⟩; exact ⟨hm, (hp.coprime_iff_not_dvd.mpr hnd).symm, hcM⟩
    · intro ⟨hm, hcp, hcM⟩; exact ⟨⟨hm, hcM⟩, hp.coprime_iff_not_dvd.mp hcp.symm⟩
  have hright : (T.filter (fun m => p ∣ m)).sum id =
      p * ((Finset.Icc 1 (n / p)).filter (fun t => Nat.Coprime t M)).sum id := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun t _ => p * t) ?_ ?_ ?_ ?_).symm
    · intro t ht
      have ⟨htr, htM⟩ := mem_filter.mp ht
      have ⟨ht1, htn⟩ := mem_Icc.mp htr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith [hp.two_le], ?_⟩, hcop.mul_left htM⟩, dvd_mul_right p t⟩
      have hle := (Nat.le_div_iff_mul_le hp.pos).mp htn; linarith
    · intro t1 _ t2 _ heq; exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro m hm
      have hmT := (mem_filter.mp hm).1
      rcases (mem_filter.mp hm).2 with ⟨k, hk⟩
      have ⟨hm1, hmn⟩ := mem_Icc.mp (mem_filter.mp hmT).1
      have hmM := (mem_filter.mp hmT).2
      refine ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, hk.symm⟩
      · by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      · rw [hk] at hmM; exact (Nat.coprime_mul_iff_left.mp hmM).2
    · intro t _; simp
  rw [← hleft, ← hright, hsplit]

def cnt210List : List ℕ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 24, 24, 24, 24, 25, 25, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 34, 34, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 45, 45, 45, 45, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48]
def sum210List : List ℕ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12, 12, 25, 25, 25, 25, 42, 42, 61, 61, 61, 61, 84, 84, 84, 84, 84, 84, 113, 113, 144, 144, 144, 144, 144, 144, 181, 181, 181, 181, 222, 222, 265, 265, 265, 265, 312, 312, 312, 312, 312, 312, 365, 365, 365, 365, 365, 365, 424, 424, 485, 485, 485, 485, 485, 485, 552, 552, 552, 552, 623, 623, 696, 696, 696, 696, 696, 696, 775, 775, 775, 775, 858, 858, 858, 858, 858, 858, 947, 947, 947, 947, 947, 947, 947, 947, 1044, 1044, 1044, 1044, 1145, 1145, 1248, 1248, 1248, 1248, 1355, 1355, 1464, 1464, 1464, 1464, 1577, 1577, 1577, 1577, 1577, 1577, 1577, 1577, 1698, 1698, 1698, 1698, 1698, 1698, 1825, 1825, 1825, 1825, 1956, 1956, 1956, 1956, 1956, 1956, 2093, 2093, 2232, 2232, 2232, 2232, 2375, 2375, 2375, 2375, 2375, 2375, 2524, 2524, 2675, 2675, 2675, 2675, 2675, 2675, 2832, 2832, 2832, 2832, 2832, 2832, 2995, 2995, 2995, 2995, 3162, 3162, 3331, 3331, 3331, 3331, 3504, 3504, 3504, 3504, 3504, 3504, 3683, 3683, 3864, 3864, 3864, 3864, 3864, 3864, 4051, 4051, 4051, 4051, 4242, 4242, 4435, 4435, 4435, 4435, 4632, 4632, 4831, 4831, 4831, 4831, 4831, 4831, 4831, 4831, 4831, 4831, 5040]
def cnt210 (r : ℕ) : ℕ := cnt210List.getD r 0
def sum210 (r : ℕ) : ℕ := sum210List.getD r 0

def phiWheel210 (n : ℕ) : ℕ :=
  let q := n / 210
  let r := n % 210
  5040 * q * q + 210 * q * cnt210 r + sum210 r

def check210Aux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | len + 1, r, c, s =>
    let c' := if Nat.gcd r 210 == 1 then c + 1 else c
    let s' := if Nat.gcd r 210 == 1 then s + r else s
    (cnt210 r == c') && (sum210 r == s') && check210Aux len (r + 1) c' s'

lemma check210_0 : check210Aux 105 0 0 0 = true := by decide
lemma check210_1 : check210Aux 105 105 24 1248 = true := by decide

lemma check210Aux_sound (len r c s : ℕ)
    (hc : c = ((Finset.Icc 1 (r - 1)).filter (fun m => Nat.Coprime m 210)).card)
    (hs : s = ((Finset.Icc 1 (r - 1)).filter (fun m => Nat.Coprime m 210)).sum id)
    (hok : check210Aux len r c s = true) :
    ∀ k : ℕ, r ≤ k → k < r + len →
      cnt210 k = ((Finset.Icc 1 k).filter (fun m => Nat.Coprime m 210)).card ∧
      sum210 k = ((Finset.Icc 1 k).filter (fun m => Nat.Coprime m 210)).sum id := by
  induction len generalizing r c s with
  | zero => intro k h1 h2; omega
  | succ t ih =>
    simp only [check210Aux, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨hck, hsk⟩, htl⟩
    have hnot : r ∉ (Finset.Icc 1 (r - 1)).filter (fun m => Nat.Coprime m 210) := by
      intro hm
      have h12 := mem_Icc.mp (mem_filter.mp hm).1
      omega
    have hstep_pos (hr0 : r ≠ 0) (hcop : Nat.Coprime r 210) :
        (Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210) =
          insert r ((Finset.Icc 1 (r - 1)).filter (fun m => Nat.Coprime m 210)) := by
      ext m; simp only [mem_filter, mem_Icc, mem_insert]
      constructor
      · intro ⟨⟨h1, h2⟩, hm⟩
        by_cases heq : m = r
        · exact Or.inl heq
        · exact Or.inr ⟨⟨h1, by omega⟩, hm⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hm⟩)
        · exact ⟨⟨by omega, le_rfl⟩, hcop⟩
        · exact ⟨⟨h1, by omega⟩, hm⟩
    have hstep_neg (hr0 : r ≠ 0) (hcop : ¬ Nat.Coprime r 210) :
        (Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210) =
          (Finset.Icc 1 (r - 1)).filter (fun m => Nat.Coprime m 210) := by
      ext m; simp only [mem_filter, mem_Icc]
      constructor
      · intro ⟨⟨h1, h2⟩, hm⟩
        refine ⟨⟨h1, ?_⟩, hm⟩
        by_contra hgt
        have heq : m = r := by omega
        exact hcop (heq ▸ hm)
      · intro ⟨⟨h1, h2⟩, hm⟩; exact ⟨⟨h1, by omega⟩, hm⟩
    have hc_eq : (if (Nat.gcd r 210 == 1) then c + 1 else c) =
        ((Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210)).card := by
      by_cases hr0 : r = 0
      · subst hr0; simp [hc]
      · by_cases hcop : Nat.Coprime r 210
        · have hg : Nat.gcd r 210 = 1 := hcop
          rw [hstep_pos hr0 hcop, Finset.card_insert_of_notMem hnot, ← hc]; simp [hg]
        · have hg : Nat.gcd r 210 ≠ 1 := hcop
          rw [hstep_neg hr0 hcop, ← hc]; simp [hg]
    have hs_eq : (if (Nat.gcd r 210 == 1) then s + r else s) =
        ((Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210)).sum id := by
      by_cases hr0 : r = 0
      · subst hr0; simp [hs]
      · by_cases hcop : Nat.Coprime r 210
        · have hg : Nat.gcd r 210 = 1 := hcop
          rw [hstep_pos hr0 hcop, Finset.sum_insert hnot, ← hs]; simp [hg]; omega
        · have hg : Nat.gcd r 210 ≠ 1 := hcop
          rw [hstep_neg hr0 hcop, ← hs]; simp [hg]
    intro k h1 h2
    by_cases heq : k = r
    · subst heq
      have hck' : cnt210 k = (if (Nat.gcd k 210 == 1) then c + 1 else c) := by
        simpa [beq_iff_eq] using hck
      have hsk' : sum210 k = (if (Nat.gcd k 210 == 1) then s + k else s) := by
        simpa [beq_iff_eq] using hsk
      exact ⟨hck'.trans hc_eq, hsk'.trans hs_eq⟩
    · have hc' : (if (Nat.gcd r 210 == 1) then c + 1 else c) =
          ((Finset.Icc 1 (r + 1 - 1)).filter (fun m => Nat.Coprime m 210)).card := by
        rw [Nat.add_sub_cancel]; exact hc_eq
      have hs' : (if (Nat.gcd r 210 == 1) then s + r else s) =
          ((Finset.Icc 1 (r + 1 - 1)).filter (fun m => Nat.Coprime m 210)).sum id := by
        rw [Nat.add_sub_cancel]; exact hs_eq
      have htl' : check210Aux t (r + 1) (if (Nat.gcd r 210 == 1) then c + 1 else c)
          (if (Nat.gcd r 210 == 1) then s + r else s) = true := by
        simpa [beq_iff_eq] using htl
      exact ih (r + 1) _ _ hc' hs' htl' k (by omega) (by omega)

lemma wheel210_sound : ∀ r < 210,
    cnt210 r = ((Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210)).card ∧
    sum210 r = ((Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210)).sum id := by
  have h0 := check210Aux_sound 105 0 0 0 (by simp) (by simp) check210_0
  have h104 := h0 104 (by omega) (by omega)
  have hc104 : cnt210 104 = 24 := by decide
  have hs104 : sum210 104 = 1248 := by decide
  have h1 := check210Aux_sound 105 105 24 1248 (by rw [← hc104]; exact h104.1) (by rw [← hs104]; exact h104.2) check210_1
  intro r hr
  by_cases hlt : r < 105
  · exact h0 r (by omega) hlt
  · exact h1 r (by omega) (by omega)

lemma coprime_210_add_mul (t k : ℕ) : Nat.Coprime (210 * k + t) 210 ↔ Nat.Coprime t 210 := by
  rw [show 210 * k + t = t + 210 * k by omega, Nat.coprime_add_mul_left_left]

lemma phiSum_210_eq_wheel (n : ℕ) : phiSum 210 n = phiWheel210 n := by
  have hblock : ∀ k : ℕ, ((Finset.Icc (210 * k + 1) (210 * k + 210)).filter (fun m => Nat.Coprime m 210)).sum id =
      10080 * k + 5040 := by
    intro k
    have hbij : ((Finset.Icc (210 * k + 1) (210 * k + 210)).filter (fun m => Nat.Coprime m 210)).sum id =
        ((Finset.Icc 1 209).filter (fun m => Nat.Coprime m 210)).sum (fun r => 210 * k + r) := by
      refine (Finset.sum_bij (fun r _ => 210 * k + r) ?_ ?_ ?_ ?_).symm
      · intro r hr
        have ⟨hr1, hr2⟩ := mem_Icc.mp (mem_filter.mp hr).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (coprime_210_add_mul r k).mpr (mem_filter.mp hr).2⟩
      · intro r1 _ r2 _ heq; omega
      · intro m hm
        have ⟨hm1, hm2⟩ := mem_Icc.mp (mem_filter.mp hm).1
        have hmc := (mem_filter.mp hm).2
        have hne : m ≠ 210 * k + 210 := by
          intro heq; rw [heq] at hmc
          have h1 : Nat.gcd (210 * k + 210) 210 = 210 := Nat.gcd_eq_right ⟨k + 1, by ring⟩
          rw [Nat.Coprime] at hmc; omega
        refine ⟨m - 210 * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hrew : m = 210 * k + (m - 210 * k) := by omega
        rw [hrew] at hmc; exact (coprime_210_add_mul (m - 210 * k) k).mp hmc
      · intro r _; simp
    have hc209 : ((Finset.Icc 1 209).filter (fun m => Nat.Coprime m 210)).card = 48 := by
      rw [← (wheel210_sound 209 (by decide)).1]; decide
    have hs209 : ((Finset.Icc 1 209).filter (fun m => Nat.Coprime m 210)).sum id = 5040 := by
      rw [← (wheel210_sound 209 (by decide)).2]; decide
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hc209]
    change 48 * (210 * k) + ((Finset.Icc 1 209).filter (fun m => Nat.Coprime m 210)).sum id = _
    rw [hs209]; ring
  have hfull : ∀ q : ℕ, phiSum 210 (210 * q) = 5040 * q * q := by
    intro q
    induction q with
    | zero => simp [phiSum]
    | succ q ih =>
      unfold phiSum
      have hsplit : (Finset.Icc 1 (210 * (q + 1))).filter (fun m => Nat.Coprime m 210) =
          (Finset.Icc 1 (210 * q)).filter (fun m => Nat.Coprime m 210) ∪
          (Finset.Icc (210 * q + 1) (210 * q + 210)).filter (fun m => Nat.Coprime m 210) := by
        ext m; simp only [mem_filter, mem_Icc, mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (210 * q)).filter (fun m => Nat.Coprime m 210))
          ((Finset.Icc (210 * q + 1) (210 * q + 210)).filter (fun m => Nat.Coprime m 210)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_filter, mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      change phiSum 210 (210 * q) + _ = _
      rw [ih, hblock q]; ring
  unfold phiWheel210
  set q := n / 210; set r := n % 210
  have hqr : n = 210 * q + r := (Nat.div_add_mod n 210).symm
  have hr : r < 210 := Nat.mod_lt n (by decide)
  unfold phiSum
  have hsplit : (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 210) =
      (Finset.Icc 1 (210 * q)).filter (fun m => Nat.Coprime m 210) ∪
      (Finset.Icc (210 * q + 1) (210 * q + r)).filter (fun m => Nat.Coprime m 210) := by
    ext m; simp only [mem_filter, mem_Icc, mem_union]; omega
  have hdisj : Disjoint ((Finset.Icc 1 (210 * q)).filter (fun m => Nat.Coprime m 210))
      ((Finset.Icc (210 * q + 1) (210 * q + r)).filter (fun m => Nat.Coprime m 210)) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_filter, mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ((Finset.Icc (210 * q + 1) (210 * q + r)).filter (fun m => Nat.Coprime m 210)).sum id =
      210 * q * cnt210 r + sum210 r := by
    have hbij : ((Finset.Icc (210 * q + 1) (210 * q + r)).filter (fun m => Nat.Coprime m 210)).sum id =
        ((Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210)).sum (fun t => 210 * q + t) := by
      refine (Finset.sum_bij (fun t _ => 210 * q + t) ?_ ?_ ?_ ?_).symm
      · intro t ht
        have ⟨ht1, ht2⟩ := mem_Icc.mp (mem_filter.mp ht).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (coprime_210_add_mul t q).mpr (mem_filter.mp ht).2⟩
      · intro t1 _ t2 _ heq; omega
      · intro m hm
        have ⟨hm1, hm2⟩ := mem_Icc.mp (mem_filter.mp hm).1
        have hmc := (mem_filter.mp hm).2
        refine ⟨m - 210 * q, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hrew : m = 210 * q + (m - 210 * q) := by omega
        rw [hrew] at hmc; exact (coprime_210_add_mul (m - 210 * q) q).mp hmc
      · intro t _; simp
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← (wheel210_sound r hr).1]
    change cnt210 r * (210 * q) + ((Finset.Icc 1 r).filter (fun m => Nat.Coprime m 210)).sum id = _
    rw [← (wheel210_sound r hr).2]; ring
  change phiSum 210 (210 * q) + _ = _
  rw [hfull q, htail]; ring

def pChunk0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
def pChunk1 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
def pChunk2 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163]
def pChunk3 : List ℕ := [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567]
def p247List : List ℕ := pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3

lemma p247_len : p247List.length = 247 := by
  unfold p247List; simp only [List.length_append]
  have h0 : pChunk0.length = 64 := by decide
  have h1 : pChunk1.length = 64 := by decide
  have h2 : pChunk2.length = 64 := by decide
  have h3 : pChunk3.length = 55 := by decide
  rw [h0, h1, h2, h3]
lemma p247_sum : p247List.sum = 177376 := by
  unfold p247List; simp only [List.sum_append]
  have h0 : pChunk0.sum = 8893 := by decide
  have h1 : pChunk1.sum = 32848 := by decide
  have h2 : pChunk2.sum = 60260 := by decide
  have h3 : pChunk3.sum = 75375 := by decide
  rw [h0, h1, h2, h3]

lemma p247_sorted : p247List.Pairwise (· < ·) := by
  have hs0 : pChunk0.Pairwise (· < ·) := by decide
  have hle0 : ∀ x ∈ pChunk0, x ≤ 311 := by
    have h : pChunk0.all (fun x => decide (x ≤ 311)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hge0 : ∀ x ∈ pChunk0, 2 ≤ x := by
    have h : pChunk0.all (fun x => decide (2 ≤ x)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hs1 : pChunk1.Pairwise (· < ·) := by decide
  have hle1 : ∀ x ∈ pChunk1, x ≤ 719 := by
    have h : pChunk1.all (fun x => decide (x ≤ 719)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hge1 : ∀ x ∈ pChunk1, 313 ≤ x := by
    have h : pChunk1.all (fun x => decide (313 ≤ x)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hs2 : pChunk2.Pairwise (· < ·) := by decide
  have hle2 : ∀ x ∈ pChunk2, x ≤ 1163 := by
    have h : pChunk2.all (fun x => decide (x ≤ 1163)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hge2 : ∀ x ∈ pChunk2, 727 ≤ x := by
    have h : pChunk2.all (fun x => decide (727 ≤ x)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hs3 : pChunk3.Pairwise (· < ·) := by decide
  have hle3 : ∀ x ∈ pChunk3, x ≤ 1567 := by
    have h : pChunk3.all (fun x => decide (x ≤ 1567)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hge3 : ∀ x ∈ pChunk3, 1171 ≤ x := by
    have h : pChunk3.all (fun x => decide (1171 ≤ x)) = true := by decide
    intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hbound : ∀ (a b : List ℕ), a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ x ∈ a, ∀ y ∈ b, x < y) → (a ++ b).Pairwise (· < ·) := fun a b ha hb hab => List.pairwise_append.mpr ⟨ha, hb, hab⟩
  unfold p247List
  refine hbound _ _ (hbound _ _ (hbound _ _ hs0 hs1 ?_) hs2 ?_) hs3 ?_
  · intro x hx y hy; have := hle0 x hx; have := hge1 y hy; omega
  · intro x hx y hy; simp only [List.mem_append] at hx; have h2 := hge2 y hy
    rcases hx with h | h
    · have := hle0 x h; omega
    · have := hle1 x h; omega
  · intro x hx y hy; simp only [List.mem_append] at hx; have h3 := hge3 y hy
    rcases hx with (h | h) | h
    · have := hle0 x h; omega
    · have := hle1 x h; omega
    · have := hle2 x h; omega

lemma p247_nodup : p247List.Nodup := p247_sorted.imp (fun h => ne_of_lt h)

lemma p247_all_prime : ∀ p ∈ p247List, p.Prime := by
  have hp0 : pChunk0.all (fun p => (primes13.contains p) || ((43 ≤ p) && (p ≤ 1840) && (Nat.gcd p P13 == 1))) = true := by decide
  have hp1 : pChunk1.all (fun p => (primes13.contains p) || ((43 ≤ p) && (p ≤ 1840) && (Nat.gcd p P13 == 1))) = true := by decide
  have hp2 : pChunk2.all (fun p => (primes13.contains p) || ((43 ≤ p) && (p ≤ 1840) && (Nat.gcd p P13 == 1))) = true := by decide
  have hp3 : pChunk3.all (fun p => (primes13.contains p) || ((43 ≤ p) && (p ≤ 1840) && (Nat.gcd p P13 == 1))) = true := by decide
  intro p hp; unfold p247List at hp
  have hok : (primes13.contains p) || ((43 ≤ p) && (p ≤ 1840) && (Nat.gcd p P13 == 1)) = true := by
    simp only [List.mem_append] at hp
    rcases hp with ((h|h)|h)|h
    · exact List.all_eq_true.mp hp0 p h
    · exact List.all_eq_true.mp hp1 p h
    · exact List.all_eq_true.mp hp2 p h
    · exact List.all_eq_true.mp hp3 p h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with h1 | ⟨⟨hlo, hhi⟩, hg⟩
  · exact primes13_prime p h1
  · exact prime_of_coprime_P13 hlo hhi hg

def checkCompChunk (p : List ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (p.contains lo || (Nat.gcd lo P13 != 1)) && checkCompChunk p (lo + 1) len

lemma checkCompChunk_sound (p : List ℕ) (lo len : ℕ) (h : checkCompChunk p lo len = true) :
    ∀ q : ℕ, lo ≤ q → q < lo + len → q ∈ p ∨ Nat.gcd q P13 ≠ 1 := by
  induction len generalizing lo with
  | zero => intro q h1 h2; omega
  | succ k ih =>
    simp only [checkCompChunk, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at h
    intro q h1 h2
    by_cases heq : q = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 q (by omega) (by omega)

private lemma compChk_0 : checkCompChunk (pChunk0) 43 50 = true := by decide
private lemma compChk_1 : checkCompChunk (pChunk0) 93 50 = true := by decide
private lemma compChk_2 : checkCompChunk (pChunk0) 143 50 = true := by decide
private lemma compChk_3 : checkCompChunk (pChunk0) 193 50 = true := by decide
private lemma compChk_4 : checkCompChunk (pChunk0) 243 50 = true := by decide
private lemma compChk_5 : checkCompChunk (pChunk0 ++ pChunk1) 293 50 = true := by decide
private lemma compChk_6 : checkCompChunk (pChunk1) 343 50 = true := by decide
private lemma compChk_7 : checkCompChunk (pChunk1) 393 50 = true := by decide
private lemma compChk_8 : checkCompChunk (pChunk1) 443 50 = true := by decide
private lemma compChk_9 : checkCompChunk (pChunk1) 493 50 = true := by decide
private lemma compChk_10 : checkCompChunk (pChunk1) 543 50 = true := by decide
private lemma compChk_11 : checkCompChunk (pChunk1) 593 50 = true := by decide
private lemma compChk_12 : checkCompChunk (pChunk1) 643 50 = true := by decide
private lemma compChk_13 : checkCompChunk (pChunk1 ++ pChunk2) 693 50 = true := by decide
private lemma compChk_14 : checkCompChunk (pChunk2) 743 50 = true := by decide
private lemma compChk_15 : checkCompChunk (pChunk2) 793 50 = true := by decide
private lemma compChk_16 : checkCompChunk (pChunk2) 843 50 = true := by decide
private lemma compChk_17 : checkCompChunk (pChunk2) 893 50 = true := by decide
private lemma compChk_18 : checkCompChunk (pChunk2) 943 50 = true := by decide
private lemma compChk_19 : checkCompChunk (pChunk2) 993 50 = true := by decide
private lemma compChk_20 : checkCompChunk (pChunk2) 1043 50 = true := by decide
private lemma compChk_21 : checkCompChunk (pChunk2) 1093 50 = true := by decide
private lemma compChk_22 : checkCompChunk (pChunk2 ++ pChunk3) 1143 50 = true := by decide
private lemma compChk_23 : checkCompChunk (pChunk3) 1193 50 = true := by decide
private lemma compChk_24 : checkCompChunk (pChunk3) 1243 50 = true := by decide
private lemma compChk_25 : checkCompChunk (pChunk3) 1293 50 = true := by decide
private lemma compChk_26 : checkCompChunk (pChunk3) 1343 50 = true := by decide
private lemma compChk_27 : checkCompChunk (pChunk3) 1393 50 = true := by decide
private lemma compChk_28 : checkCompChunk (pChunk3) 1443 50 = true := by decide
private lemma compChk_29 : checkCompChunk (pChunk3) 1493 50 = true := by decide
private lemma compChk_30 : checkCompChunk (pChunk3) 1543 25 = true := by decide

lemma p247_mem_of_prime_le_1567 {q : ℕ} (hq : q.Prime) (hhi : q ≤ 1567) : q ∈ p247List := by
  by_cases h43 : q < 43
  · have hmem : q ∈ primes13 := by
      have h2 := hq.two_le; interval_cases q <;> first | decide | exact absurd hq (by decide)
    have hsub : primes13.all (fun x => pChunk0.contains x) = true := by decide
    have hm : q ∈ pChunk0 := by simpa [List.contains_iff_mem] using List.all_eq_true.mp hsub q hmem
    unfold p247List; simp [hm]
  · have hnot : Nat.gcd q P13 = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd q P13 := Nat.gcd_pos_of_pos_left P13 hq.pos
      exact not_prime_of_gcd_gt_one (fun p hp hd => by have := prime_factor_lt_43_of_dvd_P13 hp hd; omega) (by omega) hq
    by_cases hr0 : q < 93
    · rcases checkCompChunk_sound (pChunk0) 43 50 compChk_0 q (by omega) hr0 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr1 : q < 143
    · rcases checkCompChunk_sound (pChunk0) 93 50 compChk_1 q (by omega) hr1 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr2 : q < 193
    · rcases checkCompChunk_sound (pChunk0) 143 50 compChk_2 q (by omega) hr2 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr3 : q < 243
    · rcases checkCompChunk_sound (pChunk0) 193 50 compChk_3 q (by omega) hr3 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr4 : q < 293
    · rcases checkCompChunk_sound (pChunk0) 243 50 compChk_4 q (by omega) hr4 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr5 : q < 343
    · rcases checkCompChunk_sound (pChunk0 ++ pChunk1) 293 50 compChk_5 q (by omega) hr5 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr6 : q < 393
    · rcases checkCompChunk_sound (pChunk1) 343 50 compChk_6 q (by omega) hr6 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr7 : q < 443
    · rcases checkCompChunk_sound (pChunk1) 393 50 compChk_7 q (by omega) hr7 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr8 : q < 493
    · rcases checkCompChunk_sound (pChunk1) 443 50 compChk_8 q (by omega) hr8 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr9 : q < 543
    · rcases checkCompChunk_sound (pChunk1) 493 50 compChk_9 q (by omega) hr9 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr10 : q < 593
    · rcases checkCompChunk_sound (pChunk1) 543 50 compChk_10 q (by omega) hr10 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr11 : q < 643
    · rcases checkCompChunk_sound (pChunk1) 593 50 compChk_11 q (by omega) hr11 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr12 : q < 693
    · rcases checkCompChunk_sound (pChunk1) 643 50 compChk_12 q (by omega) hr12 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr13 : q < 743
    · rcases checkCompChunk_sound (pChunk1 ++ pChunk2) 693 50 compChk_13 q (by omega) hr13 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr14 : q < 793
    · rcases checkCompChunk_sound (pChunk2) 743 50 compChk_14 q (by omega) hr14 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr15 : q < 843
    · rcases checkCompChunk_sound (pChunk2) 793 50 compChk_15 q (by omega) hr15 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr16 : q < 893
    · rcases checkCompChunk_sound (pChunk2) 843 50 compChk_16 q (by omega) hr16 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr17 : q < 943
    · rcases checkCompChunk_sound (pChunk2) 893 50 compChk_17 q (by omega) hr17 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr18 : q < 993
    · rcases checkCompChunk_sound (pChunk2) 943 50 compChk_18 q (by omega) hr18 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr19 : q < 1043
    · rcases checkCompChunk_sound (pChunk2) 993 50 compChk_19 q (by omega) hr19 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr20 : q < 1093
    · rcases checkCompChunk_sound (pChunk2) 1043 50 compChk_20 q (by omega) hr20 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr21 : q < 1143
    · rcases checkCompChunk_sound (pChunk2) 1093 50 compChk_21 q (by omega) hr21 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr22 : q < 1193
    · rcases checkCompChunk_sound (pChunk2 ++ pChunk3) 1143 50 compChk_22 q (by omega) hr22 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr23 : q < 1243
    · rcases checkCompChunk_sound (pChunk3) 1193 50 compChk_23 q (by omega) hr23 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr24 : q < 1293
    · rcases checkCompChunk_sound (pChunk3) 1243 50 compChk_24 q (by omega) hr24 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr25 : q < 1343
    · rcases checkCompChunk_sound (pChunk3) 1293 50 compChk_25 q (by omega) hr25 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr26 : q < 1393
    · rcases checkCompChunk_sound (pChunk3) 1343 50 compChk_26 q (by omega) hr26 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr27 : q < 1443
    · rcases checkCompChunk_sound (pChunk3) 1393 50 compChk_27 q (by omega) hr27 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr28 : q < 1493
    · rcases checkCompChunk_sound (pChunk3) 1443 50 compChk_28 q (by omega) hr28 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr29 : q < 1543
    · rcases checkCompChunk_sound (pChunk3) 1493 50 compChk_29 q (by omega) hr29 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    by_cases hr30 : q < 1568
    · rcases checkCompChunk_sound (pChunk3) 1543 25 compChk_30 q (by omega) hr30 with hm | hbad
      · unfold p247List; simp only [List.mem_append] at hm ⊢; tauto
      · exact absurd hnot hbad
    · omega

lemma p247_complete_lt : ∀ k : ℕ, k < 247 → ∀ q : ℕ, q.Prime → q < p247List.getD k 0 → q ∈ p247List.take k := by
  have hmax : ∀ k < 247, p247List.getD k 0 ≤ 1567 := by
    have hm0 : pChunk0.all (fun x => decide (x ≤ 1567)) = true := by decide
    have hm1 : pChunk1.all (fun x => decide (x ≤ 1567)) = true := by decide
    have hm2 : pChunk2.all (fun x => decide (x ≤ 1567)) = true := by decide
    have hm3 : pChunk3.all (fun x => decide (x ≤ 1567)) = true := by decide
    intro k hk; have hlen : k < p247List.length := by rw [p247_len]; exact hk
    rw [List.getD_eq_getElem _ _ hlen]
    have hmem : p247List[k] ∈ p247List := List.getElem_mem hlen
    unfold p247List at hmem; simp only [List.mem_append] at hmem
    rcases hmem with ((h|h)|h)|h
    · exact of_decide_eq_true (List.all_eq_true.mp hm0 _ h)
    · exact of_decide_eq_true (List.all_eq_true.mp hm1 _ h)
    · exact of_decide_eq_true (List.all_eq_true.mp hm2 _ h)
    · exact of_decide_eq_true (List.all_eq_true.mp hm3 _ h)
  intro k hk q hq hlt
  have hmem := p247_mem_of_prime_le_1567 hq (by have := hmax k hk; omega)
  rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
  have hik : i < k := by
    by_contra hge; push Not at hge
    have hklen : k < p247List.length := by rw [p247_len]; exact hk
    rw [List.getD_eq_getElem _ _ hklen] at hlt
    rcases eq_or_lt_of_le hge with rfl | hlt'
    · omega
    · exact absurd hlt (not_lt_of_gt ((List.pairwise_iff_getElem.mp p247_sorted) k i hklen hi hlt'))
  exact List.mem_take_iff_getElem.mpr ⟨i, by rw [Nat.min_eq_left (by rw [p247_len]; omega)]; exact hik, rfl⟩

def pProd (k : ℕ) : ℕ := (p247List.take k).prod

lemma pProd_4 : pProd 4 = 210 := by
  unfold pProd p247List
  have hl0 : 4 ≤ pChunk0.length := by decide
  have ht : pChunk0.take 4 = [2, 3, 5, 7] := by decide
  rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length hl0, ht]; decide

lemma pProd_succ {k : ℕ} (hk : k < 247) :
    pProd (k + 1) = p247List.getD k 0 * pProd k := by
  unfold pProd
  have hlen : k < p247List.length := by rw [p247_len]; exact hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.prod_append, List.prod_singleton, mul_comm]
  rw [List.getD_eq_getElem _ _ hlen]

lemma coprime_p_pProd {k : ℕ} (hk : k < 247) :
    Nat.Coprime (p247List.getD k 0) (pProd k) := by
  unfold pProd
  have hlen : k < p247List.length := by rw [p247_len]; exact hk
  rw [List.getD_eq_getElem _ _ hlen]
  refine coprime_list_prod_right fun q hq => ?_
  have hp1 : p247List[k].Prime := p247_all_prime _ (List.getElem_mem hlen)
  have hp2 : q.Prime := p247_all_prime _ (List.mem_of_mem_take hq)
  refine (Nat.coprime_primes hp1 hp2).mpr fun heq => ?_
  rcases List.mem_take_iff_getElem.mp hq with ⟨i, hi, rfl⟩
  have hik : i < k := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  exact (ne_of_gt ((List.pairwise_iff_getElem.mp p247_sorted) i k (by omega) hlen hik)) heq

lemma phiSum_eq_one_of_lt {k n : ℕ} (hk : k < 247) (hn1 : 1 ≤ n) (hlt : n < p247List.getD k 0) :
    phiSum (pProd k) n = 1 := by
  unfold phiSum
  have hset : (Finset.Icc 1 n).filter (fun m => Nat.Coprime m (pProd k)) = {1} := by
    ext m; simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · intro ⟨⟨hm1, hmn⟩, hcop⟩
      by_contra hne
      set d := m.minFac
      have hd_pr : d.Prime := Nat.minFac_prime (by omega)
      have hd_le : d ≤ m := Nat.minFac_le (by omega)
      have hd_mem : d ∈ p247List.take k := p247_complete_lt k hk d hd_pr (by omega)
      have hd_g : d ∣ Nat.gcd m (pProd k) := Nat.dvd_gcd (Nat.minFac_dvd m) (List.dvd_prod hd_mem)
      rw [Nat.Coprime] at hcop; rw [hcop] at hd_g; exact hd_pr.not_dvd_one hd_g
    · rintro rfl; exact ⟨⟨le_rfl, hn1⟩, Nat.coprime_one_left _⟩
  rw [hset]; simp

lemma phiSum_ge_prime_diff {k n : ℕ} (hk1 : 1 ≤ k) (hk : k < 247)
    (hn : p247List.getD (k - 1) 0 ≤ n) :
    1 + (sumPrimesLeNat n - sumPrimesLeNat (p247List.getD (k - 1) 0)) ≤ phiSum (pProd k) n := by
  set pk1 := p247List.getD (k - 1) 0
  have hlen1 : k - 1 < p247List.length := by rw [p247_len]; omega
  have hpk1_pr : pk1.Prime := by
    dsimp only [pk1]; rw [List.getD_eq_getElem _ _ hlen1]; exact p247_all_prime _ (List.getElem_mem hlen1)
  have hsub_eq : sumPrimesLeNat n - sumPrimesLeNat pk1 = sumPrimesIoc pk1 n := by
    rw [sumPrimesLeNat_eq_add_Ioc hpk1_pr.pos hn, Nat.add_sub_cancel_left]
  rw [hsub_eq]; unfold phiSum sumPrimesIoc
  have h1_not : (1 : ℕ) ∉ (Finset.Ioc pk1 n).filter Nat.Prime := by
    intro h; have := (mem_Ioc.mp (mem_filter.mp h).1).1; have := hpk1_pr.two_le; omega
  have hsub : insert 1 ((Finset.Ioc pk1 n).filter Nat.Prime) ⊆
      (Finset.Icc 1 n).filter (fun m => Nat.Coprime m (pProd k)) := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hqp
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_trans hpk1_pr.pos hn⟩, Nat.coprime_one_left _⟩
    · have ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hqp).1
      have hqpr := (mem_filter.mp hqp).2
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hhi⟩, coprime_list_prod_right fun p hp => ?_⟩
      rcases List.mem_take_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      have hik : i ≤ k - 1 := by have := lt_of_lt_of_le hi (Nat.min_le_left _ _); omega
      have hple : p247List[i] ≤ pk1 := by
        dsimp only [pk1]; rw [List.getD_eq_getElem _ _ hlen1]
        rcases eq_or_lt_of_le hik with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp p247_sorted) i (k - 1) (by omega) hlen1 hlt)
      have hppr : p247List[i].Prime := p247_all_prime _ (List.getElem_mem (by omega))
      exact (Nat.coprime_primes hqpr hppr).mpr (by omega)
  have hcard := Finset.sum_le_sum_of_subset (f := id) hsub
  rw [Finset.sum_insert h1_not] at hcard
  simp at hcard; exact hcard

lemma phiSum_le_prime_diff {k n : ℕ} (hk1 : 1 ≤ k) (hk : k < 247)
    (hn : p247List.getD (k - 1) 0 ≤ n) (hsq : n < p247List.getD k 0 * p247List.getD k 0) :
    phiSum (pProd k) n ≤ 1 + (sumPrimesLeNat n - sumPrimesLeNat (p247List.getD (k - 1) 0)) := by
  set pk1 := p247List.getD (k - 1) 0
  set pk := p247List.getD k 0
  have hlen1 : k - 1 < p247List.length := by rw [p247_len]; omega
  have hlen2 : k < p247List.length := by rw [p247_len]; exact hk
  have hpk1_pr : pk1.Prime := by
    dsimp only [pk1]; rw [List.getD_eq_getElem _ _ hlen1]; exact p247_all_prime _ (List.getElem_mem hlen1)
  have hsub_eq : sumPrimesLeNat n - sumPrimesLeNat pk1 = sumPrimesIoc pk1 n := by
    rw [sumPrimesLeNat_eq_add_Ioc hpk1_pr.pos hn, Nat.add_sub_cancel_left]
  rw [hsub_eq]; unfold phiSum sumPrimesIoc
  have h1_not : (1 : ℕ) ∉ (Finset.Ioc pk1 n).filter Nat.Prime := by
    intro h; have := (mem_Ioc.mp (mem_filter.mp h).1).1; have := hpk1_pr.two_le; omega
  have hsub : (Finset.Icc 1 n).filter (fun m => Nat.Coprime m (pProd k)) ⊆
      insert 1 ((Finset.Ioc pk1 n).filter Nat.Prime) := by
    intro m hm
    have ⟨hm1, hmn⟩ := mem_Icc.mp (mem_filter.mp hm).1
    have hcop := (mem_filter.mp hm).2
    by_cases h1 : m = 1
    · simp [h1]
    · have hm_ge_pk : pk ≤ m := by
        by_contra hlt; push Not at hlt
        set d := m.minFac
        have hd_pr : d.Prime := Nat.minFac_prime (by omega)
        have hd_lt : d < pk := lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt
        have hd_mem := p247_complete_lt k hk d hd_pr hd_lt
        have hd_g : d ∣ Nat.gcd m (pProd k) := Nat.dvd_gcd (Nat.minFac_dvd m) (List.dvd_prod hd_mem)
        rw [Nat.Coprime] at hcop; rw [hcop] at hd_g; exact hd_pr.not_dvd_one hd_g
      have hm_pr : m.Prime := by
        by_contra hnp
        set d := m.minFac
        have hd_pr : d.Prime := Nat.minFac_prime (by omega)
        have hd_sq : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
        have hd_lt : d < pk := by nlinarith
        have hd_mem := p247_complete_lt k hk d hd_pr hd_lt
        have hd_g : d ∣ Nat.gcd m (pProd k) := Nat.dvd_gcd (Nat.minFac_dvd m) (List.dvd_prod hd_mem)
        rw [Nat.Coprime] at hcop; rw [hcop] at hd_g; exact hd_pr.not_dvd_one hd_g
      have hpk1_lt : pk1 < pk := by
        dsimp only [pk1, pk]; rw [List.getD_eq_getElem _ _ hlen1, List.getD_eq_getElem _ _ hlen2]
        exact (List.pairwise_iff_getElem.mp p247_sorted) (k - 1) k hlen1 hlen2 (by omega)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hmn⟩, hm_pr⟩)
  have hcard := Finset.sum_le_sum_of_subset (f := id) hsub
  rw [Finset.sum_insert h1_not] at hcard
  simp at hcard; exact hcard

lemma phiSum_collapse {k n : ℕ} (hk4 : 4 ≤ k) (hk : k ≤ 247) :
    phiSum (pProd k) n + ∑ j ∈ Finset.Ico 4 k, p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0) =
      phiWheel210 n := by
  induction hlen : k - 4 generalizing k with
  | zero =>
    have hk_eq : k = 4 := by omega
    subst hk_eq; simp [pProd_4, phiSum_210_eq_wheel]
  | succ t ih =>
    have hk1 : k - 1 < 247 := by omega
    have hstep : phiSum (pProd k) n + p247List.getD (k - 1) 0 * phiSum (pProd (k - 1)) (n / p247List.getD (k - 1) 0) =
        phiSum (pProd (k - 1)) n := by
      have hk_rew : k = (k - 1) + 1 := by omega
      have hlen' : k - 1 < p247List.length := by rw [p247_len]; exact hk1
      have hp : (p247List.getD (k - 1) 0).Prime := by
        rw [List.getD_eq_getElem _ _ hlen']; exact p247_all_prime _ (List.getElem_mem hlen')
      rw [hk_rew, pProd_succ hk1]
      exact phiSum_mul_prime hp (coprime_p_pProd hk1)
    have hIco : Finset.Ico 4 k = insert (k - 1) (Finset.Ico 4 (k - 1)) := by ext j; simp; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hih := ih (k := k - 1) (by omega) (by omega) (by omega)
    calc phiSum (pProd k) n + (p247List.getD (k - 1) 0 * phiSum (pProd (k - 1)) (n / p247List.getD (k - 1) 0) +
            ∑ j ∈ Finset.Ico 4 (k - 1), p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0))
        = (phiSum (pProd k) n + p247List.getD (k - 1) 0 * phiSum (pProd (k - 1)) (n / p247List.getD (k - 1) 0)) +
            ∑ j ∈ Finset.Ico 4 (k - 1), p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0) := by ac_rfl
      _ = phiSum (pProd (k - 1)) n +
            ∑ j ∈ Finset.Ico 4 (k - 1), p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0) := by rw [hstep]
      _ = phiWheel210 n := hih

inductive NatMap where
  | empty
  | node (k v : ℕ) (l r : NatMap)

def NatMap.find? : NatMap → ℕ → Option ℕ
  | .empty, _ => none
  | .node k v l r, x => if x == k then some v else if x < k then l.find? x else r.find? x

def NatMap.allP (P : ℕ → ℕ → Prop) : NatMap → Prop
  | .empty => True
  | .node k v l r => P k v ∧ l.allP P ∧ r.allP P

lemma NatMap.allP_of_find? {P : ℕ → ℕ → Prop} {m : NatMap} (h : m.allP P) {x v : ℕ}
    (hf : m.find? x = some v) : P x v := by
  induction m with
  | empty => simp [NatMap.find?] at hf
  | node k w l r ihl ihr =>
    simp only [NatMap.allP] at h
    simp only [NatMap.find?] at hf
    by_cases hx : x = k
    · simp [hx] at hf; subst hx; subst hf; exact h.1
    · by_cases hlt : x < k
      · simp [hx, hlt] at hf; exact ihl h.2.1 hf
      · simp [hx, hlt] at hf; exact ihr h.2.2 hf

def buildBalPow : ℕ → List (ℕ × ℕ) → NatMap × List (ℕ × ℕ)
  | 0, xs => (.empty, xs)
  | d + 1, xs =>
    let (l, r1) := buildBalPow d xs
    match r1 with
    | [] => (l, [])
    | (k, v) :: r2 =>
      let (r, r3) := buildBalPow d r2
      (.node k v l r, r3)

lemma allP_buildBalPow {P : ℕ → ℕ → Prop} (d : ℕ) (xs : List (ℕ × ℕ))
    (hxs : ∀ p ∈ xs, P p.1 p.2) :
    (buildBalPow d xs).1.allP P ∧ ∀ p ∈ (buildBalPow d xs).2, P p.1 p.2 := by
  induction d generalizing xs with
  | zero => exact ⟨trivial, hxs⟩
  | succ d ih =>
    unfold buildBalPow
    have h1 := ih xs hxs
    cases eq1 : buildBalPow d xs with
    | mk l r1 =>
      rw [eq1] at h1
      cases r1 with
      | nil => exact ⟨h1.1, by simp⟩
      | cons hd r2 =>
        rcases hd with ⟨k, v⟩
        have hkv : P k v := h1.2 (k, v) List.mem_cons_self
        have hr2 : ∀ p ∈ r2, P p.1 p.2 := fun p hp => h1.2 p (List.mem_cons_of_mem _ hp)
        have h2 := ih r2 hr2
        cases eq2 : buildBalPow d r2 with
        | mk r r3 =>
          have hfst : (buildBalPow d r2).1 = r := by rw [eq2]
          have hsnd : (buildBalPow d r2).2 = r3 := by rw [eq2]
          rw [eq2] at h2
          exact ⟨⟨hkv, h1.1, hfst ▸ h2.1⟩, fun p hp => h2.2 p (hsnd ▸ hp)⟩

def small42Pairs : List (ℕ × ℕ) := [(1, 0), (2, 2), (3, 5), (4, 5), (5, 10), (6, 10), (7, 17), (8, 17), (9, 17), (10, 17), (11, 28), (12, 28), (13, 41), (14, 41), (15, 41), (16, 41), (17, 58), (18, 58), (19, 77), (20, 77), (21, 77), (22, 77), (23, 100), (24, 100), (25, 100), (26, 100), (27, 100), (28, 100), (29, 129), (30, 129), (31, 160), (32, 160), (33, 160), (34, 160), (35, 160), (36, 160), (37, 197), (38, 197), (39, 197), (40, 197), (41, 238), (42, 238)]

lemma small42Pairs_sound : ∀ p ∈ small42Pairs, p.2 = sumPrimesLeNat p.1 := by
  have hok : small42Pairs.all (fun p => p.2 == ((List.range (p.1 + 1)).filter (fun q => primes13.contains q)).sum) = true := by decide
  intro p hp
  have heq : p.2 = ((List.range (p.1 + 1)).filter (fun q => primes13.contains q)).sum := by
    simpa [beq_iff_eq] using List.all_eq_true.mp hok p hp
  have hp42 : p.1 ≤ 42 := by
    have hb : small42Pairs.all (fun x => decide (x.1 ≤ 42)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hb p hp)
  rw [heq]; unfold sumPrimesLeNat
  have hset : (Finset.Icc 2 p.1).filter Nat.Prime = ((List.range (p.1 + 1)).filter (fun q => primes13.contains q)).toFinset := by
    ext q; simp only [mem_filter, mem_Icc, List.mem_toFinset, List.mem_filter, List.mem_range, List.contains_iff_mem]
    constructor
    · intro ⟨⟨h2, hqp⟩, hq⟩
      refine ⟨by omega, ?_⟩
      have hq41 : q ≤ 41 := by
        by_contra hgt
        have hq42 : q = 42 := by omega
        subst hq42; exact absurd hq (by decide)
      interval_cases q <;> first | decide | exact absurd hq (by decide)
    · intro ⟨hqr, hqm⟩
      have hqpr := primes13_prime q hqm
      exact ⟨⟨hqpr.two_le, by omega⟩, hqpr⟩
  rw [hset, List.sum_toFinset _ ((List.nodup_range).filter _)]
  simp

def exactMap : NatMap := (buildBalPow 10 (small42Pairs ++ exactCutPairs)).1
lemma exactMap_sound : exactMap.allP (fun m s => s = sumPrimesLeNat m) := by
  refine (allP_buildBalPow 10 _ fun p hp => ?_).1
  simp only [List.mem_append] at hp
  rcases hp with h | h
  · exact small42Pairs_sound p h
  · exact exactCutPairs_sound p h

def lowerMap : NatMap := (buildBalPow 9 (lowerSegs.map fun s => (s.1, s.2.2))).1
lemma lowerMap_sound : lowerMap.allP (fun m s => s ≤ sumPrimesLeNat m) := by
  refine (allP_buildBalPow 9 _ fun p hp => ?_).1
  rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
  exact lowerSegs_sound s hs

def dagKey (n k : ℕ) (up : Bool) : ℕ := (n * 256 + k) * 2 + if up then 1 else 0

lemma dagKey_decode (n k : ℕ) (up : Bool) (hk : k < 256) :
    ((dagKey n k up % 2 == 1) = up) ∧ ((dagKey n k up / 2) / 256 = n) ∧ ((dagKey n k up / 2) % 256 = k) := by
  unfold dagKey; cases up <;> simp <;> omega

def dagSub_LLLL : NatMap := (NatMap.node 94730 1837661 (NatMap.node 90122 1653368 (NatMap.node 89098 1653480 (NatMap.node 87050 1564806 (NatMap.node 86538 1564857 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 89610 1653450 NatMap.empty NatMap.empty)) (NatMap.node 93706 1837647 (NatMap.node 93194 1837700 (NatMap.node 90634 1653422 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 94218 1837785 NatMap.empty NatMap.empty))) (NatMap.node 99850 2034376 (NatMap.node 97290 1837761 (NatMap.node 96266 1837686 (NatMap.node 95754 1837777 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 98314 1935523 NatMap.empty NatMap.empty)) (NatMap.node 100874 2135192 (NatMap.node 100362 2034282 NatMap.empty NatMap.empty) (NatMap.node 103434 2237005 NatMap.empty NatMap.empty))))
def dagSub_LLLR : NatMap := (NatMap.node 120842 2925145 (NatMap.node 113162 2458203 (NatMap.node 109066 2345151 (NatMap.node 108554 2345022 (NatMap.node 107018 2237032 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 109578 2345132 NatMap.empty NatMap.empty)) (NatMap.node 117258 2805890 (NatMap.node 116746 2688693 NatMap.empty NatMap.empty) (NatMap.node 118794 2805921 NatMap.empty NatMap.empty))) (NatMap.node 129546 3425852 (NatMap.node 122890 3047594 (NatMap.node 122378 3047574 (NatMap.node 121354 2925172 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 123914 3170891 NatMap.empty NatMap.empty)) (NatMap.node 132618 3557535 (NatMap.node 132106 3557449 NatMap.empty NatMap.empty) (NatMap.node 135178 3692134 NatMap.empty NatMap.empty))))
def dagSub_LLRL : NatMap := (NatMap.node 159242 5166718 (NatMap.node 146954 4399218 (NatMap.node 143882 4254255 (NatMap.node 142346 4110464 (NatMap.node 138762 3968570 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 144906 4399243 NatMap.empty NatMap.empty)) (NatMap.node 153610 4850221 (NatMap.node 152586 4697175 (NatMap.node 147980 4214315 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 154124 4364357 NatMap.empty NatMap.empty))) (NatMap.node 175114 5996600 (NatMap.node 164362 5489264 (NatMap.node 163850 5489252 (NatMap.node 161804 4841014 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 166922 5654599 NatMap.empty NatMap.empty)) (NatMap.node 179212 5867048 (NatMap.node 177164 5510687 NatMap.empty NatMap.empty) (NatMap.node 183306 6533665 NatMap.empty NatMap.empty))))
def dagSub_LLRR : NatMap := (NatMap.node 231434 10865694 (NatMap.node 211978 9088053 (NatMap.node 201738 8263748 (NatMap.node 194058 7668266 (NatMap.node 188940 6604309 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 206346 8878675 NatMap.empty NatMap.empty)) (NatMap.node 225802 10409026 (NatMap.node 214028 8202780 NatMap.empty NatMap.empty) (NatMap.node 228876 9750546 NatMap.empty NatMap.empty))) (NatMap.node 280074 15735323 (NatMap.node 247306 12303380 (NatMap.node 236554 11335731 (NatMap.node 234506 11099687 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 262154 13830181 NatMap.empty NatMap.empty)) (NatMap.node 299530 17756177 (NatMap.node 288780 15186443 NatMap.empty NatMap.empty) (NatMap.node 313354 19899929 NatMap.empty NatMap.empty))))
def dagSub_LRLL : NatMap := (NatMap.node 532499 43977999 (NatMap.node 496659 37790998 (NatMap.node 471571 34393890 (NatMap.node 422410 36090376 (NatMap.node 377866 28873226 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 490003 36803868 NatMap.empty NatMap.empty)) (NatMap.node 510986 52887044 (NatMap.node 505365 38385929 (NatMap.node 498197 37382416 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 528405 42011394 NatMap.empty NatMap.empty))) (NatMap.node 594449 57065761 (NatMap.node 565267 50038529 (NatMap.node 545301 45234939 (NatMap.node 540179 45053192 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 582675 52331258 NatMap.empty NatMap.empty)) (NatMap.node 618001 61307675 (NatMap.node 612885 55661300 NatMap.empty NatMap.empty) (NatMap.node 626193 63802133 NatMap.empty NatMap.empty))))
def dagSub_LRLR : NatMap := (NatMap.node 712721 81835264 (NatMap.node 678931 71981292 (NatMap.node 671249 74221326 (NatMap.node 654867 65985267 (NatMap.node 647189 61323493 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 672277 67927262 NatMap.empty NatMap.empty)) (NatMap.node 685589 70640854 (NatMap.node 681489 76252423 NatMap.empty NatMap.empty) (NatMap.node 691731 73343204 NatMap.empty NatMap.empty))) (NatMap.node 734231 76082354 (NatMap.node 719887 89641760 (NatMap.node 718867 78265053 (NatMap.node 713749 74148558 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 732691 81177301 NatMap.empty NatMap.empty)) (NatMap.node 748047 97745178 (NatMap.node 734737 86915833 NatMap.empty NatMap.empty) (NatMap.node 758287 99256596 NatMap.empty NatMap.empty))))
def dagSub_LRRL : NatMap := (NatMap.node 834581 105226940 (NatMap.node 817175 95450780 (NatMap.node 804365 121346847 (NatMap.node 794647 89817255 (NatMap.node 778261 89844933 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 813071 115739405 NatMap.empty NatMap.empty)) (NatMap.node 825873 112716018 (NatMap.node 824847 119837958 NatMap.empty NatMap.empty) (NatMap.node 832019 108581060 NatMap.empty NatMap.empty))) (NatMap.node 865815 107159185 (NatMap.node 856593 121131243 (NatMap.node 847373 134549267 (NatMap.node 836109 132025625 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 862735 130799359 NatMap.empty NatMap.empty)) (NatMap.node 876565 114655409 (NatMap.node 872465 125457123 NatMap.empty NatMap.empty) (NatMap.node 887321 110979195 NatMap.empty NatMap.empty))))
def dagSub_LRRR : NatMap := (NatMap.node 962577 153023180 (NatMap.node 924177 140717268 (NatMap.node 908301 155608844 (NatMap.node 906257 136141532 (NatMap.node 891923 124150971 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 921613 159262469 NatMap.empty NatMap.empty)) (NatMap.node 948757 132885670 (NatMap.node 936979 136024752 NatMap.empty NatMap.empty) (NatMap.node 951319 127933576 NatMap.empty NatMap.empty))) (NatMap.node 994317 186087159 (NatMap.node 983575 137578618 (NatMap.node 975381 141543067 (NatMap.node 964109 175314174 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 988185 135363693 NatMap.empty NatMap.empty)) (NatMap.node 1014291 158451877 (NatMap.node 999951 175561457 NatMap.empty NatMap.empty) (NatMap.node 1033749 158659728 NatMap.empty NatMap.empty))))
def dagSub_RLLL : NatMap := (NatMap.node 1108491 249446674 (NatMap.node 1062427 153085024 (NatMap.node 1052171 224594718 (NatMap.node 1049105 180224195 (NatMap.node 1042963 168734874 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1056271 196168418 NatMap.empty NatMap.empty)) (NatMap.node 1097231 213411547 (NatMap.node 1094679 170844268 (NatMap.node 1093643 241745688 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1104915 190225551 NatMap.empty NatMap.empty))) (NatMap.node 1135637 191224967 (NatMap.node 1118735 220065491 (NatMap.node 1117709 234688240 (NatMap.node 1114137 172153439 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1124881 205123258 NatMap.empty NatMap.empty)) (NatMap.node 1164815 238386891 (NatMap.node 1158669 250663657 NatMap.empty NatMap.empty) (NatMap.node 1174037 207434873 NatMap.empty NatMap.empty))))
def dagSub_RLLR : NatMap := (NatMap.node 1254931 248188535 (NatMap.node 1218073 204862032 (NatMap.node 1205771 295810308 (NatMap.node 1188363 285036299 (NatMap.node 1181713 230473391 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1213971 229667973 NatMap.empty NatMap.empty)) (NatMap.node 1234455 218691166 (NatMap.node 1226253 282869978 NatMap.empty NatMap.empty) (NatMap.node 1250317 294014674 NatMap.empty NatMap.empty))) (NatMap.node 1302029 318287049 (NatMap.node 1278993 271039652 (NatMap.node 1269775 285941954 (NatMap.node 1260555 322928893 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1300491 343429366 NatMap.empty NatMap.empty)) (NatMap.node 1314833 285293209 (NatMap.node 1306645 255943275 NatMap.empty NatMap.empty) (NatMap.node 1349655 258757710 NatMap.empty NatMap.empty))))
def dagSub_RLRL : NatMap := (NatMap.node 1530385 387561091 (NatMap.node 1430543 360382125 (NatMap.node 1415191 289183807 (NatMap.node 1396755 305430633 (NatMap.node 1393169 323294862 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1419277 378245312 NatMap.empty NatMap.empty)) (NatMap.node 1515019 466000615 (NatMap.node 1473557 326948956 (NatMap.node 1461771 431772911 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1521677 435608246 NatMap.empty NatMap.empty))) (NatMap.node 1591823 444914327 (NatMap.node 1575443 389926490 (NatMap.node 1548303 424465570 (NatMap.node 1543691 484368096 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1582097 415565429 NatMap.empty NatMap.empty)) (NatMap.node 1603595 520584408 (NatMap.node 1598989 477763755 NatMap.empty NatMap.empty) (NatMap.node 1610773 388569164 NatMap.empty NatMap.empty))))
def dagSub_RLRR : NatMap := (NatMap.node 1852431 606937729 (NatMap.node 1730061 562705056 (NatMap.node 1702923 588358343 (NatMap.node 1689621 424836157 (NatMap.node 1686543 498958477 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1721875 469182026 NatMap.empty NatMap.empty)) (NatMap.node 1778701 596063381 (NatMap.node 1761297 514231399 NatMap.empty NatMap.empty) (NatMap.node 1805843 511515195 NatMap.empty NatMap.empty))) (NatMap.node 1986577 656560216 (NatMap.node 1885197 665779340 (NatMap.node 1871893 531552304 (NatMap.node 1856011 700507326 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 1915407 650318963 NatMap.empty NatMap.empty)) (NatMap.node 2000915 631115822 (NatMap.node 1990155 804362420 NatMap.empty NatMap.empty) (NatMap.node 2070541 804219007 NatMap.empty NatMap.empty))))
def dagSub_RRLL : NatMap := (NatMap.node 2465291 1234428554 (NatMap.node 2276881 867556921 (NatMap.node 2170897 787517000 (NatMap.node 2140685 858981489 (NatMap.node 2132495 802170469 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 2262539 1035934366 NatMap.empty NatMap.empty)) (NatMap.node 2388499 907409442 (NatMap.node 2383373 1067100259 (NatMap.node 2326539 1095549587 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 2404367 1024437846 NatMap.empty NatMap.empty))) (NatMap.node 2756623 1339504183 (NatMap.node 2687501 1351030868 (NatMap.node 2628111 1218357318 (NatMap.node 2523153 1059375660 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 2707979 1488039549 NatMap.empty NatMap.empty)) (NatMap.node 2937357 1618189891 (NatMap.node 2799627 1587161711 NatMap.empty NatMap.empty) (NatMap.node 3011601 1521951776 NatMap.empty NatMap.empty))))
def dagSub_RRLR : NatMap := (NatMap.node 4028939 3289470002 (NatMap.node 3514379 2505243730 (NatMap.node 3219473 1740288022 (NatMap.node 3116555 1971545698 (NatMap.node 3080717 1777714228 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 3414029 2186840102 NatMap.empty NatMap.empty)) (NatMap.node 3841547 2994367041 (NatMap.node 3645967 2354531357 NatMap.empty NatMap.empty) (NatMap.node 3897359 2682899987 NatMap.empty NatMap.empty))) (NatMap.node 5328395 5764054552 (NatMap.node 4464139 4054001700 (NatMap.node 4355597 3554457616 (NatMap.node 4074509 3111804442 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 4913679 4260011532 NatMap.empty NatMap.empty)) (NatMap.node 5696011 6585441294 (NatMap.node 5492237 5657502217 NatMap.empty NatMap.empty) (NatMap.node 6648333 8287172613 NatMap.empty NatMap.empty))))
def dagSub_RRRL : NatMap := (NatMap.node 16909372 30099013372 (NatMap.node 14412356 21068146455 (NatMap.node 13678152 18881771811 (NatMap.node 9716747 19154196993 (NatMap.node 8693771 15325801987 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 14221382 20394903837 NatMap.empty NatMap.empty)) (NatMap.node 15674944 25211697418 (NatMap.node 15449154 24376840465 NatMap.empty NatMap.empty) (NatMap.node 16392766 27842688259 NatMap.empty NatMap.empty))) (NatMap.node 21261874 51182696151 (NatMap.node 20069942 44309189862 (NatMap.node 19701304 42131501806 (NatMap.node 19003962 38698085621 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 20849204 48435345631 NatMap.empty NatMap.empty)) (NatMap.node 24129070 68133388998 (NatMap.node 22138928 56526791375 NatMap.empty NatMap.empty) (NatMap.node 25872940 79819905213 NatMap.empty NatMap.empty))))
def dagSub_RRRR : NatMap := (NatMap.node 52377624 399599316032 (NatMap.node 36397600 176555778172 (NatMap.node 32051748 131774629522 (NatMap.node 30245926 115372036253 (NatMap.node 29417512 107218218152 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 35204642 162276562057 NatMap.empty NatMap.empty)) (NatMap.node 45690908 290429163105 (NatMap.node 40518174 223505665134 NatMap.empty NatMap.empty) (NatMap.node 49941018 354722614353 NatMap.empty NatMap.empty))) (NatMap.node 113025038 2252193866758 (NatMap.node 74051090 875757111831 (NatMap.node 69273620 739949225507 (NatMap.node 58039830 503236898353 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 93368848 1455794541581 NatMap.empty NatMap.empty)) (NatMap.node 165190666 5537383907328 (NatMap.node 126322188 2989067535362 NatMap.empty NatMap.empty) (NatMap.node 2147484143 313456502671652 NatMap.empty NatMap.empty))))
def dagTbl : NatMap := (NatMap.node 1036815 187797226 (NatMap.node 334858 22814735 (NatMap.node 136714 3692180 (NatMap.node 104458 2237111 dagSub_LLLL dagSub_LLLR) (NatMap.node 184842 6902357 dagSub_LLRL dagSub_LLRR)) (NatMap.node 763411 90162893 (NatMap.node 635413 60039405 dagSub_LRLL dagSub_LRLR) (NatMap.node 889871 138672376 dagSub_LRRL dagSub_LRRR))) (NatMap.node 2091019 888025769 (NatMap.node 1361423 325505208 (NatMap.node 1180173 261178593 dagSub_RLLL dagSub_RLLR) (NatMap.node 1635339 543262928 dagSub_RLRL dagSub_RLRR)) (NatMap.node 7181835 10468550151 (NatMap.node 3054607 1650375721 dagSub_RRLL dagSub_RRLR) (NatMap.node 27183146 89718423219 dagSub_RRRL dagSub_RRRR))))

/-- Term evaluation against static balanced `dagTbl`, enforcing strict topological order `cidx < maxIdx`. -/
def phiTermIdx (maxIdx n j : ℕ) (needUp : Bool) : Option ℕ :=
  let pj := p247List.getD j 0
  let q := n / pj
  if q = 0 then some 0
  else if q < pj then some pj
  else if q < pj * pj then
    let pj1 := p247List.getD (j - 1) 0
    match exactMap.find? pj1 with
    | none => none
    | some spj1 =>
      if needUp then
        match exactMap.find? q with
        | none => none
        | some sq => if spj1 ≤ sq then some (pj * (1 + (sq - spj1))) else none
      else
        let optSq := if q ≤ 1840 then exactMap.find? q else lowerMap.find? q
        match optSq with
        | none => none
        | some sq => if spj1 ≤ sq then some (pj * (1 + (sq - spj1))) else none
  else if j = 4 then some (pj * phiWheel210 q)
  else
    match dagTbl.find? (dagKey q j needUp) with
    | none => none
    | some packed =>
      if packed % 512 < maxIdx then some (pj * (packed / 512)) else none

/-- Tail-recursive range sum of `phiTermIdx` to stay well inside `maxRecDepth = 512`. -/
def sumTermsAcc (maxIdx n : ℕ) (needUp : Bool) : ℕ → ℕ → ℕ → Option ℕ
  | _, 0, acc => some acc
  | j, t + 1, acc =>
    match phiTermIdx maxIdx n j needUp with
    | none => none
    | some a => sumTermsAcc maxIdx n needUp (j + 1) t (acc + a)

def validNode (key packed : ℕ) : Bool :=
  let up := key % 2 == 1
  let nk := key / 2
  let n := nk / 256
  let k := nk % 256
  let v := packed / 512
  let idx := packed % 512
  (4 ≤ k) && (k ≤ 247) &&
  match sumTermsAcc idx n (!up) 4 (k - 4) 0 with
  | none => false
  | some sub => if up then phiWheel210 n ≤ v + sub else v + sub ≤ phiWheel210 n

def checkSubtree : NatMap → Bool
  | .empty => true
  | .node k v l r => validNode k v && checkSubtree l && checkSubtree r

lemma checkSubtree_sound {m : NatMap} (h : checkSubtree m = true) :
    m.allP (fun k v => validNode k v = true) := by
  induction m with
  | empty => trivial
  | node k v l r ihl ihr =>
    simp only [checkSubtree, Bool.and_eq_true] at h
    exact ⟨h.1.1, ihl h.1.2, ihr h.2⟩

private lemma chk_dagSub_LLLL : checkSubtree dagSub_LLLL = true := by decide
private lemma chk_dagSub_LLLR : checkSubtree dagSub_LLLR = true := by decide
private lemma chk_dagSub_LLRL : checkSubtree dagSub_LLRL = true := by decide
private lemma chk_dagSub_LLRR : checkSubtree dagSub_LLRR = true := by decide
private lemma chk_dagSub_LRLL : checkSubtree dagSub_LRLL = true := by decide
private lemma chk_dagSub_LRLR : checkSubtree dagSub_LRLR = true := by decide
private lemma chk_dagSub_LRRL : checkSubtree dagSub_LRRL = true := by decide
private lemma chk_dagSub_LRRR : checkSubtree dagSub_LRRR = true := by decide
private lemma chk_dagSub_RLLL : checkSubtree dagSub_RLLL = true := by decide
private lemma chk_dagSub_RLLR : checkSubtree dagSub_RLLR = true := by decide
private lemma chk_dagSub_RLRL : checkSubtree dagSub_RLRL = true := by decide
private lemma chk_dagSub_RLRR : checkSubtree dagSub_RLRR = true := by decide
private lemma chk_dagSub_RRLL : checkSubtree dagSub_RRLL = true := by decide
private lemma chk_dagSub_RRLR : checkSubtree dagSub_RRLR = true := by decide
private lemma chk_dagSub_RRRL : checkSubtree dagSub_RRRL = true := by decide
lemma sumTermsAcc_add {maxIdx n : ℕ} {needUp : Bool} {j a b acc m s : ℕ}
    (h1 : sumTermsAcc maxIdx n needUp j a acc = some m)
    (h2 : sumTermsAcc maxIdx n needUp (j + a) b m = some s) :
    sumTermsAcc maxIdx n needUp j (a + b) acc = some s := by
  induction a generalizing j acc with
  | zero => unfold sumTermsAcc at h1; cases h1; simpa using h2
  | succ t ih =>
    unfold sumTermsAcc at h1
    cases ht : phiTermIdx maxIdx n j needUp with
    | none => rw [ht] at h1; cases h1
    | some x =>
      rw [ht] at h1; dsimp only at h1
      rw [show t + 1 + b = (t + b) + 1 by omega]
      unfold sumTermsAcc; rw [ht]; dsimp only
      exact ih h1 (by rw [show j + 1 + t = j + (t + 1) by omega]; exact h2)

private lemma rootSeg0 : sumTermsAcc 292 4194304 false 4 61 0 = some 1159667769430 := by decide
private lemma rootSeg1 : sumTermsAcc 292 4194304 false 65 61 1159667769430 = some 1287176581536 := by decide
private lemma rootSeg2 : sumTermsAcc 292 4194304 false 126 61 1287176581536 = some 1357706133364 := by decide
private lemma rootSeg3 : sumTermsAcc 292 4194304 false 187 60 1357706133364 = some 1398315576484 := by decide

private lemma validNode_root : validNode 2147484143 313456502671652 = true := by
  have h1 := sumTermsAcc_add rootSeg0 rootSeg1
  have h2 := sumTermsAcc_add h1 rootSeg2
  have h3 := sumTermsAcc_add h2 rootSeg3
  have hsum : sumTermsAcc 292 4194304 false 4 243 0 = some 1398315576484 := h3
  have hw : phiWheel210 4194304 ≤ 612219731780 + 1398315576484 := by decide
  have hd1 : (2147484143 % 2 == 1) = true := by decide
  have hd2 : (2147484143 / 2) / 256 = 4194304 := by decide
  have hd3 : (2147484143 / 2) % 256 = 247 := by decide
  have hd4 : 313456502671652 / 512 = 612219731780 := by decide
  have hd5 : 313456502671652 % 512 = 292 := by decide
  unfold validNode
  dsimp only
  rw [hd1, hd2, hd3, hd4, hd5, show Bool.not true = false from rfl,
      show 247 - 4 = 243 by decide, hsum]
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by decide, by decide⟩, hw⟩

private lemma chk_dagSub_RRRR : dagSub_RRRR.allP (fun k v => validNode k v = true) := by
  have hL : checkSubtree (NatMap.node 36397600 176555778172 (NatMap.node 32051748 131774629522 (NatMap.node 30245926 115372036253 (NatMap.node 29417512 107218218152 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 35204642 162276562057 NatMap.empty NatMap.empty)) (NatMap.node 45690908 290429163105 (NatMap.node 40518174 223505665134 NatMap.empty NatMap.empty) (NatMap.node 49941018 354722614353 NatMap.empty NatMap.empty))) = true := by decide
  have hRL : checkSubtree (NatMap.node 74051090 875757111831 (NatMap.node 69273620 739949225507 (NatMap.node 58039830 503236898353 NatMap.empty NatMap.empty) NatMap.empty) (NatMap.node 93368848 1455794541581 NatMap.empty NatMap.empty)) = true := by decide
  have hRRL : checkSubtree (NatMap.node 126322188 2989067535362 NatMap.empty NatMap.empty) = true := by decide
  exact ⟨by decide, checkSubtree_sound hL, ⟨by decide, checkSubtree_sound hRL, ⟨by decide, checkSubtree_sound hRRL, ⟨validNode_root, trivial, trivial⟩⟩⟩⟩

lemma dagTbl_all_valid : dagTbl.allP (fun k v => validNode k v = true) :=
  ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, (checkSubtree_sound chk_dagSub_LLLL), (checkSubtree_sound chk_dagSub_LLLR)⟩, ⟨by decide, (checkSubtree_sound chk_dagSub_LLRL), (checkSubtree_sound chk_dagSub_LLRR)⟩⟩, ⟨by decide, ⟨by decide, (checkSubtree_sound chk_dagSub_LRLL), (checkSubtree_sound chk_dagSub_LRLR)⟩, ⟨by decide, (checkSubtree_sound chk_dagSub_LRRL), (checkSubtree_sound chk_dagSub_LRRR)⟩⟩⟩, ⟨by decide, ⟨by decide, ⟨by decide, (checkSubtree_sound chk_dagSub_RLLL), (checkSubtree_sound chk_dagSub_RLLR)⟩, ⟨by decide, (checkSubtree_sound chk_dagSub_RLRL), (checkSubtree_sound chk_dagSub_RLRR)⟩⟩, ⟨by decide, ⟨by decide, (checkSubtree_sound chk_dagSub_RRLL), (checkSubtree_sound chk_dagSub_RRLR)⟩, ⟨by decide, (checkSubtree_sound chk_dagSub_RRRL), chk_dagSub_RRRR⟩⟩⟩⟩

/-- Exact semantic invariant indexed by topological rank `idx < 512`. -/
def dagInv (idx : ℕ) : Prop :=
  ∀ key packed, dagTbl.find? key = some packed → packed % 512 = idx →
    let up := key % 2 == 1
    let nk := key / 2
    let n := nk / 256
    let k := nk % 256
    let v := packed / 512
    if up then phiSum (pProd k) n ≤ v else v ≤ phiSum (pProd k) n

lemma phiTermIdx_sound {maxIdx n j t : ℕ} {needUp : Bool}
    (hih : ∀ c < maxIdx, dagInv c)
    (hj4 : 4 ≤ j) (hj247 : j < 247) (hf : phiTermIdx maxIdx n j needUp = some t) :
    if needUp then p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0) ≤ t
    else t ≤ p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0) := by
  unfold phiTermIdx at hf
  dsimp only at hf
  generalize hpj_eq : p247List.getD j 0 = pj at hf ⊢
  generalize hq_eq : n / pj = q at hf ⊢
  by_cases hq0 : q = 0
  · rw [if_pos hq0] at hf; cases hf; cases needUp <;> simp [hq0, phiSum]
  · rw [if_neg hq0] at hf
    by_cases hqlt : q < pj
    · rw [if_pos hqlt] at hf; cases hf
      have h1 : phiSum (pProd j) q = 1 := phiSum_eq_one_of_lt hj247 (by omega) (by rwa [hpj_eq])
      cases needUp <;> simp only [↓reduceIte, Bool.false_eq_true, h1, mul_one, le_refl]
    · rw [if_neg hqlt] at hf
      by_cases hqsq : q < pj * pj
      · rw [if_pos hqsq] at hf
        set pj1 := p247List.getD (j - 1) 0
        have hpj1_lt : pj1 < pj := by
          have hl1 : j - 1 < p247List.length := by rw [p247_len]; omega
          have hl2 : j < p247List.length := by rw [p247_len]; omega
          rw [← hpj_eq]; dsimp only [pj1]; rw [List.getD_eq_getElem _ _ hl1, List.getD_eq_getElem _ _ hl2]
          exact (List.pairwise_iff_getElem.mp p247_sorted) (j - 1) j hl1 hl2 (by omega)
        have hpj1_le_q : pj1 ≤ q := by omega
        cases he1 : exactMap.find? pj1 with
        | none => rw [he1] at hf; cases hf
        | some spj1 =>
          have hspj1 : spj1 = sumPrimesLeNat pj1 := NatMap.allP_of_find? exactMap_sound he1
          rw [he1] at hf; dsimp only at hf
          cases needUp with
          | true =>
            simp only [↓reduceIte] at hf
            cases heq : exactMap.find? q with
            | none => rw [heq] at hf; cases hf
            | some sq =>
              have hsq : sq = sumPrimesLeNat q := NatMap.allP_of_find? exactMap_sound heq
              rw [heq] at hf; dsimp only at hf
              by_cases hle' : spj1 ≤ sq
              · simp only [hle', ↓reduceIte] at hf; cases hf
                have hle := phiSum_le_prime_diff (by omega) hj247 hpj1_le_q (by rwa [hpj_eq])
                rw [hspj1, hsq]; exact Nat.mul_le_mul_left pj hle
              · simp only [hle', ↓reduceIte] at hf; cases hf
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hf
            by_cases h1840 : q ≤ 1840
            · simp only [h1840, ↓reduceIte] at hf
              cases heq : exactMap.find? q with
              | none => rw [heq] at hf; cases hf
              | some sq =>
                have hsq : sq = sumPrimesLeNat q := NatMap.allP_of_find? exactMap_sound heq
                rw [heq] at hf; dsimp only at hf
                by_cases hle' : spj1 ≤ sq
                · simp only [hle', ↓reduceIte] at hf; cases hf
                  have hge := phiSum_ge_prime_diff (by omega) hj247 hpj1_le_q
                  rw [hspj1, hsq]; exact Nat.mul_le_mul_left pj hge
                · simp only [hle', ↓reduceIte] at hf; cases hf
            · simp only [h1840, ↓reduceIte] at hf
              cases heq : lowerMap.find? q with
              | none => rw [heq] at hf; cases hf
              | some sq =>
                have hsq : sq ≤ sumPrimesLeNat q := NatMap.allP_of_find? lowerMap_sound heq
                rw [heq] at hf; dsimp only at hf
                by_cases hle' : spj1 ≤ sq
                · simp only [hle', ↓reduceIte] at hf; cases hf
                  have hge := phiSum_ge_prime_diff (by omega) hj247 hpj1_le_q
                  have hsub_le : sq - spj1 ≤ sumPrimesLeNat q - sumPrimesLeNat pj1 := by omega
                  exact Nat.mul_le_mul_left pj (le_trans (Nat.add_le_add_left hsub_le 1) hge)
                · simp only [hle', ↓reduceIte] at hf; cases hf
      · rw [if_neg hqsq] at hf
        by_cases hj4eq : j = 4
        · rw [if_pos hj4eq] at hf; cases hf
          have h4 : phiSum (pProd 4) q = phiWheel210 q := by rw [pProd_4, phiSum_210_eq_wheel]
          subst hj4eq
          cases needUp <;> simp only [↓reduceIte, Bool.false_eq_true, h4, le_refl]
        · rw [if_neg hj4eq] at hf
          cases hft : dagTbl.find? (dagKey q j needUp) with
          | none => rw [hft] at hf; cases hf
          | some packed =>
            rw [hft] at hf; dsimp only at hf
            by_cases hlt : packed % 512 < maxIdx
            · rw [if_pos hlt] at hf; cases hf
              have hp := hih (packed % 512) hlt (dagKey q j needUp) packed hft rfl
              have ⟨hup, hn', hk'⟩ := dagKey_decode q j needUp (by omega)
              dsimp only at hp; rw [hup, hn', hk'] at hp
              cases needUp <;> simp at hp ⊢ <;> exact Nat.mul_le_mul_left pj hp
            · rw [if_neg hlt] at hf; cases hf

lemma sumTermsAcc_sound {maxIdx n start len acc s : ℕ} {needUp : Bool}
    (hih : ∀ c < maxIdx, dagInv c)
    (hs4 : 4 ≤ start) (hend : start + len ≤ 247)
    (hf : sumTermsAcc maxIdx n needUp start len acc = some s) :
    if needUp then acc + ∑ j ∈ Finset.Ico start (start + len), p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0) ≤ s
    else s ≤ acc + ∑ j ∈ Finset.Ico start (start + len), p247List.getD j 0 * phiSum (pProd j) (n / p247List.getD j 0) := by
  induction len generalizing start acc with
  | zero => unfold sumTermsAcc at hf; cases hf; cases needUp <;> simp
  | succ t ih =>
    unfold sumTermsAcc at hf
    cases h1 : phiTermIdx maxIdx n start needUp with
    | none => rw [h1] at hf; cases hf
    | some a =>
      rw [h1] at hf; dsimp only at hf
      have ha := phiTermIdx_sound hih hs4 (by omega) h1
      have hb := ih (by omega) (by omega) hf
      have hIco : Finset.Ico start (start + (t + 1)) = insert start (Finset.Ico (start + 1) (start + 1 + t)) := by
        ext x; simp; omega
      rw [hIco, Finset.sum_insert (by simp)]
      cases needUp <;> simp only [↓reduceIte, Bool.false_eq_true] at ha hb ⊢ <;> omega

lemma dagInv_all : ∀ idx : ℕ, dagInv idx := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro key packed hfind hidx
    have hv := NatMap.allP_of_find? dagTbl_all_valid hfind
    unfold validNode at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hk4, hk247⟩, hmatch⟩
    rw [hidx] at hmatch
    cases hs : sumTermsAcc idx ((key / 2) / 256) (!(key % 2 == 1)) 4 ((key / 2) % 256 - 4) 0 with
    | none => rw [hs] at hmatch; cases hmatch
    | some sub =>
      rw [hs] at hmatch; dsimp only at hmatch
      have hcol := phiSum_collapse (n := (key / 2) / 256) hk4 hk247
      have hst := sumTermsAcc_sound ih (le_refl 4) (by omega) hs
      rw [show 4 + ((key / 2) % 256 - 4) = (key / 2) % 256 by omega, zero_add] at hst
      dsimp only
      cases hup : (key % 2 == 1) <;> simp only [hup, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hmatch hst ⊢ <;> omega

private lemma rootFind_ok : dagTbl.find? (dagKey 4194304 247 true) = some (612219731780 * 512 + 292) := by decide

theorem phiSum_p247_2pow22_le : phiSum (pProd 247) (2 ^ 22) ≤ 612219731780 := by
  have h := dagInv_all 292 (dagKey 4194304 247 true) (612219731780 * 512 + 292) rootFind_ok (by decide)
  have ⟨hup, hn', hk'⟩ := dagKey_decode 4194304 247 true (by decide)
  dsimp only at h; rw [hup, hn', hk'] at h
  have hdiv : (612219731780 * 512 + 292) / 512 = 612219731780 := by decide
  rw [hdiv] at h; simpa using h

/-- **Unconditional composite-exclusion prime-sum upper bound (`247` primes, `p ≤ 1567`).** -/
theorem sumPrimesLe_2pow22_le : sumPrimesLe (2 ^ 22) ≤ 612219909155 := by
  rw [sumPrimesLe_eq_natCast]
  have hnat : sumPrimesLeNat (2 ^ 22) ≤ 612219909155 := by
    have h1 := sumPrimesLeNat_add_one_le p247List p247_nodup p247_all_prime (N := 2 ^ 22) (by norm_num)
    have hprod : p247List.prod = pProd 247 := by
      unfold pProd; rw [List.take_of_length_le (by rw [p247_len])]
    rw [hprod, p247_sum] at h1
    have h2 := phiSum_p247_2pow22_le
    omega
  exact_mod_cast hnat

/-- **Unconditional real base-point margin at `X₀ = 2^22`** (including the `+0.4 X₀² / (ln X₀)³` endpoint jump). -/
theorem cert_lt_env_sub_jump :
    (612219909155 : ℝ) <
      sumPrimesEnv ((2 ^ 22 : ℕ) : ℝ) - 0.4 * ((2 ^ 22 : ℕ) : ℝ) ^ 2 / (Real.log ((2 ^ 22 : ℕ) : ℝ)) ^ 3 := by
  unfold sumPrimesEnv
  set X₀ : ℝ := ((2 ^ 22 : ℕ) : ℝ)
  set L : ℝ := Real.log X₀
  have hL_eq : L = 22 * Real.log 2 := by
    dsimp only [L, X₀]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
  have hL_gt : (15.249 : ℝ) < L := by rw [hL_eq]; linarith [Real.log_two_gt_d9]
  have hL_lt : L < (15.250 : ℝ) := by rw [hL_eq]; linarith [Real.log_two_lt_d9]
  have hL_pos : 0 < L := by linarith
  have hjump_le : 0.4 * X₀ ^ 2 / L ^ 3 ≤ 0.4 * X₀ ^ 2 / (15.249 : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hL_gt.le 3)
  have hU1 : X₀ ^ 2 / (2 * (15.250 : ℝ)) ≤ X₀ ^ 2 / (2 * L) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hU2 : 1 + 1 / (15.250 : ℝ) ≤ 1 + 1 / L := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hL_pos hL_lt.le
    linarith
  have hU_ge : X₀ ^ 2 / (2 * (15.250 : ℝ)) * (1 + 1 / (15.250 : ℝ)) ≤
      (X₀ ^ 2 / (2 * L)) * (1 + 1 / L) :=
    mul_le_mul hU1 hU2 (by positivity) (by positivity)
  have hnum : (612219909155 : ℝ) <
      X₀ ^ 2 / (2 * (15.250 : ℝ)) * (1 + 1 / (15.250 : ℝ)) - 0.4 * X₀ ^ 2 / (15.249 : ℝ) ^ 3 := by
    dsimp only [X₀]; norm_num
  linarith

/-- **Combined unconditional base-point theorem** eliminating the hardcoded `sumPrimesLe (2^22)` hypothesis. -/
theorem sumPrimesLe_2pow22_lt_env_sub_jump :
    sumPrimesLe (2 ^ 22) <
      sumPrimesEnv ((2 ^ 22 : ℕ) : ℝ) - 0.4 * ((2 ^ 22 : ℕ) : ℝ) ^ 2 / (Real.log ((2 ^ 22 : ℕ) : ℝ)) ^ 3 := by
  exact lt_of_le_of_lt (b := (612219909155 : ℝ)) sumPrimesLe_2pow22_le cert_lt_env_sub_jump

end PrimeSumTightL1.PrimeSum2Pow22Cert
