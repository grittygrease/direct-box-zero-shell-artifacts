import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Certified Prime Prefix-Sum Bounds up to `25,731`

Pure `Nat` certificate proving:
1. Exact prime-sum values on `[0, 1840]` via `P13 = ∏_{p ≤ 41} p` (`43² = 1849 > 1840`).
2. Lower bounds on prime sums on `[1841, 25731]` via `P37 = ∏_{p ≤ 157} p` (`163² = 26569 > 25731`).

Uses only structural recursion and GMP-accelerated `Nat.gcd`; zero `native_decide`, zero `sorry`,
zero axioms, default `maxHeartbeats = 200000` and `maxRecDepth = 512`.
-/

namespace PrimeSumTightL1.LeafData

open Finset

/-- Sum of all primes `q ≤ N` as a natural number. -/
def sumPrimesLeNat (N : ℕ) : ℕ :=
  ((Finset.Icc 2 N).filter Nat.Prime).sum id

/-- Sum of all primes in `(a, b]` as a natural number. -/
def sumPrimesIoc (a b : ℕ) : ℕ :=
  ((Finset.Ioc a b).filter Nat.Prime).sum id

lemma sumPrimesLeNat_eq_add_Ioc {a b : ℕ} (h1 : 1 ≤ a) (hab : a ≤ b) :
    sumPrimesLeNat b = sumPrimesLeNat a + sumPrimesIoc a b := by
  unfold sumPrimesLeNat sumPrimesIoc
  have hsplit : (Finset.Icc 2 b).filter Nat.Prime =
      (Finset.Icc 2 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext q
    simp only [mem_filter, mem_Icc, mem_union, mem_Ioc]
    constructor
    · intro ⟨⟨h2, hqb⟩, hp⟩
      by_cases hqa : q ≤ a
      · exact Or.inl ⟨⟨h2, hqa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hqb⟩, hp⟩
    · rintro (⟨⟨h2, hqa⟩, hp⟩ | ⟨⟨hqa, hqb⟩, hp⟩)
      · exact ⟨⟨h2, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hqb⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 2 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mem_filter, mem_Icc, mem_Ioc] at hq1 hq2
    omega
  rw [hsplit, Finset.sum_union hdisj]

def P13 : ℕ := 304250263527210
def P37 : ℕ := 35375166993717494840635767087951744212057570647889977422429870
def primes13 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
def primes37 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

lemma dvd_P13_of_prime_le_41 {p : ℕ} (hp : p.Prime) (h : p ≤ 41) : p ∣ P13 := by
  have hmem : p ∈ primes13 := by
    have h2 : 2 ≤ p := hp.two_le
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  have hprod : P13 = primes13.prod := by decide
  rw [hprod]; exact List.dvd_prod hmem

lemma prime_of_coprime_P13 {q : ℕ} (hlo : 43 ≤ q) (hhi : q ≤ 1840) (hg : Nat.gcd q P13 = 1) :
    q.Prime := by
  by_contra hnp
  set d := q.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ q := Nat.minFac_dvd q
  have hd_sq : d ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : d ≤ 41 := by
    have hlt : d < 43 := by nlinarith
    have hne : d ≠ 42 := by intro h42; rw [h42] at hd_prime; norm_num at hd_prime
    omega
  have hd_g : d ∣ Nat.gcd q P13 := Nat.dvd_gcd hd_dvd (dvd_P13_of_prime_le_41 hd_prime hd_le)
  rw [hg] at hd_g
  exact hd_prime.not_dvd_one hd_g

lemma not_prime_of_gcd_gt_one {q P : ℕ} (hP : ∀ p : ℕ, p.Prime → p ∣ P → p < q)
    (hg : 1 < Nat.gcd q P) : ¬ q.Prime := by
  intro hq
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q P) with h1 | hqeq
  · omega
  · have hd2 : Nat.gcd q P ∣ P := Nat.gcd_dvd_right q P
    rw [hqeq] at hd2
    exact (lt_irrefl q) (hP q hq hd2)

lemma prime_dvd_mem_of_dvd_list_prod {p : ℕ} (hp : p.Prime) {xs : List ℕ} (h : p ∣ xs.prod) :
    ∃ a ∈ xs, p ∣ a := by
  induction xs with
  | nil => simp at h; rw [h] at hp; norm_num at hp
  | cons a tl ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | htl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases ih htl with ⟨b, hb, hpb⟩; exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩

lemma primes13_prime : ∀ a ∈ primes13, a.Prime := by
  intro a ha; simp [primes13] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma primes37_prime : ∀ a ∈ primes37, a.Prime := by
  intro a ha; simp [primes37] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma prime_factor_lt_43_of_dvd_P13 {p : ℕ} (hp : p.Prime) (hd : p ∣ P13) : p < 43 := by
  have hprod : P13 = primes13.prod := by decide
  rw [hprod] at hd
  rcases prime_dvd_mem_of_dvd_list_prod hp hd with ⟨a, ha, hpa⟩
  have heq : p = a := (Nat.prime_dvd_prime_iff_eq hp (primes13_prime a ha)).mp hpa
  rw [heq]; simp [primes13] at ha; omega

def checkP37Small (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (primes37.contains n || (Nat.gcd n P37 != 1)) && checkP37Small (n + 1) k

lemma checkP37Small_ok : checkP37Small 2 156 = true := by decide

lemma checkP37Small_sound (n len : ℕ) (h : checkP37Small n len = true) :
    ∀ q : ℕ, n ≤ q → q < n + len → q ∈ primes37 ∨ Nat.gcd q P37 ≠ 1 := by
  induction len generalizing n with
  | zero => intro q h1 h2; omega
  | succ k ih =>
    simp only [checkP37Small, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at h
    intro q h1 h2
    by_cases heq : q = n
    · subst heq; exact h.1
    · exact ih (n + 1) h.2 q (by omega) (by omega)

lemma coprime_list_prod_right {p : ℕ} {xs : List ℕ} (h : ∀ d ∈ xs, Nat.Coprime p d) :
    Nat.Coprime p xs.prod := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h a List.mem_cons_self) (ih fun d hd => h d (List.mem_cons_of_mem a hd))

lemma dvd_P37_of_prime_le_157 {p : ℕ} (hp : p.Prime) (h : p ≤ 157) : p ∣ P37 := by
  have hprod : P37 = primes37.prod := by decide
  rw [hprod]
  have hmem : p ∈ primes37 := by
    by_contra hnot
    rcases checkP37Small_sound 2 156 checkP37Small_ok p hp.two_le (by omega) with hm | hne
    · exact hnot hm
    · apply hne
      rw [show Nat.gcd p P37 = 1 ↔ Nat.Coprime p P37 from Iff.rfl, hprod]
      refine coprime_list_prod_right fun d hd => ?_
      exact (Nat.coprime_primes hp (primes37_prime d hd)).mpr (fun heq => hnot (heq ▸ hd))
  exact List.dvd_prod hmem

lemma prime_of_coprime_P37 {q : ℕ} (hlo : 163 ≤ q) (hhi : q ≤ 25731) (hg : Nat.gcd q P37 = 1) :
    q.Prime := by
  by_contra hnp
  set d := q.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ q := Nat.minFac_dvd q
  have hd_sq : d ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : d ≤ 157 := by
    have hlt : d < 161 := by nlinarith
    by_contra hgt
    have hpos : d = 158 ∨ d = 159 ∨ d = 160 := by omega
    rcases hpos with h158 | h159 | h160
    · rw [h158] at hd_prime; norm_num at hd_prime
    · rw [h159] at hd_prime; norm_num at hd_prime
    · rw [h160] at hd_prime; norm_num at hd_prime
  have hd_g : d ∣ Nat.gcd q P37 := Nat.dvd_gcd hd_dvd (dvd_P37_of_prime_le_157 hd_prime hd_le)
  rw [hg] at hd_g
  exact hd_prime.not_dvd_one hd_g

/-- Structurally recursive exact prime-sum accumulator on `[cur, cur + len)` inside `[43, 1840]`. -/
def sumExactAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | len + 1, cur, acc =>
    sumExactAux len (cur + 1) (if Nat.gcd cur P13 == 1 then acc + cur else acc)

lemma sumExactAux_eq (len cur acc : ℕ) (hlo : 43 ≤ cur) (hhi : cur + len ≤ 1841) :
    sumExactAux len cur acc = acc + ((Finset.Ico cur (cur + len)).filter Nat.Prime).sum id := by
  induction len generalizing cur acc with
  | zero => simp [sumExactAux]
  | succ k ih =>
    have hsplit : Finset.Ico cur (cur + (k + 1)) = insert cur (Finset.Ico (cur + 1) (cur + 1 + k)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hnotin : cur ∉ Finset.Ico (cur + 1) (cur + 1 + k) := by simp
    unfold sumExactAux
    rw [ih (cur + 1) _ (by omega) (by omega), hsplit, Finset.filter_insert]
    by_cases hg : Nat.gcd cur P13 = 1
    · have hp : cur.Prime := prime_of_coprime_P13 hlo (by omega) hg
      simp only [hg, hp, beq_self_eq_true, ↓reduceIte]
      rw [Finset.sum_insert (by simp [hnotin])]; simp only [id_eq]; omega
    · have hnp : ¬ cur.Prime := by
        have hpos : 0 < Nat.gcd cur P13 := Nat.gcd_pos_of_pos_left P13 (by omega)
        exact not_prime_of_gcd_gt_one (fun p hp hd => by
          have := prime_factor_lt_43_of_dvd_P13 hp hd; omega) (by omega)
      simp [hg, hnp]

def checkExactCuts (cur acc : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (c, s) :: rest =>
    let acc' := sumExactAux (c + 1 - cur) cur acc
    (cur ≤ c + 1) && (c ≤ 1840) && (acc' == s) && checkExactCuts (c + 1) acc' rest

lemma checkExactCuts_sound (cur acc : ℕ) (cuts : List (ℕ × ℕ))
    (hlo : 43 ≤ cur) (hacc : acc = sumPrimesLeNat (cur - 1))
    (hok : checkExactCuts cur acc cuts = true) :
    ∀ p ∈ cuts, p.2 = sumPrimesLeNat p.1 := by
  induction cuts generalizing cur acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [checkExactCuts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hcurc, hc1840⟩, hs⟩, htl⟩
    have haux := sumExactAux_eq (c + 1 - cur) cur acc hlo (by omega)
    rw [show cur + (c + 1 - cur) = c + 1 by omega] at haux
    have hstep : sumPrimesLeNat c = acc + ((Finset.Ico cur (c + 1)).filter Nat.Prime).sum id := by
      rw [hacc]
      by_cases hle : cur ≤ c
      · have h := sumPrimesLeNat_eq_add_Ioc (a := cur - 1) (b := c) (by omega) (by omega)
        unfold sumPrimesIoc at h
        have hico : Finset.Ioc (cur - 1) c = Finset.Ico cur (c + 1) := by ext x; simp; omega
        rw [hico] at h; exact h
      · have heq : cur - 1 = c := by omega
        have hemp : Finset.Ico cur (c + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        simp [heq, hemp]
    have hs_eq : s = sumPrimesLeNat c := by rw [← hs, haux, ← hstep]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hs_eq
    · exact ih (c + 1) (sumExactAux (c + 1 - cur) cur acc) (by omega)
        (by rw [haux, ← hstep]; rfl) htl p hmem

def strictlyInRange (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (lo < x) && (x ≤ hi) && strictlyInRange x hi xs

lemma strictlyInRange_mem {lo hi : ℕ} {xs : List ℕ}
    (h : strictlyInRange lo hi xs = true) : ∀ x ∈ xs, lo < x ∧ x ≤ hi := by
  induction xs generalizing lo with
  | nil => simp
  | cons y ys ih =>
    simp only [strictlyInRange, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨h.1.1, h.1.2⟩
    · have ⟨h1, h2⟩ := ih h.2 x hm; exact ⟨by omega, h2⟩

lemma strictlyInRange_nodup {lo hi : ℕ} {xs : List ℕ}
    (h : strictlyInRange lo hi xs = true) : xs.Nodup := by
  induction xs generalizing lo with
  | nil => simp
  | cons y ys ih =>
    simp only [strictlyInRange, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem; have ⟨hlt, _⟩ := strictlyInRange_mem h.2 y hmem; omega

lemma coprime_P37_of_prod {xs : List ℕ} (hg : Nat.gcd xs.prod P37 = 1) :
    ∀ x ∈ xs, Nat.gcd x P37 = 1 := by
  intro x hx
  have hdg : Nat.gcd x P37 ∣ Nat.gcd xs.prod P37 :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left x P37) (List.dvd_prod hx)) (Nat.gcd_dvd_right x P37)
  rw [hg] at hdg; exact Nat.dvd_one.mp hdg

def checkLowerSegs (lo acc : ℕ) : List (ℕ × List ℕ × ℕ) → Bool
  | [] => true
  | (hi, ps, s) :: rest =>
    let acc' := acc + ps.sum
    (lo ≤ hi) && (hi ≤ 25731) && strictlyInRange lo hi ps &&
      (Nat.gcd ps.prod P37 == 1) && (acc' == s) && checkLowerSegs hi acc' rest

lemma checkLowerSegs_sound (lo acc : ℕ) (segs : List (ℕ × List ℕ × ℕ))
    (hlo : 1840 ≤ lo) (hacc : acc ≤ sumPrimesLeNat lo)
    (hok : checkLowerSegs lo acc segs = true) :
    ∀ seg ∈ segs, seg.2.2 ≤ sumPrimesLeNat seg.1 := by
  induction segs generalizing lo acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨hi, ps, s⟩
    simp only [checkLowerSegs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hlohi, hhi⟩, hsr⟩, hgcd⟩, hs⟩, htl⟩
    have hmem_b := strictlyInRange_mem hsr
    have hnd := strictlyInRange_nodup hsr
    have hgc := coprime_P37_of_prod hgcd
    have hsub : ps.toFinset ⊆ (Finset.Ioc lo hi).filter Nat.Prime := by
      intro x hx
      have hxl : x ∈ ps := List.mem_toFinset.mp hx
      have ⟨h1, h2⟩ := hmem_b x hxl
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, prime_of_coprime_P37 (by omega) (by omega) (hgc x hxl)⟩
    have hsum_ps : ps.sum ≤ sumPrimesIoc lo hi := by
      unfold sumPrimesIoc
      calc ps.sum = ps.toFinset.sum id := by rw [List.sum_toFinset _ hnd]; simp
        _ ≤ ((Finset.Ioc lo hi).filter Nat.Prime).sum id := Finset.sum_le_sum_of_subset hsub
    have hstep : acc + ps.sum ≤ sumPrimesLeNat hi := by
      rw [sumPrimesLeNat_eq_add_Ioc (a := lo) (b := hi) (by omega) hlohi]
      exact Nat.add_le_add hacc hsum_ps
    intro seg hseg
    rcases List.mem_cons.mp hseg with rfl | hm
    · rw [← hs]; exact hstep
    · exact ih hi (acc + ps.sum) (by omega) hstep htl seg hm

lemma sumPrimesLeNat_42 : sumPrimesLeNat 42 = 238 := by
  unfold sumPrimesLeNat
  have hset : (Finset.Icc 2 42).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} := by
    ext q; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · intro ⟨⟨h1, h2⟩, hp⟩
      interval_cases q <;> first | (simp; done) | exact absurd hp (by decide)
    · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> refine ⟨⟨by decide, by decide⟩, by norm_num⟩
  rw [hset]; decide

def exactChunk0 : List (ℕ × ℕ) := [
  (43, 281), (44, 281), (45, 281), (46, 281), (47, 328), (48, 328), (49, 328), (50, 328),
  (51, 328), (52, 328), (53, 381), (54, 381), (55, 381), (56, 381), (57, 381), (58, 381),
  (59, 440), (60, 440), (61, 501), (62, 501), (63, 501), (64, 501), (65, 501), (66, 501),
  (67, 568), (68, 568), (69, 568), (70, 568), (71, 639), (73, 712), (74, 712), (75, 712),
  (76, 712), (77, 712), (78, 712), (79, 791), (80, 791), (81, 791), (82, 791), (83, 874)
]
lemma exactChunk0_ok : checkExactCuts 43 238 exactChunk0 = true := by decide
lemma exactChunk0_sound : ∀ p ∈ exactChunk0, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 43 238 exactChunk0 (by decide) sumPrimesLeNat_42.symm exactChunk0_ok

def exactChunk1 : List (ℕ × ℕ) := [
  (84, 874), (85, 874), (86, 874), (87, 874), (88, 874), (89, 963), (90, 963), (91, 963),
  (92, 963), (93, 963), (94, 963), (95, 963), (96, 963), (97, 1060), (98, 1060), (99, 1060),
  (100, 1060), (101, 1161), (102, 1161), (103, 1264), (104, 1264), (105, 1264), (106, 1264), (107, 1371),
  (108, 1371), (109, 1480), (110, 1480), (111, 1480), (112, 1480), (113, 1593), (114, 1593), (115, 1593),
  (116, 1593), (118, 1593), (119, 1593), (120, 1593), (121, 1593), (122, 1593), (123, 1593), (124, 1593)
]
lemma exactChunk1_ok : checkExactCuts 84 874 exactChunk1 = true := by decide
lemma exactChunk1_sound : ∀ p ∈ exactChunk1, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 84 874 exactChunk1 (by decide) (exactChunk0_sound (83, 874) (by decide)) exactChunk1_ok

def exactChunk2 : List (ℕ × ℕ) := [
  (125, 1593), (126, 1593), (127, 1720), (128, 1720), (129, 1720), (130, 1720), (131, 1851), (133, 1851),
  (134, 1851), (135, 1851), (136, 1851), (137, 1988), (138, 1988), (139, 2127), (140, 2127), (141, 2127),
  (142, 2127), (143, 2127), (144, 2127), (145, 2127), (146, 2127), (147, 2127), (148, 2127), (149, 2276),
  (150, 2276), (151, 2427), (152, 2427), (153, 2427), (155, 2427), (156, 2427), (157, 2584), (158, 2584),
  (159, 2584), (160, 2584), (161, 2584), (162, 2584), (163, 2747), (164, 2747), (165, 2747), (166, 2747)
]
lemma exactChunk2_ok : checkExactCuts 125 1593 exactChunk2 = true := by decide
lemma exactChunk2_sound : ∀ p ∈ exactChunk2, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 125 1593 exactChunk2 (by decide) (exactChunk1_sound (124, 1593) (by decide)) exactChunk2_ok

def exactChunk3 : List (ℕ × ℕ) := [
  (167, 2914), (168, 2914), (169, 2914), (173, 3087), (175, 3087), (176, 3087), (177, 3087), (179, 3266),
  (180, 3266), (181, 3447), (182, 3447), (185, 3447), (186, 3447), (191, 3638), (192, 3638), (193, 3831),
  (194, 3831), (195, 3831), (197, 4028), (199, 4227), (202, 4227), (203, 4227), (204, 4227), (205, 4227),
  (207, 4227), (210, 4227), (211, 4438), (212, 4438), (214, 4438), (215, 4438), (218, 4438), (220, 4438),
  (221, 4438), (223, 4661), (227, 4888), (228, 4888), (229, 5117), (230, 5117), (233, 5350), (234, 5350)
]
lemma exactChunk3_ok : checkExactCuts 167 2747 exactChunk3 = true := by decide
lemma exactChunk3_sound : ∀ p ∈ exactChunk3, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 167 2747 exactChunk3 (by decide) (exactChunk2_sound (166, 2747) (by decide)) exactChunk3_ok

def exactChunk4 : List (ℕ × ℕ) := [
  (236, 5350), (237, 5350), (239, 5589), (241, 5830), (245, 5830), (249, 5830), (251, 6081), (252, 6081),
  (254, 6081), (257, 6338), (258, 6338), (259, 6338), (260, 6338), (261, 6338), (263, 6601), (264, 6601),
  (267, 6601), (269, 6870), (270, 6870), (271, 7141), (273, 7141), (274, 7141), (275, 7141), (276, 7141),
  (277, 7418), (278, 7418), (280, 7418), (281, 7699), (282, 7699), (283, 7982), (286, 7982), (290, 7982),
  (292, 7982), (293, 8275), (297, 8275), (298, 8275), (299, 8275), (300, 8275), (302, 8275), (303, 8275)
]
lemma exactChunk4_ok : checkExactCuts 235 5350 exactChunk4 = true := by decide
lemma exactChunk4_sound : ∀ p ∈ exactChunk4, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 235 5350 exactChunk4 (by decide) (exactChunk3_sound (234, 5350) (by decide)) exactChunk4_ok

def exactChunk5 : List (ℕ × ℕ) := [
  (307, 8582), (308, 8582), (309, 8582), (310, 8582), (311, 8893), (312, 8893), (313, 9206), (315, 9206),
  (316, 9206), (317, 9523), (320, 9523), (321, 9523), (326, 9523), (330, 9523), (331, 9854), (334, 9854),
  (337, 10191), (338, 10191), (339, 10191), (340, 10191), (343, 10191), (346, 10191), (347, 10538), (349, 10887),
  (351, 10887), (353, 11240), (356, 11240), (359, 11599), (360, 11599), (363, 11599), (365, 11599), (367, 11966),
  (368, 11966), (371, 11966), (373, 12339), (376, 12339), (379, 12718), (380, 12718), (381, 12718), (382, 12718)
]
lemma exactChunk5_ok : checkExactCuts 304 8275 exactChunk5 = true := by decide
lemma exactChunk5_sound : ∀ p ∈ exactChunk5, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 304 8275 exactChunk5 (by decide) (exactChunk4_sound (303, 8275) (by decide)) exactChunk5_ok

def exactChunk6 : List (ℕ × ℕ) := [
  (383, 13101), (385, 13101), (387, 13101), (388, 13101), (389, 13490), (391, 13490), (396, 13490), (397, 13887),
  (398, 13887), (401, 14288), (403, 14288), (404, 14288), (405, 14288), (409, 14697), (413, 14697), (414, 14697),
  (417, 14697), (418, 14697), (419, 15116), (420, 15116), (421, 15537), (424, 15537), (428, 15537), (431, 15968),
  (432, 15968), (433, 16401), (437, 16401), (438, 16401), (439, 16840), (440, 16840), (443, 17283), (447, 17283),
  (449, 17732), (450, 17732), (452, 17732), (455, 17732), (456, 17732), (457, 18189), (461, 18650), (463, 19113)
]
lemma exactChunk6_ok : checkExactCuts 383 12718 exactChunk6 = true := by decide
lemma exactChunk6_sound : ∀ p ∈ exactChunk6, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 383 12718 exactChunk6 (by decide) (exactChunk5_sound (382, 12718) (by decide)) exactChunk6_ok

def exactChunk7 : List (ℕ × ℕ) := [
  (465, 19113), (466, 19113), (467, 19580), (469, 19580), (470, 19580), (472, 19580), (477, 19580), (479, 20059),
  (485, 20059), (487, 20546), (490, 20546), (491, 21037), (492, 21037), (494, 21037), (496, 21037), (499, 21536),
  (500, 21536), (501, 21536), (503, 22039), (504, 22039), (508, 22039), (509, 22548), (511, 22548), (515, 22548),
  (518, 22548), (520, 22548), (521, 23069), (522, 23069), (523, 23592), (524, 23592), (525, 23592), (527, 23592),
  (531, 23592), (536, 23592), (541, 24133), (542, 24133), (547, 24680), (552, 24680), (553, 24680), (557, 25237)
]
lemma exactChunk7_ok : checkExactCuts 464 19113 exactChunk7 = true := by decide
lemma exactChunk7_sound : ∀ p ∈ exactChunk7, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 464 19113 exactChunk7 (by decide) (exactChunk6_sound (463, 19113) (by decide)) exactChunk7_ok

def exactChunk8 : List (ℕ × ℕ) := [
  (559, 25237), (563, 25800), (567, 25800), (568, 25800), (569, 26369), (571, 26940), (573, 26940), (574, 26940),
  (577, 27517), (580, 27517), (584, 27517), (585, 27517), (587, 28104), (590, 28104), (592, 28104), (593, 28697),
  (596, 28697), (598, 28697), (599, 29296), (601, 29897), (604, 29897), (607, 30504), (608, 30504), (609, 30504),
  (613, 31117), (617, 31734), (619, 32353), (621, 32353), (623, 32353), (629, 32353), (630, 32353), (631, 32984),
  (639, 32984), (641, 33625), (642, 33625), (643, 34268), (645, 34268), (647, 34915), (651, 34915), (652, 34915)
]
lemma exactChunk8_ok : checkExactCuts 558 25237 exactChunk8 = true := by decide
lemma exactChunk8_sound : ∀ p ∈ exactChunk8, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 558 25237 exactChunk8 (by decide) (exactChunk7_sound (557, 25237) (by decide)) exactChunk8_ok

def exactChunk9 : List (ℕ × ℕ) := [
  (653, 35568), (654, 35568), (659, 36227), (660, 36227), (661, 36888), (663, 36888), (664, 36888), (667, 36888),
  (673, 37561), (677, 38238), (680, 38238), (681, 38238), (683, 38921), (686, 38921), (690, 38921), (691, 39612),
  (692, 39612), (700, 39612), (701, 40313), (702, 40313), (703, 40313), (708, 40313), (709, 41022), (711, 41022),
  (719, 41741), (722, 41741), (726, 41741), (727, 42468), (732, 42468), (733, 43201), (735, 43201), (739, 43940),
  (740, 43940), (743, 44683), (744, 44683), (746, 44683), (747, 44683), (750, 44683), (751, 45434), (754, 45434)
]
lemma exactChunk9_ok : checkExactCuts 653 34915 exactChunk9 = true := by decide
lemma exactChunk9_sound : ∀ p ∈ exactChunk9, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 653 34915 exactChunk9 (by decide) (exactChunk8_sound (652, 34915) (by decide)) exactChunk9_ok

def exactChunk10 : List (ℕ × ℕ) := [
  (757, 46191), (760, 46191), (761, 46952), (768, 46952), (769, 47721), (772, 47721), (773, 48494), (780, 48494),
  (783, 48494), (787, 49281), (789, 49281), (792, 49281), (797, 50078), (798, 50078), (805, 50078), (809, 50887),
  (811, 51698), (815, 51698), (818, 51698), (820, 51698), (821, 52519), (823, 53342), (827, 54169), (828, 54169),
  (829, 54998), (834, 54998), (839, 55837), (853, 56690), (856, 56690), (857, 57547), (859, 58406), (861, 58406),
  (863, 59269), (865, 59269), (866, 59269), (870, 59269), (877, 60146), (881, 61027), (883, 61910), (887, 62797)
]
lemma exactChunk10_ok : checkExactCuts 755 45434 exactChunk10 = true := by decide
lemma exactChunk10_sound : ∀ p ∈ exactChunk10, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 755 45434 exactChunk10 (by decide) (exactChunk9_sound (754, 45434) (by decide)) exactChunk10_ok

def exactChunk11 : List (ℕ × ℕ) := [
  (889, 62797), (892, 62797), (894, 62797), (896, 62797), (899, 62797), (900, 62797), (905, 62797), (907, 63704),
  (908, 63704), (911, 64615), (919, 65534), (920, 65534), (929, 66463), (937, 67400), (938, 67400), (941, 68341),
  (947, 69288), (953, 70241), (956, 70241), (965, 70241), (967, 71208), (968, 71208), (971, 72179), (973, 72179),
  (977, 73156), (980, 73156), (983, 74139), (991, 75130), (993, 75130), (997, 76127), (1001, 76127), (1002, 76127),
  (1003, 76127), (1005, 76127), (1009, 77136), (1012, 77136), (1013, 78149), (1019, 79168), (1021, 80189), (1026, 80189)
]
lemma exactChunk11_ok : checkExactCuts 888 62797 exactChunk11 = true := by decide
lemma exactChunk11_sound : ∀ p ∈ exactChunk11, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 888 62797 exactChunk11 (by decide) (exactChunk10_sound (887, 62797) (by decide)) exactChunk11_ok

def exactChunk12 : List (ℕ × ℕ) := [
  (1031, 81220), (1033, 82253), (1039, 83292), (1049, 84341), (1051, 85392), (1054, 85392), (1059, 85392), (1060, 85392),
  (1061, 86453), (1063, 87516), (1069, 88585), (1075, 88585), (1084, 88585), (1087, 89672), (1091, 90763), (1093, 91856),
  (1095, 91856), (1097, 92953), (1100, 92953), (1103, 94056), (1109, 95165), (1114, 95165), (1117, 96282), (1122, 96282),
  (1123, 97405), (1129, 98534), (1140, 98534), (1149, 98534), (1151, 99685), (1153, 100838), (1163, 102001), (1165, 102001),
  (1168, 102001), (1171, 103172), (1175, 103172)
]
lemma exactChunk12_ok : checkExactCuts 1027 80189 exactChunk12 = true := by decide
lemma exactChunk12_sound : ∀ p ∈ exactChunk12, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 1027 80189 exactChunk12 (by decide) (exactChunk11_sound (1026, 80189) (by decide)) exactChunk12_ok

def exactChunk13 : List (ℕ × ℕ) := [
  (1181, 104353), (1187, 105540), (1193, 106733), (1201, 107934), (1213, 109147), (1217, 110364), (1220, 110364), (1222, 110364),
  (1223, 111587), (1229, 112816), (1231, 114047), (1232, 114047), (1234, 114047), (1237, 115284), (1249, 116533), (1256, 116533),
  (1259, 117792), (1273, 117792), (1277, 119069), (1279, 120348), (1283, 121631), (1289, 122920), (1291, 124211), (1294, 124211),
  (1297, 125508), (1300, 125508), (1301, 126809), (1303, 128112), (1307, 129419), (1319, 130738), (1321, 132059)
]
lemma exactChunk13_ok : checkExactCuts 1176 103172 exactChunk13 = true := by decide
lemma exactChunk13_sound : ∀ p ∈ exactChunk13, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 1176 103172 exactChunk13 (by decide) (exactChunk12_sound (1175, 103172) (by decide)) exactChunk13_ok

def exactChunk14 : List (ℕ × ℕ) := [
  (1327, 133386), (1331, 133386), (1336, 133386), (1341, 133386), (1361, 134747), (1365, 134747), (1367, 136114), (1373, 137487),
  (1380, 137487), (1381, 138868), (1399, 140267), (1401, 140267), (1409, 141676), (1423, 143099), (1427, 144526), (1429, 145955),
  (1433, 147388), (1439, 148827), (1440, 148827), (1447, 150274), (1451, 151725), (1453, 153178), (1455, 153178), (1459, 154637),
  (1460, 154637), (1462, 154637), (1471, 156108)
]
lemma exactChunk14_ok : checkExactCuts 1322 132059 exactChunk14 = true := by decide
lemma exactChunk14_sound : ∀ p ∈ exactChunk14, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 1322 132059 exactChunk14 (by decide) (exactChunk13_sound (1321, 132059) (by decide)) exactChunk14_ok

def exactChunk15 : List (ℕ × ℕ) := [
  (1481, 157589), (1483, 159072), (1487, 160559), (1489, 162048), (1493, 163541), (1499, 165040), (1511, 166551), (1512, 166551),
  (1523, 168074), (1526, 168074), (1531, 169605), (1540, 169605), (1543, 171148), (1549, 172697), (1553, 174250), (1559, 175809),
  (1567, 177376), (1599, 183706), (1620, 191755)
]
lemma exactChunk15_ok : checkExactCuts 1472 156108 exactChunk15 = true := by decide
lemma exactChunk15_sound : ∀ p ∈ exactChunk15, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 1472 156108 exactChunk15 (by decide) (exactChunk14_sound (1471, 156108) (by decide)) exactChunk15_ok

def exactChunk16 : List (ℕ × ℕ) := [
  (1653, 196640), (1677, 203296), (1683, 203296), (1700, 208385)
]
lemma exactChunk16_ok : checkExactCuts 1621 191755 exactChunk16 = true := by decide
lemma exactChunk16_sound : ∀ p ∈ exactChunk16, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 1621 191755 exactChunk16 (by decide) (exactChunk15_sound (1620, 191755) (by decide)) exactChunk16_ok

def exactChunk17 : List (ℕ × ℕ) := [
  (1780, 224048), (1840, 236673)
]
lemma exactChunk17_ok : checkExactCuts 1701 208385 exactChunk17 = true := by decide
lemma exactChunk17_sound : ∀ p ∈ exactChunk17, p.2 = sumPrimesLeNat p.1 :=
  checkExactCuts_sound 1701 208385 exactChunk17 (by decide) (exactChunk16_sound (1700, 208385) (by decide)) exactChunk17_ok

def exactCutPairs : List (ℕ × ℕ) := exactChunk0 ++ exactChunk1 ++ exactChunk2 ++ exactChunk3 ++ exactChunk4 ++ exactChunk5 ++ exactChunk6 ++ exactChunk7 ++ exactChunk8 ++ exactChunk9 ++ exactChunk10 ++ exactChunk11 ++ exactChunk12 ++ exactChunk13 ++ exactChunk14 ++ exactChunk15 ++ exactChunk16 ++ exactChunk17

lemma exactCutPairs_sound : ∀ p ∈ exactCutPairs, p.2 = sumPrimesLeNat p.1 := by
  have hsplit : ∀ x, x ∈ exactCutPairs → x ∈ exactChunk0 ∨ x ∈ exactChunk1 ∨ x ∈ exactChunk2 ∨ x ∈ exactChunk3 ∨ x ∈ exactChunk4 ∨ x ∈ exactChunk5 ∨ x ∈ exactChunk6 ∨ x ∈ exactChunk7 ∨ x ∈ exactChunk8 ∨ x ∈ exactChunk9 ∨ x ∈ exactChunk10 ∨ x ∈ exactChunk11 ∨ x ∈ exactChunk12 ∨ x ∈ exactChunk13 ∨ x ∈ exactChunk14 ∨ x ∈ exactChunk15 ∨ x ∈ exactChunk16 ∨ x ∈ exactChunk17 := by
    intro x hx; unfold exactCutPairs at hx
    simpa [List.mem_append, or_assoc] using hx
  intro p hp
  rcases hsplit p hp with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · exact exactChunk0_sound p h0
  · exact exactChunk1_sound p h1
  · exact exactChunk2_sound p h2
  · exact exactChunk3_sound p h3
  · exact exactChunk4_sound p h4
  · exact exactChunk5_sound p h5
  · exact exactChunk6_sound p h6
  · exact exactChunk7_sound p h7
  · exact exactChunk8_sound p h8
  · exact exactChunk9_sound p h9
  · exact exactChunk10_sound p h10
  · exact exactChunk11_sound p h11
  · exact exactChunk12_sound p h12
  · exact exactChunk13_sound p h13
  · exact exactChunk14_sound p h14
  · exact exactChunk15_sound p h15
  · exact exactChunk16_sound p h16
  · exact exactChunk17_sound p h17

lemma sumPrimesLeNat_1840 : sumPrimesLeNat 1840 = 236673 :=
  (exactChunk17_sound (1840, 236673) (by simp [exactChunk17])).symm

def lowerChunk0 : List (ℕ × List ℕ × ℕ) := [
  (2179, [1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179], 327198),
  (2543, [2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543], 433449),
  (2676, [2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671], 472646),
  (2690, [2677, 2683, 2687, 2689], 483382),
  (2700, [2693, 2699], 488774),
  (2707, [2707], 491481),
  (2718, [2711, 2713], 496905),
  (2739, [2719, 2729, 2731], 505084),
  (2753, [2741, 2749, 2753], 513327),
  (2775, [2767], 516094)
]
lemma lowerChunk0_ok : checkLowerSegs 1840 236673 lowerChunk0 = true := by decide
lemma lowerChunk0_sound : ∀ seg ∈ lowerChunk0, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 1840 236673 lowerChunk0 (by decide) sumPrimesLeNat_1840.ge lowerChunk0_ok

def lowerChunk1 : List (ℕ × List ℕ × ℕ) := [
  (2798, [2777, 2789, 2791, 2797], 527248),
  (2809, [2801, 2803], 532852),
  (2816, [], 532852),
  (2820, [2819], 535671),
  (2828, [], 535671),
  (2832, [], 535671),
  (2851, [2833, 2837, 2843, 2851], 547035),
  (2874, [2857, 2861], 552753),
  (2886, [2879], 555632),
  (2890, [2887], 558519)
]
lemma lowerChunk1_ok : checkLowerSegs 2775 516094 lowerChunk1 = true := by decide
lemma lowerChunk1_sound : ∀ seg ∈ lowerChunk1, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 2775 516094 lowerChunk1 (by decide) (lowerChunk0_sound (2775, [2767], 516094) (by simp [lowerChunk0])) lowerChunk1_ok

def lowerChunk2 : List (ℕ × List ℕ × ℕ) := [
  (2898, [2897], 561416),
  (2914, [2903, 2909], 567228),
  (2926, [2917], 570145),
  (2935, [2927], 573072),
  (2939, [2939], 576011),
  (2947, [], 576011),
  (2976, [2953, 2957, 2963, 2969, 2971], 590824),
  (2998, [], 590824),
  (3037, [2999, 3001, 3011, 3019, 3023, 3037], 608914),
  (3054, [3041, 3049], 615004)
]
lemma lowerChunk2_ok : checkLowerSegs 2890 558519 lowerChunk2 = true := by decide
lemma lowerChunk2_sound : ∀ seg ∈ lowerChunk2, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 2890 558519 lowerChunk2 (by decide) (lowerChunk1_sound (2890, [2887], 558519) (by simp [lowerChunk1])) lowerChunk2_ok

def lowerChunk3 : List (ℕ × List ℕ × ℕ) := [
  (3068, [3061, 3067], 621132),
  (3081, [3079], 624211),
  (3160, [3083, 3089, 3109, 3119, 3121, 3137], 642869),
  (3175, [3163, 3167, 3169], 652368),
  (3179, [], 652368),
  (3209, [3181, 3187, 3191, 3203, 3209], 668339),
  (3218, [3217], 671556),
  (3223, [3221], 674777),
  (3233, [3229], 678006),
  (3248, [], 678006)
]
lemma lowerChunk3_ok : checkLowerSegs 3054 615004 lowerChunk3 = true := by decide
lemma lowerChunk3_sound : ∀ seg ∈ lowerChunk3, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 3054 615004 lowerChunk3 (by decide) (lowerChunk2_sound (3054, [3041, 3049], 615004) (by simp [lowerChunk2])) lowerChunk3_ok

def lowerChunk4 : List (ℕ × List ℕ × ℕ) := [
  (3253, [3251, 3253], 684510),
  (3269, [3257, 3259], 691026),
  (3279, [3271], 694297),
  (3284, [], 694297),
  (3331, [3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331], 720819),
  (3358, [3343, 3347], 727509),
  (3390, [3359, 3361, 3371, 3373, 3389], 744362),
  (3407, [3391, 3407], 751160),
  (3412, [], 751160),
  (3429, [3413], 754573)
]
lemma lowerChunk4_ok : checkLowerSegs 3248 678006 lowerChunk4 = true := by decide
lemma lowerChunk4_sound : ∀ seg ∈ lowerChunk4, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 3248 678006 lowerChunk4 (by decide) (lowerChunk3_sound (3248, [], 678006) (by simp [lowerChunk3])) lowerChunk4_ok

def lowerChunk5 : List (ℕ × List ℕ × ℕ) := [
  (3446, [3433], 758006),
  (3457, [3449, 3457], 764912),
  (3492, [3461, 3463, 3467, 3469, 3491], 782263),
  (3515, [3499, 3511], 789273),
  (3533, [3517, 3527, 3529, 3533], 803379),
  (3551, [3539, 3541, 3547], 814006),
  (3581, [3557, 3559, 3571, 3581], 828274),
  (3606, [3583, 3593], 835450),
  (3637, [3607, 3613, 3617, 3623, 3631, 3637], 857178),
  (3644, [3643], 860821)
]
lemma lowerChunk5_ok : checkLowerSegs 3429 754573 lowerChunk5 = true := by decide
lemma lowerChunk5_sound : ∀ seg ∈ lowerChunk5, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 3429 754573 lowerChunk5 (by decide) (lowerChunk4_sound (3429, [3413], 754573) (by simp [lowerChunk4])) lowerChunk5_ok

def lowerChunk6 : List (ℕ × List ℕ × ℕ) := [
  (3715, [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709], 890299),
  (3734, [3719, 3727, 3733], 901478),
  (3754, [3739], 905217),
  (3782, [3761, 3767, 3769, 3779], 920293),
  (3802, [3793, 3797], 927883),
  (3823, [3803, 3821, 3823], 939330),
  (3837, [3833], 943163),
  (3844, [], 943163),
  (3858, [3847, 3851, 3853], 954714),
  (3923, [3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923], 989801)
]
lemma lowerChunk6_ok : checkLowerSegs 3644 860821 lowerChunk6 = true := by decide
lemma lowerChunk6_sound : ∀ seg ∈ lowerChunk6, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 3644 860821 lowerChunk6 (by decide) (lowerChunk5_sound (3644, [3643], 860821) (by simp [lowerChunk5])) lowerChunk6_ok

def lowerChunk7 : List (ℕ × List ℕ × ℕ) := [
  (3945, [3929, 3931, 3943], 1001604),
  (3953, [3947], 1005551),
  (3990, [3967, 3989], 1013507),
  (3998, [], 1013507),
  (4036, [4001, 4003, 4007, 4013, 4019, 4021, 4027], 1041598),
  (4060, [4049, 4051, 4057], 1053755),
  (4068, [], 1053755),
  (4108, [4073, 4079, 4091, 4093, 4099], 1074190),
  (4116, [4111], 1078301),
  (4140, [4127, 4129, 4133, 4139], 1094829)
]
lemma lowerChunk7_ok : checkLowerSegs 3923 989801 lowerChunk7 = true := by decide
lemma lowerChunk7_sound : ∀ seg ∈ lowerChunk7, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 3923 989801 lowerChunk7 (by decide) (lowerChunk6_sound (3923, [3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923], 989801) (by simp [lowerChunk6])) lowerChunk7_ok

def lowerChunk8 : List (ℕ × List ℕ × ℕ) := [
  (4156, [4153], 1098982),
  (4206, [4157, 4159, 4177, 4201], 1115676),
  (4232, [4211, 4217, 4219, 4229, 4231], 1136783),
  (4266, [4241, 4243, 4253, 4259, 4261], 1158040),
  (4293, [4271, 4273, 4283, 4289], 1175156),
  (4319, [4297], 1179453),
  (4337, [4327, 4337], 1188117),
  (4401, [4339, 4349, 4357, 4363, 4373, 4391, 4397], 1218686),
  (4429, [4409, 4421, 4423], 1231939),
  (4457, [4441, 4447, 4451, 4457], 1249735)
]
lemma lowerChunk8_ok : checkLowerSegs 4140 1094829 lowerChunk8 = true := by decide
lemma lowerChunk8_sound : ∀ seg ∈ lowerChunk8, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 4140 1094829 lowerChunk8 (by decide) (lowerChunk7_sound (4140, [4127, 4129, 4133, 4139], 1094829) (by simp [lowerChunk7])) lowerChunk8_ok

def lowerChunk9 : List (ℕ × List ℕ × ℕ) := [
  (4476, [4463], 1254198),
  (4514, [4481, 4483, 4493, 4507, 4513], 1276675),
  (4563, [4517, 4519, 4523, 4547, 4549, 4561], 1303891),
  (4604, [4567, 4583, 4591, 4597, 4603], 1326832),
  (4624, [4621], 1331453),
  (4728, [4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723], 1392182),
  (4750, [4729, 4733], 1401644),
  (4760, [4751, 4759], 1411154),
  (4782, [], 1411154),
  (4860, [4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831], 1454367)
]
lemma lowerChunk9_ok : checkLowerSegs 4457 1249735 lowerChunk9 = true := by decide
lemma lowerChunk9_sound : ∀ seg ∈ lowerChunk9, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 4457 1249735 lowerChunk9 (by decide) (lowerChunk8_sound (4457, [4441, 4447, 4451, 4457], 1249735) (by simp [lowerChunk8])) lowerChunk9_ok

def lowerChunk10 : List (ℕ × List ℕ × ℕ) := [
  (4882, [4861, 4871, 4877], 1468976),
  (4894, [4889], 1473865),
  (4917, [4903, 4909], 1483677),
  (4999, [4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999], 1548136),
  (5059, [5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059], 1588352),
  (5071, [], 1588352),
  (5096, [5077, 5081, 5087], 1603597),
  (5108, [5099, 5101, 5107], 1618904),
  (5171, [5113, 5119, 5147, 5153, 5167, 5171], 1649774),
  (5184, [5179], 1654953)
]
lemma lowerChunk10_ok : checkLowerSegs 4860 1454367 lowerChunk10 = true := by decide
lemma lowerChunk10_sound : ∀ seg ∈ lowerChunk10, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 4860 1454367 lowerChunk10 (by decide) (lowerChunk9_sound (4860, [4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831], 1454367) (by simp [lowerChunk9])) lowerChunk10_ok

def lowerChunk11 : List (ℕ × List ℕ × ℕ) := [
  (5262, [5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261], 1696737),
  (5329, [5273, 5279, 5281, 5297, 5303, 5309, 5323], 1733802),
  (5426, [5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419], 1793049),
  (5454, [5431, 5437, 5441, 5443, 5449], 1820250),
  (5511, [5471, 5477, 5479, 5483, 5501, 5503, 5507], 1858671),
  (5540, [5519, 5521, 5527, 5531], 1880769),
  (5584, [5557, 5563, 5569, 5573, 5581], 1908612),
  (5645, [5591, 5623, 5639, 5641], 1931106),
  (5675, [5647, 5651, 5653, 5657, 5659, 5669], 1965042),
  (5722, [5683, 5689, 5693, 5701, 5711, 5717], 1999236)
]
lemma lowerChunk11_ok : checkLowerSegs 5184 1654953 lowerChunk11 = true := by decide
lemma lowerChunk11_sound : ∀ seg ∈ lowerChunk11, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 5184 1654953 lowerChunk11 (by decide) (lowerChunk10_sound (5184, [5179], 1654953) (by simp [lowerChunk10])) lowerChunk11_ok

def lowerChunk12 : List (ℕ × List ℕ × ℕ) := [
  (5769, [5737, 5741, 5743, 5749], 2022206),
  (5833, [5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827], 2068628),
  (5915, [5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903], 2139024),
  (5983, [5923, 5927, 5939, 5953, 5981], 2168747),
  (6069, [5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067], 2223028),
  (6141, [6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133], 2277959),
  (6195, [6143, 6151, 6163, 6173], 2302589),
  (6232, [6197, 6199, 6203, 6211, 6217, 6221, 6229], 2346066),
  (6345, [6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343], 2440497),
  (6364, [6353, 6359, 6361], 2459570)
]
lemma lowerChunk12_ok : checkLowerSegs 5722 1999236 lowerChunk12 = true := by decide
lemma lowerChunk12_sound : ∀ seg ∈ lowerChunk12, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 5722 1999236 lowerChunk12 (by decide) (lowerChunk11_sound (5722, [5683, 5689, 5693, 5701, 5711, 5717], 1999236) (by simp [lowerChunk11])) lowerChunk12_ok

def lowerChunk13 : List (ℕ × List ℕ × ℕ) := [
  (6423, [6367, 6373, 6379, 6389, 6397, 6421], 2497896),
  (6482, [6427, 6449, 6451, 6469, 6473, 6481], 2536646),
  (6523, [6491, 6521], 2549658),
  (6543, [6529], 2556187),
  (6647, [6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637], 2635161),
  (6775, [6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763], 2735692),
  (6797, [6779, 6781, 6791, 6793], 2762836),
  (6842, [6803, 6823, 6827, 6829, 6833, 6841], 2803792),
  (6909, [6857, 6863, 6869, 6871, 6883, 6899, 6907], 2851941),
  (6978, [6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977], 2914500)
]
lemma lowerChunk13_ok : checkLowerSegs 6364 2459570 lowerChunk13 = true := by decide
lemma lowerChunk13_sound : ∀ seg ∈ lowerChunk13, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 6364 2459570 lowerChunk13 (by decide) (lowerChunk12_sound (6364, [6353, 6359, 6361], 2459570) (by simp [lowerChunk12])) lowerChunk13_ok

def lowerChunk14 : List (ℕ × List ℕ × ℕ) := [
  (7002, [6983, 6991, 6997, 7001], 2942472),
  (7073, [7013, 7019, 7027, 7039, 7043, 7057, 7069], 2991739),
  (7145, [7079, 7103, 7109, 7121, 7127, 7129], 3034407),
  (7269, [7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253], 3135333),
  (7345, [7283, 7297, 7307, 7309, 7321, 7331, 7333], 3186514),
  (7371, [7349, 7351, 7369], 3208583),
  (7449, [7393, 7411, 7417, 7433], 3238237),
  (7530, [7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529], 3328113),
  (7667, [7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649], 3457082),
  (7752, [7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741], 3541793)
]
lemma lowerChunk14_ok : checkLowerSegs 6978 2914500 lowerChunk14 = true := by decide
lemma lowerChunk14_sound : ∀ seg ∈ lowerChunk14, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 6978 2914500 lowerChunk14 (by decide) (lowerChunk13_sound (6978, [6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977], 2914500) (by simp [lowerChunk13])) lowerChunk14_ok

def lowerChunk15 : List (ℕ × List ℕ × ℕ) := [
  (8019, [7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017], 3762603),
  (8050, [8039], 3770642),
  (8240, [8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237], 3957991),
  (8338, [8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329], 4049164),
  (8405, [8353, 8363, 8369, 8377, 8387, 8389], 4099402),
  (8542, [8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539], 4218060),
  (8612, [8543, 8563, 8573, 8581, 8597, 8599, 8609], 4278125),
  (8756, [8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753], 4451911),
  (8981, [8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971], 4664791),
  (9058, [8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049], 4745984)
]
lemma lowerChunk15_ok : checkLowerSegs 7752 3541793 lowerChunk15 = true := by decide
lemma lowerChunk15_sound : ∀ seg ∈ lowerChunk15, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 7752 3541793 lowerChunk15 (by decide) (lowerChunk14_sound (7752, [7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741], 3541793) (by simp [lowerChunk14])) lowerChunk15_ok

def lowerChunk16 : List (ℕ × List ℕ × ℕ) := [
  (9098, [9059, 9067, 9091], 4773201),
  (9177, [9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173], 4855452),
  (9341, [9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341], 5031381),
  (9467, [9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467], 5191396),
  (9554, [9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551], 5286538),
  (9686, [9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679], 5402150),
  (9731, [9689, 9697, 9719, 9721], 5440976),
  (9962, [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949], 5716456),
  (10010, [9967, 9973, 10007, 10009], 5756412),
  (10255, [10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253], 6020044)
]
lemma lowerChunk16_ok : checkLowerSegs 9058 4745984 lowerChunk16 = true := by decide
lemma lowerChunk16_sound : ∀ seg ∈ lowerChunk16, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 9058 4745984 lowerChunk16 (by decide) (lowerChunk15_sound (9058, [8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049], 4745984) (by simp [lowerChunk15])) lowerChunk16_ok

def lowerChunk17 : List (ℕ × List ℕ × ℕ) := [
  (10459, [10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459], 6258159),
  (10564, [10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559], 6352718),
  (10782, [10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781], 6608854),
  (10951, [10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949], 6793697),
  (11066, [10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059], 6903779),
  (11244, [11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243], 7115544),
  (11428, [11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423], 7330811),
  (11683, [11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681], 7607927),
  (11881, [11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867], 7855356),
  (12018, [11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011], 8058453)
]
lemma lowerChunk17_ok : checkLowerSegs 10255 6020044 lowerChunk17 = true := by decide
lemma lowerChunk17_sound : ∀ seg ∈ lowerChunk17, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 10255 6020044 lowerChunk17 (by decide) (lowerChunk16_sound (10255, [10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253], 6020044) (by simp [lowerChunk16])) lowerChunk17_ok

def lowerChunk18 : List (ℕ × List ℕ × ℕ) := [
  (12087, [12037, 12041, 12043, 12049, 12071, 12073], 8130767),
  (12446, [12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437], 8609064),
  (12671, [12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671], 8973307),
  (13103, [12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103], 9553732),
  (13231, [13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229], 9738092),
  (13400, [13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399], 9951196),
  (13486, [13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477], 10072203),
  (13662, [13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649], 10275788),
  (14057, [13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057], 10898781),
  (14315, [14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303], 11182409)
]
lemma lowerChunk18_ok : checkLowerSegs 12018 8058453 lowerChunk18 = true := by decide
lemma lowerChunk18_sound : ∀ seg ∈ lowerChunk18, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 12018 8058453 lowerChunk18 (by decide) (lowerChunk17_sound (12018, [11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011], 8058453) (by simp [lowerChunk17])) lowerChunk18_ok

def lowerChunk19 : List (ℕ × List ℕ × ℕ) := [
  (14723, [14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723], 11835730),
  (14820, [14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813], 12012908),
  (14926, [14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923], 12191294),
  (15141, [14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139], 12522204),
  (15477, [15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473], 13119565),
  (15592, [15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583], 13274977),
  (15947, [15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937], 13905611),
  (16320, [15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319], 14470146)
]
lemma lowerChunk19_ok : checkLowerSegs 14315 11182409 lowerChunk19 = true := by decide
lemma lowerChunk19_sound : ∀ seg ∈ lowerChunk19, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 14315 11182409 lowerChunk19 (by decide) (lowerChunk18_sound (14315, [14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303], 11182409) (by simp [lowerChunk18])) lowerChunk19_ok

def lowerChunk20 : List (ℕ × List ℕ × ℕ) := [
  (16710, [16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703], 15131058),
  (17183, [16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183], 15894133),
  (17403, [17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401], 16309421),
  (17549, [17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539], 16571522),
  (17981, [17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981], 17371361),
  (18001, [17987, 17989], 17407337),
  (18315, [18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313], 18061527),
  (18477, [18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461], 18355989)
]
lemma lowerChunk20_ok : checkLowerSegs 16320 14470146 lowerChunk20 = true := by decide
lemma lowerChunk20_sound : ∀ seg ∈ lowerChunk20, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 16320 14470146 lowerChunk20 (by decide) (lowerChunk19_sound (16320, [15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319], 14470146) (by simp [lowerChunk19])) lowerChunk20_ok

def lowerChunk21 : List (ℕ × List ℕ × ℕ) := [
  (18808, [18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803], 18915445),
  (19333, [18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333], 19774962),
  (19753, [19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753], 20654119),
  (19878, [19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867], 20891909),
  (20297, [19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297], 21795666),
  (20753, [20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753], 22719417)
]
lemma lowerChunk21_ok : checkLowerSegs 18477 18355989 lowerChunk21 = true := by decide
lemma lowerChunk21_sound : ∀ seg ∈ lowerChunk21, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 18477 18355989 lowerChunk21 (by decide) (lowerChunk20_sound (18477, [18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461], 18355989) (by simp [lowerChunk20])) lowerChunk21_ok

def lowerChunk22 : List (ℕ × List ℕ × ℕ) := [
  (21076, [20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067], 23389093),
  (21290, [21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283], 23833916),
  (21713, [21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713], 24801743),
  (21732, [21727], 24823470),
  (21959, [21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943], 25325639),
  (22381, [21961, 21977, 21991, 21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381], 26322834),
  (22817, [22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817], 27340639),
  (23172, [22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167], 28145934)
]
lemma lowerChunk22_ok : checkLowerSegs 20753 22719417 lowerChunk22 = true := by decide
lemma lowerChunk22_sound : ∀ seg ∈ lowerChunk22, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 20753 22719417 lowerChunk22 (by decide) (lowerChunk21_sound (20753, [20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753], 22719417) (by simp [lowerChunk21])) lowerChunk22_ok

def lowerChunk23 : List (ℕ × List ℕ × ℕ) := [
  (23431, [23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431], 28704988),
  (23869, [23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869], 29769773),
  (24244, [23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239], 30803994),
  (24793, [24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793], 31907679),
  (25115, [24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111], 32631256),
  (25579, [25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579], 33771305),
  (25731, [25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717], 34181615)
]
lemma lowerChunk23_ok : checkLowerSegs 23172 28145934 lowerChunk23 = true := by decide
lemma lowerChunk23_sound : ∀ seg ∈ lowerChunk23, seg.2.2 ≤ sumPrimesLeNat seg.1 :=
  checkLowerSegs_sound 23172 28145934 lowerChunk23 (by decide) (lowerChunk22_sound (23172, [22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167], 28145934) (by simp [lowerChunk22])) lowerChunk23_ok

def lowerSegs : List (ℕ × List ℕ × ℕ) := lowerChunk0 ++ lowerChunk1 ++ lowerChunk2 ++ lowerChunk3 ++ lowerChunk4 ++ lowerChunk5 ++ lowerChunk6 ++ lowerChunk7 ++ lowerChunk8 ++ lowerChunk9 ++ lowerChunk10 ++ lowerChunk11 ++ lowerChunk12 ++ lowerChunk13 ++ lowerChunk14 ++ lowerChunk15 ++ lowerChunk16 ++ lowerChunk17 ++ lowerChunk18 ++ lowerChunk19 ++ lowerChunk20 ++ lowerChunk21 ++ lowerChunk22 ++ lowerChunk23

lemma lowerSegs_sound : ∀ seg ∈ lowerSegs, seg.2.2 ≤ sumPrimesLeNat seg.1 := by
  have hsplit : ∀ x, x ∈ lowerSegs → x ∈ lowerChunk0 ∨ x ∈ lowerChunk1 ∨ x ∈ lowerChunk2 ∨ x ∈ lowerChunk3 ∨ x ∈ lowerChunk4 ∨ x ∈ lowerChunk5 ∨ x ∈ lowerChunk6 ∨ x ∈ lowerChunk7 ∨ x ∈ lowerChunk8 ∨ x ∈ lowerChunk9 ∨ x ∈ lowerChunk10 ∨ x ∈ lowerChunk11 ∨ x ∈ lowerChunk12 ∨ x ∈ lowerChunk13 ∨ x ∈ lowerChunk14 ∨ x ∈ lowerChunk15 ∨ x ∈ lowerChunk16 ∨ x ∈ lowerChunk17 ∨ x ∈ lowerChunk18 ∨ x ∈ lowerChunk19 ∨ x ∈ lowerChunk20 ∨ x ∈ lowerChunk21 ∨ x ∈ lowerChunk22 ∨ x ∈ lowerChunk23 := by
    intro x hx; unfold lowerSegs at hx
    simpa [List.mem_append, or_assoc] using hx
  intro seg hseg
  rcases hsplit seg hseg with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23
  · exact lowerChunk0_sound seg h0
  · exact lowerChunk1_sound seg h1
  · exact lowerChunk2_sound seg h2
  · exact lowerChunk3_sound seg h3
  · exact lowerChunk4_sound seg h4
  · exact lowerChunk5_sound seg h5
  · exact lowerChunk6_sound seg h6
  · exact lowerChunk7_sound seg h7
  · exact lowerChunk8_sound seg h8
  · exact lowerChunk9_sound seg h9
  · exact lowerChunk10_sound seg h10
  · exact lowerChunk11_sound seg h11
  · exact lowerChunk12_sound seg h12
  · exact lowerChunk13_sound seg h13
  · exact lowerChunk14_sound seg h14
  · exact lowerChunk15_sound seg h15
  · exact lowerChunk16_sound seg h16
  · exact lowerChunk17_sound seg h17
  · exact lowerChunk18_sound seg h18
  · exact lowerChunk19_sound seg h19
  · exact lowerChunk20_sound seg h20
  · exact lowerChunk21_sound seg h21
  · exact lowerChunk22_sound seg h22
  · exact lowerChunk23_sound seg h23

end PrimeSumTightL1.LeafData
