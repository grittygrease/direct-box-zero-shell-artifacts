import DelsarteThetaTailLean4.ShellDelsarte
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace DelsarteThetaTailLean4

open scoped BigOperators

noncomputable section

/-! ### Reed--Muller code `RM(1,4)` -/

def bitVal (k : ℕ) (i : Fin 16) : ZMod 2 :=
  if i.val.testBit k then 1 else 0

def rm14Codeword (a₀ a₁ a₂ a₃ a₄ : ZMod 2) (i : Fin 16) : ZMod 2 :=
  a₀ + a₁ * bitVal 0 i + a₂ * bitVal 1 i + a₃ * bitVal 2 i + a₄ * bitVal 3 i

def rm14CodewordF (a : Fin 5 → ZMod 2) : Fin 16 → ZMod 2 :=
  rm14Codeword (a 0) (a 1) (a 2) (a 3) (a 4)

def wordWeight (v : Fin 16 → ZMod 2) : ℕ :=
  ((List.finRange 16).filter (fun i : Fin 16 => decide (v i ≠ 0))).length

lemma wordWeight_eq_card_filter (v : Fin 16 → ZMod 2) :
    wordWeight v = (Finset.univ.filter (fun i : Fin 16 => v i ≠ 0)).card := by
  unfold wordWeight
  have hnodup : ((List.finRange 16).filter (fun i : Fin 16 => decide (v i ≠ 0))).Nodup :=
    (List.nodup_finRange 16).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  rw [List.toFinset_filter]
  have hto : (List.finRange 16).toFinset = (Finset.univ : Finset (Fin 16)) := by
    ext i
    simp
  rw [hto]
  rfl

lemma rm14CodewordF_zero : rm14CodewordF 0 = fun _ => 0 := by
  funext i
  simp [rm14CodewordF, rm14Codeword, bitVal]

lemma rm14CodewordF_add (a b : Fin 5 → ZMod 2) (i : Fin 16) :
    rm14CodewordF (a + b) i = rm14CodewordF a i + rm14CodewordF b i := by
  simp only [rm14CodewordF, rm14Codeword, Pi.add_apply]
  ring

lemma rm14CodewordF_smul (c : ZMod 2) (a : Fin 5 → ZMod 2) (i : Fin 16) :
    c * rm14CodewordF a i = rm14CodewordF (fun k => c * a k) i := by
  simp only [rm14CodewordF, rm14Codeword]
  ring

lemma rm14CodewordF_add_closure (a b : Fin 5 → ZMod 2) :
    ∃ c : Fin 5 → ZMod 2, ∀ i : Fin 16,
      rm14CodewordF c i = rm14CodewordF a i + rm14CodewordF b i := by
  exact ⟨a + b, fun i => rm14CodewordF_add a b i⟩

lemma zmod2_sq_eq_self (x : ZMod 2) : x ^ 2 = x := by
  revert x
  decide

lemma rm14_weight_cases (a : Fin 5 → ZMod 2) :
    wordWeight (rm14CodewordF a) = 0 ∨ wordWeight (rm14CodewordF a) = 8 ∨
      wordWeight (rm14CodewordF a) = 16 := by
  revert a
  decide

lemma rm14_weight8_card :
    Fintype.card {a : Fin 5 → ZMod 2 // wordWeight (rm14CodewordF a) = 8} = 30 := by
  decide

lemma rm14_weight_zero_apply (a : Fin 5 → ZMod 2)
    (h : wordWeight (rm14CodewordF a) = 0) (i : Fin 16) :
    rm14CodewordF a i = 0 := by
  by_contra hne
  have hcard := wordWeight_eq_card_filter (rm14CodewordF a)
  rw [h] at hcard
  have hmem : i ∈ Finset.univ.filter (fun j : Fin 16 => rm14CodewordF a j ≠ 0) := by
    simp [hne]
  have hpos : 0 < (Finset.univ.filter (fun j : Fin 16 => rm14CodewordF a j ≠ 0)).card :=
    Finset.card_pos.mpr ⟨i, hmem⟩
  omega

/-! ### Integral Barnes--Wall lattice `BW_16` -/

def IsBW16 (v : Fin 16 → ℤ) : Prop :=
  (∃ a : Fin 5 → ZMod 2, ∀ i : Fin 16, (v i : ZMod 2) = rm14CodewordF a i) ∧
    (4 : ℤ) ∣ ∑ i : Fin 16, v i

lemma int_sq_ge_one_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  have hpos : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  omega

lemma wordWeight_le_sum_sq {v : Fin 16 → ℤ} {a : Fin 5 → ZMod 2}
    (h : ∀ i : Fin 16, (v i : ZMod 2) = rm14CodewordF a i) :
    (wordWeight (rm14CodewordF a) : ℤ) ≤ ∑ i : Fin 16, (v i) ^ 2 := by
  rw [wordWeight_eq_card_filter]
  let T := Finset.univ.filter (fun i : Fin 16 => rm14CodewordF a i ≠ 0)
  have hcard : ((T.card : ℕ) : ℤ) = ∑ i ∈ T, (1 : ℤ) := by simp
  rw [hcard]
  have hstep : ∑ i ∈ T, (1 : ℤ) ≤ ∑ i ∈ T, (v i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hne : rm14CodewordF a i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hne' : (v i : ZMod 2) ≠ 0 := by
      intro h0
      apply hne
      rw [← h i, h0]
    have hz : v i ≠ 0 := by
      intro h0
      apply hne'
      rw [h0]
      decide
    exact int_sq_ge_one_of_ne_zero hz
  have hsubset : ∑ i ∈ T, (v i) ^ 2 ≤ ∑ i : Fin 16, (v i) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i _
      simp
    · intro i _ _
      exact sq_nonneg (v i)
  omega

lemma even_sum_sq_of_even_sum {k : Fin 16 → ℤ} (hk : Even (∑ i : Fin 16, k i)) :
    Even (∑ i : Fin 16, (k i) ^ 2) := by
  have hcast : (((∑ i : Fin 16, (k i) ^ 2 : ℤ) : ZMod 2)) = 0 := by
    calc (((∑ i : Fin 16, (k i) ^ 2 : ℤ) : ZMod 2))
        = ∑ i : Fin 16, ((k i : ℤ) : ZMod 2) ^ 2 := by
          push_cast
          rfl
      _ = ∑ i : Fin 16, ((k i : ℤ) : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro i _
          exact zmod2_sq_eq_self _
      _ = (((∑ i : Fin 16, k i : ℤ) : ZMod 2)) := by
          push_cast
          rfl
      _ = 0 := ZMod.intCast_eq_zero_iff_even.mpr hk
  exact ZMod.intCast_eq_zero_iff_even.mp hcast

lemma sum_sq_pos_of_ne_zero {k : Fin 16 → ℤ} (hk : k ≠ 0) :
    0 < ∑ i : Fin 16, (k i) ^ 2 := by
  have hex : ∃ i : Fin 16, k i ≠ 0 := by
    by_contra hnone
    apply hk
    funext i
    by_contra hi
    exact hnone ⟨i, hi⟩
  rcases hex with ⟨i, hi⟩
  have hpos : 0 < (k i) ^ 2 := sq_pos_of_ne_zero hi
  have hle : (k i) ^ 2 ≤ ∑ j : Fin 16, (k j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  omega

lemma IsBW16_min_sqNorm (v : Fin 16 → ℤ) (hv : IsBW16 v) (hne : v ≠ 0) :
    8 ≤ ∑ i : Fin 16, (v i) ^ 2 := by
  rcases hv with ⟨⟨a, ha⟩, hdiv⟩
  rcases rm14_weight_cases a with h0 | h8 | h16
  · have hall0 : ∀ i : Fin 16, (v i : ZMod 2) = 0 := by
      intro i
      rw [ha i]
      exact rm14_weight_zero_apply a h0 i
    have heven : ∀ i : Fin 16, Even (v i) := by
      intro i
      exact ZMod.intCast_eq_zero_iff_even.mp (hall0 i)
    let k : Fin 16 → ℤ := fun i => v i / 2
    have hvk : ∀ i : Fin 16, v i = 2 * k i := by
      intro i
      dsimp [k]
      exact (Int.two_mul_ediv_two_of_even (heven i)).symm
    have hsumv : ∑ i : Fin 16, v i = 2 * ∑ i : Fin 16, k i := by
      calc ∑ i : Fin 16, v i = ∑ i : Fin 16, 2 * k i :=
            Finset.sum_congr rfl (fun i _ => hvk i)
        _ = 2 * ∑ i : Fin 16, k i := by rw [Finset.mul_sum]
    have hk_even : Even (∑ i : Fin 16, k i) := by
      rcases hdiv with ⟨m, hm⟩
      have h2 : 2 * ∑ i : Fin 16, k i = 2 * (2 * m) := by
        rw [← hsumv, hm]
        ring
      have hS : ∑ i : Fin 16, k i = 2 * m := by omega
      exact ⟨m, by omega⟩
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hne
      funext i
      rw [hvk i, hk0]
      simp
    have hsq_even : Even (∑ i : Fin 16, (k i) ^ 2) :=
      even_sum_sq_of_even_sum hk_even
    have hsq_pos : 0 < ∑ i : Fin 16, (k i) ^ 2 := sum_sq_pos_of_ne_zero hk_ne
    have hsq_ge2 : 2 ≤ ∑ i : Fin 16, (k i) ^ 2 := by
      rcases hsq_even with ⟨r, hr⟩
      omega
    have hscale : ∑ i : Fin 16, (v i) ^ 2 = 4 * ∑ i : Fin 16, (k i) ^ 2 := by
      calc ∑ i : Fin 16, (v i) ^ 2 = ∑ i : Fin 16, (2 * k i) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => by rw [hvk i])
        _ = ∑ i : Fin 16, 4 * (k i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = 4 * ∑ i : Fin 16, (k i) ^ 2 := by rw [Finset.mul_sum]
    omega
  · have hw := wordWeight_le_sum_sq ha
    omega
  · have hw := wordWeight_le_sum_sq ha
    omega

/-! ### Integer basis of `BW_16` -/

def bwEntry (i j : ℕ) : ℤ :=
  if j = 0 then (if i = 0 then 4 else 0)
  else if j = 1 then (if i = 1 then 2 else if i = 0 then -2 else 0)
  else if j = 2 then (if i = 2 then 2 else if i = 1 then -2 else 0)
  else if j = 3 then (if i = 3 then 2 else if i = 2 then -2 else 0)
  else if j = 4 then (if i = 4 then 2 else if i = 3 then -2 else 0)
  else if j = 5 then (if i = 5 then 2 else if i = 4 then -2 else 0)
  else if j = 6 then (if i = 6 then 2 else if i = 5 then -2 else 0)
  else if j = 7 then (if i < 8 then 1 else 0)
  else if j = 8 then (if i = 8 then 2 else if i = 6 then -2 else 0)
  else if j = 9 then (if i = 9 then 2 else if i = 8 then -2 else 0)
  else if j = 10 then (if i = 10 then 2 else if i = 9 then -2 else 0)
  else if j = 11 then
    (if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 then 1 else 0)
  else if j = 12 then (if i = 12 then 2 else if i = 0 then 2 else 0)
  else if j = 13 then
    (if i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 12 ∨ i = 13 then 1 else 0)
  else if j = 14 then (if i % 2 = 0 then 1 else 0)
  else if j = 15 then 1
  else 0

def B_int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of (fun i j => bwEntry i.val j.val)

lemma B_int_isUpperTriangular : B_int.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [B_int, bwEntry] at hij ⊢

lemma B_int_det : B_int.det = 4096 := by
  rw [Matrix.det_of_isUpperTriangular B_int_isUpperTriangular]
  norm_num [Fin.prod_univ_succ, B_int, bwEntry]

lemma IsBW16_zero : IsBW16 0 := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · intro i
    simp [rm14CodewordF_zero]
  · norm_num

lemma IsBW16_add {v w : Fin 16 → ℤ} (hv : IsBW16 v) (hw : IsBW16 w) :
    IsBW16 (v + w) := by
  rcases hv with ⟨⟨a, ha⟩, hda⟩
  rcases hw with ⟨⟨b, hb⟩, hdb⟩
  rcases rm14CodewordF_add_closure a b with ⟨c, hc⟩
  refine ⟨⟨c, ?_⟩, ?_⟩
  · intro i
    simp only [Pi.add_apply, Int.cast_add, ha i, hb i]
    rw [hc i]
  · have hsum : ∑ i : Fin 16, (v + w) i = ∑ i : Fin 16, v i + ∑ i : Fin 16, w i :=
      Finset.sum_add_distrib
    rw [hsum]
    exact dvd_add hda hdb

lemma IsBW16_smul (c : ℤ) {v : Fin 16 → ℤ} (hv : IsBW16 v) :
    IsBW16 (fun i => c * v i) := by
  rcases hv with ⟨⟨a, ha⟩, hdv⟩
  refine ⟨⟨fun k => (c : ZMod 2) * a k, ?_⟩, ?_⟩
  · intro i
    have hcast : ((c * v i : ℤ) : ZMod 2) = (c : ZMod 2) * (v i : ZMod 2) := by
      exact Int.cast_mul c (v i)
    rw [hcast, ha i]
    exact rm14CodewordF_smul (c : ZMod 2) a i
  · rcases hdv with ⟨m, hm⟩
    refine ⟨c * m, ?_⟩
    calc ∑ i : Fin 16, c * v i = c * ∑ i : Fin 16, v i := by rw [Finset.mul_sum]
      _ = c * (4 * m) := by rw [hm]
      _ = 4 * (c * m) := by ring

lemma IsBW16_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 16 → ℤ)
    (h : ∀ x ∈ s, IsBW16 (f x)) :
    IsBW16 (fun i => ∑ x ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero : (fun i : Fin 16 => ∑ x ∈ (∅ : Finset ι), f x i) = 0 := by
        funext i
        simp
      rw [hzero]
      exact IsBW16_zero
  | insert x s hx ih =>
      have hfx : IsBW16 (f x) := h x (Finset.mem_insert_self x s)
      have hs : IsBW16 (fun i => ∑ y ∈ s, f y i) :=
        ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      have hsum : (fun i : Fin 16 => ∑ y ∈ insert x s, f y i)
          = f x + (fun i => ∑ y ∈ s, f y i) := by
        funext i
        simp [Finset.sum_insert hx]
      rw [hsum]
      exact IsBW16_add hfx hs

def pivotCoeff (j : Fin 16) : Fin 5 → ZMod 2 :=
  fun k =>
    if j.val = 7 then (if k = 0 ∨ k = 4 then 1 else 0)
    else if j.val = 11 then (if k = 0 ∨ k = 3 then 1 else 0)
    else if j.val = 13 then (if k = 0 ∨ k = 2 then 1 else 0)
    else if j.val = 14 then (if k = 0 ∨ k = 1 then 1 else 0)
    else if j.val = 15 then (if k = 0 then 1 else 0)
    else 0

lemma bwCol_isBW16 (j : Fin 16) : IsBW16 (fun i : Fin 16 => B_int i j) := by
  refine ⟨⟨pivotCoeff j, ?_⟩, ?_⟩
  · fin_cases j <;> decide
  · fin_cases j <;> decide

lemma B_int_mulVec_isBW16 (n : Fin 16 → ℤ) :
    IsBW16 (fun i : Fin 16 => B_int.mulVec n i) := by
  have hsum : (fun i : Fin 16 => B_int.mulVec n i)
      = fun i : Fin 16 => ∑ j : Fin 16, n j * B_int i j := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm (B_int i j) (n j)
  rw [hsum]
  apply IsBW16_finset_sum
  intro j _
  exact IsBW16_smul (n j) (bwCol_isBW16 j)

def bw16Scale : ℝ := Real.sqrt ((767 : ℝ) / 8192)

def bw16Matrix : Matrix (Fin 16) (Fin 16) ℝ :=
  bw16Scale • (B_int.map (Int.cast : ℤ → ℝ))

lemma bw16Scale_sq : bw16Scale ^ 2 = (767 : ℝ) / 8192 := by
  unfold bw16Scale
  rw [Real.sq_sqrt (by norm_num)]

lemma bw16Scale_ne_zero : bw16Scale ≠ 0 := by
  have hpos : 0 < (767 : ℝ) / 8192 := by norm_num
  unfold bw16Scale
  exact (Real.sqrt_pos.mpr hpos).ne'

lemma bw16Matrix_det_ne_zero : bw16Matrix.det ≠ 0 := by
  have hdet_int : (B_int.map (Int.cast : ℤ → ℝ)).det = 4096 := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ) B_int
    rw [B_int_det] at hmap
    norm_num at hmap
    exact hmap.symm
  unfold bw16Matrix
  rw [Matrix.det_smul, hdet_int]
  have hcard : Fintype.card (Fin 16) = 16 := by simp
  rw [hcard]
  exact mul_ne_zero (pow_ne_zero 16 bw16Scale_ne_zero) (by norm_num)

def bw16Lattice : FullRankLattice 16 :=
  ⟨bw16Matrix, bw16Matrix_det_ne_zero⟩

lemma bw16Lattice_vec_eq (n : Fin 16 → ℤ) (i : Fin 16) :
    bw16Lattice.vec n i = bw16Scale * (((B_int.mulVec n) i : ℤ) : ℝ) := by
  simp only [FullRankLattice.vec, bw16Lattice, bw16Matrix, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hcastsum : (((∑ j : Fin 16, B_int i j * n j : ℤ) : ℝ))
      = ∑ j : Fin 16, (B_int i j : ℝ) * (n j : ℝ) := by
    push_cast
    rfl
  rw [hcastsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma bw16Lattice_sqNorm_eq (n : Fin 16 → ℤ) :
    bw16Lattice.sqNorm n =
      ((767 : ℝ) / 8192) * (((∑ i : Fin 16, (B_int.mulVec n i) ^ 2 : ℤ)) : ℝ) := by
  rw [FullRankLattice.sqNorm]
  have hterm : ∀ i : Fin 16,
      (bw16Lattice.vec n i) ^ 2 =
        bw16Scale ^ 2 * (((B_int.mulVec n i : ℤ) : ℝ) ^ 2) := by
    intro i
    rw [bw16Lattice_vec_eq n i]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, bw16Scale_sq]
  congr 1
  push_cast
  rfl

lemma bw16Lattice_hasMinSqNorm : HasMinSqNorm bw16Lattice ((767 : ℝ) / 1024) := by
  intro n hn
  let v : Fin 16 → ℤ := fun i => B_int.mulVec n i
  have hv_bw : IsBW16 v := B_int_mulVec_isBW16 n
  have hdet_ne : B_int.det ≠ 0 := by
    rw [B_int_det]
    norm_num
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hn
    have hmul : B_int.mulVec n = 0 := hv0
    exact Matrix.mulVec_injective_of_det_ne_zero hdet_ne (by rw [hmul]; simp)
  have hmin := IsBW16_min_sqNorm v hv_bw hv_ne
  have hsq := bw16Lattice_sqNorm_eq n
  have hmin_real : (8 : ℝ) ≤ (((∑ i : Fin 16, (v i) ^ 2 : ℤ)) : ℝ) := by
    exact_mod_cast hmin
  rw [hsq]
  have hcoef : (0 : ℝ) ≤ (767 : ℝ) / 8192 := by norm_num
  nlinarith

/-! ### Range characterization of `B_int` -/

def pivotPart (v : Fin 16 → ℤ) : Fin 16 → ℤ :=
  fun j =>
    if j.val = 15 then v 15
    else if j.val = 7 then v 7 - v 15
    else if j.val = 11 then v 11 - v 15
    else if j.val = 13 then v 13 - v 15
    else if j.val = 14 then v 14 - v 15
    else 0

def pivotVec (v : Fin 16 → ℤ) : Fin 16 → ℤ :=
  B_int.mulVec (pivotPart v)

lemma pivotVec_at_7 (v : Fin 16 → ℤ) : pivotVec v 7 = v 7 := by
  simp [pivotVec, B_int, bwEntry, pivotPart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma pivotVec_at_11 (v : Fin 16 → ℤ) : pivotVec v 11 = v 11 := by
  simp [pivotVec, B_int, bwEntry, pivotPart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma pivotVec_at_13 (v : Fin 16 → ℤ) : pivotVec v 13 = v 13 := by
  simp [pivotVec, B_int, bwEntry, pivotPart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma pivotVec_at_14 (v : Fin 16 → ℤ) : pivotVec v 14 = v 14 := by
  simp [pivotVec, B_int, bwEntry, pivotPart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma pivotVec_at_15 (v : Fin 16 → ℤ) : pivotVec v 15 = v 15 := by
  simp [pivotVec, B_int, bwEntry, pivotPart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma pivotVec_isBW16 (v : Fin 16 → ℤ) : IsBW16 (pivotVec v) := by
  simpa [pivotVec] using B_int_mulVec_isBW16 (pivotPart v)

lemma rm14CodewordF_restrict_injective {a b : Fin 5 → ZMod 2}
    (h7 : rm14CodewordF a 7 = rm14CodewordF b 7)
    (h11 : rm14CodewordF a 11 = rm14CodewordF b 11)
    (h13 : rm14CodewordF a 13 = rm14CodewordF b 13)
    (h14 : rm14CodewordF a 14 = rm14CodewordF b 14)
    (h15 : rm14CodewordF a 15 = rm14CodewordF b 15) : a = b := by
  have at7 : ∀ a : Fin 5 → ZMod 2,
      rm14CodewordF a 7 = a 0 + a 1 + a 2 + a 3 := by decide
  have at11 : ∀ a : Fin 5 → ZMod 2,
      rm14CodewordF a 11 = a 0 + a 1 + a 2 + a 4 := by decide
  have at13 : ∀ a : Fin 5 → ZMod 2,
      rm14CodewordF a 13 = a 0 + a 1 + a 3 + a 4 := by decide
  have at14 : ∀ a : Fin 5 → ZMod 2,
      rm14CodewordF a 14 = a 0 + a 2 + a 3 + a 4 := by decide
  have at15 : ∀ a : Fin 5 → ZMod 2,
      rm14CodewordF a 15 = a 0 + a 1 + a 2 + a 3 + a 4 := by decide
  have h7' : a 0 + a 1 + a 2 + a 3 = b 0 + b 1 + b 2 + b 3 := by
    rw [← at7 a, ← at7 b]
    exact h7
  have h11' : a 0 + a 1 + a 2 + a 4 = b 0 + b 1 + b 2 + b 4 := by
    rw [← at11 a, ← at11 b]
    exact h11
  have h13' : a 0 + a 1 + a 3 + a 4 = b 0 + b 1 + b 3 + b 4 := by
    rw [← at13 a, ← at13 b]
    exact h13
  have h14' : a 0 + a 2 + a 3 + a 4 = b 0 + b 2 + b 3 + b 4 := by
    rw [← at14 a, ← at14 b]
    exact h14
  have h15' : a 0 + a 1 + a 2 + a 3 + a 4 = b 0 + b 1 + b 2 + b 3 + b 4 := by
    rw [← at15 a, ← at15 b]
    exact h15
  have ha4 : a 4 = b 4 := by
    calc a 4 = (a 0 + a 1 + a 2 + a 3 + a 4) - (a 0 + a 1 + a 2 + a 3) := by ring
      _ = (b 0 + b 1 + b 2 + b 3 + b 4) - (b 0 + b 1 + b 2 + b 3) := by rw [h15', h7']
      _ = b 4 := by ring
  have ha3 : a 3 = b 3 := by
    calc a 3 = (a 0 + a 1 + a 2 + a 3 + a 4) - (a 0 + a 1 + a 2 + a 4) := by ring
      _ = (b 0 + b 1 + b 2 + b 3 + b 4) - (b 0 + b 1 + b 2 + b 4) := by rw [h15', h11']
      _ = b 3 := by ring
  have ha2 : a 2 = b 2 := by
    calc a 2 = (a 0 + a 1 + a 2 + a 3 + a 4) - (a 0 + a 1 + a 3 + a 4) := by ring
      _ = (b 0 + b 1 + b 2 + b 3 + b 4) - (b 0 + b 1 + b 3 + b 4) := by rw [h15', h13']
      _ = b 2 := by ring
  have ha1 : a 1 = b 1 := by
    calc a 1 = (a 0 + a 1 + a 2 + a 3 + a 4) - (a 0 + a 2 + a 3 + a 4) := by ring
      _ = (b 0 + b 1 + b 2 + b 3 + b 4) - (b 0 + b 2 + b 3 + b 4) := by rw [h15', h14']
      _ = b 1 := by ring
  have ha0 : a 0 = b 0 := by
    calc a 0 = (a 0 + a 1 + a 2 + a 3 + a 4) - a 1 - a 2 - a 3 - a 4 := by ring
      _ = (b 0 + b 1 + b 2 + b 3 + b 4) - b 1 - b 2 - b 3 - b 4 := by
            rw [h15', ha1, ha2, ha3, ha4]
      _ = b 0 := by ring
  funext k
  fin_cases k
  · exact ha0
  · exact ha1
  · exact ha2
  · exact ha3
  · exact ha4

def th12 (w : Fin 16 → ℤ) : ℤ := w 12 / 2
def th10 (w : Fin 16 → ℤ) : ℤ := w 10 / 2
def th9 (w : Fin 16 → ℤ) : ℤ := w 9 / 2 + th10 w
def th8 (w : Fin 16 → ℤ) : ℤ := w 8 / 2 + th9 w
def th6 (w : Fin 16 → ℤ) : ℤ := w 6 / 2 + th8 w
def th5 (w : Fin 16 → ℤ) : ℤ := w 5 / 2 + th6 w
def th4 (w : Fin 16 → ℤ) : ℤ := w 4 / 2 + th5 w
def th3 (w : Fin 16 → ℤ) : ℤ := w 3 / 2 + th4 w
def th2 (w : Fin 16 → ℤ) : ℤ := w 2 / 2 + th3 w
def th1 (w : Fin 16 → ℤ) : ℤ := w 1 / 2 + th2 w
def th0 (w : Fin 16 → ℤ) : ℤ := (w 0 + 2 * th1 w - 2 * th12 w) / 4

def treePart (w : Fin 16 → ℤ) (j : Fin 16) : ℤ :=
  if j.val = 0 then th0 w
  else if j.val = 1 then th1 w
  else if j.val = 2 then th2 w
  else if j.val = 3 then th3 w
  else if j.val = 4 then th4 w
  else if j.val = 5 then th5 w
  else if j.val = 6 then th6 w
  else if j.val = 8 then th8 w
  else if j.val = 9 then th9 w
  else if j.val = 10 then th10 w
  else if j.val = 12 then th12 w
  else 0

lemma treePart_row0 (w : Fin 16 → ℤ)
    (h0 : (4 : ℤ) * th0 w = w 0 + 2 * th1 w - 2 * th12 w) :
    B_int.mulVec (treePart w) 0 = w 0 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row1 (w : Fin 16 → ℤ) (h1 : (2 : ℤ) * th1 w - 2 * th2 w = w 1) :
    B_int.mulVec (treePart w) 1 = w 1 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row2 (w : Fin 16 → ℤ) (h2 : (2 : ℤ) * th2 w - 2 * th3 w = w 2) :
    B_int.mulVec (treePart w) 2 = w 2 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row3 (w : Fin 16 → ℤ) (h3 : (2 : ℤ) * th3 w - 2 * th4 w = w 3) :
    B_int.mulVec (treePart w) 3 = w 3 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row4 (w : Fin 16 → ℤ) (h4 : (2 : ℤ) * th4 w - 2 * th5 w = w 4) :
    B_int.mulVec (treePart w) 4 = w 4 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row5 (w : Fin 16 → ℤ) (h5 : (2 : ℤ) * th5 w - 2 * th6 w = w 5) :
    B_int.mulVec (treePart w) 5 = w 5 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row6 (w : Fin 16 → ℤ) (h6 : (2 : ℤ) * th6 w - 2 * th8 w = w 6) :
    B_int.mulVec (treePart w) 6 = w 6 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row7 (w : Fin 16 → ℤ) (hw7 : w 7 = 0) :
    B_int.mulVec (treePart w) 7 = w 7 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  exact hw7.symm

lemma treePart_row8 (w : Fin 16 → ℤ) (h8 : (2 : ℤ) * th8 w - 2 * th9 w = w 8) :
    B_int.mulVec (treePart w) 8 = w 8 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row9 (w : Fin 16 → ℤ) (h9 : (2 : ℤ) * th9 w - 2 * th10 w = w 9) :
    B_int.mulVec (treePart w) 9 = w 9 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row10 (w : Fin 16 → ℤ) (h10 : (2 : ℤ) * th10 w = w 10) :
    B_int.mulVec (treePart w) 10 = w 10 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row11 (w : Fin 16 → ℤ) (hw11 : w 11 = 0) :
    B_int.mulVec (treePart w) 11 = w 11 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  exact hw11.symm

lemma treePart_row12 (w : Fin 16 → ℤ) (h12 : (2 : ℤ) * th12 w = w 12) :
    B_int.mulVec (treePart w) 12 = w 12 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

lemma treePart_row13 (w : Fin 16 → ℤ) (hw13 : w 13 = 0) :
    B_int.mulVec (treePart w) 13 = w 13 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  exact hw13.symm

lemma treePart_row14 (w : Fin 16 → ℤ) (hw14 : w 14 = 0) :
    B_int.mulVec (treePart w) 14 = w 14 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  exact hw14.symm

lemma treePart_row15 (w : Fin 16 → ℤ) (hw15 : w 15 = 0) :
    B_int.mulVec (treePart w) 15 = w 15 := by
  simp [B_int, bwEntry, treePart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  exact hw15.symm

lemma two_mul_th1 (w : Fin 16 → ℤ) (heven : ∀ i : Fin 16, Even (w i)) :
    (2 : ℤ) * th1 w = w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 8 + w 9 + w 10 := by
  have h2w : ∀ k : Fin 16, (2 : ℤ) * (w k / 2) = w k :=
    fun k => Int.two_mul_ediv_two_of_even (heven k)
  unfold th1 th2 th3 th4 th5 th6 th8 th9 th10
  have h1 := h2w 1; have h2 := h2w 2; have h3 := h2w 3
  have h4 := h2w 4; have h5 := h2w 5; have h6 := h2w 6
  have h8 := h2w 8; have h9 := h2w 9; have h10 := h2w 10
  omega

lemma four_mul_th0 (w : Fin 16 → ℤ)
    (hw7 : w 7 = 0) (hw11 : w 11 = 0) (hw13 : w 13 = 0) (hw14 : w 14 = 0) (hw15 : w 15 = 0)
    (heven : ∀ i : Fin 16, Even (w i))
    (hsum : (4 : ℤ) ∣ ∑ i : Fin 16, w i) :
    (4 : ℤ) * th0 w = w 0 + 2 * th1 w - 2 * th12 w := by
  have h2w : ∀ k : Fin 16, (2 : ℤ) * (w k / 2) = w k :=
    fun k => Int.two_mul_ediv_two_of_even (heven k)
  have hth1 := two_mul_th1 w heven
  have hth12 : (2 : ℤ) * th12 w = w 12 := by
    unfold th12; exact h2w 12
  let sumC : ℤ := w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 8 + w 9 + w 10 + w 12
  have hsum_eq : ∑ i : Fin 16, w i = sumC := by
    let T : Finset (Fin 16) := {0,1,2,3,4,5,6,8,9,10,12}
    have hsub : ∑ i ∈ T, w i = ∑ i : Fin 16, w i := by
      apply Finset.sum_subset (Finset.subset_univ T)
      intro x _ hx
      fin_cases x <;> simp [T] at hx ⊢ <;> assumption
    rw [← hsub]
    simp [T, Finset.sum_insert, Finset.sum_singleton]
    ring
  have hsumC : (4 : ℤ) ∣ sumC := by
    rw [← hsum_eq]
    exact hsum
  have hnum_eq : w 0 + 2 * th1 w - 2 * th12 w = sumC - 2 * w 12 := by
    rw [hth1, hth12]
    dsimp [sumC]
    ring
  have h12_dvd : (4 : ℤ) ∣ 2 * w 12 := by
    rcases heven 12 with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hr]
    ring
  have hnum_dvd : (4 : ℤ) ∣ w 0 + 2 * th1 w - 2 * th12 w := by
    rw [hnum_eq]
    exact dvd_sub hsumC h12_dvd
  unfold th0
  exact Int.mul_ediv_cancel_of_dvd hnum_dvd

lemma treePart_mulVec (w : Fin 16 → ℤ)
    (hw7 : w 7 = 0) (hw11 : w 11 = 0) (hw13 : w 13 = 0) (hw14 : w 14 = 0) (hw15 : w 15 = 0)
    (heven : ∀ i : Fin 16, Even (w i))
    (hsum : (4 : ℤ) ∣ ∑ i : Fin 16, w i) :
    B_int.mulVec (treePart w) = w := by
  have h2w : ∀ k : Fin 16, (2 : ℤ) * (w k / 2) = w k :=
    fun k => Int.two_mul_ediv_two_of_even (heven k)
  have e1 : (2 : ℤ) * th1 w - 2 * th2 w = w 1 := by
    unfold th1; have h := h2w 1; omega
  have e2 : (2 : ℤ) * th2 w - 2 * th3 w = w 2 := by
    unfold th2; have h := h2w 2; omega
  have e3 : (2 : ℤ) * th3 w - 2 * th4 w = w 3 := by
    unfold th3; have h := h2w 3; omega
  have e4 : (2 : ℤ) * th4 w - 2 * th5 w = w 4 := by
    unfold th4; have h := h2w 4; omega
  have e5 : (2 : ℤ) * th5 w - 2 * th6 w = w 5 := by
    unfold th5; have h := h2w 5; omega
  have e6 : (2 : ℤ) * th6 w - 2 * th8 w = w 6 := by
    unfold th6; have h := h2w 6; omega
  have e8 : (2 : ℤ) * th8 w - 2 * th9 w = w 8 := by
    unfold th8; have h := h2w 8; omega
  have e9 : (2 : ℤ) * th9 w - 2 * th10 w = w 9 := by
    unfold th9; have h := h2w 9; omega
  have e10 : (2 : ℤ) * th10 w = w 10 := by
    unfold th10; exact h2w 10
  have h12 : (2 : ℤ) * th12 w = w 12 := by
    unfold th12; exact h2w 12
  have h0 := four_mul_th0 w hw7 hw11 hw13 hw14 hw15 heven hsum
  funext i
  fin_cases i
  · exact treePart_row0 w h0
  · exact treePart_row1 w e1
  · exact treePart_row2 w e2
  · exact treePart_row3 w e3
  · exact treePart_row4 w e4
  · exact treePart_row5 w e5
  · exact treePart_row6 w e6
  · exact treePart_row7 w hw7
  · exact treePart_row8 w e8
  · exact treePart_row9 w e9
  · exact treePart_row10 w e10
  · exact treePart_row11 w hw11
  · exact treePart_row12 w h12
  · exact treePart_row13 w hw13
  · exact treePart_row14 w hw14
  · exact treePart_row15 w hw15

lemma exists_preimage_of_IsBW16 (v : Fin 16 → ℤ) (hv : IsBW16 v) :
    ∃ n : Fin 16 → ℤ, B_int.mulVec n = v := by
  rcases hv with ⟨⟨a, ha⟩, hdiv⟩
  let w : Fin 16 → ℤ := v - pivotVec v
  have hw7 : w 7 = 0 := by
    simp [w, pivotVec_at_7]
  have hw11 : w 11 = 0 := by
    simp [w, pivotVec_at_11]
  have hw13 : w 13 = 0 := by
    simp [w, pivotVec_at_13]
  have hw14 : w 14 = 0 := by
    simp [w, pivotVec_at_14]
  have hw15 : w 15 = 0 := by
    simp [w, pivotVec_at_15]
  have hpv_bw : IsBW16 (pivotVec v) := pivotVec_isBW16 v
  rcases hpv_bw.1 with ⟨b, hb⟩
  have hveq_of_zero {i : Fin 16} (hi : w i = 0) : v i = pivotVec v i := by
    have hsub : v i - pivotVec v i = 0 := by simpa [w] using hi
    omega
  have hab : a = b := by
    apply rm14CodewordF_restrict_injective
    · rw [← ha 7, ← hb 7]
      exact congrArg (fun z : ℤ => (z : ZMod 2)) (hveq_of_zero hw7)
    · rw [← ha 11, ← hb 11]
      exact congrArg (fun z : ℤ => (z : ZMod 2)) (hveq_of_zero hw11)
    · rw [← ha 13, ← hb 13]
      exact congrArg (fun z : ℤ => (z : ZMod 2)) (hveq_of_zero hw13)
    · rw [← ha 14, ← hb 14]
      exact congrArg (fun z : ℤ => (z : ZMod 2)) (hveq_of_zero hw14)
    · rw [← ha 15, ← hb 15]
      exact congrArg (fun z : ℤ => (z : ZMod 2)) (hveq_of_zero hw15)
  have hw_even : ∀ i : Fin 16, Even (w i) := by
    intro i
    have hcast : ((w i : ℤ) : ZMod 2) = 0 := by
      have hparity : (v i : ZMod 2) = (pivotVec v i : ZMod 2) := by
        rw [ha i, hb i, hab]
      calc ((w i : ℤ) : ZMod 2) = (v i : ZMod 2) - (pivotVec v i : ZMod 2) := by
            simp [w, Int.cast_sub]
        _ = 0 := by rw [hparity, sub_self]
    exact ZMod.intCast_eq_zero_iff_even.mp hcast
  have hw_sum : (4 : ℤ) ∣ ∑ i : Fin 16, w i := by
    have hsum_sub : ∑ i : Fin 16, w i = ∑ i : Fin 16, v i - ∑ i : Fin 16, pivotVec v i := by
      simp only [w, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [hsum_sub]
    exact dvd_sub hdiv hpv_bw.2
  have htree : B_int.mulVec (treePart w) = w :=
    treePart_mulVec w hw7 hw11 hw13 hw14 hw15 hw_even hw_sum
  let n : Fin 16 → ℤ := pivotPart v + treePart w
  refine ⟨n, ?_⟩
  have hmul : B_int.mulVec n = pivotVec v + w := by
    dsimp [n]
    rw [Matrix.mulVec_add]
    have hpv_eq : B_int.mulVec (pivotPart v) = pivotVec v := rfl
    rw [hpv_eq, htree]
  have hvsum : pivotVec v + w = v := by
    funext i
    simp [w]
  rw [hmul, hvsum]

lemma isBW16_iff_mem_range (v : Fin 16 → ℤ) :
    IsBW16 v ↔ ∃ n : Fin 16 → ℤ, B_int.mulVec n = v := by
  constructor
  · exact exists_preimage_of_IsBW16 v
  · rintro ⟨n, rfl⟩
    exact B_int_mulVec_isBW16 n

/-! ### The 4,320 minimal vectors of `BW_16` -/

theorem zmod2_ne_zero_eq_one (x : ZMod 2) : x ≠ 0 → x = 1 := by
  revert x
  decide

abbrev Weight8Codeword := {a : Fin 5 → ZMod 2 // wordWeight (rm14CodewordF a) = 8}

def supportOf (a : Weight8Codeword) : Finset (Fin 16) :=
  Finset.univ.filter (fun i : Fin 16 => rm14CodewordF a.1 i ≠ 0)

lemma supportOf_card (a : Weight8Codeword) : (supportOf a).card = 8 := by
  dsimp [supportOf]
  rw [← wordWeight_eq_card_filter (rm14CodewordF a.1)]
  exact a.2

noncomputable def supportEquiv (a : Weight8Codeword) :
    Fin 8 ≃ {i : Fin 16 // i ∈ supportOf a} := by
  have hcard : Fintype.card {i : Fin 16 // i ∈ supportOf a} = 8 := by
    rw [Fintype.card_coe, supportOf_card a]
  exact (Fintype.equivFinOfCardEq hcard).symm

def evenSignPred (f : Fin 8 → Bool) : Prop :=
  Even (((List.finRange 8).filter (fun k : Fin 8 => decide (f k = true))).length)

instance (f : Fin 8 → Bool) : Decidable (evenSignPred f) := by
  unfold evenSignPred
  infer_instance

abbrev EvenSigns := {f : Fin 8 → Bool // evenSignPred f}

private def parity7 (g : Fin 7 → Bool) : Bool :=
  (((List.finRange 7).filter (fun k : Fin 7 => decide (g k = true))).length % 2 == 1)

private lemma list_finRange_eight_eq :
    List.finRange 8 = (List.finRange 7).map (fun k : Fin 7 => ⟨k.val, by omega⟩) ++ [7] := by
  decide

private lemma card_evenSigns_equiv_aux (f : Fin 8 → Bool) :
    evenSignPred f ↔ f 7 = parity7 (fun k : Fin 7 => f ⟨k.val, by omega⟩) := by
  unfold evenSignPred parity7
  rw [list_finRange_eight_eq, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  have hcomp : ((fun k : Fin 8 => decide (f k = true)) ∘ fun k : Fin 7 => (⟨k.val, by omega⟩ : Fin 8)) =
      (fun k : Fin 7 => decide (f ⟨k.val, by omega⟩ = true)) := rfl
  rw [hcomp]
  set n := ((List.finRange 7).filter (fun k : Fin 7 => decide (f ⟨k.val, by omega⟩ = true))).length
  have hlast : (List.filter (fun k : Fin 8 => decide (f k = true)) [7]).length =
      if f 7 = true then 1 else 0 := by
    cases hf7 : f 7 <;> simp [hf7]
  rw [hlast]
  cases hf7 : f 7
  · simp [Nat.even_iff]
  · simp [Nat.even_iff]; omega

lemma card_evenSigns : Fintype.card EvenSigns = 128 := by
  let e : EvenSigns ≃ (Fin 7 → Bool) :=
    { toFun := fun f k => f.1 ⟨k.val, by omega⟩
      invFun := fun g =>
        ⟨fun i => if h : i.val < 7 then g ⟨i.val, h⟩ else parity7 g, by
          rw [card_evenSigns_equiv_aux]
          simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i.val < 7
        · simp [h]
        · have hi7 : i = 7 := Fin.ext (by omega)
          subst hi7
          simpa using ((card_evenSigns_equiv_aux f).mp hf).symm
      right_inv := fun g => by
        funext k
        simp [k.isLt] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

lemma evenSigns_sum_dvd (f : EvenSigns) :
    (4 : ℤ) ∣ ∑ k : Fin 8, (if f.1 k then (-1 : ℤ) else 1) := by
  have hterm : ∀ k : Fin 8, (if f.1 k then (-1 : ℤ) else 1) =
      1 - 2 * (if f.1 k then (1 : ℤ) else 0) := by
    intro k
    cases f.1 k <;> norm_num
  have hcard_sum : ∑ k : Fin 8, (if f.1 k then (1 : ℤ) else 0) =
      (((Finset.univ : Finset (Fin 8)).filter (fun k => f.1 k = true)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  have hsum : ∑ k : Fin 8, (if f.1 k then (-1 : ℤ) else 1) =
      8 - 2 * (((Finset.univ : Finset (Fin 8)).filter (fun k => f.1 k = true)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, hcard_sum]
    norm_num
  have hlen : ((List.finRange 8).filter (fun k : Fin 8 => decide (f.1 k = true))).length =
      ((Finset.univ : Finset (Fin 8)).filter (fun k => f.1 k = true)).card := by
    have hnodup : ((List.finRange 8).filter (fun k : Fin 8 => decide (f.1 k = true))).Nodup :=
      (List.nodup_finRange 8).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    rw [List.toFinset_filter]
    have hto : (List.finRange 8).toFinset = (Finset.univ : Finset (Fin 8)) := by
      ext k
      simp
    rw [hto]
    rfl
  have hEven : Even (((Finset.univ : Finset (Fin 8)).filter (fun k => f.1 k = true)).card) := by
    rw [← hlen]
    exact f.2
  rcases hEven with ⟨m, hm⟩
  rw [hsum, hm]
  refine ⟨2 - (m : ℤ), ?_⟩
  push_cast
  ring

noncomputable def type2Vec (a : Weight8Codeword) (f : EvenSigns) : Fin 16 → ℤ :=
  fun i =>
    if h : i ∈ supportOf a then
      if f.1 ((supportEquiv a).symm ⟨i, h⟩) then -1 else 1
    else 0

lemma type2Vec_apply_mem (a : Weight8Codeword) (f : EvenSigns) {i : Fin 16}
    (hi : i ∈ supportOf a) :
    type2Vec a f i = if f.1 ((supportEquiv a).symm ⟨i, hi⟩) then -1 else 1 := by
  simp [type2Vec, hi]

lemma type2Vec_apply_not_mem (a : Weight8Codeword) (f : EvenSigns) {i : Fin 16}
    (hi : i ∉ supportOf a) : type2Vec a f i = 0 := by
  simp [type2Vec, hi]

lemma type2Vec_entry_cases (a : Weight8Codeword) (f : EvenSigns) (i : Fin 16) :
    type2Vec a f i = 0 ∨ type2Vec a f i = 1 ∨ type2Vec a f i = -1 := by
  simp only [type2Vec]
  split_ifs with h hf
  · right; right; rfl
  · right; left; rfl
  · left; rfl

lemma type2Vec_ne_zero_iff_mem (a : Weight8Codeword) (f : EvenSigns) (i : Fin 16) :
    type2Vec a f i ≠ 0 ↔ i ∈ supportOf a := by
  by_cases h : i ∈ supportOf a
  · simp only [type2Vec, h, iff_true]; split_ifs <;> norm_num
  · simp [type2Vec, h]

lemma type2Vec_support_card (a : Weight8Codeword) (f : EvenSigns) :
    (Finset.univ.filter (fun i : Fin 16 => type2Vec a f i ≠ 0)).card = 8 := by
  have hfilter : (Finset.univ.filter (fun i : Fin 16 => type2Vec a f i ≠ 0)) = supportOf a := by
    ext i
    simp [type2Vec_ne_zero_iff_mem]
  rw [hfilter, supportOf_card]

lemma type2Vec_parity (a : Weight8Codeword) (f : EvenSigns) (i : Fin 16) :
    ((type2Vec a f i : ℤ) : ZMod 2) = rm14CodewordF a.1 i := by
  by_cases h : i ∈ supportOf a
  · have hcw : rm14CodewordF a.1 i ≠ 0 := (Finset.mem_filter.mp h).2
    have hcw1 : rm14CodewordF a.1 i = 1 := zmod2_ne_zero_eq_one _ hcw
    rw [hcw1]
    unfold type2Vec
    rw [dite_eq_left h]
    split_ifs <;> decide
  · have hcw0 : rm14CodewordF a.1 i = 0 := by
      by_contra hne
      exact h (by simp [supportOf, hne])
    rw [hcw0]
    unfold type2Vec
    rw [dite_eq_right h]
    norm_num

lemma sum_type2Vec_eq_signs (a : Weight8Codeword) (f : EvenSigns) :
    ∑ i : Fin 16, type2Vec a f i =
      ∑ k : Fin 8, (if f.1 k then (-1 : ℤ) else 1) := by
  have hsub : ∑ i ∈ supportOf a, type2Vec a f i = ∑ i : Fin 16, type2Vec a f i := by
    apply Finset.sum_subset (Finset.subset_univ (supportOf a))
    intro i _ hi
    exact type2Vec_apply_not_mem a f hi
  rw [← hsub]
  symm
  apply Finset.sum_bij (fun k _ => (supportEquiv a k).1)
  · intro k _
    exact (supportEquiv a k).2
  · intro k₁ _ k₂ _ h
    exact (supportEquiv a).injective (Subtype.ext h)
  · intro i hi
    refine ⟨(supportEquiv a).symm ⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    simp
  · intro k _
    have hk := (supportEquiv a k).2
    rw [type2Vec_apply_mem a f hk]
    congr 2
    simp

lemma type2Vec_sum_dvd (a : Weight8Codeword) (f : EvenSigns) :
    (4 : ℤ) ∣ ∑ i : Fin 16, type2Vec a f i := by
  rw [sum_type2Vec_eq_signs]
  exact evenSigns_sum_dvd f

lemma type2Vec_sq_sum (a : Weight8Codeword) (f : EvenSigns) :
    ∑ i : Fin 16, (type2Vec a f i) ^ 2 = 8 := by
  have hsub : ∑ i ∈ supportOf a, (type2Vec a f i) ^ 2 = ∑ i : Fin 16, (type2Vec a f i) ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ (supportOf a))
    intro i _ hi
    rw [type2Vec_apply_not_mem a f hi]
    norm_num
  rw [← hsub]
  have hterm : ∀ i ∈ supportOf a, (type2Vec a f i) ^ 2 = 1 := by
    intro i hi
    rw [type2Vec_apply_mem a f hi]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm]
  simp [supportOf_card]

lemma type2Vec_injective_on_fiber (a : Weight8Codeword) :
    Function.Injective (fun f : EvenSigns => type2Vec a f) := by
  intro f g h
  apply Subtype.ext
  funext k
  let x : Fin 16 := (supportEquiv a k).1
  have hx : x ∈ supportOf a := (supportEquiv a k).2
  have hval : type2Vec a f x = type2Vec a g x := congrFun h x
  have hk : (supportEquiv a).symm ⟨x, hx⟩ = k := by simp [x]
  rw [type2Vec_apply_mem a f hx, type2Vec_apply_mem a g hx, hk] at hval
  by_cases hf : f.1 k = true <;> by_cases hg : g.1 k = true
  · simp [hf, hg]
  · simp [hf, hg] at hval
  · simp [hf, hg] at hval
  · simp [hf, hg]

lemma type2Vec_pair_injective :
    Function.Injective (fun idx : Weight8Codeword × EvenSigns =>
      type2Vec idx.1 idx.2) := by
  intro x y h
  rcases x with ⟨a, f⟩
  rcases y with ⟨b, g⟩
  have hpar : ∀ i : Fin 16, rm14CodewordF a.1 i = rm14CodewordF b.1 i := by
    intro i
    have hh := congrArg (fun z : ℤ => (z : ZMod 2)) (congrFun h i)
    simpa [type2Vec_parity] using hh
  have hab_val : a.1 = b.1 :=
    rm14CodewordF_restrict_injective (hpar 7) (hpar 11) (hpar 13) (hpar 14) (hpar 15)
  have hab : a = b := Subtype.ext hab_val
  subst hab
  have hfg : f = g := type2Vec_injective_on_fiber a h
  rw [hfg]

lemma type2Vec_isBW16 (a : Weight8Codeword) (f : EvenSigns) :
    IsBW16 (type2Vec a f) := by
  refine ⟨⟨a.1, type2Vec_parity a f⟩, ?_⟩
  rw [sum_type2Vec_eq_signs]
  exact evenSigns_sum_dvd f

noncomputable def S_type2 : Finset (Fin 16 → ℤ) :=
  Finset.univ.image (fun idx : Weight8Codeword × EvenSigns => type2Vec idx.1 idx.2)

lemma S_type2_card : S_type2.card = 3840 := by
  rw [S_type2, Finset.card_image_of_injective Finset.univ type2Vec_pair_injective,
    Finset.card_univ, Fintype.card_prod, rm14_weight8_card, card_evenSigns]

def type1Vec (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool) : Fin 16 → ℤ :=
  fun i =>
    if i = p.1.1 then (if s.1 then -2 else 2)
    else if i = p.1.2 then (if s.2 then -2 else 2)
    else 0

lemma type1Vec_at_first (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool) :
    type1Vec p s p.1.1 = if s.1 then -2 else 2 := by
  simp [type1Vec]

lemma type1Vec_at_second (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool) :
    type1Vec p s p.1.2 = if s.2 then -2 else 2 := by
  have hne : p.1.2 ≠ p.1.1 := (ne_of_lt p.2).symm
  simp [type1Vec, hne]

lemma type1Vec_entry_cases (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool)
    (i : Fin 16) :
    type1Vec p s i = 0 ∨ type1Vec p s i = 2 ∨ type1Vec p s i = -2 := by
  simp only [type1Vec]
  split_ifs <;> simp

lemma type1Vec_injective :
    Function.Injective (fun idx : {p : Fin 16 × Fin 16 // p.1 < p.2} × (Bool × Bool) =>
      type1Vec idx.1 idx.2) := by
  intro idx1 idx2 h
  rcases idx1 with ⟨⟨⟨a, b⟩, hab⟩, s⟩
  rcases idx2 with ⟨⟨⟨c, d⟩, hcd⟩, t⟩
  have hne_ab : a ≠ b := ne_of_lt hab
  have h_at_a : type1Vec ⟨⟨a, b⟩, hab⟩ s a = type1Vec ⟨⟨c, d⟩, hcd⟩ t a :=
    congrFun h a
  have ha_nz : type1Vec ⟨⟨a, b⟩, hab⟩ s a ≠ 0 := by
    rw [type1Vec_at_first]
    split_ifs <;> norm_num
  have h_mem_a : a = c ∨ a = d := by
    by_contra hmem
    push Not at hmem
    have hzero : type1Vec ⟨⟨c, d⟩, hcd⟩ t a = 0 := by
      simp [type1Vec, hmem.1, hmem.2]
    exact ha_nz (h_at_a.trans hzero)
  have h_at_b : type1Vec ⟨⟨a, b⟩, hab⟩ s b = type1Vec ⟨⟨c, d⟩, hcd⟩ t b :=
    congrFun h b
  have hb_nz : type1Vec ⟨⟨a, b⟩, hab⟩ s b ≠ 0 := by
    rw [type1Vec_at_second]
    split_ifs <;> norm_num
  have h_mem_b : b = c ∨ b = d := by
    by_contra hmem
    push Not at hmem
    have hzero : type1Vec ⟨⟨c, d⟩, hcd⟩ t b = 0 := by
      simp [type1Vec, hmem.1, hmem.2]
    exact hb_nz (h_at_b.trans hzero)
  have hpair : a = c ∧ b = d := by
    rcases h_mem_a with hac | had
    · rcases h_mem_b with hbc | hbd
      · exact absurd (hac.trans hbc.symm) hne_ab
      · exact ⟨hac, hbd⟩
    · rcases h_mem_b with hbc | hbd
      · have hlt : d < c := by
          have : a < b := hab
          rw [had, hbc] at this
          exact this
        exact (lt_asymm hlt hcd).elim
      · exact absurd (had.trans hbd.symm) hne_ab
  rcases hpair with ⟨rfl, rfl⟩
  have h_c := congrFun h a
  have h_d := congrFun h b
  have hne_dc : b ≠ a := hne_ab.symm
  simp [type1Vec, hne_dc] at h_c h_d
  have hs1 : s.1 = t.1 := by
    cases hs : s.1 <;> cases ht : t.1 <;> simp [hs, ht] at h_c ⊢
  have hs2 : s.2 = t.2 := by
    cases hs : s.2 <;> cases ht : t.2 <;> simp [hs, ht] at h_d ⊢
  rw [Prod.ext hs1 hs2]

lemma type1Vec_index_injective :
    Function.Injective (fun idx : Bool × (Bool × {p : Fin 16 × Fin 16 // p.1 < p.2}) =>
      type1Vec idx.2.2 (idx.1, idx.2.1)) := by
  intro x y h
  rcases x with ⟨x1, x2, p⟩
  rcases y with ⟨y1, y2, q⟩
  have h' : (p, (x1, x2)) = (q, (y1, y2)) := by
    apply type1Vec_injective
    simpa using h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hp, hx1, hx2⟩ := h'
  subst hp
  subst hx1
  subst hx2
  rfl

lemma type1Vec_sum_eq (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool) :
    ∑ i : Fin 16, type1Vec p s i =
      (if s.1 then (-2 : ℤ) else 2) + (if s.2 then (-2 : ℤ) else 2) := by
  let T : Finset (Fin 16) := {p.1.1, p.1.2}
  have hsumT : ∑ i ∈ T, type1Vec p s i = ∑ i : Fin 16, type1Vec p s i := by
    apply Finset.sum_subset (Finset.subset_univ T)
    intro x _ hx
    have hx1 : x ≠ p.1.1 := by
      intro h ; exact hx (by simp [T, h])
    have hx2 : x ≠ p.1.2 := by
      intro h ; exact hx (by simp [T, h])
    simp [type1Vec, hx1, hx2]
  rw [← hsumT, Finset.sum_pair (ne_of_lt p.2)]
  rw [type1Vec_at_first, type1Vec_at_second]

lemma type1Vec_sum_dvd (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool) :
    (4 : ℤ) ∣ ∑ i : Fin 16, type1Vec p s i := by
  rw [type1Vec_sum_eq]
  rcases s with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;> norm_num

lemma type1Vec_sq_sum (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool) :
    ∑ i : Fin 16, (type1Vec p s i) ^ 2 = 8 := by
  let T : Finset (Fin 16) := {p.1.1, p.1.2}
  have hsumT : ∑ i ∈ T, (type1Vec p s i) ^ 2 = ∑ i : Fin 16, (type1Vec p s i) ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ T)
    intro x _ hx
    have hx1 : x ≠ p.1.1 := by
      intro h ; exact hx (by simp [T, h])
    have hx2 : x ≠ p.1.2 := by
      intro h ; exact hx (by simp [T, h])
    simp [type1Vec, hx1, hx2]
  rw [← hsumT, Finset.sum_pair (ne_of_lt p.2)]
  rw [type1Vec_at_first, type1Vec_at_second]
  cases s.1 <;> cases s.2 <;> norm_num

lemma type1Vec_isBW16 (p : {p : Fin 16 × Fin 16 // p.1 < p.2}) (s : Bool × Bool) :
    IsBW16 (type1Vec p s) := by
  refine ⟨⟨0, ?_⟩, type1Vec_sum_dvd p s⟩
  intro i
  rcases type1Vec_entry_cases p s i with h | h | h
  · rw [h]; norm_num [rm14CodewordF_zero]
  · rw [h]; norm_num [rm14CodewordF_zero]; decide
  · rw [h]; norm_num [rm14CodewordF_zero]; decide

noncomputable def S_type1 : Finset (Fin 16 → ℤ) :=
  Finset.univ.image (fun idx : Bool × (Bool × {p : Fin 16 × Fin 16 // p.1 < p.2}) =>
    type1Vec idx.2.2 (idx.1, idx.2.1))

lemma card_type1_index :
    Fintype.card (Bool × (Bool × {p : Fin 16 × Fin 16 // p.1 < p.2})) = 480 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  have hpair : Fintype.card {p : Fin 16 × Fin 16 // p.1 < p.2} = 120 := by decide +kernel
  rw [hpair]

lemma S_type1_card : S_type1.card = 480 := by
  rw [S_type1, Finset.card_image_of_injective Finset.univ type1Vec_index_injective,
    Finset.card_univ, card_type1_index]

lemma S_type1_disjoint_S_type2 : Disjoint S_type1 S_type2 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_image.mp hv1 with ⟨⟨b1, b2, p1⟩, -, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨idx2, -, hEq⟩
  have h_at := congrFun hEq p1.1.1
  have ht1 := type1Vec_at_first p1 (b1, b2)
  have ht2 := type2Vec_entry_cases idx2.1 idx2.2 p1.1.1
  rw [ht1] at h_at
  rcases ht2 with h0 | h1 | hm1
  · rw [h0] at h_at
    cases b1 <;> norm_num at h_at
  · rw [h1] at h_at
    cases b1 <;> norm_num at h_at
  · rw [hm1] at h_at
    cases b1 <;> norm_num at h_at

noncomputable def S : Finset (Fin 16 → ℤ) := S_type1 ∪ S_type2

lemma S_card : S.card = 4320 := by
  rw [S, Finset.card_union_eq_card_add_card.mpr S_type1_disjoint_S_type2,
    S_type1_card, S_type2_card]

lemma S_isBW16 {v : Fin 16 → ℤ} (hv : v ∈ S) : IsBW16 v := by
  rw [S, Finset.mem_union] at hv
  rcases hv with hv1 | hv2
  · rcases Finset.mem_image.mp hv1 with ⟨idx, -, rfl⟩
    exact type1Vec_isBW16 idx.2.2 (idx.1, idx.2.1)
  · rcases Finset.mem_image.mp hv2 with ⟨idx, -, rfl⟩
    exact type2Vec_isBW16 idx.1 idx.2

lemma S_sq_sum {v : Fin 16 → ℤ} (hv : v ∈ S) :
    ∑ i : Fin 16, (v i) ^ 2 = 8 := by
  rw [S, Finset.mem_union] at hv
  rcases hv with hv1 | hv2
  · rcases Finset.mem_image.mp hv1 with ⟨idx, -, rfl⟩
    exact type1Vec_sq_sum idx.2.2 (idx.1, idx.2.1)
  · rcases Finset.mem_image.mp hv2 with ⟨idx, -, rfl⟩
    exact type2Vec_sq_sum idx.1 idx.2

theorem thetaTail_bw16_lower :
    (4320 : ℝ) * Real.exp (-(4 * Real.pi) * ((767 : ℝ) / 1024)) ≤
      thetaTail bw16Lattice (4 * Real.pi) := by
  classical
  let α : ℝ := 4 * Real.pi
  change (4320 : ℝ) * Real.exp (-α * ((767 : ℝ) / 1024)) ≤ thetaTail bw16Lattice α
  have hα : 0 < α := by dsimp [α]; positivity
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hmin : HasMinSqNorm bw16Lattice ((767 : ℝ) / 1024) := bw16Lattice_hasMinSqNorm
  let pre : {v : Fin 16 → ℤ // v ∈ S} → {n : Fin 16 → ℤ // n ≠ 0} :=
    fun x =>
      let h : ∃ n : Fin 16 → ℤ, B_int.mulVec n = x.1 :=
        exists_preimage_of_IsBW16 x.1 (S_isBW16 x.2)
      let n : Fin 16 → ℤ := Classical.choose h
      have hn : B_int.mulVec n = x.1 := Classical.choose_spec h
      have hv_ne : x.1 ≠ 0 := by
        intro h0
        have hsq : ∑ i : Fin 16, (x.1 i) ^ 2 = 8 := S_sq_sum x.2
        rw [h0] at hsq
        norm_num at hsq
      have hn_ne : n ≠ 0 := by
        intro hn0
        apply hv_ne
        rw [← hn, hn0]
        simp
      ⟨n, hn_ne⟩
  have hpre_spec : ∀ x : {v : Fin 16 → ℤ // v ∈ S},
      B_int.mulVec (pre x).1 = x.1 := by
    intro x
    dsimp [pre]
    exact Classical.choose_spec (exists_preimage_of_IsBW16 x.1 (S_isBW16 x.2))
  have hpre_inj : Function.Injective pre := by
    intro x y hxy
    apply Subtype.ext
    have hx := hpre_spec x
    have hy := hpre_spec y
    have hval : (pre x).1 = (pre y).1 := by
      simpa using congrArg Subtype.val hxy
    rw [← hx, ← hy, hval]
  let T : Finset {n : Fin 16 → ℤ // n ≠ 0} := Finset.univ.image pre
  have hT_card : T.card = 4320 := by
    dsimp only [T]
    rw [Finset.card_image_of_injective Finset.univ hpre_inj, Finset.card_univ,
      Fintype.card_coe, S_card]
  have hT_norm : ∀ n ∈ T, bw16Lattice.sqNorm n.1 = (767 : ℝ) / 1024 := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, -, rfl⟩
    have hspec := hpre_spec x
    have hsq : ∑ i : Fin 16, (x.1 i) ^ 2 = 8 := S_sq_sum x.2
    rw [bw16Lattice_sqNorm_eq]
    have hsum_cast : (((∑ i : Fin 16, (B_int.mulVec (pre x).1 i) ^ 2 : ℤ)) : ℝ) = 8 := by
      have hsum_eq : (∑ i : Fin 16, (B_int.mulVec (pre x).1 i) ^ 2 : ℤ) =
          ∑ i : Fin 16, (x.1 i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show B_int.mulVec (pre x).1 i = x.1 i from congrFun hspec i]
      rw [hsum_eq, hsq]
      norm_num
    rw [hsum_cast]
    norm_num
  have hsumT : ∑ n ∈ T, Real.exp (-α * bw16Lattice.sqNorm n.1) =
      (4320 : ℝ) * Real.exp (-α * ((767 : ℝ) / 1024)) := by
    have hcongr : ∀ n ∈ T, Real.exp (-α * bw16Lattice.sqNorm n.1) =
        Real.exp (-α * ((767 : ℝ) / 1024)) := by
      intro n hn
      rw [hT_norm n hn]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hT_card]
    simp [nsmul_eq_mul]
  have htot : Summable (fun n : Fin 16 → ℤ => Real.exp (-α * bw16Lattice.sqNorm n)) :=
    summable_thetaTotal bw16Lattice hα hc0 hmin
  have hsum_sub : Summable (fun n : {n : Fin 16 → ℤ // n ≠ 0} =>
      Real.exp (-α * bw16Lattice.sqNorm n.1)) :=
    summable_subtype_of_summable_nonneg (fun _ => Real.exp_nonneg _) htot
  calc (4320 : ℝ) * Real.exp (-α * ((767 : ℝ) / 1024))
      = ∑ n ∈ T, Real.exp (-α * bw16Lattice.sqNorm n.1) := hsumT.symm
    _ ≤ ∑' n : {n : Fin 16 → ℤ // n ≠ 0}, Real.exp (-α * bw16Lattice.sqNorm n.1) :=
        Summable.sum_le_tsum T
          (fun i _ => Real.exp_nonneg (-α * bw16Lattice.sqNorm i.1)) hsum_sub
    _ = thetaTail bw16Lattice α := rfl

lemma exp_9413_lt_12960 : Real.exp ((9413 : ℝ) / 1000) < 12960 := by
  let y : ℝ := (9413 : ℝ) / 16000
  have hy_nonneg : 0 ≤ y := by dsimp [y]; norm_num
  have hy_abs : |y| ≤ 1 := by
    rw [abs_of_nonneg hy_nonneg]
    dsimp [y]
    norm_num
  have hbound := Real.exp_bound (x := y) hy_abs (n := 4) (by norm_num)
  rw [abs_of_nonneg hy_nonneg] at hbound
  have hle : Real.exp y ≤
      (∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ)) +
        y ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) := by
    have h := (abs_le.mp hbound).2
    linarith
  have hRHS : (∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ)) +
      y ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) < (901 : ℝ) / 500 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [y]
    norm_num
  have hy_lt : Real.exp y < (901 : ℝ) / 500 := lt_of_le_of_lt hle hRHS
  have hpow_lt : (Real.exp y) ^ 16 < ((901 : ℝ) / 500) ^ 16 :=
    pow_lt_pow_left₀ hy_lt (Real.exp_nonneg y) (by norm_num : (16 : ℕ) ≠ 0)
  have hB : ((901 : ℝ) / 500) ^ 16 < 12960 := by norm_num
  have h_exp_eq : Real.exp ((9413 : ℝ) / 1000) = (Real.exp y) ^ 16 := by
    rw [← Real.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    dsimp [y]
    norm_num
  rw [h_exp_eq]
  exact lt_trans hpow_lt hB

lemma one_third_lt_bw16_exp :
    (1 : ℝ) / 3 < 4320 * Real.exp (-(4 * Real.pi) * ((767 : ℝ) / 1024)) := by
  let x : ℝ := 4 * Real.pi * ((767 : ℝ) / 1024)
  have hx_eq : -(4 * Real.pi) * ((767 : ℝ) / 1024) = -x := by
    dsimp [x]; ring
  rw [hx_eq]
  have hx_lt : x < (9413 : ℝ) / 1000 := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    dsimp [x]
    nlinarith
  have hexp1 : Real.exp x < Real.exp ((9413 : ℝ) / 1000) := Real.exp_lt_exp.mpr hx_lt
  have hexp2 : Real.exp x < 12960 := lt_trans hexp1 exp_9413_lt_12960
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  rw [← div_eq_mul_inv]
  rw [lt_div_iff₀ hpos]
  nlinarith

theorem bw16_refutes_literal_tau2_s16 :
    ∃ Λ : FullRankLattice 16, HasMinSqNorm Λ ((767 : ℝ) / 1024) ∧
      (1 : ℝ) / 3 < thetaTail Λ ((2 : ℝ) ^ 2 * Real.pi) := by
  refine ⟨bw16Lattice, bw16Lattice_hasMinSqNorm, ?_⟩
  have hα : (2 : ℝ) ^ 2 * Real.pi = 4 * Real.pi := by norm_num
  rw [hα]
  exact lt_of_lt_of_le one_third_lt_bw16_exp thetaTail_bw16_lower

theorem bw16_refutes_literal_tau2_ge16 {s : ℕ} (hs : 16 ≤ s) :
    ∃ Λ : FullRankLattice s, HasMinSqNorm Λ ((767 : ℝ) / 1024) ∧
      (1 : ℝ) / 3 < thetaTail Λ ((2 : ℝ) ^ 2 * Real.pi) := by
  obtain ⟨Λ16, hmin16, htheta16⟩ := bw16_refutes_literal_tau2_s16
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hα : (0 : ℝ) < (2 : ℝ) ^ 2 * Real.pi := by positivity
  obtain ⟨Λs, hmin_s, hle⟩ :=
    thetaTail_le_embed_dim (s := 16) (S := s) (by norm_num) hs Λ16 hc0 hα hmin16
  exact ⟨Λs, hmin_s, lt_of_lt_of_le htheta16 hle⟩

end

end DelsarteThetaTailLean4
