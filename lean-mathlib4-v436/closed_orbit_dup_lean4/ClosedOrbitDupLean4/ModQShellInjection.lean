module
public import ClosedOrbitDupLean4.NonDiagY
public import ClosedOrbitDupLean4.ShiftSymmetry
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

@[expose] public section

open scoped BigOperators Matrix NumberField
open Matrix Polynomial Complex

namespace ClosedOrbitDupLean4

/-! ## Common conventions: real quadratic form, parity coset minima, and modulus-`p` weights -/

/-- Real quadratic form `xᵀ Y x` for a real square matrix `Y`. -/
noncomputable def qf {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → ℝ) : ℝ :=
  x ⬝ᵥ (Y *ᵥ x)

lemma qf_pos {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    {x : Fin s → ℝ} (hx : x ≠ 0) : 0 < qf Y x := by
  have h := hY.re_dotProduct_pos hx
  simpa [qf] using h

lemma qf_nonneg {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (x : Fin s → ℝ) :
    0 ≤ qf Y x := by
  by_cases hx : x = 0
  · simp [hx, qf]
  · exact le_of_lt (qf_pos hY hx)

lemma qf_eq_sum {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → ℝ) :
    qf Y x = ∑ i : Fin s, ∑ j : Fin s, x i * Y i j * x j := by
  simp [qf, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma qf_bilin_symm {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (x y : Fin s → ℝ) :
    x ⬝ᵥ (Y *ᵥ y) = y ⬝ᵥ (Y *ᵥ x) := by
  exact hY.isHermitian.isSymm.dotProduct_mulVec_comm

lemma qf_add_eq {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (a b : Fin s → ℝ) :
    qf Y (a + b) = qf Y a + qf Y b + 2 * (a ⬝ᵥ (Y *ᵥ b)) := by
  unfold qf
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  have hcomm : b ⬝ᵥ (Y *ᵥ a) = a ⬝ᵥ (Y *ᵥ b) := (qf_bilin_symm hY a b).symm
  rw [hcomm]
  ring

lemma qf_sub_eq {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (a b : Fin s → ℝ) :
    qf Y (a - b) = qf Y a + qf Y b - 2 * (a ⬝ᵥ (Y *ᵥ b)) := by
  unfold qf
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  have hcomm : b ⬝ᵥ (Y *ᵥ a) = a ⬝ᵥ (Y *ᵥ b) := (qf_bilin_symm hY a b).symm
  rw [hcomm]
  ring

lemma qf_parallelogram {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (a b : Fin s → ℝ) :
    qf Y (a + b) + qf Y (a - b) = 2 * qf Y a + 2 * qf Y b := by
  rw [qf_add_eq hY, qf_sub_eq hY]
  ring

lemma qf_smul {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (c : ℝ) (x : Fin s → ℝ) :
    qf Y (fun i => c * x i) = c ^ 2 * qf Y x := by
  rw [qf_eq_sum, qf_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma qf_one_eq_sum_sq {s : ℕ} (x : Fin s → ℝ) :
    qf (1 : Matrix (Fin s) (Fin s) ℝ) x = ∑ i : Fin s, (x i) ^ 2 := by
  rw [qf_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
    ring
  · intro j _ hji
    have hij : i ≠ j := fun h => hji h.symm
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Half-parity shift `(R₀ i) / 2`. -/
noncomputable def parityHalfVec {s : ℕ} (R0 : Fin s → Fin 2) : Fin s → ℝ :=
  fun i => ((R0 i : ℕ) : ℝ) / 2

/-- The vector `n` minimizes the quadratic form in the parity coset `R0/2 + ℤ^s`. -/
noncomputable def IsParityMin {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (R0 : Fin s → Fin 2)
    (n : Fin s → ℤ) : Prop :=
  ∀ m : Fin s → ℤ,
    qf Y (fun i => (n i : ℝ) + parityHalfVec R0 i) ≤
      qf Y (fun i => (m i : ℝ) + parityHalfVec R0 i)

/-- `d` minimizes the quadratic form in its `2ℤ^s`-coset. -/
noncomputable def IsL2Min {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℤ) : Prop :=
  ∀ z : Fin s → ℤ,
    qf Y (fun i => (d i : ℝ)) ≤ qf Y (fun i => ((d i + 2 * z i : ℤ) : ℝ))

/-! ## Part B — Universal Voronoi parity-tie geometry -/

/-- Distinct parity minima in the same coset cannot be congruent modulo `2ℤ^s`. -/
theorem voronoi_parity_shell_mod2_injective {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {R0 : Fin s → Fin 2} {n₁ n₂ : Fin s → ℤ}
    (h1 : IsParityMin Y R0 n₁) (h2 : IsParityMin Y R0 n₂)
    (hmod : ∀ i, (2 : ℤ) ∣ (n₁ i - n₂ i)) : n₁ = n₂ := by
  choose z hz using hmod
  let half := parityHalfVec R0
  let a : Fin s → ℝ := fun i => (n₁ i : ℝ) + half i
  let b : Fin s → ℝ := fun i => (n₂ i : ℝ) + half i
  let midInt : Fin s → ℤ := fun i => n₁ i - z i
  let mid : Fin s → ℝ := fun i => (midInt i : ℝ) + half i
  let zR : Fin s → ℝ := fun i => (z i : ℝ)
  have h1' : qf Y a ≤ qf Y mid := h1 midInt
  have h2' : qf Y b ≤ qf Y mid := h2 midInt
  have hsum : a + b = fun i => 2 * mid i := by
    funext i
    simp only [a, b, mid, midInt, half, parityHalfVec, Pi.add_apply]
    push_cast
    have hzi : (n₂ i : ℝ) = (n₁ i : ℝ) - 2 * (z i : ℝ) := by
      have h' : ((n₁ i - n₂ i : ℤ) : ℝ) = ((2 * z i : ℤ) : ℝ) := by rw [hz i]
      push_cast at h'
      linarith
    linarith
  have hdiff : a - b = fun i => 2 * zR i := by
    funext i
    simp only [a, b, zR, Pi.sub_apply]
    have hzi : (n₁ i : ℝ) - (n₂ i : ℝ) = 2 * (z i : ℝ) := by
      have h' : ((n₁ i - n₂ i : ℤ) : ℝ) = ((2 * z i : ℤ) : ℝ) := by rw [hz i]
      push_cast at h'
      linarith
    linarith
  have hpar := qf_parallelogram hY a b
  have hqsum : qf Y (a + b) = 4 * qf Y mid := by
    rw [hsum, qf_smul]
    norm_num
  have hqdiff : qf Y (a - b) = 4 * qf Y zR := by
    rw [hdiff, qf_smul]
    norm_num
  have h4 : 4 * qf Y mid + 4 * qf Y zR = 2 * qf Y a + 2 * qf Y b := by
    rw [← hqsum, ← hqdiff, hpar]
  have hzR_nonpos : qf Y zR ≤ 0 := by linarith
  have hzR_zero : zR = 0 := by
    by_contra hne
    have hpos : 0 < qf Y zR := qf_pos hY hne
    linarith
  funext i
  have hzi : (z i : ℝ) = 0 := congrFun hzR_zero i
  have hz0 : z i = 0 := by exact_mod_cast hzi
  have hdiff0 : n₁ i - n₂ i = 0 := by
    rw [hz i, hz0]
    ring
  omega

/-- Cardinality bound of any subset of the parity-minimal shell: at most `2^s`. -/
theorem voronoi_parity_shell_card_le {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {R0 : Fin s → Fin 2} {S : Finset (Fin s → ℤ)}
    (hS : ∀ n ∈ S, IsParityMin Y R0 n) : S.card ≤ 2 ^ s := by
  let f : (Fin s → ℤ) → (Fin s → ZMod 2) := fun n i => ((n i : ℤ) : ZMod 2)
  have hinj : Set.InjOn f (S : Set (Fin s → ℤ)) := by
    intro n₁ hn₁ n₂ hn₂ hf
    apply voronoi_parity_shell_mod2_injective hY (hS n₁ hn₁) (hS n₂ hn₂)
    intro i
    have hzero : ((n₁ i - n₂ i : ℤ) : ZMod 2) = 0 := by
      have hEq : ((n₁ i : ℤ) : ZMod 2) = ((n₂ i : ℤ) : ZMod 2) := congrFun hf i
      push_cast
      rw [hEq]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n₁ i - n₂ i) 2).mp hzero
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  calc S.card = (S.image f).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin s → ZMod 2)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ s := by
        rw [Finset.card_univ]
        simp [ZMod.card]

/-- Difference of two parity minima is a `2ℤ^s`-coset minimum. -/
theorem voronoi_parity_diff_mem_L2 {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {R0 : Fin s → Fin 2} {n₁ n₂ : Fin s → ℤ}
    (h1 : IsParityMin Y R0 n₁) (h2 : IsParityMin Y R0 n₂) :
    IsL2Min Y (n₁ - n₂) := by
  intro z
  let half := parityHalfVec R0
  let a : Fin s → ℝ := fun i => (n₁ i : ℝ) + half i
  let b : Fin s → ℝ := fun i => (n₂ i : ℝ) + half i
  let zR : Fin s → ℝ := fun i => (z i : ℝ)
  let p : Fin s → ℝ := a + zR
  let q : Fin s → ℝ := b - zR
  have hp : p = fun i => ((n₁ i + z i : ℤ) : ℝ) + half i := by
    funext i
    simp only [p, a, zR, Pi.add_apply]
    push_cast
    ring
  have hq : q = fun i => ((n₂ i - z i : ℤ) : ℝ) + half i := by
    funext i
    simp only [q, b, zR, Pi.sub_apply]
    push_cast
    ring
  have hp_ge : qf Y a ≤ qf Y p := by
    rw [hp]
    exact h1 (n₁ + z)
  have hq_ge : qf Y b ≤ qf Y q := by
    rw [hq]
    exact h2 (n₂ - z)
  have hpq_plus : p + q = a + b := by
    funext i
    simp only [p, q, Pi.add_apply, Pi.sub_apply]
    ring
  have hpq_minus : p - q = fun i => ((n₁ i - n₂ i + 2 * z i : ℤ) : ℝ) := by
    funext i
    simp only [p, q, a, b, zR, Pi.sub_apply, Pi.add_apply]
    push_cast
    ring
  have hab_minus : a - b = fun i => ((n₁ i - n₂ i : ℤ) : ℝ) := by
    funext i
    simp only [a, b, half, Pi.sub_apply]
    push_cast
    ring
  have hpar_pq := qf_parallelogram hY p q
  have hpar_ab := qf_parallelogram hY a b
  rw [hpq_plus, hpq_minus] at hpar_pq
  rw [hab_minus] at hpar_ab
  have hineq : 2 * qf Y a + 2 * qf Y b ≤ 2 * qf Y p + 2 * qf Y q := by linarith
  have hcancel : qf Y (a + b) + qf Y (fun i => ((n₁ i - n₂ i : ℤ) : ℝ)) ≤
      qf Y (a + b) + qf Y (fun i => ((n₁ i - n₂ i + 2 * z i : ℤ) : ℝ)) := by
    rw [hpar_ab, hpar_pq]
    linarith
  change qf Y (fun i => ((n₁ i - n₂ i : ℤ) : ℝ)) ≤
    qf Y (fun i => ((n₁ i - n₂ i + 2 * z i : ℤ) : ℝ))
  linarith

/-- A nonzero odd-prime multiple of a nonzero `L2`-minimum cannot stay `L2`-minimal. -/
theorem odd_prime_not_dvd_L2_nonzero {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {d : Fin s → ℤ} (hL2 : IsL2Min Y d) (hd : d ≠ 0) :
    ¬ (∀ i, (p : ℤ) ∣ d i) := by
  intro hdvd
  choose u hu using hdvd
  have hpmod : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hpodd : Odd p := by
    rw [Nat.odd_iff]
    exact hpmod
  rcases hpodd with ⟨k, hk⟩
  let z : Fin s → ℤ := fun i => -((k : ℤ) * u i)
  have hz_sum : ∀ i, d i + 2 * z i = u i := by
    intro i
    have hp_cast : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    simp only [z, hu i]
    rw [hp_cast]
    ring
  have hle : qf Y (fun i => (d i : ℝ)) ≤ qf Y (fun i => (u i : ℝ)) := by
    have h := hL2 z
    have hfun : (fun i => ((d i + 2 * z i : ℤ) : ℝ)) = fun i => (u i : ℝ) := by
      funext i
      rw [hz_sum i]
    rwa [hfun] at h
  have hd_eq : (fun i => (d i : ℝ)) = fun i => ((p : ℝ) * (u i : ℝ)) := by
    funext i
    rw [hu i]
    push_cast
    ring
  have hscale : qf Y (fun i => (d i : ℝ)) = (p : ℝ) ^ 2 * qf Y (fun i => (u i : ℝ)) := by
    rw [hd_eq, qf_smul]
  have hune : u ≠ 0 := by
    intro hu0
    apply hd
    funext i
    rw [hu i, hu0]
    simp
  have huRne : (fun i => (u i : ℝ)) ≠ 0 := by
    intro hR
    apply hune
    funext i
    have hi : (u i : ℝ) = 0 := congrFun hR i
    exact_mod_cast hi
  have hqpos : 0 < qf Y (fun i => (u i : ℝ)) := qf_pos hY huRne
  have hp2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpsq : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have : (p : ℝ) ^ 2 * qf Y (fun i => (u i : ℝ)) ≤ qf Y (fun i => (u i : ℝ)) := by
    rwa [← hscale]
  nlinarith

/-! ## Part A — Chebotarev's theorem on prime-order roots of unity -/

/-- **Step A1 (sparse polynomial non-divisibility):**
over a domain `F` of characteristic `p`, a nonzero polynomial `P` with `natDegree P < p` and
`P.support.card ≤ m` cannot be divisible by `(X - 1)^m`. -/
theorem poly_not_dvd_X_sub_one_pow_of_card_support
    {F : Type*} [CommRing F] [IsDomain F] {p : ℕ} [CharP F p] :
    ∀ (m : ℕ) (P : F[X]), P ≠ 0 → P.natDegree < p → P.support.card ≤ m →
      ¬ ((X - 1 : F[X]) ^ m ∣ P) := by
  intro m
  induction m with
  | zero =>
      intro P hP0 _ hsupp _
      have hsupp_empty : P.support = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hsupp)
      apply hP0
      rw [Polynomial.as_sum_support_C_mul_X_pow P, hsupp_empty]
      simp
  | succ m ih =>
      intro P hP0 hdeg hsupp hdiv
      let k := P.natTrailingDegree
      let Q : F[X] := ∑ i ∈ P.support, C (P.coeff i) * X ^ (i - k)
      have hP_eq : P = X ^ k * Q := by
        rw [Polynomial.as_sum_support_C_mul_X_pow P, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hik : k ≤ i := by
          by_contra hlt
          push Not at hlt
          have hzero : P.coeff i = 0 :=
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
          exact (Polynomial.mem_support_iff.mp hi) hzero
        have hpow : (X : F[X]) ^ k * X ^ (i - k) = X ^ i := by
          rw [← pow_add, Nat.add_sub_of_le hik]
        calc
          (C (P.coeff i) : F[X]) * X ^ i =
              (C (P.coeff i) : F[X]) * ((X : F[X]) ^ k * X ^ (i - k)) := by rw [hpow]
          _ = (X : F[X]) ^ k * ((C (P.coeff i) : F[X]) * X ^ (i - k)) := by ring
      have hQcard : Q.support.card = P.support.card := by
        have hsupp_eq : P.support = Q.support.image (fun j => j + k) := by
          ext d
          rw [Polynomial.mem_support_iff, Finset.mem_image]
          constructor
          · intro hPd
            have hcoeff : P.coeff d = (X ^ k * Q).coeff d := by rw [hP_eq]
            rw [Polynomial.coeff_X_pow_mul'] at hcoeff
            by_cases hkd : k ≤ d
            · simp only [hkd, ↓reduceIte] at hcoeff
              have hQcoeff : Q.coeff (d - k) ≠ 0 := by
                intro hz
                apply hPd
                rw [hcoeff, hz]
              exact ⟨d - k, Polynomial.mem_support_iff.mpr hQcoeff, Nat.sub_add_cancel hkd⟩
            · simp only [hkd, ↓reduceIte] at hcoeff
              exact absurd hcoeff hPd
          · rintro ⟨j, hj, rfl⟩
            have hcoeff : P.coeff (j + k) = (X ^ k * Q).coeff (j + k) := by rw [hP_eq]
            rw [hcoeff, Polynomial.coeff_X_pow_mul' Q k (j + k)]
            simp only [Nat.le_add_left k j, ↓reduceIte]
            rw [Nat.add_sub_cancel]
            exact Polynomial.mem_support_iff.mp hj
        rw [hsupp_eq]
        rw [Finset.card_image_of_injective Q.support (fun a b h => Nat.add_right_cancel h)]
      have hQ0 : Q.coeff 0 ≠ 0 := by
        intro h0
        have hne : P.coeff k ≠ 0 :=
          Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP0
        apply hne
        have hcoeff : (X ^ k * Q).coeff k = Q.coeff 0 := by
          simpa using Polynomial.coeff_X_pow_mul Q k 0
        rw [hP_eq, hcoeff]
        simp [h0]
      have hQne : Q ≠ 0 := by
        intro hQ
        apply hQ0
        simp [hQ]
      have hQdeg_le : Q.natDegree ≤ P.natDegree := by
        have hXne : (X ^ k : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
        have hdeg_eq : P.natDegree = k + Q.natDegree := by
          rw [hP_eq, Polynomial.natDegree_mul hXne hQne, Polynomial.natDegree_X_pow]
        omega
      have hQdeg : Q.natDegree < p := lt_of_le_of_lt hQdeg_le hdeg
      have h0supp : 0 ∈ Q.support := Polynomial.mem_support_iff.mpr hQ0
      have hcop : IsCoprime (X ^ k : F[X]) (X - 1 : F[X]) := by
        have h0 : IsCoprime (X : F[X]) (X - C (1 : F)) := by
          have h := Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (R := F) (a := 0) (b := 1) (by simp : IsUnit ((0 : F) - 1))
          simpa using h
        have h0p : IsCoprime ((X : F[X]) ^ k) (X - C (1 : F)) := h0.pow_left
        simpa using h0p
      have hcop' : IsCoprime ((X - 1 : F[X]) ^ (m + 1)) (X ^ k : F[X]) := by
        exact hcop.symm.pow_left
      have hdivQ : (X - 1 : F[X]) ^ (m + 1) ∣ Q := by
        apply hcop'.dvd_of_dvd_mul_left
        rw [← hP_eq]
        exact hdiv
      by_cases hcard1 : Q.support.card = 1
      · rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
        have ha0 : a = 0 := by
          have hmem : (0 : ℕ) ∈ ({a} : Finset ℕ) := by
            rw [← ha]
            exact h0supp
          exact (Finset.mem_singleton.mp hmem).symm
        have hQ_const : Q = C (Q.coeff 0) := by
          have hsum : Q = ∑ i ∈ Q.support, C (Q.coeff i) * X ^ i :=
            Polynomial.as_sum_support_C_mul_X_pow Q
          rw [ha, Finset.sum_singleton, ha0] at hsum
          simpa using hsum
        have hlin : (X - 1 : F[X]) ∣ C (Q.coeff 0) := by
          rw [hQ_const] at hdivQ
          rcases hdivQ with ⟨R, hR⟩
          refine ⟨(X - 1 : F[X]) ^ m * R, ?_⟩
          rw [hR, pow_succ']
          ring
        rcases hlin with ⟨R, hR⟩
        have heval := congrArg (Polynomial.eval (1 : F)) hR
        have hzero : Q.coeff 0 = 0 := by
          simpa using heval
        exact hQ0 hzero
      · have hcard_ge2 : 2 ≤ Q.support.card := by
          have hpos : 0 < Q.support.card := Finset.card_pos.mpr ⟨0, h0supp⟩
          omega
        have hother : ∃ j ∈ Q.support, j ≠ 0 := by
          have hnonempty : (Q.support.erase 0).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem h0supp]
            omega
          rcases hnonempty with ⟨j, hj⟩
          exact ⟨j, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj⟩
        rcases hother with ⟨j, hj_supp, hj0⟩
        have hQj : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj_supp
        have hj_le : j ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp j hj_supp
        have hj_pos : 0 < j := by omega
        have hj_lt_p : j < p := lt_of_le_of_lt hj_le hQdeg
        have hcastj : ((j : F)) ≠ 0 := by
          intro hzero
          have hdvd : p ∣ j := (CharP.cast_eq_zero_iff F p j).mp hzero
          exact (Nat.not_dvd_of_pos_of_lt hj_pos hj_lt_p) hdvd
        have hderiv_ne : Q.derivative ≠ 0 := by
          intro hder
          have hcoeff_eq : Q.derivative.coeff (j - 1) = (j : F) * Q.coeff j := by
            rw [Polynomial.coeff_derivative]
            have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
            rw [hj_eq]
            have hcast : ((j - 1 : ℕ) : F) + 1 = (j : F) := by
              have h1 : (((j - 1) + 1 : ℕ) : F) = (j : F) := by rw [hj_eq]
              rwa [Nat.cast_add, Nat.cast_one] at h1
            rw [hcast, mul_comm]
          have hcoeff_zero : Q.derivative.coeff (j - 1) = 0 := by
            rw [hder]
            simp
          rw [hcoeff_eq] at hcoeff_zero
          exact mul_ne_zero hcastj hQj hcoeff_zero
        have hderiv_deg : Q.derivative.natDegree < p := by
          have hle := Polynomial.natDegree_derivative_le Q
          have : Q.natDegree - 1 ≤ Q.natDegree := Nat.sub_le _ _
          omega
        have hderiv_supp : Q.derivative.support.card ≤ Q.support.card - 1 := by
          have hsub : Q.derivative.support ⊆
              (Q.support.erase 0).image (fun t => t - 1) := by
            intro i hi
            have hcoeff_i : Q.derivative.coeff i ≠ 0 :=
              Polynomial.mem_support_iff.mp hi
            rw [Polynomial.coeff_derivative] at hcoeff_i
            have hQi : Q.coeff (i + 1) ≠ 0 := by
              intro hz
              simp [hz] at hcoeff_i
            have hmem : i + 1 ∈ Q.support := Polynomial.mem_support_iff.mpr hQi
            have hne0 : i + 1 ≠ 0 := by omega
            refine Finset.mem_image.mpr ⟨i + 1, ?_, ?_⟩
            · exact Finset.mem_erase.mpr ⟨hne0, hmem⟩
            · omega
          calc Q.derivative.support.card
              ≤ ((Q.support.erase 0).image (fun t => t - 1)).card :=
                Finset.card_le_card hsub
            _ ≤ (Q.support.erase 0).card := Finset.card_image_le
            _ = Q.support.card - 1 := Finset.card_erase_of_mem h0supp
        have hderiv_supp_le : Q.derivative.support.card ≤ m := by
          have hQcard_le : Q.support.card ≤ m + 1 := by
            rw [hQcard]
            exact hsupp
          exact le_trans hderiv_supp (Nat.sub_le_iff_le_add.mpr hQcard_le)
        have hderiv_div : (X - 1 : F[X]) ^ m ∣ Q.derivative := by
          have h := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hdivQ
          simpa using h
        exact ih Q.derivative hderiv_ne hderiv_deg hderiv_supp_le hderiv_div

/-! ### The primitive `p`-th root `omega p` and sparse Chebotarev machinery -/

/-- Standard primitive `p`-th root of unity `exp(2πi / p)`. -/
noncomputable def omega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

lemma omega_isPrimitiveRoot {p : ℕ} (hp : p.Prime) : IsPrimitiveRoot (omega p) p := by
  simpa [omega] using Complex.isPrimitiveRoot_exp p hp.ne_zero

/-- Over a domain, if `r` is injective on a finite set `s` and every `r i` is a root of `P`,
then `∏ i ∈ s, (X - r i)` divides `P`. -/
lemma finset_prod_X_sub_C_dvd_of_roots {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} (s : Finset ι) (r : ι → R) (P : R[X])
    (hroot : ∀ i ∈ s, P.IsRoot (r i))
    (hinj : Set.InjOn r (s : Set ι)) :
    (s.prod (fun i => X - C (r i))) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s ha ih =>
    have hroot_a : P.IsRoot (r a) := hroot a (Finset.mem_insert_self a s)
    rcases (Polynomial.dvd_iff_isRoot.mpr hroot_a) with ⟨Q, hQ⟩
    have hroot_s : ∀ i ∈ s, Q.IsRoot (r i) := by
      intro i hi
      have hPi : P.eval (r i) = 0 := hroot i (Finset.mem_insert_of_mem hi)
      have hne : r i ≠ r a := by
        intro heq
        have h1 : i ∈ (insert a s : Finset ι) := Finset.mem_insert_of_mem hi
        have h2 : a ∈ (insert a s : Finset ι) := Finset.mem_insert_self a s
        have hia : i = a := hinj h1 h2 heq
        rw [hia] at hi
        exact ha hi
      have hPeval : P.eval (r i) = (r i - r a) * Q.eval (r i) := by
        rw [hQ]
        simp
      rw [hPi] at hPeval
      have hdiff : r i - r a ≠ 0 := sub_ne_zero.mpr hne
      rcases mul_eq_zero.mp hPeval.symm with h | h
      · exact absurd h hdiff
      · exact h
    have hinj_s : Set.InjOn r (s : Set ι) := by
      intro x hx y hy hxy
      have hx' : x ∈ (insert a s : Finset ι) := Finset.mem_insert_of_mem hx
      have hy' : y ∈ (insert a s : Finset ι) := Finset.mem_insert_of_mem hy
      exact hinj hx' hy' hxy
    have ih' : (s.prod (fun i => X - C (r i))) ∣ Q := ih Q hroot_s hinj_s
    rw [Finset.prod_insert ha, hQ]
    exact mul_dvd_mul_left (X - C (r a)) ih'

/-- A ring homomorphism from `CyclotomicField p ℚ` to `ℂ` sending the canonical primitive
`p`-th root to `omega p`. -/
lemma exists_ringHom_cyclotomicField_zeta (p : ℕ) [NeZero p] {K : Type*} [Field K]
    [CharZero K] [IsCyclotomicExtension {p} ℚ K] (hp : p.Prime) :
    ∃ φ : K →+* ℂ,
      φ (IsCyclotomicExtension.zeta p ℚ K) = omega p := by
  have : Fact p.Prime := ⟨hp⟩
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  have hζC : IsPrimitiveRoot (omega p) p := omega_isPrimitiveRoot hp
  have : NeZero (p : K) := IsCyclotomicExtension.neZero p ℚ K
  let pb : PowerBasis ℚ K := hζ.powerBasis ℚ
  have hpbgen : pb.gen = ζ := IsPrimitiveRoot.powerBasis_gen ℚ hζ
  have hmin : minpoly ℚ pb.gen = cyclotomic p ℚ := by
    rw [hpbgen]
    exact (hζ.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm
  have hy : aeval (omega p) (minpoly ℚ pb.gen) = 0 := by
    rw [hmin, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic]
    exact hζC.isRoot_cyclotomic hp.pos
  let φalg : K →ₐ[ℚ] ℂ := pb.lift (omega p) hy
  refine ⟨φalg.toRingHom, ?_⟩
  have h := PowerBasis.lift_gen pb (omega p) hy
  simpa [φalg, hpbgen] using h

/-- Clearing denominators: a nonzero kernel vector over the fraction field `K` can be scaled
to a nonzero kernel vector over the domain `O`. -/
lemma exists_integral_kernel_of_fractionRing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] {O : Type*} [CommRing O] [IsDomain O] [Algebra O K]
    [IsFractionRing O K]
    (M : Matrix ι ι O) (v : ι → K) (hv : v ≠ 0)
    (hMv : M.map (algebraMap O K) *ᵥ v = 0) :
    ∃ w : ι → O, w ≠ 0 ∧ M *ᵥ w = 0 := by
  classical
  have hdiv : ∀ i : ι, ∃ a b : O, b ∈ nonZeroDivisors O ∧
      algebraMap O K a / algebraMap O K b = v i := fun i =>
    IsFractionRing.div_surjective O (v i)
  choose a b hb hdiv_eq using hdiv
  let B : O := ∏ i : ι, b i
  have hb_map_ne : ∀ i, algebraMap O K (b i) ≠ 0 := fun i =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hb i)
  have hB_map_ne : algebraMap O K B ≠ 0 := by
    simp only [B]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb_map_ne i)
  let w : ι → O := fun i => a i * ∏ j ∈ Finset.univ.erase i, b j
  have hw_map : ∀ i, algebraMap O K (w i) = algebraMap O K B * v i := by
    intro i
    have ha_eq : algebraMap O K (a i) = v i * algebraMap O K (b i) :=
      (div_eq_iff (hb_map_ne i)).mp (hdiv_eq i)
    have hBprod : B = b i * ∏ j ∈ Finset.univ.erase i, b j :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
    have hB_eq : algebraMap O K B =
        algebraMap O K (b i) * ∏ j ∈ Finset.univ.erase i, algebraMap O K (b j) := by
      rw [hBprod, map_mul, map_prod]
    have hw_eq : algebraMap O K (w i) =
        algebraMap O K (a i) * ∏ j ∈ Finset.univ.erase i, algebraMap O K (b j) := by
      simp only [w, map_mul, map_prod]
    calc algebraMap O K (w i)
        = algebraMap O K (a i) * ∏ j ∈ Finset.univ.erase i, algebraMap O K (b j) := hw_eq
      _ = (v i * algebraMap O K (b i)) *
            ∏ j ∈ Finset.univ.erase i, algebraMap O K (b j) := by rw [ha_eq]
      _ = v i * (algebraMap O K (b i) *
            ∏ j ∈ Finset.univ.erase i, algebraMap O K (b j)) := by ring
      _ = v i * algebraMap O K B := by rw [hB_eq]
      _ = algebraMap O K B * v i := by ring
  have hM_w : M *ᵥ w = 0 := by
    funext i₁
    have hmapped : algebraMap O K ((M *ᵥ w) i₁) = 0 := by
      have hcalc : algebraMap O K ((M *ᵥ w) i₁) =
          algebraMap O K B * (M.map (algebraMap O K) *ᵥ v) i₁ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i₂ _
        rw [hw_map i₂]
        ring
      rw [hcalc, hMv]
      simp
    exact IsFractionRing.injective (R := O) (K := K)
      (hmapped.trans (map_zero (algebraMap O K)).symm)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    funext i
    have hmapi : algebraMap O K (w i) = 0 := by rw [hw0]; simp
    rw [hw_map i] at hmapi
    exact (mul_eq_zero.mp hmapi).resolve_left hB_map_ne
  exact ⟨w, hw_ne, hM_w⟩

/-- Reindexing a sum over a `Finset` through an equivalence from a finite type. -/
lemma finset_sum_equiv_coe {α β M : Type*} [Fintype α] [AddCommMonoid M]
    (A : Finset β) (e : α ≃ A) (g : β → M) :
    (∑ a ∈ A, g a) = ∑ z : α, g ((e z : A) : β) := by
  calc ∑ a ∈ A, g a = ∑ a : A, g (a : β) := (Finset.sum_coe_sort A g).symm
    _ = ∑ z : α, g ((e z : A) : β) :=
        (Equiv.sum_comp e (fun a : A => g (a : β))).symm

/-- **Chebotarev's theorem on prime-order roots of unity (sparse non-vanishing form):**
for a prime `p`, a finite coefficient support `A ⊆ Fin p`, and coefficients `c` not all zero
on `A`, at least `p - A.card + 1` of the `p` Fourier evaluations
`∑ a ∈ A, c a * (omega p)^(m * a)` are nonzero. -/
theorem chebotarev_sparse_nonvanishing (p : ℕ) (hp : p.Prime)
    (A : Finset (Fin p)) (c : Fin p → ℂ)
    (hc : ∃ a ∈ A, c a ≠ 0) :
    p - A.card + 1 ≤
      (Finset.univ.filter (fun m : Fin p =>
        ∑ a ∈ A, c a * (omega p) ^ (m.val * a.val) ≠ 0)).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let Z : Finset (Fin p) := Finset.univ.filter (fun m : Fin p =>
    ∑ a ∈ A, c a * (omega p) ^ (m.val * a.val) = 0)
  have hZgood : (Finset.univ.filter (fun m : Fin p =>
      ∑ a ∈ A, c a * (omega p) ^ (m.val * a.val) ≠ 0)).card = p - Z.card := by
    have hnot_eq : (Finset.univ.filter (fun m : Fin p =>
        ∑ a ∈ A, c a * (omega p) ^ (m.val * a.val) ≠ 0)) =
        Finset.univ.filter (fun m : Fin p =>
          ¬ (∑ a ∈ A, c a * (omega p) ^ (m.val * a.val) = 0)) := by
      ext m
      simp [ne_eq]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p)))
      (p := fun m : Fin p => ∑ a ∈ A, c a * (omega p) ^ (m.val * a.val) = 0)
    have hsum : Z.card + (Finset.univ.filter (fun m : Fin p =>
        ∑ a ∈ A, c a * (omega p) ^ (m.val * a.val) ≠ 0)).card = p := by
      rw [hnot_eq]
      simpa [Z, Finset.card_univ] using hsplit
    have hZle : Z.card ≤ p := by
      simpa [Z] using Finset.card_le_univ Z
    omega
  suffices hZlt : Z.card < A.card by
    have hAle : A.card ≤ p := by
      simpa using Finset.card_le_univ A
    have hgood : p - A.card + 1 ≤ p - Z.card := by omega
    rw [hZgood]
    exact hgood
  by_contra hge
  push Not at hge
  rcases Finset.exists_subset_card_eq hge with ⟨Z₀, hZ₀sub, hZ₀card⟩
  have hcardEq : Fintype.card Z₀ = Fintype.card A := by
    simp [Fintype.card_coe, hZ₀card]
  let e : Z₀ ≃ A := Fintype.equivOfCardEq hcardEq
  let M_C : Matrix Z₀ Z₀ ℂ := fun z₁ z₂ =>
    (omega p) ^ ((z₁ : Fin p).val * ((e z₂ : A) : Fin p).val)
  let vC : Z₀ → ℂ := fun z₂ => c ((e z₂ : A) : Fin p)
  have hvC_ne : vC ≠ 0 := by
    rcases hc with ⟨a₀, ha₀, hca₀⟩
    let a₀A : A := ⟨a₀, ha₀⟩
    let z₀ : Z₀ := e.symm a₀A
    have hz₀ : vC z₀ = c a₀ := by
      simp [vC, z₀, a₀A]
    intro hv0
    have hzero := congrFun hv0 z₀
    rw [hz₀] at hzero
    exact hca₀ hzero
  have hMC_v : M_C *ᵥ vC = 0 := by
    funext z₁
    have hsum_zero : ∑ a ∈ A, c a * (omega p) ^ ((z₁ : Fin p).val * a.val) = 0 :=
      (Finset.mem_filter.mp (hZ₀sub z₁.2)).2
    have hsum_eq : (M_C *ᵥ vC) z₁ =
        ∑ a ∈ A, c a * (omega p) ^ ((z₁ : Fin p).val * a.val) := by
      simp only [Matrix.mulVec, dotProduct, M_C, vC]
      rw [finset_sum_equiv_coe A e (fun a : Fin p =>
        c a * (omega p) ^ ((z₁ : Fin p).val * a.val))]
      apply Finset.sum_congr rfl
      intro z₂ _
      ring
    exact hsum_eq.trans hsum_zero
  have hMC_det : M_C.det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff).mp ⟨vC, hvC_ne, hMC_v⟩
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero p ℚ
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  rcases exists_ringHom_cyclotomicField_zeta (p := p) (K := K) hp with ⟨φ, hφζ⟩
  let M_K : Matrix Z₀ Z₀ K := fun z₁ z₂ =>
    ζ ^ ((z₁ : Fin p).val * ((e z₂ : A) : Fin p).val)
  have hMKmap : φ.mapMatrix M_K = M_C := by
    ext z₁ z₂
    change φ (ζ ^ ((z₁ : Fin p).val * ((e z₂ : A) : Fin p).val)) =
      (omega p) ^ ((z₁ : Fin p).val * ((e z₂ : A) : Fin p).val)
    rw [map_pow, hφζ]
  have hdet_map : φ M_K.det = M_C.det := by
    rw [RingHom.map_det, hMKmap]
  have hMK_det : M_K.det = 0 := by
    apply RingHom.injective φ
    rw [hdet_map, hMC_det, map_zero]
  rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hMK_det with ⟨vK, hvK_ne, hMK_v⟩
  let M_O : Matrix Z₀ Z₀ (𝓞 K) := fun z₁ z₂ =>
    (hζ.toInteger) ^ ((z₁ : Fin p).val * ((e z₂ : A) : Fin p).val)
  have hMK_eq : M_K = M_O.map (algebraMap (𝓞 K) K) := by
    ext z₁ z₂
    change ζ ^ ((z₁ : Fin p).val * ((e z₂ : A) : Fin p).val) =
      algebraMap (𝓞 K) K
        (hζ.toInteger ^ ((z₁ : Fin p).val * ((e z₂ : A) : Fin p).val))
    rw [map_pow]
    have hcoe : algebraMap (𝓞 K) K hζ.toInteger = ζ := IsPrimitiveRoot.coe_toInteger hζ
    rw [hcoe]
  have hMO_v : M_O.map (algebraMap (𝓞 K) K) *ᵥ vK = 0 := by
    rw [← hMK_eq]
    exact hMK_v
  rcases exists_integral_kernel_of_fractionRing M_O vK hvK_ne hMO_v with
    ⟨w₀, hw₀_ne, hMO_w₀⟩
  let π : 𝓞 K := hζ.toInteger - 1
  have hprimeπ : Prime π := IsPrimitiveRoot.zeta_sub_one_prime' hζ
  have hπ0 : π ≠ 0 := hprimeπ.ne_zero
  have hnormπ : (Algebra.norm ℤ π).natAbs = p := by
    by_cases h2 : p = 2
    · subst h2
      have hnorm : Algebra.norm ℤ π = -2 :=
        IsPrimitiveRoot.norm_toInteger_sub_one_of_eq_two hζ
      rw [hnorm]
      norm_num
    · have hnorm : Algebra.norm ℤ π = (p : ℤ) :=
        IsPrimitiveRoot.norm_toInteger_sub_one_of_prime_ne_two' hζ h2
      rw [hnorm]
      exact Int.natAbs_natCast p
  let meas : (Z₀ → 𝓞 K) → ℕ := fun x =>
    ∑ z : Z₀, (Algebra.norm ℤ (x z)).natAbs
  have hmeas_pos : ∀ x : Z₀ → 𝓞 K, x ≠ 0 → 0 < meas x := by
    intro x hxne
    have hsome : ∃ z : Z₀, x z ≠ 0 := by
      by_contra h
      push Not at h
      exact hxne (funext h)
    rcases hsome with ⟨z₀, hz₀⟩
    have hnorm_ne : Algebra.norm ℤ (x z₀) ≠ 0 := by
      intro hzero
      exact hz₀ ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mp hzero)
    have hterm : 0 < (Algebra.norm ℤ (x z₀)).natAbs := Int.natAbs_pos.mpr hnorm_ne
    exact Finset.sum_pos' (fun z _ => Nat.zero_le _) ⟨z₀, Finset.mem_univ _, hterm⟩
  have hdesc : ∀ n : ℕ, ∀ x : Z₀ → 𝓞 K,
      M_O *ᵥ x = 0 → x ≠ 0 → meas x = n →
      ∃ w : Z₀ → 𝓞 K, M_O *ᵥ w = 0 ∧ w ≠ 0 ∧ ∃ z, ¬ π ∣ w z := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hMx hxne hmeasn
      by_cases hdiv : ∀ z, π ∣ x z
      · choose u hu using hdiv
        have hx_eq : x = π • u := by
          funext z
          simp [Pi.smul_apply, smul_eq_mul, hu z]
        have hMu : M_O *ᵥ u = 0 := by
          funext z₁
          have h0 : (M_O *ᵥ x) z₁ = 0 := congrFun hMx z₁
          have hfactor : (M_O *ᵥ x) z₁ = π * (M_O *ᵥ u) z₁ := by
            have hxz : ∀ z₂, x z₂ = π * u z₂ := fun z₂ => by
              rw [hx_eq]
              simp [Pi.smul_apply, smul_eq_mul]
            simp only [Matrix.mulVec, dotProduct]
            simp_rw [hxz]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z₂ _
            ring
          rw [hfactor] at h0
          exact (mul_eq_zero.mp h0).resolve_left hπ0
        have hune : u ≠ 0 := by
          intro hu0
          apply hxne
          rw [hx_eq, hu0]
          simp
        have hmeas_eq : meas x = p * meas u := by
          have hterm : ∀ z : Z₀,
              (Algebra.norm ℤ (x z)).natAbs = p * (Algebra.norm ℤ (u z)).natAbs := by
            intro z
            have hxz : x z = π * u z := by
              rw [hx_eq]
              simp [Pi.smul_apply, smul_eq_mul]
            rw [hxz]
            have hnm : Algebra.norm ℤ (π * u z) =
                Algebra.norm ℤ π * Algebra.norm ℤ (u z) :=
              map_mul (Algebra.norm ℤ) π (u z)
            rw [hnm, Int.natAbs_mul, hnormπ]
          simp only [meas]
          rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.mul_sum]
        have hpos_u : 0 < meas u := hmeas_pos u hune
        have hlt : meas u < n := by
          rw [← hmeasn, hmeas_eq]
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        exact ih (meas u) hlt u hMu hune rfl
      · push Not at hdiv
        exact ⟨x, hMx, hxne, hdiv⟩
  rcases hdesc (meas w₀) w₀ hMO_w₀ hw₀_ne rfl with ⟨w, hMO_w, hw_ne, ⟨z₀, hz₀_nodiv⟩⟩
  let I : Ideal (𝓞 K) := Ideal.span {π}
  have : I.IsPrime := (Ideal.span_singleton_prime hπ0).mpr hprimeπ
  let F := 𝓞 K ⧸ I
  have : IsDomain F := Ideal.Quotient.isDomain I
  let mk : 𝓞 K →+* F := Ideal.Quotient.mk I
  have hpF : (p : F) = 0 := by
    have hmem : (p : 𝓞 K) ∈ I :=
      Ideal.mem_span_singleton.mpr (IsPrimitiveRoot.toInteger_sub_one_dvd_prime' hζ)
    have h0 : mk (p : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [mk] using h0
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hpF
  have hmkζ : mk hζ.toInteger = 1 := by
    have hπ_mem : π ∈ I := Ideal.mem_span_singleton.mpr (dvd_refl π)
    have hzero : mk π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ_mem
    have hsub : mk hζ.toInteger - 1 = 0 := by
      simpa [π, map_sub, map_one] using hzero
    exact sub_eq_zero.mp hsub
  let exp : Z₀ → ℕ := fun z₂ => ((e z₂ : A) : Fin p).val
  have hinj_exp : Function.Injective exp := by
    intro z₁ z₂ hval
    have hfin : ((e z₁ : A) : Fin p) = ((e z₂ : A) : Fin p) := Fin.ext hval
    have hAeq : e z₁ = e z₂ := Subtype.ext hfin
    exact e.injective hAeq
  let P_O : (𝓞 K)[X] := ∑ z₂ : Z₀, (C (w z₂) : (𝓞 K)[X]) * X ^ (exp z₂)
  let P_F : F[X] := P_O.map mk
  have hroot_O : ∀ z₁ : Z₀, P_O.IsRoot (hζ.toInteger ^ (z₁ : Fin p).val) := by
    intro z₁
    have hM0 : (M_O *ᵥ w) z₁ = 0 := congrFun hMO_w z₁
    have heval : P_O.eval (hζ.toInteger ^ (z₁ : Fin p).val) = (M_O *ᵥ w) z₁ := by
      simp only [P_O, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Matrix.mulVec, dotProduct, M_O]
      apply Finset.sum_congr rfl
      intro z₂ _
      rw [← pow_mul]
      ring
    change P_O.eval (hζ.toInteger ^ (z₁ : Fin p).val) = 0
    rw [heval]
    exact hM0
  have hζO : IsPrimitiveRoot hζ.toInteger p := IsPrimitiveRoot.toInteger_isPrimitiveRoot hζ
  have hζO0 : hζ.toInteger ≠ 0 := hζO.ne_zero hp.ne_zero
  have hpow_inj : ∀ {a b : ℕ}, a < p → b < p →
      (hζ.toInteger : 𝓞 K) ^ a = (hζ.toInteger : 𝓞 K) ^ b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hsub : b = a + (b - a) := (Nat.add_sub_of_le hlt.le).symm
      have hpow : (hζ.toInteger : 𝓞 K) ^ b =
          (hζ.toInteger : 𝓞 K) ^ a * (hζ.toInteger : 𝓞 K) ^ (b - a) := by
        conv_lhs => rw [hsub]
        rw [pow_add]
      rw [hpow] at hab
      have h1 : (hζ.toInteger : 𝓞 K) ^ (b - a) = 1 := by
        have hcancel : (hζ.toInteger : 𝓞 K) ^ a * (hζ.toInteger : 𝓞 K) ^ (b - a) =
            (hζ.toInteger : 𝓞 K) ^ a * 1 := by
          rw [mul_one]
          exact hab.symm
        exact mul_left_cancel₀ (pow_ne_zero a hζO0) hcancel
      have hdvd : p ∣ b - a := (hζO.pow_eq_one_iff_dvd (b - a)).mp h1
      exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt)
        (lt_of_le_of_lt (Nat.sub_le b a) hb))
    · exact heq
    · have hsub : a = b + (a - b) := (Nat.add_sub_of_le hgt.le).symm
      have hpow : (hζ.toInteger : 𝓞 K) ^ a =
          (hζ.toInteger : 𝓞 K) ^ b * (hζ.toInteger : 𝓞 K) ^ (a - b) := by
        conv_lhs => rw [hsub]
        rw [pow_add]
      rw [hpow] at hab
      have h1 : (hζ.toInteger : 𝓞 K) ^ (a - b) = 1 := by
        have hcancel : (hζ.toInteger : 𝓞 K) ^ b * (hζ.toInteger : 𝓞 K) ^ (a - b) =
            (hζ.toInteger : 𝓞 K) ^ b * 1 := by
          rw [mul_one]
          exact hab
        exact mul_left_cancel₀ (pow_ne_zero b hζO0) hcancel
      have hdvd : p ∣ a - b := (hζO.pow_eq_one_iff_dvd (a - b)).mp h1
      exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hgt)
        (lt_of_le_of_lt (Nat.sub_le a b) ha))
  have hinj_r : Set.InjOn (fun z₁ : Z₀ => hζ.toInteger ^ (z₁ : Fin p).val)
      (Finset.univ : Finset Z₀) := by
    intro z₁ _ z₂ _ heq
    have hvals : (z₁ : Fin p).val = (z₂ : Fin p).val :=
      hpow_inj (z₁ : Fin p).isLt (z₂ : Fin p).isLt heq
    exact Subtype.ext (Fin.ext hvals)
  have hprod_dvd : (∏ z₁ : Z₀, (X - C (hζ.toInteger ^ (z₁ : Fin p).val) : (𝓞 K)[X])) ∣ P_O :=
    finset_prod_X_sub_C_dvd_of_roots Finset.univ
      (fun z₁ : Z₀ => hζ.toInteger ^ (z₁ : Fin p).val) P_O
      (fun z₁ _ => hroot_O z₁) hinj_r
  have hP_F_expand : P_F = ∑ z₂ : Z₀, (C (mk (w z₂)) : F[X]) * X ^ (exp z₂) := by
    simp only [P_F, P_O, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
  have hcoeff_formula : ∀ N : ℕ, P_F.coeff N =
      ∑ z₂ ∈ (Finset.univ.filter (fun z₂ : Z₀ => exp z₂ = N)), mk (w z₂) := by
    intro N
    rw [hP_F_expand]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    have h1 : (∑ z₂ : Z₀, if N = exp z₂ then mk (w z₂) else 0) =
        ∑ z₂ : Z₀, if exp z₂ = N then mk (w z₂) else 0 := by
      apply Finset.sum_congr rfl
      intro z₂ _
      by_cases h : exp z₂ = N
      · rw [h]
      · have h' : N ≠ exp z₂ := fun h2 => h h2.symm
        simp [h, h']
    rw [h1, ← Finset.sum_filter]
  have hmk_w_z0 : mk (w z₀) ≠ 0 := by
    intro h0
    apply hz₀_nodiv
    have hmem : w z₀ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact Ideal.mem_span_singleton.mp hmem
  have hPF_ne : P_F ≠ 0 := by
    intro h0
    have hcoeff := hcoeff_formula (exp z₀)
    rw [h0] at hcoeff
    simp only [Polynomial.coeff_zero] at hcoeff
    have hmem : z₀ ∈ Finset.univ.filter (fun z₂ : Z₀ => exp z₂ = exp z₀) := by
      simp
    have hsingle : ∑ z₂ ∈ (Finset.univ.filter (fun z₂ : Z₀ => exp z₂ = exp z₀)),
        mk (w z₂) = mk (w z₀) := by
      apply Finset.sum_eq_single z₀
      · intro z₂ hz₂ hne
        have hEq : exp z₂ = exp z₀ := (Finset.mem_filter.mp hz₂).2
        exact absurd (hinj_exp hEq) hne
      · intro hnot
        exact absurd hmem hnot
    rw [hsingle] at hcoeff
    exact hmk_w_z0 hcoeff.symm
  have hcoeff_zero_large : ∀ N : ℕ, p ≤ N → P_F.coeff N = 0 := by
    intro N hN
    rw [hcoeff_formula N]
    have hfilter_empty : (Finset.univ.filter (fun z₂ : Z₀ => exp z₂ = N)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z₂ _ hEq
      have hlt : exp z₂ < p := ((e z₂ : A) : Fin p).isLt
      omega
    rw [hfilter_empty]
    simp
  have hPF_deg : P_F.natDegree < p := by
    have hp2 : 2 ≤ p := hp.two_le
    have hle : P_F.natDegree ≤ p - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      exact hcoeff_zero_large N (by omega)
    omega
  have hPF_supp_subset : P_F.support ⊆ (Finset.univ : Finset Z₀).image exp := by
    intro N hN
    by_contra hnot
    have hcoeff0 : P_F.coeff N = 0 := by
      rw [hcoeff_formula N]
      have hfilter_empty : (Finset.univ.filter (fun z₂ : Z₀ => exp z₂ = N)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z₂ _ hEq
        apply hnot
        exact Finset.mem_image.mpr ⟨z₂, Finset.mem_univ z₂, hEq⟩
      rw [hfilter_empty]
      simp
    exact (Polynomial.mem_support_iff.mp hN) hcoeff0
  have hPF_supp_card : P_F.support.card ≤ A.card := by
    calc P_F.support.card
        ≤ ((Finset.univ : Finset Z₀).image exp).card := Finset.card_le_card hPF_supp_subset
      _ = A.card := by
          rw [Finset.card_image_of_injective _ hinj_exp, Finset.card_univ, Fintype.card_coe,
            hZ₀card]
  have hfactor_map : ∀ z₁ : Z₀,
      ((X - C (hζ.toInteger ^ (z₁ : Fin p).val) : (𝓞 K)[X])).map mk = (X - 1 : F[X]) := by
    intro z₁
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hmkζ]
  have hmap_prod : ((∏ z₁ : Z₀,
      (X - C (hζ.toInteger ^ (z₁ : Fin p).val) : (𝓞 K)[X])).map mk) =
      (X - 1 : F[X]) ^ A.card := by
    rw [Polynomial.map_prod]
    simp only [hfactor_map]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hZ₀card]
  have hdiv_PF : (X - 1 : F[X]) ^ A.card ∣ P_F := by
    rw [← hmap_prod]
    exact Polynomial.map_dvd mk hprod_dvd
  exact (poly_not_dvd_X_sub_one_pow_of_card_support (F := F) A.card P_F
    hPF_ne hPF_deg hPF_supp_card) hdiv_PF

/-! ## Part C — Positive mod-`p` subgroup theorems -/

/-- Bertrand's postulate specialized to a power of two: there is a prime strictly between
`2 * 2^s` and `4 * 2^s`. -/
theorem exists_bertrand_prime_two_pow (s : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 * 2 ^ s < p ∧ p ≤ 4 * 2 ^ s := by
  have h := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ s) (by positivity)
  rcases h with ⟨p, hp, hlt, hle⟩
  refine ⟨p, hp, hlt, ?_⟩
  calc p ≤ 2 * (2 * 2 ^ s) := hle
    _ = 4 * 2 ^ s := by ring

/-- The mod-`p` dot product with `(w i).val` computes the same class as
`∑ i, w i * (n i : ZMod p)`. -/
lemma sum_zmod_mul_intCast {p : ℕ} [NeZero p] {s : ℕ} (w : Fin s → ZMod p)
    (n : Fin s → ℤ) :
    (∑ i : Fin s, w i * ((n i : ℤ) : ZMod p)) =
      ((∑ i : Fin s, ((w i).val : ℤ) * n i : ℤ) : ZMod p) := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- A nonzero linear functional on `(ZMod p)^s` has a kernel of exact cardinality
`p ^ (s - 1)` (for `s ≥ 1`). -/
lemma card_hyperplane_zmod {p : ℕ} (hp : p.Prime) [NeZero p] {s : ℕ} (hs : 1 ≤ s)
    {d : Fin s → ZMod p} (hd : d ≠ 0) :
    (Finset.univ.filter (fun w : Fin s → ZMod p => ∑ i : Fin s, w i * d i = 0)).card
      = p ^ (s - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hex : ∃ i₀ : Fin s, d i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  let L : (Fin s → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun w => ∑ i : Fin s, w i * d i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨Pi.single i₀ (y * (d i₀)⁻¹), ?_⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same]
      rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
    · intro i _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hrange : Module.finrank (ZMod p) (LinearMap.range L) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    exact CommSemiring.finrank_self (ZMod p)
  have hV : Module.finrank (ZMod p) (Fin s → ZMod p) = s := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hker : Module.finrank (ZMod p) (LinearMap.ker L) = s - 1 := by
    omega
  have hcardker : Fintype.card (LinearMap.ker L) = p ^ (s - 1) := by
    rw [← hker]
    exact (FiniteField.pow_finrank_eq_card p (LinearMap.ker L)).symm
  have hfilt : (Finset.univ.filter (fun w : Fin s → ZMod p => ∑ i, w i * d i = 0)).card
      = Fintype.card (LinearMap.ker L) := by
    rw [← Fintype.card_subtype (fun w : Fin s → ZMod p => ∑ i, w i * d i = 0)]
    apply Fintype.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro w
    simp [L, LinearMap.mem_ker]
  rw [hfilt, hcardker]

/-- **Good weight lemma over `ZMod p`:** if `p` is prime and `D` is a finite set of nonzero
vectors in `(ZMod p)^s` with `|D| < p`, some weight `w` separates every `d ∈ D` from `0`. -/
theorem exists_good_weight_zmod {p : ℕ} (hp : p.Prime) (s : ℕ)
    (D : Finset (Fin s → ZMod p))
    (hD : ∀ d ∈ D, d ≠ 0) (hcard : D.card < p) :
    ∃ w : Fin s → ZMod p, ∀ d ∈ D, ∑ i : Fin s, w i * d i ≠ 0 := by
  classical
  by_cases hs : s = 0
  · subst hs
    refine ⟨0, ?_⟩
    intro d hd hne
    exact hD d hd (funext fun i => Fin.elim0 i)
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
    have : NeZero p := ⟨hp.ne_zero⟩
    let bad : Finset (Fin s → ZMod p) :=
      Finset.univ.filter (fun w => ∃ d ∈ D, ∑ i, w i * d i = 0)
    have hbad_subset : bad ⊆ D.biUnion (fun d =>
        Finset.univ.filter (fun w : Fin s → ZMod p => ∑ i, w i * d i = 0)) := by
      intro w hw
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨d, hdD, hwd⟩
      exact Finset.mem_biUnion.mpr ⟨d, hdD, by simp [hwd]⟩
    have hbad_card : bad.card ≤ D.card * p ^ (s - 1) := by
      calc bad.card
          ≤ (D.biUnion (fun d =>
              Finset.univ.filter (fun w : Fin s → ZMod p => ∑ i, w i * d i = 0))).card :=
            Finset.card_le_card hbad_subset
        _ ≤ ∑ d ∈ D, (Finset.univ.filter (fun w : Fin s → ZMod p =>
              ∑ i, w i * d i = 0)).card := Finset.card_biUnion_le
        _ = ∑ _d ∈ D, p ^ (s - 1) := by
            apply Finset.sum_congr rfl
            intro d hd
            exact card_hyperplane_zmod hp hs1 (hD d hd)
        _ = D.card * p ^ (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have htotal : Fintype.card (Fin s → ZMod p) = p ^ s := by
      simp [ZMod.card]
    have hlt_total : bad.card < Fintype.card (Fin s → ZMod p) := by
      rw [htotal]
      have hpowpos : 0 < p ^ (s - 1) := pow_pos hp.pos _
      have h1 : D.card * p ^ (s - 1) < p * p ^ (s - 1) :=
        Nat.mul_lt_mul_of_pos_right hcard hpowpos
      have h2 : p * p ^ (s - 1) = p ^ s := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hs1]
      exact lt_of_le_of_lt hbad_card (h2 ▸ h1)
    have hnotuniv : bad ≠ Finset.univ := by
      intro h
      have hc : bad.card = Fintype.card (Fin s → ZMod p) := by
        rw [h, Finset.card_univ]
      omega
    have hex : ∃ w : Fin s → ZMod p, w ∉ bad := by
      by_contra h
      push Not at h
      exact hnotuniv (Finset.eq_univ_of_forall h)
    rcases hex with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    intro d hd hsum
    apply hw
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨d, hd, hsum⟩

/-- Integer exponents congruent modulo `p` give the same power of the primitive `p`-th root. -/
lemma omega_zpow_eq_pow_of_modEq {p : ℕ} (hp : p.Prime) {e : ℤ} {k : ℕ}
    (h : (e : ZMod p) = (k : ZMod p)) :
    (omega p) ^ e = (omega p) ^ k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : (p : ℤ) ∣ (e - (k : ℤ)) := by
    have h0 : ((e - (k : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (e - (k : ℤ)) p).mp h0
  have hpow1 : (omega p) ^ (e - (k : ℤ)) = 1 :=
    ((omega_isPrimitiveRoot hp).zpow_eq_one_iff_dvd (e - (k : ℤ))).mpr hdvd
  have hne : omega p ≠ 0 := (omega_isPrimitiveRoot hp).ne_zero hp.ne_zero
  calc (omega p) ^ e = (omega p) ^ ((e - (k : ℤ)) + (k : ℤ)) := by
        congr 1; ring
    _ = (omega p) ^ (e - (k : ℤ)) * (omega p) ^ (k : ℤ) := zpow_add₀ hne _ _
    _ = (omega p) ^ k := by rw [hpow1, one_mul, zpow_natCast]

/-- **Chebotarev bound from injectivity of an integer functional mod `p`:**
if `D : ℤ^s → ℤ` takes pairwise distinct values modulo `p` on `S` and `c` is nonzero on `S`,
then at least `p - |S| + 1` of the `p` Fourier evaluations are nonzero. -/
lemma chebotarev_bound_of_injOn {p : ℕ} (hp : p.Prime) {s : ℕ}
    {S : Finset (Fin s → ℤ)} {c : (Fin s → ℤ) → ℂ}
    (hSne : S.Nonempty) (hc : ∀ n ∈ S, c n ≠ 0)
    (D : (Fin s → ℤ) → ℤ)
    (hDinj : Set.InjOn (fun n : Fin s → ℤ => (D n : ZMod p)) (S : Set (Fin s → ℤ))) :
    p - S.card + 1 ≤
      (Finset.univ.filter (fun m : Fin p =>
        ∑ n ∈ S, c n * (omega p) ^ ((m.val : ℤ) * D n) ≠ 0)).card := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let aOf : (Fin s → ℤ) → Fin p := fun n =>
    ⟨((D n : ZMod p)).val, ZMod.val_lt _⟩
  have hinj_a : Set.InjOn aOf (S : Set (Fin s → ℤ)) := by
    intro n₁ hn₁ n₂ hn₂ heq
    apply hDinj hn₁ hn₂
    change (D n₁ : ZMod p) = (D n₂ : ZMod p)
    have hval : ((D n₁ : ZMod p)).val = ((D n₂ : ZMod p)).val := congrArg Fin.val heq
    have h1 : ((D n₁ : ZMod p)) = (((D n₁ : ZMod p)).val : ZMod p) :=
      (ZMod.natCast_zmod_val _).symm
    have h2 : ((D n₂ : ZMod p)) = (((D n₂ : ZMod p)).val : ZMod p) :=
      (ZMod.natCast_zmod_val _).symm
    rw [h1, h2, hval]
  let A : Finset (Fin p) := S.image aOf
  have hAcard : A.card = S.card := Finset.card_image_of_injOn hinj_a
  let c' : Fin p → ℂ := fun a =>
    if h : ∃ n ∈ S, aOf n = a then c (Classical.choose h) else 0
  have hc'_eq : ∀ n ∈ S, c' (aOf n) = c n := by
    intro n hn
    have hex : ∃ m ∈ S, aOf m = aOf n := ⟨n, hn, rfl⟩
    have h1 : c' (aOf n) = c (Classical.choose hex) := by
      simp [c', hex]
    rw [h1]
    congr 1
    exact hinj_a (Classical.choose_spec hex).1 hn (Classical.choose_spec hex).2
  have hc_ex : ∃ a ∈ A, c' a ≠ 0 := by
    rcases hSne with ⟨n₀, hn₀⟩
    refine ⟨aOf n₀, Finset.mem_image.mpr ⟨n₀, hn₀, rfl⟩, ?_⟩
    rw [hc'_eq n₀ hn₀]
    exact hc n₀ hn₀
  have hsum_eq : ∀ m : Fin p,
      (∑ n ∈ S, c n * (omega p) ^ ((m.val : ℤ) * D n)) =
      (∑ a ∈ A, c' a * (omega p) ^ (m.val * a.val)) := by
    intro m
    have h1 : (∑ n ∈ S, c n * (omega p) ^ ((m.val : ℤ) * D n)) =
        ∑ n ∈ S, c n * (omega p) ^ (m.val * (aOf n).val) := by
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      apply omega_zpow_eq_pow_of_modEq hp
      have hDval : (D n : ZMod p) = ((aOf n).val : ZMod p) := by
        simp [aOf]
      push_cast
      rw [hDval]
    have h2 : (∑ n ∈ S, c n * (omega p) ^ (m.val * (aOf n).val)) =
        ∑ a ∈ A, c' a * (omega p) ^ (m.val * a.val) := by
      symm
      rw [show A = S.image aOf from rfl, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [hc'_eq n hn]
      · intro n₁ hn₁ n₂ hn₂ heq
        exact hinj_a hn₁ hn₂ heq
    exact h1.trans h2
  have hfilt_eq :
      (Finset.univ.filter (fun m : Fin p =>
        ∑ n ∈ S, c n * (omega p) ^ ((m.val : ℤ) * D n) ≠ 0)) =
      (Finset.univ.filter (fun m : Fin p =>
        ∑ a ∈ A, c' a * (omega p) ^ (m.val * a.val) ≠ 0)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsum_eq m]
  rw [hfilt_eq]
  have hcheb := chebotarev_sparse_nonvanishing p hp A c' hc_ex
  rwa [hAcard] at hcheb

/-- **Size-`O(2^s)` SPD subgroup theorem (tie-free case):**
for a positive definite `Y` and an odd prime `p > 2 * 2^s`, any set `D_L2` of nonzero
`2ℤ^s`-coset minima of `Y` with `|D_L2| < p` admits a single weight `w : (ZMod p)^s` such that
on every parity-minimal shell `S` whose pairwise differences lie in `± D_L2`,
the mod-`p` linear form is injective and the cyclic subgroup of size `p` has at least
`p - 2^s + 1 > p / 2` non-vanishing Fourier evaluations. -/
theorem tie_free_SPD_cyclic_subgroup_ge_half {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {p : ℕ} (hp : p.Prime) (hp_big : 2 * 2 ^ s < p)
    (D_L2 : Finset (Fin s → ℤ))
    (hD : ∀ d ∈ D_L2, d ≠ 0 ∧ IsL2Min Y d)
    (hDcard : D_L2.card < p) :
    ∃ w : Fin s → ZMod p,
      ∀ R0 : Fin s → Fin 2, ∀ S : Finset (Fin s → ℤ), S.Nonempty →
        (∀ n ∈ S, IsParityMin Y R0 n) →
        (∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≠ n₂ →
          (n₁ - n₂) ∈ D_L2 ∨ -(n₁ - n₂) ∈ D_L2) →
        Set.InjOn (fun n : Fin s → ℤ =>
            ∑ i : Fin s, w i * ((n i : ℤ) : ZMod p)) (S : Set (Fin s → ℤ)) ∧
        ∀ c : (Fin s → ℤ) → ℂ, (∀ n ∈ S, c n ≠ 0) →
          p - 2 ^ s + 1 ≤
            (Finset.univ.filter (fun m : Fin p =>
              ∑ n ∈ S, c n * (omega p) ^
                ((m.val : ℤ) * (∑ i : Fin s, ((w i).val : ℤ) * n i)) ≠ 0)).card := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    have h1 : 2 ≤ 2 * 2 ^ s := by
      have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    omega
  let toZ : (Fin s → ℤ) → (Fin s → ZMod p) := fun d i => ((d i : ℤ) : ZMod p)
  let Dz : Finset (Fin s → ZMod p) := D_L2.image toZ
  have hDz_card : Dz.card < p := lt_of_le_of_lt Finset.card_image_le hDcard
  have hDz_ne : ∀ e ∈ Dz, e ≠ 0 := by
    intro e he hzero
    rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
    have hdvd : ∀ i : Fin s, (p : ℤ) ∣ d i := by
      intro i
      have hi : ((d i : ℤ) : ZMod p) = 0 := congrFun hzero i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d i) p).mp hi
    exact odd_prime_not_dvd_L2_nonzero hY hp hp2 (hD d hd).2 (hD d hd).1 hdvd
  rcases exists_good_weight_zmod hp s Dz hDz_ne hDz_card with ⟨w, hw⟩
  have hw_d : ∀ d ∈ D_L2, ∑ i : Fin s, w i * ((d i : ℤ) : ZMod p) ≠ 0 := by
    intro d hd
    exact hw (toZ d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  refine ⟨w, ?_⟩
  intro R0 S hSne hSmin hdiff
  have hinj : Set.InjOn (fun n : Fin s → ℤ =>
      ∑ i : Fin s, w i * ((n i : ℤ) : ZMod p)) (S : Set (Fin s → ℤ)) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    by_contra hne
    have hdiff0 := hdiff n₁ hn₁ n₂ hn₂ hne
    have hzero : ∑ i : Fin s, w i * (((n₁ - n₂) i : ℤ) : ZMod p) = 0 := by
      have hsub : (∑ i, w i * ((n₁ i : ℤ) : ZMod p)) -
          (∑ i, w i * ((n₂ i : ℤ) : ZMod p)) = 0 := sub_eq_zero.mpr hEq
      rw [← hsub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      push_cast
      ring
    have hnonzero : ∑ i : Fin s, w i * (((n₁ - n₂) i : ℤ) : ZMod p) ≠ 0 := by
      rcases hdiff0 with hmem | hmem
      · exact hw_d (n₁ - n₂) hmem
      · intro h0
        apply hw_d (-(n₁ - n₂)) hmem
        have hneg : ∑ i, w i * (((-(n₁ - n₂)) i : ℤ) : ZMod p) =
            - ∑ i, w i * (((n₁ - n₂) i : ℤ) : ZMod p) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Pi.neg_apply]
          push_cast
          ring
        rw [hneg, h0, neg_zero]
    exact hnonzero hzero
  refine ⟨hinj, ?_⟩
  intro c hc
  let D : (Fin s → ℤ) → ℤ := fun n => ∑ i : Fin s, ((w i).val : ℤ) * n i
  have hDinj : Set.InjOn (fun n : Fin s → ℤ => (D n : ZMod p)) (S : Set (Fin s → ℤ)) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    apply hinj hn₁ hn₂
    change (∑ i, w i * ((n₁ i : ℤ) : ZMod p)) =
      ∑ i, w i * ((n₂ i : ℤ) : ZMod p)
    rw [sum_zmod_mul_intCast w n₁, sum_zmod_mul_intCast w n₂]
    exact hEq
  have hcheb := chebotarev_bound_of_injOn hp hSne hc D hDinj
  have hSle : S.card ≤ 2 ^ s := voronoi_parity_shell_card_le hY hSmin
  have hpowlt : 2 ^ s < p := by
    have : 2 ^ s ≤ 2 * 2 ^ s := by
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    omega
  have hbound : p - 2 ^ s + 1 ≤ p - S.card + 1 := by omega
  exact le_trans hbound hcheb

/-! ### Explicit binary-box weights `wBin i = 2^i` -/

/-- Explicit binary weights `wBin i = 2 ^ i.val`. -/
def wBin {s : ℕ} (i : Fin s) : ℕ := 2 ^ i.val

/-- Integer binary dot product `∑ i, 2^i * n i`. -/
def binDot {s : ℕ} (n : Fin s → ℤ) : ℤ :=
  ∑ i : Fin s, (wBin i : ℤ) * n i

lemma sum_fin_pow_two : ∀ s : ℕ, (∑ i : Fin s, 2 ^ i.val) = 2 ^ s - 1
  | 0 => by simp
  | s + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_pow_two s]
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := pow_succ 2 s
      omega

/-- Sum of binary weights with digits in `{0, 1}`. -/
def binarySum {s : ℕ} (b : Fin s → ℕ) : ℕ :=
  ∑ i : Fin s, 2 ^ i.val * b i

lemma binarySum_le {s : ℕ} (b : Fin s → ℕ) (hb : ∀ i, b i ≤ 1) :
    binarySum b ≤ 2 ^ s - 1 := by
  unfold binarySum
  calc (∑ i : Fin s, 2 ^ i.val * b i)
      ≤ ∑ i : Fin s, 2 ^ i.val := by
        apply Finset.sum_le_sum
        intro i _
        simpa using Nat.mul_le_mul_left (2 ^ i.val) (hb i)
    _ = 2 ^ s - 1 := sum_fin_pow_two s

/-- Uniqueness of binary expansions with digits in `{0, 1}`. -/
lemma binarySum_inj : ∀ (s : ℕ) (b b' : Fin s → ℕ),
    (∀ i, b i ≤ 1) → (∀ i, b' i ≤ 1) →
    binarySum b = binarySum b' → b = b'
  | 0, b, b', _, _, _ => by
      funext i
      exact Fin.elim0 i
  | s + 1, b, b', hb, hb', hEq => by
      have hEq' : (∑ i : Fin s, 2 ^ i.val * b (Fin.castSucc i)) +
            2 ^ s * b (Fin.last s) =
          (∑ i : Fin s, 2 ^ i.val * b' (Fin.castSucc i)) +
            2 ^ s * b' (Fin.last s) := by
        simpa [binarySum, Fin.sum_univ_castSucc] using hEq
      have hlow_le : (∑ i : Fin s, 2 ^ i.val * b (Fin.castSucc i)) ≤ 2 ^ s - 1 :=
        binarySum_le (fun i => b (Fin.castSucc i)) (fun i => hb _)
      have hlow'_le : (∑ i : Fin s, 2 ^ i.val * b' (Fin.castSucc i)) ≤ 2 ^ s - 1 :=
        binarySum_le (fun i => b' (Fin.castSucc i)) (fun i => hb' _)
      have hpowpos : 0 < 2 ^ s := pow_pos (by norm_num) s
      have hlast : b (Fin.last s) = b' (Fin.last s) := by
        have hbl := hb (Fin.last s)
        have hb'l := hb' (Fin.last s)
        rcases lt_trichotomy (b (Fin.last s)) (b' (Fin.last s)) with hlt | heq | hgt
        · have hb0 : b (Fin.last s) = 0 := by omega
          have hb'1 : b' (Fin.last s) = 1 := by omega
          rw [hb0, hb'1] at hEq'
          simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hEq'
          omega
        · exact heq
        · have hb1 : b (Fin.last s) = 1 := by omega
          have hb'0 : b' (Fin.last s) = 0 := by omega
          rw [hb1, hb'0] at hEq'
          simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hEq'
          omega
      have hlow_eq : binarySum (fun i : Fin s => b (Fin.castSucc i)) =
          binarySum (fun i : Fin s => b' (Fin.castSucc i)) := by
        unfold binarySum
        rw [hlast] at hEq'
        exact Nat.add_right_cancel hEq'
      have hIH := binarySum_inj s (fun i : Fin s => b (Fin.castSucc i))
        (fun i : Fin s => b' (Fin.castSucc i)) (fun i => hb _) (fun i => hb' _) hlow_eq
      funext i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast j => exact congrFun hIH j

lemma binDot_eq_neg_binarySum {s : ℕ} {n : Fin s → ℤ}
    (hn : ∀ i : Fin s, n i = 0 ∨ n i = -1) :
    binDot n = - (binarySum (fun i => if n i = -1 then 1 else 0) : ℤ) := by
  unfold binDot binarySum
  simp only [wBin]
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hni : n i = - (((if n i = -1 then 1 else 0 : ℕ) : ℤ)) := by
    rcases hn i with h0 | hneg
    · simp [h0]
    · simp [hneg]
  conv_lhs => rw [hni]
  by_cases h : n i = -1 <;> simp [h]

lemma binary_box_zmod_injOn {s : ℕ} {p : ℕ} (hp_big : 2 * 2 ^ s < p)
    {S : Finset (Fin s → ℤ)}
    (hS : ∀ n ∈ S, ∀ i : Fin s, n i = 0 ∨ n i = -1) :
    Set.InjOn (fun n : Fin s → ℤ => (binDot n : ZMod p)) (S : Set (Fin s → ℤ)) := by
  classical
  have hp_pos : 0 < p := by
    have := Nat.one_le_two_pow (n := s)
    omega
  have : NeZero p := ⟨hp_pos.ne'⟩
  intro n₁ hn₁ n₂ hn₂ hEq
  change (binDot n₁ : ZMod p) = (binDot n₂ : ZMod p) at hEq
  let b₁ : Fin s → ℕ := fun i => if n₁ i = -1 then 1 else 0
  let b₂ : Fin s → ℕ := fun i => if n₂ i = -1 then 1 else 0
  have hble₁ : ∀ i, b₁ i ≤ 1 := by
    intro i; simp only [b₁]; split_ifs <;> omega
  have hble₂ : ∀ i, b₂ i ≤ 1 := by
    intro i; simp only [b₂]; split_ifs <;> omega
  have hD1 : binDot n₁ = - (binarySum b₁ : ℤ) := binDot_eq_neg_binarySum (hS n₁ hn₁)
  have hD2 : binDot n₂ = - (binarySum b₂ : ℤ) := binDot_eq_neg_binarySum (hS n₂ hn₂)
  have hdvd : (p : ℤ) ∣ binDot n₁ - binDot n₂ := by
    have h0 : ((binDot n₁ - binDot n₂ : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hEq]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (binDot n₁ - binDot n₂) p).mp h0
  have hB1le : binarySum b₁ ≤ 2 ^ s - 1 := binarySum_le b₁ hble₁
  have hB2le : binarySum b₂ ≤ 2 ^ s - 1 := binarySum_le b₂ hble₂
  have hpgt : 2 ^ s < p := by
    have h1 : 2 ^ s ≤ 2 * 2 ^ s := by
      have := Nat.one_le_two_pow (n := s)
      omega
    omega
  have habs_lt : |binDot n₁ - binDot n₂| < (p : ℤ) := by
    have hpow1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hB1' : binarySum b₁ + 1 ≤ 2 ^ s := by omega
    have hB2' : binarySum b₂ + 1 ≤ 2 ^ s := by omega
    have h1z : ((binarySum b₁ : ℤ) + 1) ≤ (2 ^ s : ℤ) := by exact_mod_cast hB1'
    have h2z : ((binarySum b₂ : ℤ) + 1) ≤ (2 ^ s : ℤ) := by exact_mod_cast hB2'
    have h0 : (0 : ℤ) ≤ (binarySum b₁ : ℤ) := by exact_mod_cast Nat.zero_le _
    have h0' : (0 : ℤ) ≤ (binarySum b₂ : ℤ) := by exact_mod_cast Nat.zero_le _
    have hple : (2 ^ s : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
    have hdiff : binDot n₁ - binDot n₂ =
        -((binarySum b₁ : ℤ) - (binarySum b₂ : ℤ)) := by rw [hD1, hD2]; ring
    rw [hdiff, abs_neg, abs_lt]
    constructor <;> omega
  have hzero : binDot n₁ - binDot n₂ = 0 := by
    by_contra hne
    rcases hdvd with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hne
      rw [hk, hk0]
      ring
    have hk_abs : (1 : ℤ) ≤ |k| := by
      have hpos : 0 < |k| := abs_pos.mpr hk_ne
      omega
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hge : (p : ℤ) ≤ |binDot n₁ - binDot n₂| := by
      rw [hk, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (p : ℤ))]
      nlinarith
    omega
  have hBeq : binarySum b₁ = binarySum b₂ := by
    have h1 : -(binarySum b₁ : ℤ) = -(binarySum b₂ : ℤ) := by
      have h2 := sub_eq_zero.mp hzero
      rw [hD1, hD2] at h2
      exact h2
    exact_mod_cast (neg_inj.mp h1)
  have hbeq : b₁ = b₂ := binarySum_inj s b₁ b₂ hble₁ hble₂ hBeq
  funext i
  have hbi := congrFun hbeq i
  rcases hS n₁ hn₁ i with h1 | h1 <;> rcases hS n₂ hn₂ i with h2 | h2
  · rw [h1, h2]
  · simp [b₁, b₂, h1, h2] at hbi
  · simp [b₁, b₂, h1, h2] at hbi
  · rw [h1, h2]

lemma binary_dot_eq_binDot {s : ℕ} {p : ℕ} [NeZero p] (n : Fin s → ℤ) :
    (∑ i : Fin s, ((wBin i : ℕ) : ZMod p) * ((n i : ℤ) : ZMod p)) =
      ((binDot n : ℤ) : ZMod p) := by
  unfold binDot
  simp only [wBin]
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- **Explicit binary-box subgroup theorem:**
for any nonempty set `S ⊆ {0, -1}^s` and any prime `p` with `2 * 2^s < p ≤ 4 * 2^s`,
the explicit weights `wBin i = 2^i` give a mod-`p` injection on `S` and at least
`p - 2^s + 1 > p / 2` non-vanishing Fourier evaluations. -/
theorem binary_box_explicit_cyclic_subgroup_ge_half {s : ℕ} {p : ℕ}
    (hp : p.Prime) (hp_big : 2 * 2 ^ s < p)
    {S : Finset (Fin s → ℤ)} (hSne : S.Nonempty)
    (hS : ∀ n ∈ S, ∀ i : Fin s, n i = 0 ∨ n i = -1)
    (c : (Fin s → ℤ) → ℂ) (hc : ∀ n ∈ S, c n ≠ 0) :
    Set.InjOn (fun n : Fin s → ℤ =>
        ∑ i : Fin s, ((wBin i : ℕ) : ZMod p) * ((n i : ℤ) : ZMod p)) (S : Set (Fin s → ℤ)) ∧
    p - 2 ^ s + 1 ≤
      (Finset.univ.filter (fun m : Fin p =>
        ∑ n ∈ S, c n * (omega p) ^
          ((m.val : ℤ) * (∑ i : Fin s, (wBin i : ℤ) * n i)) ≠ 0)).card := by
  classical
  have hpgt : 2 ^ s < p := by
    have h1 : 2 ^ s ≤ 2 * 2 ^ s := by
      have := Nat.one_le_two_pow (n := s)
      omega
    omega
  have : NeZero p := ⟨by omega⟩
  have hDinj : Set.InjOn (fun n : Fin s → ℤ => (binDot n : ZMod p)) (S : Set (Fin s → ℤ)) :=
    binary_box_zmod_injOn hp_big hS
  have hinj : Set.InjOn (fun n : Fin s → ℤ =>
      ∑ i : Fin s, ((wBin i : ℕ) : ZMod p) * ((n i : ℤ) : ZMod p)) (S : Set (Fin s → ℤ)) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    change (∑ i : Fin s, ((wBin i : ℕ) : ZMod p) * ((n₁ i : ℤ) : ZMod p)) =
      ∑ i : Fin s, ((wBin i : ℕ) : ZMod p) * ((n₂ i : ℤ) : ZMod p) at hEq
    apply hDinj hn₁ hn₂
    change (binDot n₁ : ZMod p) = (binDot n₂ : ZMod p)
    rw [← binary_dot_eq_binDot (p := p) n₁, ← binary_dot_eq_binDot (p := p) n₂]
    exact hEq
  refine ⟨hinj, ?_⟩
  have hcheb := chebotarev_bound_of_injOn hp hSne hc
    (fun n : Fin s → ℤ => ∑ i : Fin s, (wBin i : ℤ) * n i) hDinj
  let f : (Fin s → ℤ) → (Fin s → Fin 2) := fun n i =>
    if n i = -1 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
  have hf_inj : Set.InjOn f (S : Set (Fin s → ℤ)) := by
    intro n₁ hn₁ n₂ hn₂ heq
    funext i
    have hi := congrFun heq i
    rcases hS n₁ hn₁ i with h1 | h1 <;> rcases hS n₂ hn₂ i with h2 | h2
    · rw [h1, h2]
    · simp [f, h1, h2] at hi
    · simp [f, h1, h2] at hi
    · rw [h1, h2]
  have hSle : S.card ≤ 2 ^ s := by
    have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    calc S.card = (S.image f).card := hcard
      _ ≤ (Finset.univ : Finset (Fin s → Fin 2)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ s := by simp
  have hbound : p - 2 ^ s + 1 ≤ p - S.card + 1 := by omega
  exact le_trans hbound hcheb

/-! ## Part D — Sharp exponential lower bound and explicit refutations -/

/-- Coefficient `c_s = 1 / (4 s^2)` of the `Y_v` family. -/
noncomputable def yvC (s : ℕ) : ℝ := 1 / (4 * (s : ℝ) ^ 2)

lemma yvC_pos {s : ℕ} (hs : 1 ≤ s) : 0 < yvC s := by
  unfold yvC
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  positivity

/-- The rank-one perturbed diagonal family `Y_v` on `Fin s`. -/
noncomputable def Yv (s : ℕ) (v : Fin s → ℤ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j =>
    (if i = j then 1 + (if v i = 0 then 0 else yvC s) else 0)
      - yvC s * (v i : ℝ) * (v j : ℝ)

/-- Coordinate parities of `v`, as a `Fin 2`-valued vector. -/
def absFin2 {s : ℕ} (v : Fin s → ℤ) : Fin s → Fin 2 :=
  fun i => ⟨Int.natAbs (v i) % 2, Nat.mod_lt _ (by norm_num)⟩

lemma parityHalfVec_absFin2 {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (i : Fin s) :
    parityHalfVec (absFin2 v) i = if v i = 0 then 0 else 1 / 2 := by
  unfold parityHalfVec absFin2
  rcases hv i with h | h | h <;> simp [h]

lemma sum_indicator_ne_zero {s : ℕ} (v : Fin s → ℤ) :
    (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1)) =
      ((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) := by
  trans ∑ i ∈ Finset.univ.filter (fun i : Fin s => v i ≠ 0), (1 : ℝ)
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i = 0 <;> simp [h]
  · simp

lemma Yv_isHermitian (s : ℕ) (v : Fin s → ℤ) : (Yv s v).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.conjTranspose_apply, Yv]
  · have h' : j ≠ i := fun hh => h hh.symm
    simp [Matrix.conjTranspose_apply, Yv, h, h']
    ring

lemma qf_Yv {s : ℕ} (v : Fin s → ℤ) (x : Fin s → ℝ) :
    qf (Yv s v) x =
      (∑ i : Fin s, x i ^ 2)
        + yvC s * (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * x i ^ 2)
        - yvC s * (∑ i : Fin s, (v i : ℝ) * x i) ^ 2 := by
  have hdiag : ∀ i : Fin s,
      (∑ j : Fin s, x i * (if i = j then
          1 + (if v i = 0 then (0 : ℝ) else yvC s) else 0) * x j)
        = (1 + (if v i = 0 then (0 : ℝ) else yvC s)) * x i ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [sq]
      ring
    · intro j _ hji
      have hij : i ≠ j := fun hh => hji hh.symm
      simp [hij]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hA :
      (∑ i : Fin s, ∑ j : Fin s, x i * (if i = j then
          1 + (if v i = 0 then (0 : ℝ) else yvC s) else 0) * x j)
        = (∑ i : Fin s, x i ^ 2)
          + yvC s * (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * x i ^ 2) := by
    rw [Finset.sum_congr rfl (fun i _ => hdiag i)]
    calc (∑ i : Fin s, (1 + (if v i = 0 then (0 : ℝ) else yvC s)) * x i ^ 2)
        = ∑ i : Fin s, (x i ^ 2 +
            yvC s * ((if v i = 0 then (0 : ℝ) else 1) * x i ^ 2)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : v i = 0
          · simp [h]
          · simp [h]; ring
      _ = (∑ i : Fin s, x i ^ 2) +
            ∑ i : Fin s, yvC s * ((if v i = 0 then (0 : ℝ) else 1) * x i ^ 2) :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin s, x i ^ 2)
            + yvC s * (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * x i ^ 2) := by
          rw [← Finset.mul_sum]
  have hB :
      (∑ i : Fin s, ∑ j : Fin s, x i * (yvC s * (v i : ℝ) * (v j : ℝ)) * x j)
        = yvC s * (∑ i : Fin s, (v i : ℝ) * x i) ^ 2 := by
    have hinner : ∀ i : Fin s,
        (∑ j : Fin s, x i * (yvC s * (v i : ℝ) * (v j : ℝ)) * x j)
          = yvC s * ((v i : ℝ) * x i) * (∑ j : Fin s, ((v j : ℝ) * x j)) := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc (∑ i : Fin s, ∑ j : Fin s, x i * (yvC s * (v i : ℝ) * (v j : ℝ)) * x j)
        = ∑ i : Fin s, yvC s * ((v i : ℝ) * x i) *
            (∑ j : Fin s, (v j : ℝ) * x j) := by
          apply Finset.sum_congr rfl; intro i _; exact hinner i
      _ = (∑ i : Fin s, yvC s * ((v i : ℝ) * x i)) * (∑ j : Fin s, (v j : ℝ) * x j) := by
          rw [Finset.sum_mul]
      _ = (yvC s * (∑ i : Fin s, (v i : ℝ) * x i)) * (∑ j : Fin s, (v j : ℝ) * x j) := by
          congr 1
          rw [Finset.mul_sum]
      _ = yvC s * (∑ i : Fin s, (v i : ℝ) * x i) ^ 2 := by
          rw [sq]; ring
  rw [qf_eq_sum]
  have hsplit :
      (∑ i : Fin s, ∑ j : Fin s, x i * Yv s v i j * x j)
        = (∑ i : Fin s, ∑ j : Fin s, x i * (if i = j then
              1 + (if v i = 0 then (0 : ℝ) else yvC s) else 0) * x j)
          - (∑ i : Fin s, ∑ j : Fin s, x i * (yvC s * (v i : ℝ) * (v j : ℝ)) * x j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold Yv
    ring
  rw [hsplit, hA, hB]

lemma int_cast_sq_eq_natAbs_sq (z : ℤ) :
    ((z : ℝ) ^ 2) = ((z.natAbs : ℝ) ^ 2) := by
  have h3 : ((z.natAbs : ℤ) : ℝ) = |(z : ℝ)| := by
    conv_lhs => rw [← Int.abs_eq_natAbs z]
    exact Int.cast_abs
  have h4 : (z.natAbs : ℝ) = |(z : ℝ)| := by simp
  rw [← sq_abs (z : ℝ), h4]

lemma qf_Yv_ge_three_quarter {s : ℕ} (hs : 1 ≤ s) {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (x : Fin s → ℝ) :
    (3 / 4) * (∑ i : Fin s, x i ^ 2) ≤ qf (Yv s v) x := by
  rw [qf_Yv]
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsne : (s : ℝ) ≠ 0 := by linarith
  have hc_nonneg : 0 ≤ yvC s := le_of_lt (yvC_pos hs)
  have hcs : yvC s * (s : ℝ) ≤ 1 / 4 := by
    unfold yvC
    have h1 : (s : ℝ) / (4 * (s : ℝ) ^ 2) = 1 / (4 * (s : ℝ)) := by
      field_simp [hsne]
    calc 1 / (4 * (s : ℝ) ^ 2) * (s : ℝ)
        = (s : ℝ) / (4 * (s : ℝ) ^ 2) := by ring
      _ = 1 / (4 * (s : ℝ)) := h1
      _ ≤ 1 / 4 := by
          apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
          linarith
  have hCS : (∑ i : Fin s, (v i : ℝ) * x i) ^ 2 ≤
      (s : ℝ) * (∑ i : Fin s, x i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
      (fun i : Fin s => (v i : ℝ)) (fun i : Fin s => x i)
    have hv2 : (∑ i : Fin s, (v i : ℝ) ^ 2) ≤ (s : ℝ) := by
      calc (∑ i : Fin s, (v i : ℝ) ^ 2)
          ≤ ∑ _i : Fin s, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            rcases hv i with h | h | h <;> simp [h]
        _ = (s : ℝ) := by simp
    have hSnn : 0 ≤ ∑ i : Fin s, x i ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    calc (∑ i : Fin s, (v i : ℝ) * x i) ^ 2
        ≤ (∑ i : Fin s, (v i : ℝ) ^ 2) * (∑ i : Fin s, x i ^ 2) := by
          simpa using h
      _ ≤ (s : ℝ) * (∑ i : Fin s, x i ^ 2) :=
          mul_le_mul_of_nonneg_right hv2 hSnn
  have hTnn : 0 ≤ ∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * x i ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    by_cases h : v i = 0
    · simp [h]
    · simp [h]
      exact sq_nonneg (x i)
  have hSnn : 0 ≤ ∑ i : Fin s, x i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hbig : yvC s * (∑ i : Fin s, (v i : ℝ) * x i) ^ 2 ≤
      yvC s * ((s : ℝ) * (∑ i : Fin s, x i ^ 2)) :=
    mul_le_mul_of_nonneg_left hCS hc_nonneg
  have hmul : yvC s * ((s : ℝ) * (∑ i : Fin s, x i ^ 2)) =
      (yvC s * (s : ℝ)) * (∑ i : Fin s, x i ^ 2) := by ring
  rw [hmul] at hbig
  have hle : (yvC s * (s : ℝ)) * (∑ i : Fin s, x i ^ 2) ≤
      (1 / 4) * (∑ i : Fin s, x i ^ 2) :=
    mul_le_mul_of_nonneg_right hcs hSnn
  nlinarith

theorem Yv_posDef {s : ℕ} (hs : 1 ≤ s) (v : Fin s → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) : (Yv s v).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Yv_isHermitian s v)
  intro x hx
  have hge := qf_Yv_ge_three_quarter hs hv x
  have hSpos : 0 < ∑ i : Fin s, x i ^ 2 := by
    by_contra hle
    push Not at hle
    have hSnonneg : 0 ≤ ∑ i : Fin s, x i ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hzero : ∑ i : Fin s, x i ^ 2 = 0 := le_antisymm hle hSnonneg
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin s)), x i = 0 :=
      (Finset.sum_sq_eq_zero_iff (s := (Finset.univ : Finset (Fin s)))
        (f := x)).mp (by simpa using hzero)
    apply hx
    funext i
    exact hall i (Finset.mem_univ i)
  have hqpos : 0 < qf (Yv s v) x := by nlinarith
  simpa [qf] using hqpos

lemma sum_natAbs_sq_eq_one {s : ℕ} {n : Fin s → ℤ}
    (hN : (∑ i : Fin s, (n i).natAbs ^ 2) = 1) :
    ∃ i₀ : Fin s, (n i₀ = 1 ∨ n i₀ = -1) ∧ ∀ i : Fin s, i ≠ i₀ → n i = 0 := by
  classical
  let a : Fin s → ℕ := fun i => (n i).natAbs ^ 2
  have hsum : ∑ i : Fin s, a i = 1 := hN
  have hex : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ i : Fin s, a i = 0 := Finset.sum_eq_zero (fun i _ => h i)
    omega
  rcases hex with ⟨i₀, hi₀⟩
  have hpos : 1 ≤ a i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
  have hle : a i₀ ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i₀)
  have ha1 : a i₀ = 1 := le_antisymm hle hpos
  have hrest : ∑ i ∈ Finset.univ.erase i₀, a i = 0 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin s)) a
      (Finset.mem_univ i₀)
    rw [hsum, ha1] at hsplit
    omega
  have hrest0 : ∀ i ∈ Finset.univ.erase i₀, a i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.erase i₀) (f := a)
      (fun i _ => Nat.zero_le (a i))).mp hrest
  have hzero : ∀ i : Fin s, i ≠ i₀ → n i = 0 := by
    intro i hi
    have hai : a i = 0 :=
      hrest0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have habs : (n i).natAbs = 0 := by
      have hsq : (n i).natAbs ^ 2 = 0 := hai
      exact (Nat.pow_eq_zero.mp hsq).1
    by_contra hni
    exact (Int.natAbs_ne_zero.mpr hni) habs
  have hnat1 : (n i₀).natAbs = 1 := by
    have hsq : (n i₀).natAbs ^ 2 = 1 := ha1
    rcases Nat.pow_eq_one.mp hsq with h | h
    · exact h
    · omega
  have hsign : n i₀ = 1 ∨ n i₀ = -1 := by
    rcases le_total (0 : ℤ) (n i₀) with hnonneg | hnonpos
    · left
      have hcast := Int.natAbs_of_nonneg hnonneg
      rw [hnat1] at hcast
      omega
    · right
      have hcast : (((-n i₀).natAbs : ℤ)) = -n i₀ :=
        Int.natAbs_of_nonneg (neg_nonneg.mpr hnonpos)
      rw [Int.natAbs_neg, hnat1] at hcast
      omega
  exact ⟨i₀, hsign, hzero⟩

lemma Yv_lambda1_ge_one {s : ℕ} (hs : 1 ≤ s) {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    ∀ n : Fin s → ℤ, n ≠ 0 → 1 ≤ qf (Yv s v) (fun i => (n i : ℝ)) := by
  intro n hn
  let N : ℕ := ∑ i : Fin s, (n i).natAbs ^ 2
  have hS_eq : (∑ i : Fin s, (n i : ℝ) ^ 2) = (N : ℝ) := by
    simp only [N]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    exact int_cast_sq_eq_natAbs_sq (n i)
  have hNpos : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := by omega
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin s)), (n i).natAbs ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i : Fin s => (n i).natAbs ^ 2)
        (fun i _ => Nat.zero_le _)).mp (by simpa [N] using hN0)
    apply hn
    funext i
    have hi := hall i (Finset.mem_univ i)
    have habs : (n i).natAbs = 0 := (Nat.pow_eq_zero.mp hi).1
    by_contra hni
    exact (Int.natAbs_ne_zero.mpr hni) habs
  by_cases hNle : N ≤ 1
  · have hN1 : N = 1 := le_antisymm hNle hNpos
    rcases sum_natAbs_sq_eq_one (s := s) (n := n) (by simpa [N] using hN1) with
      ⟨i₀, hsign, hzero⟩
    have hS1 : (∑ i : Fin s, (n i : ℝ) ^ 2) = 1 := by
      rw [hS_eq, hN1]; norm_num
    have honly : ∀ i : Fin s, (n i : ℝ) ^ 2 = if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rcases hsign with h | h <;> simp [h]
      · have h0 := hzero i hi
        simp [h0, hi]
    have hT_eq : (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * (n i : ℝ) ^ 2) =
        (if v i₀ = 0 then (0 : ℝ) else 1) := by
      rw [Finset.sum_eq_single i₀]
      · simp [honly i₀]
      · intro i _ hne
        simp [honly i, hne]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    have hL_eq : (∑ i : Fin s, (v i : ℝ) * (n i : ℝ)) ^ 2 =
        (if v i₀ = 0 then (0 : ℝ) else 1) := by
      have hsum : (∑ i : Fin s, (v i : ℝ) * (n i : ℝ)) =
          (v i₀ : ℝ) * (n i₀ : ℝ) := by
        rw [Finset.sum_eq_single i₀]
        · intro i _ hne
          rw [hzero i hne]
          simp
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      rw [hsum]
      rcases hsign with hn' | hn' <;> rcases hv i₀ with h | h | h <;> simp [hn', h]
    rw [qf_Yv, hS1, hT_eq, hL_eq]
    have hId : (1 : ℝ) + yvC s * (if v i₀ = 0 then (0 : ℝ) else 1)
        - yvC s * (if v i₀ = 0 then (0 : ℝ) else 1) = 1 := by ring
    linarith
  · push Not at hNle
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    have hge := qf_Yv_ge_three_quarter hs hv (fun i => (n i : ℝ))
    rw [hS_eq] at hge
    nlinarith

lemma half_le_abs_of_int_add_half {y : ℝ} {m : ℤ} (h : y = m + 1 / 2) :
    (1 / 2 : ℝ) ≤ |y| := by
  rw [h]
  have hm : m ≤ -1 ∨ 0 ≤ m := by omega
  rcases hm with hm | hm
  · have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    have hneg : (m : ℝ) + 1 / 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  · have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 ≤ (m : ℝ) + 1 / 2 := by linarith
    rw [abs_of_nonneg hpos]
    linarith

lemma abs_cast_v_eq_one {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) {i : Fin s} (h : v i ≠ 0) :
    |(v i : ℝ)| = 1 := by
  rcases hv i with hh | hh | hh
  · have h1 : (v i : ℝ) = -1 := by exact_mod_cast hh
    rw [h1]; norm_num
  · exact absurd hh h
  · have h1 : (v i : ℝ) = 1 := by exact_mod_cast hh
    rw [h1]; norm_num

lemma sq_cast_v {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (i : Fin s) :
    (v i : ℝ) ^ 2 = if v i = 0 then 0 else 1 := by
  rcases hv i with hh | hh | hh
  · have h1 : (v i : ℝ) = -1 := by exact_mod_cast hh
    rw [h1, hh]; norm_num
  · rw [hh]; norm_num
  · have h1 : (v i : ℝ) = 1 := by exact_mod_cast hh
    rw [h1, hh]; norm_num

lemma yvC_mul_le_quarter {s : ℕ} (hs : 1 ≤ s) : yvC s * (s : ℝ) ≤ 1 / 4 := by
  unfold yvC
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsne : (s : ℝ) ≠ 0 := by linarith
  have h1 : (s : ℝ) / (4 * (s : ℝ) ^ 2) = 1 / (4 * (s : ℝ)) := by
    field_simp [hsne]
  calc 1 / (4 * (s : ℝ) ^ 2) * (s : ℝ)
      = (s : ℝ) / (4 * (s : ℝ) ^ 2) := by ring
    _ = 1 / (4 * (s : ℝ)) := h1
    _ ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        linarith

lemma Yv_qf_half {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    qf (Yv s v) (fun i => σ * (v i : ℝ) / 2) =
      (1 + yvC s) * (((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 4)
        - yvC s * ((((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 2) ^ 2) := by
  let M : ℝ := ((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ)
  have hx2 : ∀ i : Fin s, (σ * (v i : ℝ) / 2) ^ 2 =
      (if v i = 0 then (0 : ℝ) else 1) * (1 / 4) := by
    intro i
    rcases hv i with h | h | h
    · have hvR : (v i : ℝ) = -1 := by exact_mod_cast h
      have hcond : (v i = 0) = False := by rw [h]; norm_num
      rw [hvR]
      have h1 : (σ * (-1 : ℝ) / 2) ^ 2 = 1 / 4 := by
        rw [show (σ * (-1 : ℝ) / 2) ^ 2 = σ ^ 2 / 4 by ring, hσ]
      simpa [hcond] using h1
    · have hvR : (v i : ℝ) = 0 := by exact_mod_cast h
      simp [h]
    · have hvR : (v i : ℝ) = 1 := by exact_mod_cast h
      have hcond : (v i = 0) = False := by rw [h]; norm_num
      rw [hvR]
      have h1 : (σ * (1 : ℝ) / 2) ^ 2 = 1 * (1 / 4) := by
        rw [show (σ * (1 : ℝ) / 2) ^ 2 = σ ^ 2 / 4 by ring, hσ]
        norm_num
      simpa [hcond] using h1
  have hS1 : (∑ i : Fin s, (σ * (v i : ℝ) / 2) ^ 2) = M / 4 := by
    calc (∑ i : Fin s, (σ * (v i : ℝ) / 2) ^ 2)
        = ∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * (1 / 4) := by
          apply Finset.sum_congr rfl; intro i _; exact hx2 i
      _ = (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1)) * (1 / 4) := by
          rw [Finset.sum_mul]
      _ = M / 4 := by
          rw [sum_indicator_ne_zero v]
          simp [M]
          ring
  have hT1 : (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * (σ * (v i : ℝ) / 2) ^ 2) =
      M / 4 := by
    calc (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * (σ * (v i : ℝ) / 2) ^ 2)
        = ∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * (1 / 4) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hx2 i, ← mul_assoc]
          have hsq : (if v i = 0 then (0 : ℝ) else 1) *
              (if v i = 0 then (0 : ℝ) else 1) =
              (if v i = 0 then (0 : ℝ) else 1) := by
            by_cases h : v i = 0 <;> simp [h]
          rw [hsq]
      _ = M / 4 := by
          rw [← Finset.sum_mul, sum_indicator_ne_zero v]
          simp [M]
          ring
  have hLsum : (∑ i : Fin s, (v i : ℝ) * (σ * (v i : ℝ) / 2)) = σ * M / 2 := by
    have hterm : ∀ i : Fin s, (v i : ℝ) * (σ * (v i : ℝ) / 2) =
        (σ / 2) * (if v i = 0 then (0 : ℝ) else 1) := by
      intro i
      rcases hv i with h | h | h
      · simp [h]; ring
      · simp [h]
      · simp [h]
    calc (∑ i : Fin s, (v i : ℝ) * (σ * (v i : ℝ) / 2))
        = ∑ i : Fin s, (σ / 2) * (if v i = 0 then (0 : ℝ) else 1) := by
          apply Finset.sum_congr rfl; intro i _; exact hterm i
      _ = (σ / 2) * (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1)) := by
          rw [Finset.mul_sum]
      _ = (σ / 2) * M := by
          rw [sum_indicator_ne_zero v]
      _ = σ * M / 2 := by ring
  have hL2 : (∑ i : Fin s, (v i : ℝ) * (σ * (v i : ℝ) / 2)) ^ 2 = (M / 2) ^ 2 := by
    rw [hLsum]
    have : (σ * M / 2) ^ 2 = σ ^ 2 * (M / 2) ^ 2 := by ring
    rw [this, hσ, one_mul]
  rw [qf_Yv, hS1, hT1, hL2]
  simp only [M]
  ring

lemma Yv_qf_coset_ge_and_eq {s : ℕ} (hs : 1 ≤ s) {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (y : Fin s → ℝ)
    (hy1 : ∀ i, v i ≠ 0 → ∃ k : ℤ, y i = k + 1 / 2) :
    let c := yvC s
    let M : ℝ := ((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ)
    (1 + c) * (M / 4) - c * (M / 2) ^ 2 ≤ qf (Yv s v) y ∧
    (qf (Yv s v) y = (1 + c) * (M / 4) - c * (M / 2) ^ 2 ↔
      y = (fun i => (v i : ℝ) / 2) ∨ y = (fun i => -((v i : ℝ) / 2))) := by
  intro c M
  let ind : Fin s → ℝ := fun i => if v i = 0 then (0 : ℝ) else 1
  let k : Fin s → ℝ := fun i => if v i = 0 then 0 else |y i| - 1 / 2
  let A : ℝ := ∑ i : Fin s, (1 - ind i) * y i ^ 2
  let B : ℝ := ∑ i : Fin s, ind i * y i ^ 2
  let L : ℝ := ∑ i : Fin s, (v i : ℝ) * y i
  let K : ℝ := ∑ i : Fin s, k i
  let S2 : ℝ := ∑ i : Fin s, (k i) ^ 2
  let Q : ℝ := (1 + c) * (M / 4) - c * (M / 2) ^ 2
  have hc_pos : 0 < c := yvC_pos hs
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have hM_le_s : M ≤ (s : ℝ) := by
    have hcard : (Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card ≤ s := by
      calc (Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card
          ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ _
        _ = s := by simp
    have hcardR : (((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℕ) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hcard
    simpa [M] using hcardR
  have hcM_le : c * M ≤ 1 / 4 := by
    have h1 := yvC_mul_le_quarter hs
    have h2 := mul_le_mul_of_nonneg_left hM_le_s hc_nonneg
    exact le_trans h2 h1
  have hαpos : 0 < 1 + c - c * M := by nlinarith
  have hk_nonneg : ∀ i : Fin s, 0 ≤ k i := by
    intro i
    by_cases h : v i = 0
    · simp [k, h]
    · rcases hy1 i h with ⟨m, hm⟩
      have hhalf := half_le_abs_of_int_add_half hm
      have hk : k i = |y i| - 1 / 2 := by simp [k, h]
      rw [hk]
      linarith
  have hA_nonneg : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro i _
    have hnonneg : 0 ≤ 1 - ind i := by
      by_cases h : v i = 0 <;> simp [ind, h]
    exact mul_nonneg hnonneg (sq_nonneg (y i))
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg (fun i _ => hk_nonneg i)
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg (fun i _ => sq_nonneg (k i))
  have hB_eq : B = M / 4 + K + S2 := by
    have hterm : ∀ i : Fin s,
        ind i * y i ^ 2 = ind i * (1 / 4) + k i + (k i) ^ 2 := by
      intro i
      by_cases h : v i = 0
      · simp [ind, k, h]
      · have hk : k i = |y i| - 1 / 2 := by simp [k, h]
        have hind1 : ind i = 1 := by simp [ind, h]
        have h1 : |y i| = 1 / 2 + k i := by rw [hk]; ring
        have habs : y i ^ 2 = |y i| ^ 2 := (sq_abs (y i)).symm
        rw [hind1, one_mul]
        rw [habs, h1]
        ring
    have hMsum : (∑ i : Fin s, ind i) = M := by
      simp only [ind]; exact sum_indicator_ne_zero v
    calc B = ∑ i : Fin s, (ind i * (1 / 4) + k i + (k i) ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; exact hterm i
      _ = (∑ i : Fin s, ind i * (1 / 4)) + (∑ i : Fin s, k i) +
            (∑ i : Fin s, (k i) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = M / 4 + K + S2 := by
          have h1 : (∑ i : Fin s, ind i * (1 / 4)) = M * (1 / 4) := by
            rw [← Finset.sum_mul, hMsum]
          rw [h1]
          simp only [K, S2]
          ring
  have hL_bound : |L| ≤ M / 2 + K := by
    have h1 : |L| ≤ ∑ i : Fin s, ind i * |y i| := by
      calc |L| = |∑ i : Fin s, (v i : ℝ) * y i| := rfl
        _ ≤ ∑ i : Fin s, |(v i : ℝ) * y i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, ind i * |y i| := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases h : v i = 0
              · simp [ind, h]
              · have hvabs : |(v i : ℝ)| = 1 := by
                  exact abs_cast_v_eq_one hv h
                rw [abs_mul, hvabs, one_mul]
                simp [ind, h]
    have h2 : (∑ i : Fin s, ind i * |y i|) = M / 2 + K := by
      have hterm : ∀ i : Fin s, ind i * |y i| = ind i * (1 / 2) + k i := by
        intro i
        by_cases h : v i = 0
        · simp [ind, k, h]
        · have hk : k i = |y i| - 1 / 2 := by simp [k, h]
          have hind1 : ind i = 1 := by simp [ind, h]
          rw [hind1, one_mul, hk]; ring
      have hMsum : (∑ i : Fin s, ind i) = M := by
        simp only [ind]; exact sum_indicator_ne_zero v
      calc (∑ i : Fin s, ind i * |y i|) = ∑ i : Fin s, (ind i * (1 / 2) + k i) := by
            apply Finset.sum_congr rfl; intro i _; exact hterm i
        _ = (∑ i : Fin s, ind i * (1 / 2)) + ∑ i : Fin s, k i := Finset.sum_add_distrib
        _ = M / 2 + K := by
            have h1' : (∑ i : Fin s, ind i * (1 / 2)) = M * (1 / 2) := by
              rw [← Finset.sum_mul, hMsum]
            rw [h1']
            simp only [K]
            ring
    rw [h2] at h1
    exact h1
  have hL_sq : L ^ 2 ≤ (M / 2 + K) ^ 2 := by
    have hB0 : 0 ≤ M / 2 + K := by linarith
    have hA0 : 0 ≤ |L| := abs_nonneg L
    rw [← sq_abs L]
    exact pow_le_pow_left₀ hA0 hL_bound 2
  have hksum_filter : ∀ f : Fin s → ℝ, (∀ i, v i = 0 → f i = 0) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin s => v i ≠ 0), f i) = ∑ i : Fin s, f i := by
    intro f hf
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i = 0
    · simp [h, hf i h]
    · simp [h]
  have hKCS : K ^ 2 ≤ M * S2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ.filter (fun i : Fin s => v i ≠ 0))
      (f := k)
    rw [hksum_filter k (fun i h => by simp [k, h]),
      hksum_filter (fun i => (k i) ^ 2) (fun i h => by simp [k, h])] at h
    simpa [M, K, S2] using h
  have hqf_eq : qf (Yv s v) y = A + (1 + c) * B - c * L ^ 2 := by
    rw [qf_Yv]
    have hsplit : (∑ i : Fin s, y i ^ 2) = A + B := by
      have hterm : ∀ i : Fin s, y i ^ 2 = (1 - ind i) * y i ^ 2 + ind i * y i ^ 2 := by
        intro i
        by_cases h : v i = 0
        · simp [ind, h]
        · simp [ind, h]
      calc (∑ i : Fin s, y i ^ 2)
          = ∑ i : Fin s, ((1 - ind i) * y i ^ 2 + ind i * y i ^ 2) := by
            apply Finset.sum_congr rfl; intro i _; exact hterm i
        _ = A + B := Finset.sum_add_distrib
    have hTB : (∑ i : Fin s, (if v i = 0 then (0 : ℝ) else 1) * y i ^ 2) = B := rfl
    rw [hsplit, hTB]
    ring
  have hdecomp : qf (Yv s v) y - Q =
      A + (1 + c) * (K + S2) + c * ((M / 2) ^ 2 - L ^ 2) := by
    rw [hqf_eq, hB_eq]
    simp only [Q]
    ring
  have hstep : A + (1 + c - c * M) * (K + S2) ≤ qf (Yv s v) y - Q := by
    rw [hdecomp]
    have hD_bound : (M / 2) ^ 2 - L ^ 2 ≥ -(M * K + K ^ 2) := by nlinarith [hL_sq]
    have hDmul : -c * M * K - c * K ^ 2 ≤ c * ((M / 2) ^ 2 - L ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hD_bound hc_nonneg
      have hEq : c * (-(M * K + K ^ 2)) = -c * M * K - c * K ^ 2 := by ring
      rwa [hEq] at h
    have hKmul : -c * (M * S2) ≤ -c * K ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hKCS hc_nonneg
      nlinarith
    nlinarith [hDmul, hKmul]
  have hQle : Q ≤ qf (Yv s v) y := by
    have hnonneg : 0 ≤ A + (1 + c - c * M) * (K + S2) := by
      have h1 : 0 ≤ (1 + c - c * M) * (K + S2) :=
        mul_nonneg (le_of_lt hαpos) (by linarith)
      linarith
    linarith
  refine ⟨hQle, ?_⟩
  constructor
  · intro hEq
    have hEqQ : qf (Yv s v) y = Q := by simpa [Q] using hEq
    have hstep0 : A + (1 + c - c * M) * (K + S2) ≤ 0 := by linarith
    have hKsum_nonneg : 0 ≤ K + S2 := by linarith
    have hprod_nonneg : 0 ≤ (1 + c - c * M) * (K + S2) :=
      mul_nonneg (le_of_lt hαpos) hKsum_nonneg
    have hA0 : A = 0 := le_antisymm (by linarith) hA_nonneg
    have hprod_le : (1 + c - c * M) * (K + S2) ≤ 0 := by linarith
    have hprod0 : (1 + c - c * M) * (K + S2) = 0 :=
      le_antisymm hprod_le hprod_nonneg
    have hKS0 : K + S2 = 0 := (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hαpos)
    have hK0 : K = 0 := by
      have hKle : K ≤ 0 := by linarith
      exact le_antisymm hKle hK_nonneg
    have hS20 : S2 = 0 := by linarith
    have hAterms0 : ∀ i : Fin s, (1 - ind i) * y i ^ 2 = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ (1 - ind i) * y i ^ 2 := by
        intro i _
        have h1 : 0 ≤ 1 - ind i := by
          by_cases h : v i = 0 <;> simp [ind, h]
        exact mul_nonneg h1 (sq_nonneg (y i))
      have hsum0 : (∑ i : Fin s, (1 - ind i) * y i ^ 2) = 0 := by
        simpa [A] using hA0
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
    have hy_off : ∀ i : Fin s, v i = 0 → y i = 0 := by
      intro i hi
      have h1 := hAterms0 i
      have hind0 : ind i = 0 := by simp [ind, hi]
      rw [hind0] at h1
      have hy2 : y i ^ 2 = 0 := by simpa using h1
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hy2
    have hk_all0 : ∀ i : Fin s, k i = 0 := by
      have hsum0 : (∑ i : Fin s, k i) = 0 := by simpa [K] using hK0
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := k)
        (fun i _ => hk_nonneg i)).mp hsum0 i (Finset.mem_univ i)
    have hy_supp_abs : ∀ i : Fin s, v i ≠ 0 → |y i| = 1 / 2 := by
      intro i hi
      have hki := hk_all0 i
      have hk : k i = |y i| - 1 / 2 := by simp [k, hi]
      rw [hk] at hki
      linarith
    have hD0 : c * ((M / 2) ^ 2 - L ^ 2) = 0 := by
      have h1 : qf (Yv s v) y - Q = 0 := by linarith
      rw [hdecomp] at h1
      rw [hA0, hK0, hS20] at h1
      linarith
    have hDzero : (M / 2) ^ 2 - L ^ 2 = 0 := by
      rcases mul_eq_zero.mp hD0 with hc0 | hD
      · exact absurd hc0 (ne_of_gt hc_pos)
      · exact hD
    have hLsq : L ^ 2 = (M / 2) ^ 2 := by linarith
    let T : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => v i ≠ 0)
    let sgn : Fin s → ℝ := fun i => 2 * ((v i : ℝ) * y i)
    have hTcard : (T.card : ℝ) = M := rfl
    have hLT : L = ∑ i ∈ T, (v i : ℝ) * y i := by
      symm
      dsimp only [T]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : v i = 0 <;> simp [h]
    have hs_sum : (∑ i ∈ T, sgn i) = 2 * L := by
      simp only [sgn]
      rw [← Finset.mul_sum, ← hLT]
    have hs_abs : ∀ i ∈ T, |sgn i| = 1 := by
      intro i hi
      have hvne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hyabs := hy_supp_abs i hvne
      have hvabs : |(v i : ℝ)| = 1 := by
        exact abs_cast_v_eq_one hv hvne
      simp only [sgn]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, hvabs, hyabs]
      norm_num
    have hsum_sq : (∑ i ∈ T, sgn i) ^ 2 = M ^ 2 := by
      rw [hs_sum]
      calc (2 * L) ^ 2 = 4 * L ^ 2 := by ring
        _ = 4 * (M / 2) ^ 2 := by rw [hLsq]
        _ = M ^ 2 := by ring
    have hsign_all : (∀ i ∈ T, sgn i = 1) ∨ (∀ i ∈ T, sgn i = -1) := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsum_sq with hsum_pos | hsum_neg
      · left
        have hzero : (∑ i ∈ T, (1 - sgn i)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const]
          simp only [nsmul_eq_mul, mul_one]
          rw [hTcard]
          linarith
        have hnonneg : ∀ i ∈ T, 0 ≤ 1 - sgn i := by
          intro i hi
          have hle : sgn i ≤ 1 := by
            have := hs_abs i hi
            rw [← this]
            exact le_abs_self (sgn i)
          linarith
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := T)
          (f := fun i => 1 - sgn i) hnonneg).mp hzero
        intro i hi
        have := hall i hi
        linarith
      · right
        have hzero : (∑ i ∈ T, (1 + sgn i)) = 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const]
          simp only [nsmul_eq_mul, mul_one]
          rw [hTcard]
          linarith
        have hnonneg : ∀ i ∈ T, 0 ≤ 1 + sgn i := by
          intro i hi
          have hge : -1 ≤ sgn i := by
            have := hs_abs i hi
            rw [← this]
            exact neg_abs_le (sgn i)
          linarith
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := T)
          (f := fun i => 1 + sgn i) hnonneg).mp hzero
        intro i hi
        have := hall i hi
        linarith
    have hv_sq_one : ∀ i : Fin s, (v i : ℝ) ^ 2 = if v i = 0 then 0 else 1 := by
      intro i
      exact sq_cast_v hv i
    rcases hsign_all with hall1 | hallm1
    · left
      funext i
      by_cases h : v i = 0
      · have hy0 := hy_off i h
        simp [h, hy0]
      · have hmem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        have hs1 := hall1 i hmem
        have hprod : (v i : ℝ) * y i = 1 / 2 := by
          simp only [sgn] at hs1
          linarith
        have hv2 : (v i : ℝ) ^ 2 = 1 := by
          rw [hv_sq_one i]
          simp [h]
        calc y i = (v i : ℝ) ^ 2 * y i := by rw [hv2, one_mul]
          _ = (v i : ℝ) * ((v i : ℝ) * y i) := by ring
          _ = (v i : ℝ) / 2 := by rw [hprod]; ring
    · right
      funext i
      by_cases h : v i = 0
      · have hy0 := hy_off i h
        simp [h, hy0]
      · have hmem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        have hsm1 := hallm1 i hmem
        have hprod : (v i : ℝ) * y i = -1 / 2 := by
          simp only [sgn] at hsm1
          linarith
        have hv2 : (v i : ℝ) ^ 2 = 1 := by
          rw [hv_sq_one i]
          simp [h]
        calc y i = (v i : ℝ) ^ 2 * y i := by rw [hv2, one_mul]
          _ = (v i : ℝ) * ((v i : ℝ) * y i) := by ring
          _ = -((v i : ℝ) / 2) := by rw [hprod]; ring
  · intro hy
    rcases hy with hy | hy
    · rw [hy]
      have hhalf := Yv_qf_half hv 1 (by norm_num)
      simpa [Q, M] using hhalf
    · rw [hy]
      have hhalf := Yv_qf_half hv (-1) (by norm_num)
      have hfun : (fun i : Fin s => -((v i : ℝ) / 2)) =
          fun i => (-1 : ℝ) * (v i : ℝ) / 2 := by
        funext i
        ring
      rw [hfun]
      change qf (Yv s v) (fun i : Fin s => (-1 : ℝ) * (v i : ℝ) / 2) =
        (1 + yvC s) * (((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 4)
          - yvC s * ((((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 2) ^ 2)
      exact hhalf

#print axioms poly_not_dvd_X_sub_one_pow_of_card_support
#print axioms voronoi_parity_shell_mod2_injective
#print axioms voronoi_parity_shell_card_le
#print axioms voronoi_parity_diff_mem_L2
#print axioms odd_prime_not_dvd_L2_nonzero
#print axioms chebotarev_sparse_nonvanishing

end ClosedOrbitDupLean4
