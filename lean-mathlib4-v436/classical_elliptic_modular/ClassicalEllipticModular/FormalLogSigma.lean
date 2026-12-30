import Mathlib

/-!
# Formal logarithm, normalized Weierstrass sigma, and complex curve scaling

Priority 3.1 formalization for the classical elliptic modular project.
This file is self-contained and only imports Mathlib.
-/

namespace ClassicalEllipticModular.FormalLogSigma

open PowerSeries

/-! ## Part 1. Short Weierstrass curves and the formal `w`-series -/

section ShortWeierstrass

variable {R : Type*} [CommRing R]

/-- The short Weierstrass curve `Y^2 = X^3 + A X + B`. -/
def shortCurve (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

/-- The discriminant of a short Weierstrass curve is `-16 (4 A^3 + 27 B^2)`. -/
theorem shortCurve_delta (A B : R) :
    (shortCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end ShortWeierstrass

section PowerSeriesSupport

variable {R : Type*} [CommRing R]

/-! Basic support lemmas for formal power series. -/

lemma coeff_mul_eq_zero_of_support {a b : PowerSeries R} {s t m : ℕ}
    (ha : ∀ i < s, PowerSeries.coeff i a = 0)
    (hb : ∀ j < t, PowerSeries.coeff j b = 0) (hm : m < s + t) :
    PowerSeries.coeff m (a * b) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < s
  · rw [ha p.1 h1, zero_mul]
  · have h2 : p.2 < t := by omega
    rw [hb p.2 h2, mul_zero]

lemma coeff_mul_right_eq_zero_of_support {a b : PowerSeries R} {s m : ℕ}
    (ha : ∀ i < s, PowerSeries.coeff i a = 0) (hm : m < s) :
    PowerSeries.coeff m (a * b) = 0 :=
  coeff_mul_eq_zero_of_support (a := a) (b := b) (s := s) (t := 0) (m := m) ha
    (fun j hj => (Nat.not_lt_zero j hj).elim) (by simpa using hm)

lemma coeff_X_mul_eq_zero_of_lt {f : PowerSeries R} {s m : ℕ}
    (hf : ∀ i < s, PowerSeries.coeff i f = 0) (hm : m < s + 1) :
    PowerSeries.coeff m (PowerSeries.X * f) = 0 := by
  cases m with
  | zero => exact PowerSeries.coeff_zero_X_mul f
  | succ k =>
      rw [PowerSeries.coeff_succ_X_mul]
      exact hf k (by omega)

lemma coeff_X_pow_mul_eq_zero_of_lt {f : PowerSeries R} {k s m : ℕ}
    (hf : ∀ i < s, PowerSeries.coeff i f = 0) (hm : m < k + s) :
    PowerSeries.coeff m (PowerSeries.X ^ k * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact hf (m - k) (by omega)
  · rfl

lemma eq_X_pow_mul_mk_of_coeff_lt_zero {f : PowerSeries R} {k : ℕ}
    (hf : ∀ i < k, PowerSeries.coeff i f = 0) :
    f = PowerSeries.X ^ k * PowerSeries.mk (fun n => PowerSeries.coeff (n + k) f) := by
  ext m
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  by_cases hm : k ≤ m
  · simp only [hm, ↓reduceIte, Nat.sub_add_cancel hm]
  · simp only [hm, ↓reduceIte]
    exact hf m (by omega)

lemma coeff_pow_eq_zero_of_lt {f : PowerSeries R} {k : ℕ}
    (hf : PowerSeries.coeff 0 f = 0) :
    ∀ i < k, PowerSeries.coeff i (f ^ k) = 0 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      have hf1 : ∀ j < 1, PowerSeries.coeff j f = 0 := by
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using hf
      rw [pow_succ']
      exact coeff_mul_eq_zero_of_support hf1 ih (by omega)

lemma coeff_subst_eq_zero_of_lt_of_coeff_eq_zero {f g : PowerSeries R} {k : ℕ}
    (hf : ∀ i < k, PowerSeries.coeff i f = 0)
    (hg0 : PowerSeries.constantCoeff g = 0) :
    ∀ i < k, PowerSeries.coeff i (f.subst g) = 0 := by
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  let q : PowerSeries R := PowerSeries.mk (fun n => PowerSeries.coeff (n + k) f)
  have hfq : f = PowerSeries.X ^ k * q := eq_X_pow_mul_mk_of_coeff_lt_zero hf
  have hgcoeff : PowerSeries.coeff 0 g = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hg0
  have hpow : ∀ i < k, PowerSeries.coeff i (g ^ k) = 0 :=
    coeff_pow_eq_zero_of_lt hgcoeff
  have hsubst : f.subst g = g ^ k * q.subst g := by
    rw [hfq, PowerSeries.subst_mul hg, PowerSeries.subst_pow hg, PowerSeries.subst_X hg]
  intro i hi
  rw [hsubst]
  exact coeff_mul_eq_zero_of_support (a := g ^ k) (b := q.subst g) (s := k) (t := 0) (m := i)
    hpow (fun j hj => (Nat.not_lt_zero j hj).elim) (by omega)

lemma coeff_mul_self_eq_of_agree {u v : PowerSeries R} {m : ℕ}
    (h : ∀ i ≤ m, PowerSeries.coeff i u = PowerSeries.coeff i v) :
    PowerSeries.coeff m (u * u) = PowerSeries.coeff m (v * v) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h p.1 (by omega), h p.2 (by omega)]

lemma coeff_cube (w : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (w ^ 3) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k w * PowerSeries.coeff (n - k) (w ^ 2) := by
  rw [show w ^ 3 = w * w ^ 2 by ring, PowerSeries.coeff_mul]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (fun i j => PowerSeries.coeff i w * PowerSeries.coeff j (w ^ 2)) p.1 p.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i w * PowerSeries.coeff j (w ^ 2)) n]

lemma coeff_pow3_eq_of_agree_below {u v : PowerSeries R} {n : ℕ}
    (hu0 : PowerSeries.coeff 0 u = 0) (hv0 : PowerSeries.coeff 0 v = 0)
    (h : ∀ i < n, PowerSeries.coeff i u = PowerSeries.coeff i v) :
    PowerSeries.coeff n (u ^ 3) = PowerSeries.coeff n (v ^ 3) := by
  have hu1 : ∀ i < 1, PowerSeries.coeff i u = 0 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hu0
  have hv1 : ∀ i < 1, PowerSeries.coeff i v = 0 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hv0
  have hu2zero : PowerSeries.coeff 0 (u ^ 2) = 0 := by
    have h := coeff_mul_eq_zero_of_support (a := u) (b := u) (s := 1) (t := 1) hu1 hu1
      (by norm_num : 0 < 1 + 1)
    simpa [sq] using h
  have hv2zero : PowerSeries.coeff 0 (v ^ 2) = 0 := by
    have h := coeff_mul_eq_zero_of_support (a := v) (b := v) (s := 1) (t := 1) hv1 hv1
      (by norm_num : 0 < 1 + 1)
    simpa [sq] using h
  rw [coeff_cube u n, coeff_cube v n]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  by_cases hk0 : k = 0
  · subst hk0
    rw [hu0, zero_mul, hv0, zero_mul]
  · by_cases hkn : k = n
    · subst hkn
      rw [Nat.sub_self, hu2zero, mul_zero, hv2zero, mul_zero]
    · have hkn' : k < n := by omega
      have hnk : n - k < n := by omega
      rw [h k hkn']
      have hsq0 := coeff_mul_self_eq_of_agree (m := n - k) (fun i hi => h i (by omega))
      have hsq : PowerSeries.coeff (n - k) (u ^ 2) = PowerSeries.coeff (n - k) (v ^ 2) := by
        simpa [sq] using hsq0
      rw [hsq]

end PowerSeriesSupport

section FormalWSeries

variable {R : Type*} [CommRing R]

/-- The contraction map `T(w) = X^3 + A X w^2 + B w^3`. -/
noncomputable def T (A B : R) (w : PowerSeries R) : PowerSeries R :=
  PowerSeries.X ^ 3 + PowerSeries.C A * PowerSeries.X * w ^ 2 + PowerSeries.C B * w ^ 3

lemma coeff_T_succ (A B : R) (w : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff (k + 1) (T A B w) =
      (if k + 1 = 3 then 1 else 0) + A * PowerSeries.coeff k (w ^ 2) +
        B * PowerSeries.coeff (k + 1) (w ^ 3) := by
  unfold T
  rw [map_add, map_add]
  have h1 : PowerSeries.coeff (k + 1) (PowerSeries.X ^ 3 : PowerSeries R) =
      if k + 1 = 3 then 1 else 0 := by
    rw [PowerSeries.coeff_X_pow]
  have h2 : PowerSeries.coeff (k + 1) (PowerSeries.C A * PowerSeries.X * w ^ 2) =
      A * PowerSeries.coeff k (w ^ 2) := by
    rw [show PowerSeries.C A * PowerSeries.X * w ^ 2 =
      PowerSeries.C A * (PowerSeries.X * w ^ 2) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have h3 : PowerSeries.coeff (k + 1) (PowerSeries.C B * w ^ 3) =
      B * PowerSeries.coeff (k + 1) (w ^ 3) := by
    rw [PowerSeries.coeff_C_mul]
  rw [h1, h2, h3]

lemma coeff_T_lt_three_of_constantCoeff_eq_zero (A B : R) {w : PowerSeries R}
    (hw : PowerSeries.constantCoeff w = 0) :
    PowerSeries.coeff 0 (T A B w) = 0 ∧
      PowerSeries.coeff 1 (T A B w) = 0 ∧
      PowerSeries.coeff 2 (T A B w) = 0 := by
  have hw0 : PowerSeries.coeff 0 w = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hw
  have hw1 : ∀ i < 1, PowerSeries.coeff i w = 0 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hw0
  have hw2 : ∀ i < 2, PowerSeries.coeff i (w ^ 2) = 0 := by
    intro i hi
    have h := coeff_mul_eq_zero_of_support (a := w) (b := w) (s := 1) (t := 1) hw1 hw1
      (by omega : i < 1 + 1)
    simpa [sq] using h
  have hw3 : ∀ i < 3, PowerSeries.coeff i (w ^ 3) = 0 := by
    have h12 : ∀ i < 1 + 2, PowerSeries.coeff i (w * w ^ 2) = 0 :=
      fun i hi => coeff_mul_eq_zero_of_support hw1 hw2 hi
    intro i hi
    rw [show w ^ 3 = w * w ^ 2 by ring]
    exact h12 i (by omega)
  have hX3 : ∀ i < 3, PowerSeries.coeff i (PowerSeries.X ^ 3 : PowerSeries R) = 0 := by
    intro i hi
    rw [PowerSeries.coeff_X_pow]
    simp only [show i ≠ 3 by omega, ↓reduceIte]
  have hXw2 : ∀ i < 3, PowerSeries.coeff i (PowerSeries.C A * (PowerSeries.X * w ^ 2)) = 0 := by
    intro i hi
    rw [PowerSeries.coeff_C_mul]
    have hX : PowerSeries.coeff i (PowerSeries.X * w ^ 2) = 0 :=
      coeff_X_mul_eq_zero_of_lt hw2 (by omega)
    rw [hX, mul_zero]
  have hCw3 : ∀ i < 3, PowerSeries.coeff i (PowerSeries.C B * w ^ 3) = 0 := by
    intro i hi
    rw [PowerSeries.coeff_C_mul, hw3 i hi, mul_zero]
  unfold T
  rw [show PowerSeries.C A * PowerSeries.X * w ^ 2 =
    PowerSeries.C A * (PowerSeries.X * w ^ 2) by ring]
  constructor
  · rw [map_add, map_add, hX3 0 (by norm_num), hXw2 0 (by norm_num), hCw3 0 (by norm_num)]
    ring
  constructor
  · rw [map_add, map_add, hX3 1 (by norm_num), hXw2 1 (by norm_num), hCw3 1 (by norm_num)]
    ring
  · rw [map_add, map_add, hX3 2 (by norm_num), hXw2 2 (by norm_num), hCw3 2 (by norm_num)]
    ring

lemma constantCoeff_T_of_constantCoeff_eq_zero (A B : R) {w : PowerSeries R}
    (hw : PowerSeries.constantCoeff w = 0) :
    PowerSeries.constantCoeff (T A B w) = 0 := by
  have h := (coeff_T_lt_three_of_constantCoeff_eq_zero A B hw).1
  rwa [PowerSeries.coeff_zero_eq_constantCoeff] at h

lemma coeff_three_T_of_coeff_lt_three (A B : R) {w : PowerSeries R}
    (hw : ∀ i < 3, PowerSeries.coeff i w = 0) :
    PowerSeries.coeff 3 (T A B w) = 1 := by
  have hsq : ∀ i < 6, PowerSeries.coeff i (w ^ 2) = 0 := by
    intro i hi
    have h := coeff_mul_eq_zero_of_support (a := w) (b := w) (s := 3) (t := 3) hw hw hi
    simpa [sq] using h
  have hcube : ∀ i < 9, PowerSeries.coeff i (w ^ 3) = 0 := by
    have hs2 : ∀ i < 6, PowerSeries.coeff i (w ^ 2) = 0 := hsq
    intro i hi
    rw [show w ^ 3 = w * w ^ 2 by ring]
    exact coeff_mul_eq_zero_of_support hw hs2 (by omega)
  rw [coeff_T_succ A B w 2]
  have h2 := hsq 2 (by norm_num)
  have h3 := hcube 3 (by norm_num)
  simp [h2, h3]

lemma coeff_T_eq_of_agree_below (A B : R) {w v : PowerSeries R} {n : ℕ} (hn : 4 ≤ n)
    (hw0 : PowerSeries.constantCoeff w = 0) (hv0 : PowerSeries.constantCoeff v = 0)
    (h : ∀ i < n, PowerSeries.coeff i w = PowerSeries.coeff i v) :
    PowerSeries.coeff n (T A B w) = PowerSeries.coeff n (T A B v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [coeff_T_succ A B w k, coeff_T_succ A B v k]
  simp only [show k + 1 ≠ 3 by omega, ↓reduceIte]
  have hsq : PowerSeries.coeff k (w ^ 2) = PowerSeries.coeff k (v ^ 2) := by
    have h1 := coeff_mul_self_eq_of_agree (m := k) (fun i hi => h i (by omega))
    simpa [sq] using h1
  have hcube : PowerSeries.coeff (k + 1) (w ^ 3) = PowerSeries.coeff (k + 1) (v ^ 3) := by
    apply coeff_pow3_eq_of_agree_below
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hw0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hv0
    · intro i hi
      exact h i (by omega)
  rw [hsq, hcube]

lemma T_sub_T_eq (A B : R) (u v : PowerSeries R) :
    T A B u - T A B v =
      (u - v) * (PowerSeries.C A * PowerSeries.X * (u + v) +
        PowerSeries.C B * (u ^ 2 + u * v + v ^ 2)) := by
  unfold T
  ring

lemma coeff_T_sub_T_eq_zero_of_support (A B : R) {u v : PowerSeries R} {s : ℕ}
    (hu : ∀ i < 3, PowerSeries.coeff i u = 0)
    (hv : ∀ i < 3, PowerSeries.coeff i v = 0)
    (huv : ∀ i < s, PowerSeries.coeff i (u - v) = 0) :
    ∀ m < s + 4, PowerSeries.coeff m (T A B u - T A B v) = 0 := by
  have hsum : ∀ i < 3, PowerSeries.coeff i (u + v) = 0 := by
    intro i hi
    rw [map_add, hu i hi, hv i hi, add_zero]
  have hAXu : ∀ i < 4,
      PowerSeries.coeff i (PowerSeries.C A * (PowerSeries.X * (u + v))) = 0 := by
    intro i hi
    rw [PowerSeries.coeff_C_mul]
    have hX : PowerSeries.coeff i (PowerSeries.X * (u + v)) = 0 :=
      coeff_X_mul_eq_zero_of_lt hsum hi
    rw [hX, mul_zero]
  have hprod : ∀ (x y : PowerSeries R),
      (∀ i < 3, PowerSeries.coeff i x = 0) →
      (∀ i < 3, PowerSeries.coeff i y = 0) →
      ∀ i < 6, PowerSeries.coeff i (x * y) = 0 := by
    intro x y hx hy i hi
    exact coeff_mul_eq_zero_of_support (a := x) (b := y) (s := 3) (t := 3) (m := i) hx hy
      (by omega)
  have hu2 : ∀ i < 6, PowerSeries.coeff i (u ^ 2) = 0 := by
    simpa [sq] using hprod u u hu hu
  have huv' : ∀ i < 6, PowerSeries.coeff i (u * v) = 0 := hprod u v hu hv
  have hv2 : ∀ i < 6, PowerSeries.coeff i (v ^ 2) = 0 := by
    simpa [sq] using hprod v v hv hv
  have hsum2 : ∀ i < 6, PowerSeries.coeff i (u ^ 2 + u * v + v ^ 2) = 0 := by
    intro i hi
    rw [map_add, map_add, hu2 i hi, huv' i hi, hv2 i hi]
    ring
  have hBsum2 : ∀ i < 4,
      PowerSeries.coeff i (PowerSeries.C B * (u ^ 2 + u * v + v ^ 2)) = 0 := by
    intro i hi
    rw [PowerSeries.coeff_C_mul, hsum2 i (by omega), mul_zero]
  have hbracket : ∀ i < 4, PowerSeries.coeff i
      (PowerSeries.C A * PowerSeries.X * (u + v) +
        PowerSeries.C B * (u ^ 2 + u * v + v ^ 2)) = 0 := by
    intro i hi
    rw [map_add]
    have h1 : PowerSeries.coeff i (PowerSeries.C A * PowerSeries.X * (u + v)) = 0 := by
      rw [show PowerSeries.C A * PowerSeries.X * (u + v) =
        PowerSeries.C A * (PowerSeries.X * (u + v)) by ring]
      exact hAXu i hi
    rw [h1, hBsum2 i hi, add_zero]
  intro m hm
  rw [T_sub_T_eq]
  exact coeff_mul_eq_zero_of_support huv hbracket hm

noncomputable def wApprox (A B : R) : ℕ → PowerSeries R
  | 0 => 0
  | k + 1 => T A B (wApprox A B k)

lemma constantCoeff_wApprox (A B : R) : ∀ k, PowerSeries.constantCoeff (wApprox A B k) = 0
  | 0 => rfl
  | k + 1 => constantCoeff_T_of_constantCoeff_eq_zero A B (constantCoeff_wApprox A B k)

lemma coeff_wApprox_lt_three (A B : R) : ∀ k, ∀ i < 3,
    PowerSeries.coeff i (wApprox A B k) = 0 := by
  intro k
  cases k with
  | zero =>
      intro i hi
      simp [wApprox]
  | succ k =>
      intro i hi
      have hT := coeff_T_lt_three_of_constantCoeff_eq_zero A B (constantCoeff_wApprox A B k)
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact hT.1
      · exact hT.2.1
      · exact hT.2.2

lemma coeff_wApprox_step (A B : R) (k : ℕ) :
    ∀ m < 4 * k + 3, PowerSeries.coeff m (wApprox A B (k + 1)) =
      PowerSeries.coeff m (wApprox A B k) := by
  induction k with
  | zero =>
      intro m hm
      simp only [Nat.mul_zero, Nat.zero_add] at hm ⊢
      have h1 : wApprox A B 1 - wApprox A B 0 = PowerSeries.X ^ 3 := by
        simp [wApprox, T]
      have hdiff : PowerSeries.coeff m (wApprox A B 1 - wApprox A B 0) = 0 := by
        rw [h1, PowerSeries.coeff_X_pow]
        simp only [show m ≠ 3 by omega, ↓reduceIte]
      rw [map_sub] at hdiff
      exact sub_eq_zero.mp hdiff
  | succ k ih =>
      intro m hm
      have hdiff : PowerSeries.coeff m
          (wApprox A B (k + 2) - wApprox A B (k + 1)) = 0 := by
        have h := coeff_T_sub_T_eq_zero_of_support A B
          (coeff_wApprox_lt_three A B (k + 1))
          (coeff_wApprox_lt_three A B k)
          (s := 4 * k + 3) (fun i hi => by
            have hstep := ih i hi
            rw [map_sub, hstep, sub_self]) m (by omega)
        simpa [wApprox, Nat.succ_eq_add_one] using h
      rw [map_sub] at hdiff
      exact sub_eq_zero.mp hdiff

noncomputable def wSeries (A B : R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff n (wApprox A B (n + 1)))

lemma coeff_wSeries (A B : R) (n : ℕ) :
    PowerSeries.coeff n (wSeries A B) = PowerSeries.coeff n (wApprox A B (n + 1)) := by
  rw [wSeries, PowerSeries.coeff_mk]

lemma coeff_wApprox_eq_of_le (A B : R) {m k l : ℕ} (hkl : k ≤ l)
    (hm : m < 4 * (k + 1) + 3) :
    PowerSeries.coeff m (wApprox A B (l + 1)) =
      PowerSeries.coeff m (wApprox A B (k + 1)) := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
      rw [coeff_wApprox_step A B (l + 1) m (by omega)]
      exact ih

lemma wSeries_agree_below (A B : R) (n : ℕ) :
    ∀ i < n, PowerSeries.coeff i (wSeries A B) =
      PowerSeries.coeff i (wApprox A B (n + 1)) := by
  intro i hi
  rw [coeff_wSeries]
  exact (coeff_wApprox_eq_of_le A B (m := i) (k := i) (l := n) (by omega) (by omega)).symm

lemma wSeries_constantCoeff (A B : R) : PowerSeries.constantCoeff (wSeries A B) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_wSeries]
  have h := coeff_wApprox_lt_three A B 1 0 (by norm_num)
  simpa using h

lemma wSeries_coeff_lt_three (A B : R) : ∀ i < 3, PowerSeries.coeff i (wSeries A B) = 0 := by
  intro i hi
  rw [coeff_wSeries]
  exact coeff_wApprox_lt_three A B (i + 1) i hi

lemma wSeries_eq (A B : R) :
    wSeries A B = PowerSeries.X ^ 3 +
      PowerSeries.C A * PowerSeries.X * (wSeries A B) ^ 2 +
      PowerSeries.C B * (wSeries A B) ^ 3 := by
  ext n
  rw [← T]
  by_cases hn3 : n < 3
  · rw [wSeries_coeff_lt_three A B n hn3]
    have hc := wSeries_constantCoeff A B
    have hT := coeff_T_lt_three_of_constantCoeff_eq_zero A B hc
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact hT.1.symm
    · exact hT.2.1.symm
    · exact hT.2.2.symm
  · by_cases hn3' : n = 3
    · subst hn3'
      have hw3 : PowerSeries.coeff 3 (wSeries A B) = 1 := by
        rw [coeff_wSeries, show (3 : ℕ) + 1 = 4 by norm_num]
        exact coeff_three_T_of_coeff_lt_three A B (coeff_wApprox_lt_three A B 3)
      rw [hw3]
      exact (coeff_three_T_of_coeff_lt_three A B (wSeries_coeff_lt_three A B)).symm
    · have hn4 : 4 ≤ n := by omega
      have hagree : ∀ i < n, PowerSeries.coeff i (wApprox A B n) =
          PowerSeries.coeff i (wSeries A B) := by
        intro i hi
        rw [coeff_wSeries]
        have h1 : PowerSeries.coeff i (wApprox A B n) =
            PowerSeries.coeff i (wApprox A B (i + 1)) := by
          have h := coeff_wApprox_eq_of_le A B (m := i) (k := i) (l := n - 1)
            (by omega) (by omega)
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h
        exact h1
      have hT := coeff_T_eq_of_agree_below A B hn4 (constantCoeff_wApprox A B n)
        (wSeries_constantCoeff A B) hagree
      rw [coeff_wSeries]
      have hdef : wApprox A B (n + 1) = T A B (wApprox A B n) := rfl
      rw [hdef, hT]

lemma wSeries_unique (A B : R) (w : PowerSeries R)
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw : w = PowerSeries.X ^ 3 +
      PowerSeries.C A * PowerSeries.X * w ^ 2 + PowerSeries.C B * w ^ 3) :
    w = wSeries A B := by
  have hwT : w = T A B w := by
    unfold T
    exact hw
  have hw0coeff : PowerSeries.coeff 0 w = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hw0
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn3 : n < 3
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
      · rw [hw0coeff, wSeries_coeff_lt_three A B 0 (by norm_num)]
      · have hT := coeff_T_lt_three_of_constantCoeff_eq_zero A B hw0
        have hw1 : PowerSeries.coeff 1 w = PowerSeries.coeff 1 (T A B w) :=
          congrArg (PowerSeries.coeff 1) hwT
        rw [hw1, hT.2.1, wSeries_coeff_lt_three A B 1 (by norm_num)]
      · have hT := coeff_T_lt_three_of_constantCoeff_eq_zero A B hw0
        have hw2 : PowerSeries.coeff 2 w = PowerSeries.coeff 2 (T A B w) :=
          congrArg (PowerSeries.coeff 2) hwT
        rw [hw2, hT.2.2, wSeries_coeff_lt_three A B 2 (by norm_num)]
    · by_cases hn3' : n = 3
      · subst hn3'
        have hw_one : PowerSeries.coeff 1 w = 0 := by
          rw [ih 1 (by norm_num), wSeries_coeff_lt_three A B 1 (by norm_num)]
        have hw_two : PowerSeries.coeff 2 w = 0 := by
          rw [ih 2 (by norm_num), wSeries_coeff_lt_three A B 2 (by norm_num)]
        have hsupp_w : ∀ i < 3, PowerSeries.coeff i w = 0 := by
          intro i hi
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact hw0coeff
          · exact hw_one
          · exact hw_two
        have hwT' : PowerSeries.coeff 3 w = PowerSeries.coeff 3 (T A B w) :=
          congrArg (PowerSeries.coeff 3) hwT
        rw [hwT', coeff_three_T_of_coeff_lt_three A B hsupp_w]
        have hEq := congrArg (PowerSeries.coeff 3) (wSeries_eq A B)
        rw [← T] at hEq
        rw [show PowerSeries.coeff 3 (wSeries A B) = PowerSeries.coeff 3 (T A B (wSeries A B))
          from hEq]
        exact (coeff_three_T_of_coeff_lt_three A B (wSeries_coeff_lt_three A B)).symm
      · have hn4 : 4 ≤ n := by omega
        have hagree : ∀ i < n, PowerSeries.coeff i w =
            PowerSeries.coeff i (wSeries A B) := fun i hi => ih i hi
        have hwT' : PowerSeries.coeff n w = PowerSeries.coeff n (T A B w) :=
          congrArg (PowerSeries.coeff n) hwT
        rw [hwT', coeff_T_eq_of_agree_below A B hn4 hw0 (wSeries_constantCoeff A B) hagree]
        have hEq := congrArg (PowerSeries.coeff n) (wSeries_eq A B)
        rw [← T] at hEq
        exact hEq.symm

/-! ### Exact low-degree coefficients of `wSeries` -/

lemma wApprox_one_eq (A B : R) : wApprox A B 1 = PowerSeries.X ^ 3 := by
  simp [wApprox, T]

lemma wApprox_two_eq (A B : R) :
    wApprox A B 2 = PowerSeries.X ^ 3 + PowerSeries.C A * PowerSeries.X ^ 7 +
      PowerSeries.C B * PowerSeries.X ^ 9 := by
  have h : wApprox A B 2 = T A B (wApprox A B 1) := rfl
  rw [h, wApprox_one_eq]
  unfold T
  ring

lemma coeff_wSeries_eq_wApprox_two_of_lt_eleven (A B : R) {n : ℕ} (hn : n < 11) :
    PowerSeries.coeff n (wSeries A B) = PowerSeries.coeff n (wApprox A B 2) := by
  rw [coeff_wSeries]
  cases n with
  | zero => exact (coeff_wApprox_step A B 1 0 (by norm_num)).symm
  | succ n' =>
      have h := coeff_wApprox_eq_of_le A B (m := n' + 1) (k := 1) (l := n' + 1)
        (by omega) (by omega : n' + 1 < 4 * (1 + 1) + 3)
      exact h

lemma coeff_wApprox_two (A B : R) (n : ℕ) :
    PowerSeries.coeff n (wApprox A B 2) =
      (if n = 3 then 1 else 0) + (if n = 7 then A else 0) + (if n = 9 then B else 0) := by
  rw [wApprox_two_eq]
  rw [map_add, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

lemma wSeries_coeff_0 (A B : R) : PowerSeries.coeff 0 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 0 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_1 (A B : R) : PowerSeries.coeff 1 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 1 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_2 (A B : R) : PowerSeries.coeff 2 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 2 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_3 (A B : R) : PowerSeries.coeff 3 (wSeries A B) = 1 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 3 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_4 (A B : R) : PowerSeries.coeff 4 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 4 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_5 (A B : R) : PowerSeries.coeff 5 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 5 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_6 (A B : R) : PowerSeries.coeff 6 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 6 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_7 (A B : R) : PowerSeries.coeff 7 (wSeries A B) = A := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 7 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_8 (A B : R) : PowerSeries.coeff 8 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 8 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_9 (A B : R) : PowerSeries.coeff 9 (wSeries A B) = B := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 9 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_10 (A B : R) : PowerSeries.coeff 10 (wSeries A B) = 0 := by
  rw [coeff_wSeries_eq_wApprox_two_of_lt_eleven A B (by norm_num : 10 < 11), coeff_wApprox_two]
  norm_num

lemma wSeries_coeff_11 (A B : R) : PowerSeries.coeff 11 (wSeries A B) = 2 * A ^ 2 := by
  rw [coeff_wSeries]
  have h := coeff_wApprox_eq_of_le A B (m := 11) (k := 2) (l := 11) (by norm_num)
    (by norm_num : 11 < 4 * (2 + 1) + 3)
  rw [h]
  have h3 : wApprox A B 3 = T A B (wApprox A B 2) := rfl
  rw [h3, coeff_T_succ A B (wApprox A B 2) 10]
  let g : PowerSeries R := PowerSeries.C A * PowerSeries.X ^ 4 +
    PowerSeries.C B * PowerSeries.X ^ 6
  have hg_lt : ∀ i < 4, PowerSeries.coeff i g = 0 := by
    intro i hi
    dsimp [g]
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    interval_cases i <;> norm_num
  have hg4 : PowerSeries.coeff 4 g = A := by
    dsimp [g]
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    norm_num
  have hfac : wApprox A B 2 = PowerSeries.X ^ 3 * (1 + g) := by
    rw [wApprox_two_eq]
    dsimp [g]
    ring
  have hsq : PowerSeries.coeff 10 ((wApprox A B 2) ^ 2) = 2 * A := by
    rw [hfac, mul_pow, ← pow_mul, show 3 * 2 = 6 by norm_num]
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [show 6 ≤ 10 by norm_num, ↓reduceIte, show 10 - 6 = 4 by norm_num]
    have hg2 : ∀ i < 8, PowerSeries.coeff i (g ^ 2) = 0 := by
      intro i hi
      have h1 := coeff_mul_eq_zero_of_support (a := g) (b := g) (s := 4) (t := 4) (m := i)
        hg_lt hg_lt hi
      simpa [sq] using h1
    have hq2 : (1 + g) ^ 2 = 1 + (g + g) + g ^ 2 := by ring
    rw [hq2, map_add, map_add, map_add, PowerSeries.coeff_one]
    simp only [show (4 : ℕ) ≠ 0 by norm_num, ↓reduceIte, zero_add]
    rw [hg4]
    have hg2_4 : PowerSeries.coeff 4 (g ^ 2) = 0 := hg2 4 (by norm_num)
    rw [hg2_4]
    ring
  have hcube : PowerSeries.coeff 11 ((wApprox A B 2) ^ 3) = 0 := by
    rw [hfac, mul_pow, ← pow_mul, show 3 * 3 = 9 by norm_num]
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [show 9 ≤ 11 by norm_num, ↓reduceIte, show 11 - 9 = 2 by norm_num]
    have hq3sub : (1 + g) ^ 3 - 1 = g * (3 + 3 * g + g ^ 2) := by ring
    have hd : PowerSeries.coeff 2 ((1 + g) ^ 3 - 1) = 0 := by
      rw [hq3sub]
      exact coeff_mul_right_eq_zero_of_support (a := g) (b := 3 + 3 * g + g ^ 2)
        (s := 4) (m := 2) hg_lt (by norm_num)
    rw [map_sub, PowerSeries.coeff_one] at hd
    simp only [show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, sub_zero] at hd
    exact hd
  rw [hsq, hcube]
  have hif : ¬ (10 + 1 = 3) := by norm_num
  simp only [hif, ↓reduceIte, zero_add]
  ring

end FormalWSeries

/-! ## Part 2. All-degrees formal logarithm `z(t)` -/

section FormalLog

variable {R : Type*} [CommRing R]

/-- The denominator `1 - 2 A t w(t) - 3 B w(t)^2` of the invariant differential. -/
noncomputable def omegaDenom (A B : R) : PowerSeries R :=
  1 - PowerSeries.C (2 * A) * PowerSeries.X * wSeries A B -
    PowerSeries.C (3 * B) * (wSeries A B) ^ 2

lemma omegaDenom_constantCoeff (A B : R) :
    PowerSeries.constantCoeff (omegaDenom A B) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  unfold omegaDenom
  rw [map_sub, map_sub, PowerSeries.coeff_one]
  simp only [↓reduceIte]
  have hx : PowerSeries.coeff 0 (PowerSeries.C (2 * A) * PowerSeries.X * wSeries A B) = 0 := by
    rw [show PowerSeries.C (2 * A) * PowerSeries.X * wSeries A B =
      PowerSeries.C (2 * A) * (PowerSeries.X * wSeries A B) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
  have hsq : PowerSeries.coeff 0 ((wSeries A B) ^ 2) = 0 := by
    have h := coeff_mul_eq_zero_of_support (a := wSeries A B) (b := wSeries A B)
      (s := 3) (t := 3) (m := 0) (wSeries_coeff_lt_three A B) (wSeries_coeff_lt_three A B)
      (by norm_num)
    simpa [sq] using h
  have hy : PowerSeries.coeff 0 (PowerSeries.C (3 * B) * (wSeries A B) ^ 2) = 0 := by
    rw [PowerSeries.coeff_C_mul, hsq, mul_zero]
  rw [hx, hy]
  ring

lemma omegaDenom_isUnit (A B : R) : IsUnit (omegaDenom A B) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [omegaDenom_constantCoeff]
    exact isUnit_one)

/-- The power series `1 / (1 - 2 A t w - 3 B w^2)`. -/
noncomputable def omegaSeries (A B : R) : PowerSeries R :=
  Ring.inverse (omegaDenom A B)

lemma omegaSeries_mul_omegaDenom (A B : R) :
    omegaSeries A B * omegaDenom A B = 1 :=
  Ring.inverse_mul_cancel (omegaDenom A B) (omegaDenom_isUnit A B)

lemma omegaDenom_mul_omegaSeries (A B : R) :
    omegaDenom A B * omegaSeries A B = 1 :=
  Ring.mul_inverse_cancel (omegaDenom A B) (omegaDenom_isUnit A B)

lemma omegaDenom_coeff_succ (A B : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (omegaDenom A B) =
      -((2 * A) * PowerSeries.coeff n (wSeries A B)) -
        (3 * B) * PowerSeries.coeff (n + 1) ((wSeries A B) ^ 2) := by
  unfold omegaDenom
  rw [map_sub, map_sub]
  have h1 : PowerSeries.coeff (n + 1) (1 : PowerSeries R) = 0 := by
    rw [PowerSeries.coeff_one]
    simp
  have h2 : PowerSeries.coeff (n + 1) (PowerSeries.C (2 * A) * PowerSeries.X * wSeries A B) =
      (2 * A) * PowerSeries.coeff n (wSeries A B) := by
    rw [show PowerSeries.C (2 * A) * PowerSeries.X * wSeries A B =
      PowerSeries.C (2 * A) * (PowerSeries.X * wSeries A B) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have h3 : PowerSeries.coeff (n + 1) (PowerSeries.C (3 * B) * (wSeries A B) ^ 2) =
      (3 * B) * PowerSeries.coeff (n + 1) ((wSeries A B) ^ 2) := by
    rw [PowerSeries.coeff_C_mul]
  rw [h1, h2, h3]
  ring

lemma wSeries_sq_coeff_of_lt_ten (A B : R) {n : ℕ} (hn : n < 10) :
    PowerSeries.coeff n ((wSeries A B) ^ 2) = if n = 6 then 1 else 0 := by
  let wP : PowerSeries R := PowerSeries.X ^ 3 + PowerSeries.C A * PowerSeries.X ^ 7 +
    PowerSeries.C B * PowerSeries.X ^ 9
  let E : PowerSeries R := wSeries A B - wP
  have hE : ∀ i < 10, PowerSeries.coeff i E = 0 := by
    intro i hi
    dsimp [E, wP]
    simp only [map_sub, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
    interval_cases i <;>
      simp [wSeries_coeff_0, wSeries_coeff_1, wSeries_coeff_2, wSeries_coeff_3,
        wSeries_coeff_4, wSeries_coeff_5, wSeries_coeff_6, wSeries_coeff_7,
        wSeries_coeff_8, wSeries_coeff_9]
  have hw : wSeries A B = wP + E := by dsimp [E]; ring
  have hsq : (wSeries A B) ^ 2 = wP ^ 2 + E * (2 * wP + E) := by
    rw [hw]
    ring
  have hE2 : ∀ i < 10, PowerSeries.coeff i (E * (2 * wP + E)) = 0 := by
    intro i hi
    exact coeff_mul_right_eq_zero_of_support (a := E) (b := 2 * wP + E) (s := 10) (m := i) hE hi
  have hcoeff : PowerSeries.coeff n ((wSeries A B) ^ 2) = PowerSeries.coeff n (wP ^ 2) := by
    rw [hsq, map_add, hE2 n hn, add_zero]
  rw [hcoeff]
  let H : PowerSeries R := PowerSeries.C A * PowerSeries.X ^ 7 + PowerSeries.C B * PowerSeries.X ^ 9
  have hwP : wP = PowerSeries.X ^ 3 + H := by dsimp [wP, H]; ring
  have hH7 : ∀ i < 7, PowerSeries.coeff i H = 0 := by
    intro i hi
    dsimp [H]
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    interval_cases i <;> norm_num
  have h2X3H : ∀ i < 3, PowerSeries.coeff i (2 * PowerSeries.X ^ 3 + H) = 0 := by
    intro i hi
    have hX3 : ∀ j < 3, PowerSeries.coeff j ((2 : PowerSeries R) * PowerSeries.X ^ 3) = 0 := by
      intro j hj
      rw [show (2 : PowerSeries R) * PowerSeries.X ^ 3 =
        PowerSeries.C (2 : R) * PowerSeries.X ^ 3 by
        rw [map_ofNat (PowerSeries.C (R := R))]]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp only [show j ≠ 3 by omega, ↓reduceIte, mul_zero]
    rw [map_add, hX3 i hi, hH7 i (by omega), add_zero]
  have hwP2 : wP ^ 2 = PowerSeries.X ^ 6 + H * (2 * PowerSeries.X ^ 3 + H) := by
    rw [hwP]
    ring
  have hHprod : ∀ i < 10, PowerSeries.coeff i (H * (2 * PowerSeries.X ^ 3 + H)) = 0 := by
    intro i hi
    exact coeff_mul_eq_zero_of_support (a := H) (b := 2 * PowerSeries.X ^ 3 + H)
      (s := 7) (t := 3) (m := i) hH7 h2X3H (by omega)
  rw [hwP2, map_add, hHprod n hn, add_zero, PowerSeries.coeff_X_pow]

lemma omegaDenom_coeff_0 (A B : R) : PowerSeries.coeff 0 (omegaDenom A B) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact omegaDenom_constantCoeff A B

lemma omegaDenom_coeff_1 (A B : R) : PowerSeries.coeff 1 (omegaDenom A B) = 0 := by
  have h := omegaDenom_coeff_succ A B 0
  simp only [zero_add] at h
  rw [h, wSeries_coeff_0, wSeries_sq_coeff_of_lt_ten A B (by norm_num : 1 < 10)]
  norm_num

lemma omegaDenom_coeff_2 (A B : R) : PowerSeries.coeff 2 (omegaDenom A B) = 0 := by
  have h := omegaDenom_coeff_succ A B 1
  rw [show 1 + 1 = 2 by norm_num, wSeries_coeff_1,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 2 < 10)] at h
  rw [h]
  norm_num

lemma omegaDenom_coeff_3 (A B : R) : PowerSeries.coeff 3 (omegaDenom A B) = 0 := by
  have h := omegaDenom_coeff_succ A B 2
  rw [show 2 + 1 = 3 by norm_num, wSeries_coeff_2,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 3 < 10)] at h
  rw [h]
  norm_num

lemma omegaDenom_coeff_4 (A B : R) : PowerSeries.coeff 4 (omegaDenom A B) = -(2 * A) := by
  have h := omegaDenom_coeff_succ A B 3
  rw [show 3 + 1 = 4 by norm_num, wSeries_coeff_3,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 4 < 10)] at h
  rw [h]
  simp only [show (4 : ℕ) ≠ 6 by norm_num, ↓reduceIte, mul_zero, sub_zero]
  ring

lemma omegaDenom_coeff_5 (A B : R) : PowerSeries.coeff 5 (omegaDenom A B) = 0 := by
  have h := omegaDenom_coeff_succ A B 4
  rw [show 4 + 1 = 5 by norm_num, wSeries_coeff_4,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 5 < 10)] at h
  rw [h]
  norm_num

lemma omegaDenom_coeff_6 (A B : R) : PowerSeries.coeff 6 (omegaDenom A B) = -(3 * B) := by
  have h := omegaDenom_coeff_succ A B 5
  rw [show 5 + 1 = 6 by norm_num, wSeries_coeff_5,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 6 < 10)] at h
  rw [h]
  norm_num

lemma omegaDenom_coeff_7 (A B : R) : PowerSeries.coeff 7 (omegaDenom A B) = 0 := by
  have h := omegaDenom_coeff_succ A B 6
  rw [show 6 + 1 = 7 by norm_num, wSeries_coeff_6,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 7 < 10)] at h
  rw [h]
  norm_num

lemma omegaDenom_coeff_8 (A B : R) : PowerSeries.coeff 8 (omegaDenom A B) = -(2 * A ^ 2) := by
  have h := omegaDenom_coeff_succ A B 7
  rw [show 7 + 1 = 8 by norm_num, wSeries_coeff_7,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 8 < 10)] at h
  rw [h]
  simp only [show (8 : ℕ) ≠ 6 by norm_num, ↓reduceIte, mul_zero, sub_zero]
  ring

lemma omegaDenom_coeff_9 (A B : R) : PowerSeries.coeff 9 (omegaDenom A B) = 0 := by
  have h := omegaDenom_coeff_succ A B 8
  rw [show 8 + 1 = 9 by norm_num, wSeries_coeff_8,
    wSeries_sq_coeff_of_lt_ten A B (by norm_num : 9 < 10)] at h
  rw [h]
  norm_num

end FormalLog

section FormalLogIntegrate

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Formal antiderivative -/

/-- Formal antiderivative of a power series. -/
noncomputable def integratePS (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => match n with
    | 0 => 0
    | k + 1 => algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.coeff k f)

lemma coeff_zero_integratePS (f : PowerSeries R) :
    PowerSeries.coeff 0 (integratePS f) = 0 := by
  simp [integratePS]

lemma coeff_succ_integratePS (f : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff (k + 1) (integratePS f) =
      algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.coeff k f := by
  simp [integratePS]

lemma constantCoeff_integratePS (f : PowerSeries R) :
    (integratePS f).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact coeff_zero_integratePS f

lemma algebraMap_inv_mul_natCast_succ (k : ℕ) :
    algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * ((k + 1 : ℕ) : R) = 1 := by
  have hcast : ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by
    norm_num [map_natCast]
  rw [hcast, ← map_mul]
  have hne : (((k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hne, map_one]

lemma derivative_integratePS (f : PowerSeries R) :
    PowerSeries.derivative (integratePS f) = f := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_succ_integratePS]
  have hcancel := algebraMap_inv_mul_natCast_succ (R := R) n
  calc algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.coeff n f * ((n : R) + 1)
      = (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 : ℕ) : R)) *
          PowerSeries.coeff n f := by
        push_cast; ring
    _ = 1 * PowerSeries.coeff n f := by rw [hcancel]
    _ = PowerSeries.coeff n f := one_mul _

lemma integratePS_unique (f g : PowerSeries R)
    (hg : PowerSeries.derivative g = f) (hc : g.constantCoeff = 0) :
    g = integratePS f := by
  ext n
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hc, constantCoeff_integratePS]
  | succ k =>
      have hdg : PowerSeries.coeff k f = PowerSeries.coeff (k + 1) g * ((k : R) + 1) := by
        rw [← PowerSeries.coeff_derivative g k, hg]
      rw [coeff_succ_integratePS]
      have hcancel := algebraMap_inv_mul_natCast_succ (R := R) k
      calc PowerSeries.coeff (k + 1) g
          = (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * ((k + 1 : ℕ) : R)) *
              PowerSeries.coeff (k + 1) g := by rw [hcancel, one_mul]
        _ = algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) *
              (PowerSeries.coeff (k + 1) g * ((k : R) + 1)) := by
            push_cast; ring
        _ = algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.coeff k f := by rw [← hdg]

/-- The formal logarithm `z(t) = ∫ dt / (1 - 2 A t w(t) - 3 B w(t)^2)`. -/
noncomputable def formalLog (A B : R) : PowerSeries R :=
  integratePS (omegaSeries A B)

lemma formalLog_constantCoeff (A B : R) :
    (formalLog A B).constantCoeff = 0 :=
  constantCoeff_integratePS (omegaSeries A B)

lemma formalLog_exists_unique (A B : R) :
    ∃! z : PowerSeries R,
      z.constantCoeff = 0 ∧ PowerSeries.derivative z * omegaDenom A B = 1 := by
  refine ⟨formalLog A B, ⟨formalLog_constantCoeff A B, ?_⟩, ?_⟩
  · rw [formalLog, derivative_integratePS]
    exact omegaSeries_mul_omegaDenom A B
  · intro z hz
    rcases hz with ⟨hz0, hzmul⟩
    have hderiv : PowerSeries.derivative z = omegaSeries A B := by
      calc PowerSeries.derivative z = PowerSeries.derivative z * 1 := (mul_one _).symm
        _ = PowerSeries.derivative z * (omegaDenom A B * omegaSeries A B) := by
            rw [omegaDenom_mul_omegaSeries]
        _ = (PowerSeries.derivative z * omegaDenom A B) * omegaSeries A B := by rw [mul_assoc]
        _ = 1 * omegaSeries A B := by rw [hzmul]
        _ = omegaSeries A B := one_mul _
    calc z = integratePS (omegaSeries A B) := integratePS_unique (omegaSeries A B) z hderiv hz0
      _ = formalLog A B := rfl

end FormalLogIntegrate

section OmegaCoeff

variable {R : Type*} [CommRing R]

/-! ### Exact coefficients of `omegaSeries` and `formalLog` -/

noncomputable def omegaApprox (A B : R) : PowerSeries R :=
  1 + PowerSeries.C (2 * A) * PowerSeries.X ^ 4 +
    PowerSeries.C (3 * B) * PowerSeries.X ^ 6 +
    PowerSeries.C (6 * A ^ 2) * PowerSeries.X ^ 8

lemma coeff_omegaApprox (A B : R) (n : ℕ) :
    PowerSeries.coeff n (omegaApprox A B) =
      (if n = 0 then 1 else 0) + (if n = 4 then 2 * A else 0) +
        (if n = 6 then 3 * B else 0) + (if n = 8 then 6 * A ^ 2 else 0) := by
  unfold omegaApprox
  rw [map_add, map_add, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

lemma omegaDenom_mul_omegaApprox_coeff_lt_ten (A B : R) {m : ℕ} (hm : m < 10) :
    PowerSeries.coeff m (omegaDenom A B * omegaApprox A B) =
      if m = 0 then 1 else 0 := by
  let P : PowerSeries R := 1 - PowerSeries.C (2 * A) * PowerSeries.X ^ 4 -
    PowerSeries.C (3 * B) * PowerSeries.X ^ 6 - PowerSeries.C (2 * A ^ 2) * PowerSeries.X ^ 8
  let E : PowerSeries R := omegaDenom A B - P
  have hE : ∀ i < 10, PowerSeries.coeff i E = 0 := by
    intro i hi
    dsimp [E, P]
    simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    interval_cases i <;>
      simp [omegaDenom_coeff_0, omegaDenom_coeff_1, omegaDenom_coeff_2,
        omegaDenom_coeff_3, omegaDenom_coeff_4, omegaDenom_coeff_5,
        omegaDenom_coeff_6, omegaDenom_coeff_7, omegaDenom_coeff_8,
        omegaDenom_coeff_9]
  have hden : omegaDenom A B = P + E := by dsimp [E]; ring
  let G : PowerSeries R := omegaApprox A B
  let Q : PowerSeries R :=
    -12 * (PowerSeries.C A * PowerSeries.C B) +
      (-16 * (PowerSeries.C A) ^ 3 - 9 * (PowerSeries.C B) ^ 2) * PowerSeries.X ^ 2 +
      (-24 * (PowerSeries.C A) ^ 2 * PowerSeries.C B) * PowerSeries.X ^ 4 +
      (-12 * (PowerSeries.C A) ^ 4) * PowerSeries.X ^ 6
  have hPG : P * G = 1 + PowerSeries.X ^ 10 * Q := by
    dsimp [P, G, omegaApprox, Q]
    rw [show PowerSeries.C (2 * A) = (2 : PowerSeries R) * PowerSeries.C A by
      rw [map_mul, map_ofNat (PowerSeries.C (R := R))]]
    rw [show PowerSeries.C (3 * B) = (3 : PowerSeries R) * PowerSeries.C B by
      rw [map_mul, map_ofNat (PowerSeries.C (R := R))]]
    rw [show PowerSeries.C (2 * A ^ 2) = (2 : PowerSeries R) * (PowerSeries.C A) ^ 2 by
      rw [map_mul, map_pow, map_ofNat (PowerSeries.C (R := R))]]
    rw [show PowerSeries.C (6 * A ^ 2) = (6 : PowerSeries R) * (PowerSeries.C A) ^ 2 by
      rw [map_mul, map_pow, map_ofNat (PowerSeries.C (R := R))]]
    ring
  have hEG : ∀ i < 10, PowerSeries.coeff i (E * G) = 0 := by
    intro i hi
    exact coeff_mul_right_eq_zero_of_support (a := E) (b := G) (s := 10) (m := i) hE hi
  have hprod : omegaDenom A B * omegaApprox A B = P * G + E * G := by
    rw [hden]
    dsimp [G]
    ring
  have hQ10 : ∀ i < 10, PowerSeries.coeff i (PowerSeries.X ^ 10 * Q) = 0 := by
    intro i hi
    exact coeff_X_pow_mul_eq_zero_of_lt (f := Q) (k := 10) (s := 0) (m := i)
      (fun j hj => (Nat.not_lt_zero j hj).elim) (by omega)
  rw [hprod, map_add, hEG m hm, add_zero, hPG, map_add, hQ10 m hm, add_zero,
    PowerSeries.coeff_one]

lemma coeff_eq_zero_of_mul_eq_zero_of_lt {f d : PowerSeries R} {N : ℕ}
    (hf : PowerSeries.constantCoeff f = 1)
    (hd : ∀ i < N, PowerSeries.coeff i (f * d) = 0) :
    ∀ i < N, PowerSeries.coeff i d = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hprod := hd i hi
    rw [PowerSeries.coeff_mul] at hprod
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
      (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b d) p.1 p.2) = 0 at hprod
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b d) i] at hprod
    rw [Finset.sum_range_succ'] at hprod
    have htail : (∑ k ∈ Finset.range i,
        PowerSeries.coeff (k + 1) f * PowerSeries.coeff (i - (k + 1)) d) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : k < i := Finset.mem_range.mp hk
      have hlt : i - (k + 1) < i := by omega
      rw [ih (i - (k + 1)) hlt (by omega), mul_zero]
    rw [htail, zero_add] at hprod
    have hf0 : PowerSeries.coeff 0 f = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact hf
    rw [hf0, one_mul] at hprod
    exact hprod

lemma omegaSeries_coeff_eq_omegaApprox (A B : R) {m : ℕ} (hm : m < 10) :
    PowerSeries.coeff m (omegaSeries A B) = PowerSeries.coeff m (omegaApprox A B) := by
  let d : PowerSeries R := omegaApprox A B - omegaSeries A B
  have hd : ∀ i < 10, PowerSeries.coeff i (omegaDenom A B * d) = 0 := by
    intro i hi
    rw [show omegaDenom A B * d =
      omegaDenom A B * omegaApprox A B - omegaDenom A B * omegaSeries A B by
      dsimp [d]; ring]
    rw [map_sub, omegaDenom_mul_omegaApprox_coeff_lt_ten A B hi, omegaDenom_mul_omegaSeries,
      PowerSeries.coeff_one]
    split_ifs <;> simp
  have hdz : PowerSeries.coeff m d = 0 :=
    coeff_eq_zero_of_mul_eq_zero_of_lt (omegaDenom_constantCoeff A B) hd m hm
  rw [map_sub] at hdz
  exact (sub_eq_zero.mp hdz).symm

lemma omegaSeries_coeff_of_lt_ten (A B : R) {n : ℕ} (hn : n < 10) :
    PowerSeries.coeff n (omegaSeries A B) =
      (if n = 0 then 1 else 0) + (if n = 4 then 2 * A else 0) +
        (if n = 6 then 3 * B else 0) + (if n = 8 then 6 * A ^ 2 else 0) := by
  rw [omegaSeries_coeff_eq_omegaApprox A B hn, coeff_omegaApprox]

lemma omegaSeries_coeff_0 (A B : R) : PowerSeries.coeff 0 (omegaSeries A B) = 1 := by
  rw [omegaSeries_coeff_of_lt_ten A B (by norm_num : 0 < 10)]
  norm_num

end OmegaCoeff

section FormalLogCoeffs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

lemma formalLog_coeff_0 (A B : R) : PowerSeries.coeff 0 (formalLog A B) = 0 := by
  rw [formalLog, coeff_zero_integratePS]

lemma formalLog_coeff_1 (A B : R) : PowerSeries.coeff 1 (formalLog A B) = 1 := by
  rw [formalLog, show (1 : ℕ) = 0 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_0]
  norm_num

lemma formalLog_coeff_2 (A B : R) : PowerSeries.coeff 2 (formalLog A B) = 0 := by
  rw [formalLog, show (2 : ℕ) = 1 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 1 < 10)]
  norm_num

lemma formalLog_coeff_3 (A B : R) : PowerSeries.coeff 3 (formalLog A B) = 0 := by
  rw [formalLog, show (3 : ℕ) = 2 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 2 < 10)]
  norm_num

lemma formalLog_coeff_4 (A B : R) : PowerSeries.coeff 4 (formalLog A B) = 0 := by
  rw [formalLog, show (4 : ℕ) = 3 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 3 < 10)]
  norm_num

lemma formalLog_coeff_5 (A B : R) :
    PowerSeries.coeff 5 (formalLog A B) = algebraMap ℚ R (2 / 5) * A := by
  rw [formalLog, show (5 : ℕ) = 4 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 4 < 10)]
  norm_num
  rw [show (2 : R) = algebraMap ℚ R (2 : ℚ) from (map_natCast (algebraMap ℚ R) 2).symm, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

lemma formalLog_coeff_6 (A B : R) : PowerSeries.coeff 6 (formalLog A B) = 0 := by
  rw [formalLog, show (6 : ℕ) = 5 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 5 < 10)]
  norm_num

lemma formalLog_coeff_7 (A B : R) :
    PowerSeries.coeff 7 (formalLog A B) = algebraMap ℚ R (3 / 7) * B := by
  rw [formalLog, show (7 : ℕ) = 6 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 6 < 10)]
  norm_num
  rw [show (3 : R) = algebraMap ℚ R (3 : ℚ) from (map_natCast (algebraMap ℚ R) 3).symm, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

lemma formalLog_coeff_8 (A B : R) : PowerSeries.coeff 8 (formalLog A B) = 0 := by
  rw [formalLog, show (8 : ℕ) = 7 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 7 < 10)]
  norm_num

lemma formalLog_coeff_9 (A B : R) :
    PowerSeries.coeff 9 (formalLog A B) = algebraMap ℚ R (2 / 3) * A ^ 2 := by
  rw [formalLog, show (9 : ℕ) = 8 + 1 by norm_num, coeff_succ_integratePS,
    omegaSeries_coeff_of_lt_ten A B (by norm_num : 8 < 10)]
  norm_num
  rw [show (6 : R) = algebraMap ℚ R (6 : ℚ) from (map_natCast (algebraMap ℚ R) 6).symm, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

theorem formalLog_coeffs (A B : R) :
    PowerSeries.coeff 0 (formalLog A B) = 0 ∧
      PowerSeries.coeff 1 (formalLog A B) = 1 ∧
      PowerSeries.coeff 2 (formalLog A B) = 0 ∧
      PowerSeries.coeff 3 (formalLog A B) = 0 ∧
      PowerSeries.coeff 4 (formalLog A B) = 0 ∧
      PowerSeries.coeff 5 (formalLog A B) = algebraMap ℚ R (2 / 5) * A ∧
      PowerSeries.coeff 6 (formalLog A B) = 0 ∧
      PowerSeries.coeff 7 (formalLog A B) = algebraMap ℚ R (3 / 7) * B ∧
      PowerSeries.coeff 8 (formalLog A B) = 0 ∧
      PowerSeries.coeff 9 (formalLog A B) = algebraMap ℚ R (2 / 3) * A ^ 2 :=
  ⟨formalLog_coeff_0 A B, formalLog_coeff_1 A B, formalLog_coeff_2 A B,
    formalLog_coeff_3 A B, formalLog_coeff_4 A B, formalLog_coeff_5 A B,
    formalLog_coeff_6 A B, formalLog_coeff_7 A B, formalLog_coeff_8 A B,
    formalLog_coeff_9 A B⟩

end FormalLogCoeffs

/-! ## Part 3A. Compositional inverse `formalExpT` and its low-degree coefficients -/

section FormalExpT

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Coefficient `2/5 * A` of `t^5` in the formal logarithm. -/
def c5 (A : R) : R := algebraMap ℚ R (2 / 5) * A

/-- Coefficient `3/7 * B` of `t^7` in the formal logarithm. -/
def c7 (B : R) : R := algebraMap ℚ R (3 / 7) * B

/-- Coefficient `2/3 * A^2` of `t^9` in the formal logarithm. -/
def c9 (A : R) : R := algebraMap ℚ R (2 / 3) * A ^ 2

/-- Truncation of `formalLog` through degree `9`. -/
noncomputable def formalLogPoly (A B : R) : PowerSeries R :=
  PowerSeries.X + PowerSeries.C (c5 A) * PowerSeries.X ^ 5 +
    PowerSeries.C (c7 B) * PowerSeries.X ^ 7 +
    PowerSeries.C (c9 A) * PowerSeries.X ^ 9

/-- Compositional inverse of `formalLog`, `t(z)`. -/
noncomputable def formalExpT (A B : R) : PowerSeries R :=
  PowerSeries.substInvOfIsUnit (formalLog A B) (by
    rw [formalLog_coeff_1]
    exact isUnit_one)

lemma formalExpT_constantCoeff (A B : R) :
    (formalExpT A B).constantCoeff = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit (formalLog A B) (by
    rw [formalLog_coeff_1]
    exact isUnit_one)

lemma formalLog_subst_formalExpT (A B : R) :
    (formalLog A B).subst (formalExpT A B) = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_right (formalLog A B) (formalLog_constantCoeff A B) (by
    rw [formalLog_coeff_1]
    exact isUnit_one)

lemma formalExpT_subst_formalLog (A B : R) :
    (formalExpT A B).subst (formalLog A B) = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_left (formalLog A B) (formalLog_constantCoeff A B) (by
    rw [formalLog_coeff_1]
    exact isUnit_one)

lemma formalLog_sub_X_support (A B : R) :
    ∀ i < 5, PowerSeries.coeff i (formalLog A B - (PowerSeries.X : PowerSeries R)) = 0 := by
  intro i hi
  simp only [map_sub, PowerSeries.coeff_X]
  interval_cases i <;>
    simp [formalLog_coeff_0, formalLog_coeff_1, formalLog_coeff_2,
      formalLog_coeff_3, formalLog_coeff_4]

lemma formalExpT_decomp (A B : R) :
    formalExpT A B +
      (formalLog A B - (PowerSeries.X : PowerSeries R)).subst (formalExpT A B) =
        (PowerSeries.X : PowerSeries R) := by
  have ht : PowerSeries.HasSubst (formalExpT A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (formalExpT_constantCoeff A B)
  have hst : (PowerSeries.X : PowerSeries R).subst (formalExpT A B) = formalExpT A B :=
    PowerSeries.subst_X ht
  have hdecomp : formalLog A B =
      (PowerSeries.X : PowerSeries R) + (formalLog A B - (PowerSeries.X : PowerSeries R)) := by
    ring
  calc formalExpT A B + (formalLog A B - (PowerSeries.X : PowerSeries R)).subst (formalExpT A B)
      = (PowerSeries.X : PowerSeries R).subst (formalExpT A B) +
          (formalLog A B - (PowerSeries.X : PowerSeries R)).subst (formalExpT A B) := by rw [hst]
    _ = ((PowerSeries.X : PowerSeries R) +
          (formalLog A B - (PowerSeries.X : PowerSeries R))).subst (formalExpT A B) := by
          rw [PowerSeries.subst_add ht, hst]
    _ = (formalLog A B).subst (formalExpT A B) := by rw [← hdecomp]
    _ = PowerSeries.X := formalLog_subst_formalExpT A B

lemma formalExpT_coeff_lt_five (A B : R) {i : ℕ} (hi : i < 5) :
    PowerSeries.coeff i (formalExpT A B) = if i = 1 then 1 else 0 := by
  have hD : PowerSeries.coeff i
      ((formalLog A B - PowerSeries.X).subst (formalExpT A B)) = 0 :=
    coeff_subst_eq_zero_of_lt_of_coeff_eq_zero (f := formalLog A B - PowerSeries.X)
      (g := formalExpT A B) (k := 5) (formalLog_sub_X_support A B)
      (formalExpT_constantCoeff A B) i hi
  have h := congrArg (PowerSeries.coeff i) (formalExpT_decomp A B)
  rw [map_add, hD, add_zero, PowerSeries.coeff_X] at h
  exact h

lemma formalExpT_coeff_0 (A B : R) : PowerSeries.coeff 0 (formalExpT A B) = 0 := by
  simpa using formalExpT_coeff_lt_five A B (i := 0) (by norm_num)

lemma formalExpT_coeff_1 (A B : R) : PowerSeries.coeff 1 (formalExpT A B) = 1 := by
  simpa using formalExpT_coeff_lt_five A B (i := 1) (by norm_num)

lemma formalExpT_coeff_2 (A B : R) : PowerSeries.coeff 2 (formalExpT A B) = 0 := by
  simpa using formalExpT_coeff_lt_five A B (i := 2) (by norm_num)

lemma formalExpT_coeff_3 (A B : R) : PowerSeries.coeff 3 (formalExpT A B) = 0 := by
  simpa using formalExpT_coeff_lt_five A B (i := 3) (by norm_num)

lemma formalExpT_coeff_4 (A B : R) : PowerSeries.coeff 4 (formalExpT A B) = 0 := by
  simpa using formalExpT_coeff_lt_five A B (i := 4) (by norm_num)

lemma formalLog_sub_formalLogPoly_support (A B : R) :
    ∀ i < 10, PowerSeries.coeff i (formalLog A B - formalLogPoly A B) = 0 := by
  intro i hi
  dsimp [formalLogPoly, c5, c7, c9]
  simp only [map_sub, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  interval_cases i <;>
    simp [formalLog_coeff_0, formalLog_coeff_1, formalLog_coeff_2,
      formalLog_coeff_3, formalLog_coeff_4, formalLog_coeff_5,
      formalLog_coeff_6, formalLog_coeff_7, formalLog_coeff_8,
      formalLog_coeff_9]

lemma formalLogPoly_subst_formalExpT (A B : R) :
    (formalLogPoly A B).subst (formalExpT A B) =
      formalExpT A B + PowerSeries.C (c5 A) * (formalExpT A B) ^ 5 +
        PowerSeries.C (c7 B) * (formalExpT A B) ^ 7 +
        PowerSeries.C (c9 A) * (formalExpT A B) ^ 9 := by
  have ht : PowerSeries.HasSubst (formalExpT A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (formalExpT_constantCoeff A B)
  dsimp [formalLogPoly]
  simp only [PowerSeries.subst_add ht, PowerSeries.subst_mul ht, PowerSeries.subst_pow ht,
    PowerSeries.subst_X ht, PowerSeries.subst_C]
  rfl

lemma formalExpT_poly_decomp (A B : R) :
    formalExpT A B + PowerSeries.C (c5 A) * (formalExpT A B) ^ 5 +
      PowerSeries.C (c7 B) * (formalExpT A B) ^ 7 +
      PowerSeries.C (c9 A) * (formalExpT A B) ^ 9 +
      (formalLog A B - formalLogPoly A B).subst (formalExpT A B) = PowerSeries.X := by
  have ht : PowerSeries.HasSubst (formalExpT A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (formalExpT_constantCoeff A B)
  have h := formalLog_subst_formalExpT A B
  have hdecomp : formalLog A B = formalLogPoly A B + (formalLog A B - formalLogPoly A B) := by
    ring
  rw [hdecomp, PowerSeries.subst_add ht, formalLogPoly_subst_formalExpT] at h
  exact h

lemma formalExpT_poly_coeff_eq (A B : R) {n : ℕ} (hn : n < 10) :
    PowerSeries.coeff n (formalExpT A B) +
      c5 A * PowerSeries.coeff n ((formalExpT A B) ^ 5) +
      c7 B * PowerSeries.coeff n ((formalExpT A B) ^ 7) +
      c9 A * PowerSeries.coeff n ((formalExpT A B) ^ 9) =
      if n = 1 then 1 else 0 := by
  have hL : PowerSeries.coeff n
      ((formalLog A B - formalLogPoly A B).subst (formalExpT A B)) = 0 :=
    coeff_subst_eq_zero_of_lt_of_coeff_eq_zero (f := formalLog A B - formalLogPoly A B)
      (g := formalExpT A B) (k := 10) (formalLog_sub_formalLogPoly_support A B)
      (formalExpT_constantCoeff A B) n hn
  have h := congrArg (PowerSeries.coeff n) (formalExpT_poly_decomp A B)
  simp only [map_add, PowerSeries.coeff_C_mul, hL, add_zero] at h
  rw [PowerSeries.coeff_X] at h
  exact h

/-! ### Auxiliary power series `uT` and coercions by powers of `X` -/

noncomputable def divX (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) f)

noncomputable def uT (A B : R) : PowerSeries R := divX (formalExpT A B)

lemma coeff_divX_formalExpT (A B : R) (n : ℕ) :
    PowerSeries.coeff n (uT A B) = PowerSeries.coeff (n + 1) (formalExpT A B) := by
  rw [uT, divX, PowerSeries.coeff_mk]

lemma formalExpT_eq_X_mul_uT (A B : R) :
    formalExpT A B = PowerSeries.X * uT A B := by
  have h := eq_X_pow_mul_mk_of_coeff_lt_zero (f := formalExpT A B) (k := 1) (fun i hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    exact formalExpT_coeff_0 A B)
  simpa [uT, divX, pow_one] using h

omit [Algebra ℚ R] in
lemma coeff_X_pow_eq_zero_of_lt (k : ℕ) :
    ∀ i < k, PowerSeries.coeff i (PowerSeries.X ^ k : PowerSeries R) = 0 := by
  intro i hi
  rw [PowerSeries.coeff_X_pow]
  simp only [show i ≠ k by omega, ↓reduceIte]

omit [Algebra ℚ R] in
lemma coeff_X_pow_mul_of_le {f : PowerSeries R} {k n : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) = PowerSeries.coeff (n - k) f := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [hk, ↓reduceIte]

lemma uT_coeff_0 (A B : R) : PowerSeries.coeff 0 (uT A B) = 1 := by
  rw [coeff_divX_formalExpT, zero_add, formalExpT_coeff_1]

lemma uT_coeff_1 (A B : R) : PowerSeries.coeff 1 (uT A B) = 0 := by
  rw [coeff_divX_formalExpT, show 1 + 1 = 2 by norm_num, formalExpT_coeff_2]

lemma uT_coeff_2 (A B : R) : PowerSeries.coeff 2 (uT A B) = 0 := by
  rw [coeff_divX_formalExpT, show 2 + 1 = 3 by norm_num, formalExpT_coeff_3]

lemma uT_coeff_3 (A B : R) : PowerSeries.coeff 3 (uT A B) = 0 := by
  rw [coeff_divX_formalExpT, show 3 + 1 = 4 by norm_num, formalExpT_coeff_4]

lemma uT_coeff_4 (A B : R) :
    PowerSeries.coeff 4 (uT A B) = PowerSeries.coeff 5 (formalExpT A B) := by
  rw [coeff_divX_formalExpT]

noncomputable def hT (A B : R) : PowerSeries R := uT A B - 1

lemma hT_coeff_lt_four (A B : R) : ∀ i < 4, PowerSeries.coeff i (hT A B) = 0 := by
  intro i hi
  dsimp [hT]
  rw [map_sub, PowerSeries.coeff_one]
  interval_cases i
  · rw [uT_coeff_0]; norm_num
  · rw [uT_coeff_1]; norm_num
  · rw [uT_coeff_2]; norm_num
  · rw [uT_coeff_3]; norm_num

lemma hT_coeff_4 (A B : R) :
    PowerSeries.coeff 4 (hT A B) = PowerSeries.coeff 5 (formalExpT A B) := by
  dsimp [hT]
  rw [map_sub, uT_coeff_4, PowerSeries.coeff_one]
  norm_num

lemma hT_constantCoeff (A B : R) :
    PowerSeries.constantCoeff (hT A B) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact hT_coeff_lt_four A B 0 (by norm_num)

lemma coeff_hT_sq_lt_eight (A B : R) :
    ∀ i < 8, PowerSeries.coeff i ((hT A B) ^ 2) = 0 := by
  intro i hi
  rw [show (hT A B) ^ 2 = hT A B * hT A B by ring]
  exact coeff_mul_eq_zero_of_support (a := hT A B) (b := hT A B) (s := 4) (t := 4)
    (m := i) (hT_coeff_lt_four A B) (hT_coeff_lt_four A B) hi

lemma coeff_hT_sq_eight (A B : R) :
    PowerSeries.coeff 8 ((hT A B) ^ 2) = (PowerSeries.coeff 4 (hT A B)) ^ 2 := by
  rw [show (hT A B) ^ 2 = hT A B * hT A B by ring, PowerSeries.coeff_mul]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 8,
      (fun i j => PowerSeries.coeff i (hT A B) * PowerSeries.coeff j (hT A B)) p.1 p.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (hT A B) * PowerSeries.coeff j (hT A B)) 8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  simp only [hT_constantCoeff A B, hT_coeff_lt_four A B 1 (by norm_num),
    hT_coeff_lt_four A B 2 (by norm_num), hT_coeff_lt_four A B 3 (by norm_num)]
  norm_num
  ring

lemma coeff_hT_cube_lt_twelve (A B : R) :
    ∀ i < 12, PowerSeries.coeff i ((hT A B) ^ 3) = 0 := by
  intro i hi
  rw [show (hT A B) ^ 3 = hT A B * (hT A B) ^ 2 by ring]
  exact coeff_mul_eq_zero_of_support (a := hT A B) (b := (hT A B) ^ 2) (s := 4) (t := 8)
    (m := i) (hT_coeff_lt_four A B) (coeff_hT_sq_lt_eight A B) hi

omit [Algebra ℚ R] in
lemma natCast_powerSeries_eq_C (n : ℕ) :
    (n : PowerSeries R) = PowerSeries.C (n : R) :=
  (map_natCast (PowerSeries.C (R := R)) n).symm

lemma uT_constantCoeff (A B : R) :
    PowerSeries.constantCoeff (uT A B) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact uT_coeff_0 A B

lemma coeff_formalExpT_pow_five_lt_ten (A B : R) {n : ℕ} (hn : n < 10) :
    PowerSeries.coeff n ((formalExpT A B) ^ 5) =
      if n = 5 then 1 else if n = 9 then 5 * PowerSeries.coeff 5 (formalExpT A B) else 0 := by
  have hpow : (formalExpT A B) ^ 5 = PowerSeries.X ^ 5 * (uT A B) ^ 5 := by
    rw [formalExpT_eq_X_mul_uT, mul_pow]
  rw [hpow]
  by_cases h5 : n < 5
  · rw [coeff_X_pow_mul_eq_zero_of_lt (f := (uT A B) ^ 5) (k := 5) (s := 0) (m := n)
      (fun j hj => (Nat.not_lt_zero j hj).elim) (by omega)]
    have hn5 : n ≠ 5 := by omega
    have hn9 : n ≠ 9 := by omega
    simp only [hn5, hn9, ↓reduceIte]
  · have hle : 5 ≤ n := by omega
    rw [coeff_X_pow_mul_of_le hle]
    let h := hT A B
    have hu : uT A B = 1 + h := by dsimp [h, hT]; ring
    have hexp : (uT A B) ^ 5 = 1 + 5 * h + h ^ 2 * (10 + 10 * h + 5 * h ^ 2 + h ^ 3) := by
      rw [hu]
      ring
    have hQ : ∀ i < 5, PowerSeries.coeff i
        (h ^ 2 * (10 + 10 * h + 5 * h ^ 2 + h ^ 3)) = 0 := by
      intro i hi
      exact coeff_mul_right_eq_zero_of_support (a := h ^ 2) (b := _) (s := 8) (m := i)
        (coeff_hT_sq_lt_eight A B) (by omega)
    rw [hexp, map_add, map_add, hQ (n - 5) (by omega), add_zero, PowerSeries.coeff_one]
    have h5C : (5 : PowerSeries R) = PowerSeries.C (5 : R) :=
      (map_ofNat (PowerSeries.C (R := R)) 5).symm
    rw [h5C]
    rw [PowerSeries.coeff_C_mul]
    dsimp [h]
    interval_cases n
    · change (if (0 : ℕ) = 0 then 1 else 0) +
          (5 : R) * PowerSeries.coeff 0 (hT A B) = 1
      rw [hT_coeff_lt_four A B 0 (by norm_num)]
      norm_num
    · change (if (1 : ℕ) = 0 then 1 else 0) +
          (5 : R) * PowerSeries.coeff 1 (hT A B) = 0
      rw [hT_coeff_lt_four A B 1 (by norm_num)]
      norm_num
    · change (if (2 : ℕ) = 0 then 1 else 0) +
          (5 : R) * PowerSeries.coeff 2 (hT A B) = 0
      rw [hT_coeff_lt_four A B 2 (by norm_num)]
      norm_num
    · change (if (3 : ℕ) = 0 then 1 else 0) +
          (5 : R) * PowerSeries.coeff 3 (hT A B) = 0
      rw [hT_coeff_lt_four A B 3 (by norm_num)]
      norm_num
    · change (if (4 : ℕ) = 0 then 1 else 0) +
          (5 : R) * PowerSeries.coeff 4 (hT A B) =
          5 * PowerSeries.coeff 5 (formalExpT A B)
      rw [hT_coeff_4 A B]
      norm_num

lemma coeff_formalExpT_pow_seven_lt_ten (A B : R) {n : ℕ} (hn : n < 10) :
    PowerSeries.coeff n ((formalExpT A B) ^ 7) = if n = 7 then 1 else 0 := by
  have hpow : (formalExpT A B) ^ 7 = PowerSeries.X ^ 7 * (uT A B) ^ 7 := by
    rw [formalExpT_eq_X_mul_uT, mul_pow]
  rw [hpow]
  by_cases h7 : n < 7
  · rw [coeff_X_pow_mul_eq_zero_of_lt (f := (uT A B) ^ 7) (k := 7) (s := 0) (m := n)
      (fun j hj => (Nat.not_lt_zero j hj).elim) (by omega)]
    have hn7 : n ≠ 7 := by omega
    simp only [hn7, ↓reduceIte]
  · have hle : 7 ≤ n := by omega
    rw [coeff_X_pow_mul_of_le hle]
    let h := hT A B
    have hu : uT A B = 1 + h := by dsimp [h, hT]; ring
    have hexp : (uT A B) ^ 7 =
        1 + 7 * h + h ^ 2 * (21 + 35 * h + 35 * h ^ 2 + 21 * h ^ 3 + 7 * h ^ 4 + h ^ 5) := by
      rw [hu]
      ring
    have hQ : ∀ i < 3, PowerSeries.coeff i
        (h ^ 2 * (21 + 35 * h + 35 * h ^ 2 + 21 * h ^ 3 + 7 * h ^ 4 + h ^ 5)) = 0 := by
      intro i hi
      exact coeff_mul_right_eq_zero_of_support (a := h ^ 2) (b := _) (s := 8) (m := i)
        (coeff_hT_sq_lt_eight A B) (by omega)
    rw [hexp, map_add, map_add, hQ (n - 7) (by omega), add_zero, PowerSeries.coeff_one]
    have h7C : (7 : PowerSeries R) = PowerSeries.C (7 : R) :=
      (map_ofNat (PowerSeries.C (R := R)) 7).symm
    rw [h7C]
    rw [PowerSeries.coeff_C_mul]
    dsimp [h]
    interval_cases n
    · change (if (0 : ℕ) = 0 then 1 else 0) +
          (7 : R) * PowerSeries.coeff 0 (hT A B) = 1
      rw [hT_coeff_lt_four A B 0 (by norm_num)]
      norm_num
    · change (if (1 : ℕ) = 0 then 1 else 0) +
          (7 : R) * PowerSeries.coeff 1 (hT A B) = 0
      rw [hT_coeff_lt_four A B 1 (by norm_num)]
      norm_num
    · change (if (2 : ℕ) = 0 then 1 else 0) +
          (7 : R) * PowerSeries.coeff 2 (hT A B) = 0
      rw [hT_coeff_lt_four A B 2 (by norm_num)]
      norm_num

lemma coeff_formalExpT_pow_nine_lt_ten (A B : R) {n : ℕ} (hn : n < 10) :
    PowerSeries.coeff n ((formalExpT A B) ^ 9) = if n = 9 then 1 else 0 := by
  have hpow : (formalExpT A B) ^ 9 = PowerSeries.X ^ 9 * (uT A B) ^ 9 := by
    rw [formalExpT_eq_X_mul_uT, mul_pow]
  rw [hpow]
  by_cases h9 : n < 9
  · rw [coeff_X_pow_mul_eq_zero_of_lt (f := (uT A B) ^ 9) (k := 9) (s := 0) (m := n)
      (fun j hj => (Nat.not_lt_zero j hj).elim) (by omega)]
    have hn9 : n ≠ 9 := by omega
    simp only [hn9, ↓reduceIte]
  · have hle : 9 ≤ n := by omega
    rw [coeff_X_pow_mul_of_le hle]
    have hn9 : n = 9 := by omega
    subst hn9
    rw [show 9 - 9 = 0 by norm_num, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      uT_constantCoeff]
    norm_num

lemma formalExpT_coeff_5 (A B : R) :
    PowerSeries.coeff 5 (formalExpT A B) = -c5 A := by
  have h := formalExpT_poly_coeff_eq A B (n := 5) (by norm_num)
  rw [coeff_formalExpT_pow_five_lt_ten A B (by norm_num : 5 < 10),
    coeff_formalExpT_pow_seven_lt_ten A B (by norm_num : 5 < 10),
    coeff_formalExpT_pow_nine_lt_ten A B (by norm_num : 5 < 10)] at h
  norm_num at h
  exact eq_neg_of_add_eq_zero_left h

lemma formalExpT_coeff_6 (A B : R) :
    PowerSeries.coeff 6 (formalExpT A B) = 0 := by
  have h := formalExpT_poly_coeff_eq A B (n := 6) (by norm_num)
  rw [coeff_formalExpT_pow_five_lt_ten A B (by norm_num : 6 < 10),
    coeff_formalExpT_pow_seven_lt_ten A B (by norm_num : 6 < 10),
    coeff_formalExpT_pow_nine_lt_ten A B (by norm_num : 6 < 10)] at h
  norm_num at h
  exact h

lemma formalExpT_coeff_7 (A B : R) :
    PowerSeries.coeff 7 (formalExpT A B) = -c7 B := by
  have h := formalExpT_poly_coeff_eq A B (n := 7) (by norm_num)
  rw [coeff_formalExpT_pow_five_lt_ten A B (by norm_num : 7 < 10),
    coeff_formalExpT_pow_seven_lt_ten A B (by norm_num : 7 < 10),
    coeff_formalExpT_pow_nine_lt_ten A B (by norm_num : 7 < 10)] at h
  norm_num at h
  exact eq_neg_of_add_eq_zero_left h

lemma formalExpT_coeff_8 (A B : R) :
    PowerSeries.coeff 8 (formalExpT A B) = 0 := by
  have h := formalExpT_poly_coeff_eq A B (n := 8) (by norm_num)
  rw [coeff_formalExpT_pow_five_lt_ten A B (by norm_num : 8 < 10),
    coeff_formalExpT_pow_seven_lt_ten A B (by norm_num : 8 < 10),
    coeff_formalExpT_pow_nine_lt_ten A B (by norm_num : 8 < 10)] at h
  norm_num at h
  exact h

lemma formalExpT_coeff_9 (A B : R) :
    PowerSeries.coeff 9 (formalExpT A B) = algebraMap ℚ R (2 / 15) * A ^ 2 := by
  have h := formalExpT_poly_coeff_eq A B (n := 9) (by norm_num)
  rw [coeff_formalExpT_pow_five_lt_ten A B (by norm_num : 9 < 10),
    coeff_formalExpT_pow_seven_lt_ten A B (by norm_num : 9 < 10),
    coeff_formalExpT_pow_nine_lt_ten A B (by norm_num : 9 < 10),
    formalExpT_coeff_5] at h
  norm_num at h
  -- now h has t9 + c5 * (5 * (-c5 A)) + c9 A = 0
  have h9 : PowerSeries.coeff 9 (formalExpT A B) = 5 * (c5 A) ^ 2 - c9 A := by
    have : PowerSeries.coeff 9 (formalExpT A B) + c5 A * (5 * -c5 A) + c9 A = 0 := by
      simpa using h
    linear_combination (norm := ring) this
  rw [h9]
  dsimp [c5, c9]
  have hsq : (algebraMap ℚ R (2 / 5) * A) ^ 2 =
      algebraMap ℚ R ((2 / 5 : ℚ) ^ 2) * A ^ 2 := by
    calc (algebraMap ℚ R (2 / 5) * A) ^ 2
        = (algebraMap ℚ R (2 / 5) * algebraMap ℚ R (2 / 5)) * (A * A) := by ring
      _ = algebraMap ℚ R ((2 / 5 : ℚ) * (2 / 5)) * A ^ 2 := by
          rw [← map_mul]
          ring
      _ = algebraMap ℚ R ((2 / 5 : ℚ) ^ 2) * A ^ 2 := by
          rw [show (2 / 5 : ℚ) * (2 / 5) = (2 / 5 : ℚ) ^ 2 by ring]
  rw [hsq]
  have hrat : (5 : R) * algebraMap ℚ R ((2 / 5 : ℚ) ^ 2) - algebraMap ℚ R (2 / 3) =
      algebraMap ℚ R (2 / 15) := by
    rw [show (5 : R) = algebraMap ℚ R (5 : ℚ) from (map_natCast (algebraMap ℚ R) 5).symm]
    rw [← map_mul, ← map_sub]
    congr 1
    norm_num
  calc (5 : R) * (algebraMap ℚ R ((2 / 5 : ℚ) ^ 2) * A ^ 2) -
        algebraMap ℚ R (2 / 3) * A ^ 2
      = ((5 : R) * algebraMap ℚ R ((2 / 5 : ℚ) ^ 2) - algebraMap ℚ R (2 / 3)) * A ^ 2 := by ring
    _ = algebraMap ℚ R (2 / 15) * A ^ 2 := by rw [hrat]

end FormalExpT

/-! ## Part 3B. Substitution of `wSeries` in `formalExpT` and coefficients of `u_w` -/

section WSub

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def t5 (A : R) : R := algebraMap ℚ R (-2 / 5) * A
def t7 (B : R) : R := algebraMap ℚ R (-3 / 7) * B
def t9 (A : R) : R := algebraMap ℚ R (2 / 15) * A ^ 2

lemma formalExpT_coeff_5_eq_t5 (A B : R) :
    PowerSeries.coeff 5 (formalExpT A B) = t5 A := by
  rw [formalExpT_coeff_5]
  dsimp [t5, c5]
  have h : algebraMap ℚ R (-2 / 5) = -algebraMap ℚ R (2 / 5) := by
    rw [show (-2 / 5 : ℚ) = -(2 / 5) by norm_num, map_neg]
  rw [h]
  ring

lemma formalExpT_coeff_7_eq_t7 (A B : R) :
    PowerSeries.coeff 7 (formalExpT A B) = t7 B := by
  rw [formalExpT_coeff_7]
  dsimp [t7, c7]
  have h : algebraMap ℚ R (-3 / 7) = -algebraMap ℚ R (3 / 7) := by
    rw [show (-3 / 7 : ℚ) = -(3 / 7) by norm_num, map_neg]
  rw [h]
  ring

lemma formalExpT_coeff_9_eq_t9 (A B : R) :
    PowerSeries.coeff 9 (formalExpT A B) = t9 A := by
  rw [formalExpT_coeff_9]
  dsimp [t9]

noncomputable def tPoly (A B : R) : PowerSeries R :=
  PowerSeries.X + PowerSeries.C (t5 A) * PowerSeries.X ^ 5 +
    PowerSeries.C (t7 B) * PowerSeries.X ^ 7 +
    PowerSeries.C (t9 A) * PowerSeries.X ^ 9

lemma formalExpT_sub_tPoly_support (A B : R) :
    ∀ i < 10, PowerSeries.coeff i (formalExpT A B - tPoly A B) = 0 := by
  intro i hi
  dsimp [tPoly]
  simp only [map_sub, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  interval_cases i <;>
    simp [formalExpT_coeff_0, formalExpT_coeff_1, formalExpT_coeff_2,
      formalExpT_coeff_3, formalExpT_coeff_4, formalExpT_coeff_5_eq_t5,
      formalExpT_coeff_6, formalExpT_coeff_7_eq_t7, formalExpT_coeff_8,
      formalExpT_coeff_9_eq_t9]

lemma tPoly_constantCoeff (A B : R) :
    PowerSeries.constantCoeff (tPoly A B) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  dsimp [tPoly]
  simp only [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  norm_num

omit [Algebra ℚ R] in
lemma coeff_pow_sub_pow_eq_zero_of_lt {x y : PowerSeries R} {s : ℕ}
    (hxy : ∀ i < s, PowerSeries.coeff i (x - y) = 0)
    (hx0 : PowerSeries.constantCoeff x = 0)
    (hy0 : PowerSeries.constantCoeff y = 0) :
    ∀ k : ℕ, ∀ i < s + (k - 1), PowerSeries.coeff i (x ^ k - y ^ k) = 0 := by
  intro k
  induction k with
  | zero =>
      intro i hi
      simp only [pow_zero, sub_self, map_zero]
  | succ k ih =>
      intro i hi
      by_cases hk : k = 0
      · subst hk
        simpa using hxy i (by simpa using hi)
      · have hk1 : 1 ≤ k := by omega
        have hid : x ^ (k + 1) - y ^ (k + 1) =
            x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
        have hx_supp : ∀ j < 1, PowerSeries.coeff j x = 0 := by
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          exact hx0
        have hy_pow : ∀ j < k, PowerSeries.coeff j (y ^ k) = 0 := by
          apply coeff_pow_eq_zero_of_lt
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          exact hy0
        have h1 : PowerSeries.coeff i (x * (x ^ k - y ^ k)) = 0 := by
          exact coeff_mul_eq_zero_of_support (a := x) (b := x ^ k - y ^ k) (s := 1)
            (t := s + (k - 1)) (m := i) hx_supp (ih) (by omega)
        have h2 : PowerSeries.coeff i ((x - y) * y ^ k) = 0 := by
          exact coeff_mul_eq_zero_of_support (a := x - y) (b := y ^ k) (s := s)
            (t := k) (m := i) hxy hy_pow (by omega)
        rw [hid, map_add, h1, h2, add_zero]

noncomputable def wSeriesPoly (A B : R) : PowerSeries R :=
  PowerSeries.X ^ 3 + PowerSeries.C A * PowerSeries.X ^ 7 +
    PowerSeries.C B * PowerSeries.X ^ 9 +
    PowerSeries.C (2 * A ^ 2) * PowerSeries.X ^ 11

omit [Algebra ℚ R] in
lemma wSeries_sub_wSeriesPoly_support (A B : R) :
    ∀ i < 12, PowerSeries.coeff i (wSeries A B - wSeriesPoly A B) = 0 := by
  intro i hi
  dsimp [wSeriesPoly]
  simp only [map_sub, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
  interval_cases i <;>
    simp [wSeries_coeff_0, wSeries_coeff_1, wSeries_coeff_2, wSeries_coeff_3,
      wSeries_coeff_4, wSeries_coeff_5, wSeries_coeff_6, wSeries_coeff_7,
      wSeries_coeff_8, wSeries_coeff_9, wSeries_coeff_10, wSeries_coeff_11]

omit [Algebra ℚ R] in
lemma wSeriesPoly_subst_eq (A B : R) (f : PowerSeries R) (hf : PowerSeries.HasSubst f) :
    (wSeriesPoly A B).subst f =
      f ^ 3 + PowerSeries.C A * f ^ 7 + PowerSeries.C B * f ^ 9 +
        PowerSeries.C (2 * A ^ 2) * f ^ 11 := by
  dsimp [wSeriesPoly]
  simp only [PowerSeries.subst_add hf, PowerSeries.subst_mul hf, PowerSeries.subst_pow hf,
    PowerSeries.subst_X hf, PowerSeries.subst_C]
  rfl

lemma wSeriesPoly_subst_subst_support (A B : R) :
    ∀ i < 12, PowerSeries.coeff i ((wSeriesPoly A B).subst (formalExpT A B) -
      (wSeriesPoly A B).subst (tPoly A B)) = 0 := by
  have ht : PowerSeries.HasSubst (formalExpT A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (formalExpT_constantCoeff A B)
  have htp : PowerSeries.HasSubst (tPoly A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (tPoly_constantCoeff A B)
  have hdiff := formalExpT_sub_tPoly_support A B
  have ht0 := formalExpT_constantCoeff A B
  have htp0 := tPoly_constantCoeff A B
  have h3 := coeff_pow_sub_pow_eq_zero_of_lt (x := formalExpT A B) (y := tPoly A B)
    (s := 10) hdiff ht0 htp0 3
  have h7 := coeff_pow_sub_pow_eq_zero_of_lt (x := formalExpT A B) (y := tPoly A B)
    (s := 10) hdiff ht0 htp0 7
  have h9 := coeff_pow_sub_pow_eq_zero_of_lt (x := formalExpT A B) (y := tPoly A B)
    (s := 10) hdiff ht0 htp0 9
  have h11 := coeff_pow_sub_pow_eq_zero_of_lt (x := formalExpT A B) (y := tPoly A B)
    (s := 10) hdiff ht0 htp0 11
  intro i hi
  have hrew : (wSeriesPoly A B).subst (formalExpT A B) -
      (wSeriesPoly A B).subst (tPoly A B) =
      ((formalExpT A B) ^ 3 - (tPoly A B) ^ 3) +
        PowerSeries.C A * ((formalExpT A B) ^ 7 - (tPoly A B) ^ 7) +
        PowerSeries.C B * ((formalExpT A B) ^ 9 - (tPoly A B) ^ 9) +
        PowerSeries.C (2 * A ^ 2) * ((formalExpT A B) ^ 11 - (tPoly A B) ^ 11) := by
    rw [wSeriesPoly_subst_eq A B _ ht, wSeriesPoly_subst_eq A B _ htp]
    ring
  rw [hrew]
  simp only [map_add]
  rw [h3 i (by omega), PowerSeries.coeff_C_mul, h7 i (by omega), mul_zero,
    PowerSeries.coeff_C_mul, h9 i (by omega), mul_zero,
    PowerSeries.coeff_C_mul, h11 i (by omega), mul_zero]
  ring

noncomputable def wSub (A B : R) : PowerSeries R :=
  (wSeries A B).subst (formalExpT A B)

noncomputable def uW (A B : R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff (n + 3) (wSub A B))

lemma coeff_wSub_eq_wSeriesPoly_tPoly (A B : R) {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n (wSub A B) =
      PowerSeries.coeff n ((wSeriesPoly A B).subst (tPoly A B)) := by
  have ht : PowerSeries.HasSubst (formalExpT A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (formalExpT_constantCoeff A B)
  have hL : ∀ i < 12, PowerSeries.coeff i
      ((wSeries A B - wSeriesPoly A B).subst (formalExpT A B)) = 0 :=
    coeff_subst_eq_zero_of_lt_of_coeff_eq_zero (f := wSeries A B - wSeriesPoly A B)
      (g := formalExpT A B) (k := 12) (wSeries_sub_wSeriesPoly_support A B)
      (formalExpT_constantCoeff A B)
  have hD := wSeriesPoly_subst_subst_support A B
  have hdecomp : wSub A B = (wSeriesPoly A B).subst (formalExpT A B) +
      (wSeries A B - wSeriesPoly A B).subst (formalExpT A B) := by
    have hdec : wSeries A B = wSeriesPoly A B + (wSeries A B - wSeriesPoly A B) := by ring
    rw [wSub]
    nth_rewrite 1 [hdec]
    rw [PowerSeries.subst_add ht]
  rw [hdecomp, map_add, hL n hn, add_zero]
  have hstep : (wSeriesPoly A B).subst (formalExpT A B) =
      (wSeriesPoly A B).subst (tPoly A B) +
        ((wSeriesPoly A B).subst (formalExpT A B) -
          (wSeriesPoly A B).subst (tPoly A B)) := by ring
  rw [hstep, map_add, hD n hn, add_zero]

noncomputable def hPoly (A B : R) : PowerSeries R :=
  PowerSeries.C (t5 A) * PowerSeries.X ^ 5 +
    PowerSeries.C (t7 B) * PowerSeries.X ^ 7 +
    PowerSeries.C (t9 A) * PowerSeries.X ^ 9

lemma tPoly_eq_X_add_hPoly (A B : R) :
    tPoly A B = PowerSeries.X + hPoly A B := by
  dsimp [tPoly, hPoly]
  ring

lemma hPoly_coeff_lt_five (A B : R) :
    ∀ i < 5, PowerSeries.coeff i (hPoly A B) = 0 := by
  intro i hi
  dsimp [hPoly]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  interval_cases i <;> norm_num

lemma hPoly_constantCoeff (A B : R) :
    PowerSeries.constantCoeff (hPoly A B) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact hPoly_coeff_lt_five A B 0 (by norm_num)

lemma hPoly_coeff_5 (A B : R) : PowerSeries.coeff 5 (hPoly A B) = t5 A := by
  dsimp [hPoly]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  norm_num

lemma hPoly_coeff_7 (A B : R) : PowerSeries.coeff 7 (hPoly A B) = t7 B := by
  dsimp [hPoly]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  norm_num

lemma hPoly_coeff_9 (A B : R) : PowerSeries.coeff 9 (hPoly A B) = t9 A := by
  dsimp [hPoly]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  norm_num

lemma coeff_hPoly_sq_lt_ten (A B : R) :
    ∀ i < 10, PowerSeries.coeff i ((hPoly A B) ^ 2) = 0 := by
  intro i hi
  rw [show (hPoly A B) ^ 2 = hPoly A B * hPoly A B by ring]
  exact coeff_mul_eq_zero_of_support (a := hPoly A B) (b := hPoly A B) (s := 5) (t := 5)
    (m := i) (hPoly_coeff_lt_five A B) (hPoly_coeff_lt_five A B) hi

lemma coeff_hPoly_sq_ten (A B : R) :
    PowerSeries.coeff 10 ((hPoly A B) ^ 2) = (t5 A) ^ 2 := by
  rw [show (hPoly A B) ^ 2 = hPoly A B * hPoly A B by ring, PowerSeries.coeff_mul]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 10,
      (fun i j => PowerSeries.coeff i (hPoly A B) * PowerSeries.coeff j (hPoly A B)) p.1 p.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (hPoly A B) * PowerSeries.coeff j (hPoly A B)) 10]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  simp only [hPoly_constantCoeff A B, hPoly_coeff_lt_five A B 1 (by norm_num),
    hPoly_coeff_lt_five A B 2 (by norm_num), hPoly_coeff_lt_five A B 3 (by norm_num),
    hPoly_coeff_lt_five A B 4 (by norm_num)]
  norm_num
  rw [hPoly_coeff_5]
  ring

lemma coeff_hPoly_cube_lt_fifteen (A B : R) :
    ∀ i < 15, PowerSeries.coeff i ((hPoly A B) ^ 3) = 0 := by
  intro i hi
  rw [show (hPoly A B) ^ 3 = hPoly A B * (hPoly A B) ^ 2 by ring]
  exact coeff_mul_eq_zero_of_support (a := hPoly A B) (b := (hPoly A B) ^ 2) (s := 5) (t := 10)
    (m := i) (hPoly_coeff_lt_five A B) (coeff_hPoly_sq_lt_ten A B) hi

lemma coeff_X2_hPoly (A B : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * hPoly A B) =
      (if n = 7 then t5 A else 0) + (if n = 9 then t7 B else 0) +
        (if n = 11 then t9 A else 0) := by
  have hid : PowerSeries.X ^ 2 * hPoly A B =
      PowerSeries.C (t5 A) * PowerSeries.X ^ 7 + PowerSeries.C (t7 B) * PowerSeries.X ^ 9 +
        PowerSeries.C (t9 A) * PowerSeries.X ^ 11 := by
    dsimp [hPoly]
    ring
  rw [hid]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

lemma coeff_X_hPoly_sq_lt_twelve (A B : R) {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n (PowerSeries.X * (hPoly A B) ^ 2) =
      if n = 11 then (t5 A) ^ 2 else 0 := by
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul]
      simp
  | succ k =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_cases hk : k = 10
      · subst hk
        rw [coeff_hPoly_sq_ten]
        norm_num
      · have hklt : k < 10 := by omega
        rw [coeff_hPoly_sq_lt_ten A B k hklt]
        have hne : k + 1 ≠ 11 := by omega
        simp [hne]

lemma coeff_tPoly_pow3_lt_twelve (A B : R) {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n ((tPoly A B) ^ 3) =
      (if n = 3 then 1 else 0) + (if n = 7 then 3 * t5 A else 0) +
        (if n = 9 then 3 * t7 B else 0) +
        (if n = 11 then 3 * t9 A + 3 * (t5 A) ^ 2 else 0) := by
  have hexp : (tPoly A B) ^ 3 =
      PowerSeries.X ^ 3 + 3 * (PowerSeries.X ^ 2 * hPoly A B) +
        3 * (PowerSeries.X * (hPoly A B) ^ 2) + (hPoly A B) ^ 3 := by
    rw [tPoly_eq_X_add_hPoly]
    ring
  rw [hexp]
  simp only [map_add]
  have h3C : (3 : PowerSeries R) = PowerSeries.C (3 : R) :=
    (map_ofNat (PowerSeries.C (R := R)) 3).symm
  rw [h3C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_X2_hPoly, coeff_X_hPoly_sq_lt_twelve A B hn,
    coeff_hPoly_cube_lt_fifteen A B n (by omega), PowerSeries.coeff_X_pow]
  split_ifs <;> ring

lemma coeff_tPoly_pow7_lt_twelve (A B : R) {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n ((tPoly A B) ^ 7) =
      (if n = 7 then 1 else 0) + (if n = 11 then 7 * t5 A else 0) := by
  by_cases h11 : n = 11
  · subst h11
    let Q7 : PowerSeries R :=
      21 * PowerSeries.X ^ 5 + hPoly A B *
        (35 * PowerSeries.X ^ 4 + 35 * PowerSeries.X ^ 3 * hPoly A B +
          21 * PowerSeries.X ^ 2 * (hPoly A B) ^ 2 + 7 * PowerSeries.X * (hPoly A B) ^ 3 +
            (hPoly A B) ^ 4)
    have h7C : (7 : PowerSeries R) = PowerSeries.C (7 : R) :=
      (map_ofNat (PowerSeries.C (R := R)) 7).symm
    have hexp : (tPoly A B) ^ 7 =
        PowerSeries.X ^ 7 + PowerSeries.C (7 : R) * (PowerSeries.X ^ 6 * hPoly A B) +
          (hPoly A B) ^ 2 * Q7 := by
      rw [tPoly_eq_X_add_hPoly, ← h7C]
      dsimp [Q7]
      ring
    have hQ7 : ∀ i < 2, PowerSeries.coeff i Q7 = 0 := by
      intro i hi
      have h21C : (21 : PowerSeries R) = PowerSeries.C (21 : R) :=
        by
          have h := (map_natCast (PowerSeries.C (R := R)) 21).symm
          have hcast : ((21 : ℕ) : R) = (21 : R) := by norm_num
          rw [hcast] at h
          exact h
      have h1 : PowerSeries.coeff i ((21 : PowerSeries R) * (PowerSeries.X : PowerSeries R) ^ 5) = 0 := by
        rw [h21C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp only [show i ≠ 5 by omega, ↓reduceIte, mul_zero]
      have h2 : PowerSeries.coeff i (hPoly A B *
          (35 * PowerSeries.X ^ 4 + 35 * PowerSeries.X ^ 3 * hPoly A B +
            21 * PowerSeries.X ^ 2 * (hPoly A B) ^ 2 + 7 * PowerSeries.X * (hPoly A B) ^ 3 +
              (hPoly A B) ^ 4)) = 0 := by
        exact coeff_mul_right_eq_zero_of_support (a := hPoly A B) (b := _) (s := 5) (m := i)
          (hPoly_coeff_lt_five A B) (by omega)
      dsimp [Q7]
      rw [map_add, h1, h2, add_zero]
    have hprod : PowerSeries.coeff 11 ((hPoly A B) ^ 2 * Q7) = 0 := by
      exact coeff_mul_eq_zero_of_support (a := (hPoly A B) ^ 2) (b := Q7) (s := 10) (t := 2)
        (m := 11) (coeff_hPoly_sq_lt_ten A B) hQ7 (by norm_num)
    have hX6H : PowerSeries.coeff 11 (PowerSeries.X ^ 6 * hPoly A B) = t5 A := by
      rw [show (11 : ℕ) = 5 + 6 by norm_num, PowerSeries.coeff_X_pow_mul, hPoly_coeff_5]
    rw [hexp, map_add, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul, hX6H, hprod]
    norm_num
  · have hle : n < 11 := by omega
    have h := coeff_pow_sub_pow_eq_zero_of_lt (x := tPoly A B) (y := PowerSeries.X)
      (s := 5) (by simpa [tPoly_eq_X_add_hPoly] using hPoly_coeff_lt_five A B)
      (tPoly_constantCoeff A B) PowerSeries.constantCoeff_X 7
    have hz := h n (by omega : n < 5 + (7 - 1))
    rw [map_sub, PowerSeries.coeff_X_pow] at hz
    rw [sub_eq_zero.mp hz]
    simp only [h11, ↓reduceIte, add_zero]

lemma coeff_tPoly_pow9_lt_twelve (A B : R) {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n ((tPoly A B) ^ 9) = if n = 9 then 1 else 0 := by
  have h := coeff_pow_sub_pow_eq_zero_of_lt (x := tPoly A B) (y := PowerSeries.X)
    (s := 5) (by simpa [tPoly_eq_X_add_hPoly] using hPoly_coeff_lt_five A B)
    (tPoly_constantCoeff A B) PowerSeries.constantCoeff_X 9
  have hz := h n (by omega : n < 5 + (9 - 1))
  rw [map_sub, PowerSeries.coeff_X_pow] at hz
  exact sub_eq_zero.mp hz

lemma coeff_tPoly_pow11_lt_twelve (A B : R) {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n ((tPoly A B) ^ 11) = if n = 11 then 1 else 0 := by
  have h := coeff_pow_sub_pow_eq_zero_of_lt (x := tPoly A B) (y := PowerSeries.X)
    (s := 5) (by simpa [tPoly_eq_X_add_hPoly] using hPoly_coeff_lt_five A B)
    (tPoly_constantCoeff A B) PowerSeries.constantCoeff_X 11
  have hz := h n (by omega : n < 5 + (11 - 1))
  rw [map_sub, PowerSeries.coeff_X_pow] at hz
  exact sub_eq_zero.mp hz

lemma coeff_wSeriesPoly_subst_tPoly_lt_twelve (A B : R) {n : ℕ} (_hn : n < 12) :
    PowerSeries.coeff n ((wSeriesPoly A B).subst (tPoly A B)) =
      PowerSeries.coeff n ((tPoly A B) ^ 3) +
        A * PowerSeries.coeff n ((tPoly A B) ^ 7) +
        B * PowerSeries.coeff n ((tPoly A B) ^ 9) +
        (2 * A ^ 2) * PowerSeries.coeff n ((tPoly A B) ^ 11) := by
  have htp : PowerSeries.HasSubst (tPoly A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (tPoly_constantCoeff A B)
  rw [wSeriesPoly_subst_eq A B _ htp]
  simp only [map_add, PowerSeries.coeff_C_mul]

lemma wSub_coeff_3 (A B : R) : PowerSeries.coeff 3 (wSub A B) = 1 := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 3 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 3 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 3 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 3 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 3 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 3 < 12)]
  norm_num

lemma wSub_coeff_4 (A B : R) : PowerSeries.coeff 4 (wSub A B) = 0 := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 4 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 4 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 4 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 4 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 4 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 4 < 12)]
  norm_num

lemma wSub_coeff_5 (A B : R) : PowerSeries.coeff 5 (wSub A B) = 0 := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 5 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 5 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 5 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 5 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 5 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 5 < 12)]
  norm_num

lemma wSub_coeff_6 (A B : R) : PowerSeries.coeff 6 (wSub A B) = 0 := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 6 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 6 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 6 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 6 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 6 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 6 < 12)]
  norm_num

lemma wSub_coeff_7 (A B : R) :
    PowerSeries.coeff 7 (wSub A B) = algebraMap ℚ R (-1 / 5) * A := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 7 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 7 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 7 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 7 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 7 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 7 < 12)]
  norm_num
  dsimp [t5]
  have hq : (3 : R) * algebraMap ℚ R (-2 / 5) + 1 = -algebraMap ℚ R (1 / 5) := by
    calc (3 : R) * algebraMap ℚ R (-2 / 5) + 1
        = algebraMap ℚ R (3 : ℚ) * algebraMap ℚ R (-2 / 5) +
            algebraMap ℚ R 1 := by
          rw [map_ofNat (algebraMap ℚ R) 3, map_one]
      _ = algebraMap ℚ R ((3 : ℚ) * (-2 / 5) + 1) := by
            rw [← map_mul, ← map_add]
      _ = algebraMap ℚ R (-(1 / 5)) := by norm_num
      _ = -algebraMap ℚ R (1 / 5) := by rw [map_neg]
  calc (3 : R) * (algebraMap ℚ R (-2 / 5) * A) + A
      = ((3 : R) * algebraMap ℚ R (-2 / 5) + 1) * A := by ring
    _ = (-algebraMap ℚ R (1 / 5)) * A := by rw [hq]
    _ = -((algebraMap ℚ R (1 / 5)) * A) := by ring

lemma wSub_coeff_8 (A B : R) : PowerSeries.coeff 8 (wSub A B) = 0 := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 8 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 8 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 8 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 8 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 8 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 8 < 12)]
  norm_num

lemma wSub_coeff_9 (A B : R) :
    PowerSeries.coeff 9 (wSub A B) = algebraMap ℚ R (-2 / 7) * B := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 9 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 9 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 9 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 9 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 9 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 9 < 12)]
  norm_num
  dsimp [t7]
  have hq : (3 : R) * algebraMap ℚ R (-3 / 7) + 1 = -algebraMap ℚ R (2 / 7) := by
    calc (3 : R) * algebraMap ℚ R (-3 / 7) + 1
        = algebraMap ℚ R (3 : ℚ) * algebraMap ℚ R (-3 / 7) +
            algebraMap ℚ R 1 := by
          rw [map_ofNat (algebraMap ℚ R) 3, map_one]
      _ = algebraMap ℚ R ((3 : ℚ) * (-3 / 7) + 1) := by
            rw [← map_mul, ← map_add]
      _ = algebraMap ℚ R (-(2 / 7)) := by norm_num
      _ = -algebraMap ℚ R (2 / 7) := by rw [map_neg]
  calc (3 : R) * (algebraMap ℚ R (-3 / 7) * B) + B
      = ((3 : R) * algebraMap ℚ R (-3 / 7) + 1) * B := by ring
    _ = (-algebraMap ℚ R (2 / 7)) * B := by rw [hq]
    _ = -((algebraMap ℚ R (2 / 7)) * B) := by ring

lemma wSub_coeff_10 (A B : R) : PowerSeries.coeff 10 (wSub A B) = 0 := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 10 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 10 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 10 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 10 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 10 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 10 < 12)]
  norm_num

lemma wSub_coeff_11 (A B : R) :
    PowerSeries.coeff 11 (wSub A B) = algebraMap ℚ R (2 / 25) * A ^ 2 := by
  rw [coeff_wSub_eq_wSeriesPoly_tPoly A B (by norm_num : 11 < 12),
    coeff_wSeriesPoly_subst_tPoly_lt_twelve A B (by norm_num : 11 < 12),
    coeff_tPoly_pow3_lt_twelve A B (by norm_num : 11 < 12),
    coeff_tPoly_pow7_lt_twelve A B (by norm_num : 11 < 12),
    coeff_tPoly_pow9_lt_twelve A B (by norm_num : 11 < 12),
    coeff_tPoly_pow11_lt_twelve A B (by norm_num : 11 < 12)]
  norm_num
  dsimp [t5, t9]
  have hscalar : (3 : R) * algebraMap ℚ R (2 / 15) +
      3 * (algebraMap ℚ R (-2 / 5)) ^ 2 +
      7 * algebraMap ℚ R (-2 / 5) + 2 = algebraMap ℚ R (2 / 25) := by
    have h3 : (3 : R) = algebraMap ℚ R (3 : ℚ) := (map_natCast (algebraMap ℚ R) 3).symm
    have h7 : (7 : R) = algebraMap ℚ R (7 : ℚ) := (map_natCast (algebraMap ℚ R) 7).symm
    have h2 : (2 : R) = algebraMap ℚ R (2 : ℚ) := (map_natCast (algebraMap ℚ R) 2).symm
    rw [h3, h7, h2, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_add]
    congr 1
    norm_num
  rw [← hscalar]
  ring

lemma uW_coeff_0 (A B : R) : PowerSeries.coeff 0 (uW A B) = 1 := by
  rw [uW, PowerSeries.coeff_mk, show (0 : ℕ) + 3 = 3 by norm_num, wSub_coeff_3]

lemma uW_coeff_1 (A B : R) : PowerSeries.coeff 1 (uW A B) = 0 := by
  rw [uW, PowerSeries.coeff_mk, show (1 : ℕ) + 3 = 4 by norm_num, wSub_coeff_4]

lemma uW_coeff_2 (A B : R) : PowerSeries.coeff 2 (uW A B) = 0 := by
  rw [uW, PowerSeries.coeff_mk, show (2 : ℕ) + 3 = 5 by norm_num, wSub_coeff_5]

lemma uW_coeff_3 (A B : R) : PowerSeries.coeff 3 (uW A B) = 0 := by
  rw [uW, PowerSeries.coeff_mk, show (3 : ℕ) + 3 = 6 by norm_num, wSub_coeff_6]

lemma uW_coeff_4 (A B : R) :
    PowerSeries.coeff 4 (uW A B) = algebraMap ℚ R (-1 / 5) * A := by
  rw [uW, PowerSeries.coeff_mk, show (4 : ℕ) + 3 = 7 by norm_num, wSub_coeff_7]

lemma uW_coeff_5 (A B : R) : PowerSeries.coeff 5 (uW A B) = 0 := by
  rw [uW, PowerSeries.coeff_mk, show (5 : ℕ) + 3 = 8 by norm_num, wSub_coeff_8]

lemma uW_coeff_6 (A B : R) :
    PowerSeries.coeff 6 (uW A B) = algebraMap ℚ R (-2 / 7) * B := by
  rw [uW, PowerSeries.coeff_mk, show (6 : ℕ) + 3 = 9 by norm_num, wSub_coeff_9]

lemma uW_coeff_7 (A B : R) : PowerSeries.coeff 7 (uW A B) = 0 := by
  rw [uW, PowerSeries.coeff_mk, show (7 : ℕ) + 3 = 10 by norm_num, wSub_coeff_10]

lemma uW_coeff_8 (A B : R) :
    PowerSeries.coeff 8 (uW A B) = algebraMap ℚ R (2 / 25) * A ^ 2 := by
  rw [uW, PowerSeries.coeff_mk, show (8 : ℕ) + 3 = 11 by norm_num, wSub_coeff_11]

lemma uW_constantCoeff (A B : R) : PowerSeries.constantCoeff (uW A B) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact uW_coeff_0 A B

end WSub

/-! ## Part 3C. The ratio `u_t / u_w`, its inverse approximation, and `wpRegular` -/

section RatioWP

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def uW4 (A : R) : R := algebraMap ℚ R (-1 / 5) * A
def uW6 (B : R) : R := algebraMap ℚ R (-2 / 7) * B
def uW8 (A : R) : R := algebraMap ℚ R (2 / 25) * A ^ 2

lemma algebraMap_mul_sq (q : ℚ) (A : R) :
    (algebraMap ℚ R q * A) ^ 2 = algebraMap ℚ R (q ^ 2) * A ^ 2 := by
  calc (algebraMap ℚ R q * A) ^ 2
      = (algebraMap ℚ R q * algebraMap ℚ R q) * (A * A) := by ring
    _ = algebraMap ℚ R (q * q) * A ^ 2 := by rw [← map_mul]; ring
    _ = algebraMap ℚ R (q ^ 2) * A ^ 2 := by rw [show q * q = q ^ 2 by ring]

lemma algebraMap_mul_mul (q r : ℚ) (A : R) :
    (algebraMap ℚ R q * A) * (algebraMap ℚ R r * A) = algebraMap ℚ R (q * r) * A ^ 2 := by
  calc (algebraMap ℚ R q * A) * (algebraMap ℚ R r * A)
      = (algebraMap ℚ R q * algebraMap ℚ R r) * (A * A) := by ring
    _ = algebraMap ℚ R (q * r) * A ^ 2 := by rw [← map_mul]; ring

lemma uW4_sq_sub_uW8 (A : R) :
    uW4 A ^ 2 - uW8 A = algebraMap ℚ R (-1 / 25) * A ^ 2 := by
  dsimp [uW4, uW8]
  rw [algebraMap_mul_sq]
  have hq : algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2)) - algebraMap ℚ R (2 / 25) =
      algebraMap ℚ R (-1 / 25) := by
    rw [← map_sub]
    congr 1
    norm_num
  calc algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2)) * A ^ 2 - algebraMap ℚ R (2 / 25) * A ^ 2
      = (algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2)) - algebraMap ℚ R (2 / 25)) * A ^ 2 := by ring
    _ = algebraMap ℚ R (-1 / 25) * A ^ 2 := by rw [hq]

lemma uW4_coeff_eq (A B : R) : PowerSeries.coeff 4 (uW A B) = uW4 A := by
  rw [uW_coeff_4]; rfl

lemma uW6_coeff_eq (A B : R) : PowerSeries.coeff 6 (uW A B) = uW6 B := by
  rw [uW_coeff_6]; rfl

lemma uW8_coeff_eq (A B : R) : PowerSeries.coeff 8 (uW A B) = uW8 A := by
  rw [uW_coeff_8]; rfl

lemma uT_coeff_4_eq_t5 (A B : R) :
    PowerSeries.coeff 4 (uT A B) = t5 A := by
  rw [uT_coeff_4, formalExpT_coeff_5_eq_t5]

lemma uT_coeff_5 (A B : R) : PowerSeries.coeff 5 (uT A B) = 0 := by
  rw [coeff_divX_formalExpT, show (5 : ℕ) + 1 = 6 by norm_num, formalExpT_coeff_6]

lemma uT_coeff_6 (A B : R) : PowerSeries.coeff 6 (uT A B) = t7 B := by
  rw [coeff_divX_formalExpT, show (6 : ℕ) + 1 = 7 by norm_num, formalExpT_coeff_7_eq_t7]

lemma uT_coeff_7 (A B : R) : PowerSeries.coeff 7 (uT A B) = 0 := by
  rw [coeff_divX_formalExpT, show (7 : ℕ) + 1 = 8 by norm_num, formalExpT_coeff_8]

lemma uT_coeff_8 (A B : R) : PowerSeries.coeff 8 (uT A B) = t9 A := by
  rw [coeff_divX_formalExpT, show (8 : ℕ) + 1 = 9 by norm_num, formalExpT_coeff_9_eq_t9]

lemma uT_coeff_of_lt_nine (A B : R) {n : ℕ} (hn : n < 9) :
    PowerSeries.coeff n (uT A B) =
      (if n = 0 then 1 else 0) + (if n = 4 then t5 A else 0) +
        (if n = 6 then t7 B else 0) + (if n = 8 then t9 A else 0) := by
  interval_cases n
  · rw [uT_coeff_0]; norm_num
  · rw [uT_coeff_1]; norm_num
  · rw [uT_coeff_2]; norm_num
  · rw [uT_coeff_3]; norm_num
  · rw [uT_coeff_4_eq_t5]; norm_num
  · rw [uT_coeff_5]; norm_num
  · rw [uT_coeff_6]; norm_num
  · rw [uT_coeff_7]; norm_num
  · rw [uT_coeff_8]; norm_num

lemma uW_coeff_of_lt_nine (A B : R) {n : ℕ} (hn : n < 9) :
    PowerSeries.coeff n (uW A B) =
      (if n = 0 then 1 else 0) + (if n = 4 then uW4 A else 0) +
        (if n = 6 then uW6 B else 0) + (if n = 8 then uW8 A else 0) := by
  interval_cases n
  · rw [uW_coeff_0]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_1]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_2]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_3]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_4]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_5]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_6]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_7]; dsimp [uW4, uW6, uW8]; norm_num
  · rw [uW_coeff_8]; dsimp [uW4, uW6, uW8]; norm_num

noncomputable def uTP (A B : R) : PowerSeries R :=
  1 + PowerSeries.C (t5 A) * PowerSeries.X ^ 4 +
    PowerSeries.C (t7 B) * PowerSeries.X ^ 6 +
    PowerSeries.C (t9 A) * PowerSeries.X ^ 8

noncomputable def uWP (A B : R) : PowerSeries R :=
  1 + PowerSeries.C (uW4 A) * PowerSeries.X ^ 4 +
    PowerSeries.C (uW6 B) * PowerSeries.X ^ 6 +
    PowerSeries.C (uW8 A) * PowerSeries.X ^ 8

noncomputable def invUw (A B : R) : PowerSeries R :=
  1 - PowerSeries.C (uW4 A) * PowerSeries.X ^ 4 -
    PowerSeries.C (uW6 B) * PowerSeries.X ^ 6 +
    PowerSeries.C (algebraMap ℚ R (-1 / 25) * A ^ 2) * PowerSeries.X ^ 8

lemma coeff_uTP (A B : R) (n : ℕ) :
    PowerSeries.coeff n (uTP A B) =
      (if n = 0 then 1 else 0) + (if n = 4 then t5 A else 0) +
        (if n = 6 then t7 B else 0) + (if n = 8 then t9 A else 0) := by
  dsimp [uTP]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

lemma coeff_uWP (A B : R) (n : ℕ) :
    PowerSeries.coeff n (uWP A B) =
      (if n = 0 then 1 else 0) + (if n = 4 then uW4 A else 0) +
        (if n = 6 then uW6 B else 0) + (if n = 8 then uW8 A else 0) := by
  dsimp [uWP]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

lemma uT_sub_uTP_support (A B : R) :
    ∀ i < 9, PowerSeries.coeff i (uT A B - uTP A B) = 0 := by
  intro i hi
  rw [map_sub, uT_coeff_of_lt_nine A B hi, coeff_uTP]
  ring

lemma uW_sub_uWP_support (A B : R) :
    ∀ i < 9, PowerSeries.coeff i (uW A B - uWP A B) = 0 := by
  intro i hi
  rw [map_sub, uW_coeff_of_lt_nine A B hi, coeff_uWP]
  ring

lemma invUw_eq_alt (A B : R) :
    invUw A B =
      1 - PowerSeries.C (uW4 A) * PowerSeries.X ^ 4 -
        PowerSeries.C (uW6 B) * PowerSeries.X ^ 6 +
        (PowerSeries.C (uW4 A) * PowerSeries.C (uW4 A) -
          PowerSeries.C (uW8 A)) * PowerSeries.X ^ 8 := by
  dsimp [invUw]
  have hC : PowerSeries.C (algebraMap ℚ R (-1 / 25) * A ^ 2) =
      PowerSeries.C (uW4 A) * PowerSeries.C (uW4 A) - PowerSeries.C (uW8 A) := by
    rw [← uW4_sq_sub_uW8, map_sub, map_pow]
    ring
  rw [hC]

lemma uWP_mul_invUw_mod_nine (A B : R) :
    uWP A B * invUw A B =
      1 + PowerSeries.X ^ 10 *
        (-(2 : PowerSeries R) * PowerSeries.C (uW4 A) * PowerSeries.C (uW6 B) +
          (PowerSeries.C (uW4 A) ^ 3 - PowerSeries.C (uW6 B) ^ 2 -
            2 * PowerSeries.C (uW4 A) * PowerSeries.C (uW8 A)) * PowerSeries.X ^ 2 +
          (PowerSeries.C (uW4 A) ^ 2 * PowerSeries.C (uW6 B) -
            2 * PowerSeries.C (uW6 B) * PowerSeries.C (uW8 A)) * PowerSeries.X ^ 4 +
          (PowerSeries.C (uW4 A) ^ 2 * PowerSeries.C (uW8 A) -
            PowerSeries.C (uW8 A) ^ 2) * PowerSeries.X ^ 6) := by
  rw [invUw_eq_alt]
  dsimp [uWP]
  ring

lemma uW_mul_invUw_sub_one_support (A B : R) :
    ∀ i < 9, PowerSeries.coeff i (uW A B * invUw A B - 1) = 0 := by
  let E : PowerSeries R := uW A B - uWP A B
  have hE : ∀ i < 9, PowerSeries.coeff i E = 0 := uW_sub_uWP_support A B
  have hprod : uW A B * invUw A B - 1 =
      PowerSeries.X ^ 10 * (-(2 : PowerSeries R) * PowerSeries.C (uW4 A) * PowerSeries.C (uW6 B) +
          (PowerSeries.C (uW4 A) ^ 3 - PowerSeries.C (uW6 B) ^ 2 -
            2 * PowerSeries.C (uW4 A) * PowerSeries.C (uW8 A)) * PowerSeries.X ^ 2 +
          (PowerSeries.C (uW4 A) ^ 2 * PowerSeries.C (uW6 B) -
            2 * PowerSeries.C (uW6 B) * PowerSeries.C (uW8 A)) * PowerSeries.X ^ 4 +
          (PowerSeries.C (uW4 A) ^ 2 * PowerSeries.C (uW8 A) -
            PowerSeries.C (uW8 A) ^ 2) * PowerSeries.X ^ 6) +
        E * invUw A B := by
    have huw : uW A B = uWP A B + E := by dsimp [E]; ring
    rw [huw]
    have hdist : (uWP A B + E) * invUw A B - 1 =
        (uWP A B * invUw A B - 1) + E * invUw A B := by ring
    rw [hdist, uWP_mul_invUw_mod_nine]
    ring
  intro i hi
  rw [hprod, map_add]
  have h1 : PowerSeries.coeff i (PowerSeries.X ^ 10 * (-(2 : PowerSeries R) *
      PowerSeries.C (uW4 A) * PowerSeries.C (uW6 B) +
        (PowerSeries.C (uW4 A) ^ 3 - PowerSeries.C (uW6 B) ^ 2 -
          2 * PowerSeries.C (uW4 A) * PowerSeries.C (uW8 A)) * PowerSeries.X ^ 2 +
        (PowerSeries.C (uW4 A) ^ 2 * PowerSeries.C (uW6 B) -
          2 * PowerSeries.C (uW6 B) * PowerSeries.C (uW8 A)) * PowerSeries.X ^ 4 +
        (PowerSeries.C (uW4 A) ^ 2 * PowerSeries.C (uW8 A) -
          PowerSeries.C (uW8 A) ^ 2) * PowerSeries.X ^ 6)) = 0 := by
    exact coeff_X_pow_mul_eq_zero_of_lt (f := _) (k := 10) (s := 0) (m := i)
      (fun j hj => (Nat.not_lt_zero j hj).elim) (by omega)
  have h2 : PowerSeries.coeff i (E * invUw A B) = 0 :=
    coeff_mul_right_eq_zero_of_support (a := E) (b := invUw A B) (s := 9) (m := i) hE hi
  rw [h1, h2, add_zero]

lemma coeff_invUw_eq_inverse (A B : R) {n : ℕ} (hn : n < 9) :
    PowerSeries.coeff n (invUw A B) =
      PowerSeries.coeff n (Ring.inverse (uW A B)) := by
  have huW_unit : IsUnit (uW A B) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [uW_constantCoeff]
      exact isUnit_one)
  have hmul : uW A B * Ring.inverse (uW A B) = 1 :=
    Ring.mul_inverse_cancel (uW A B) huW_unit
  let d : PowerSeries R := invUw A B - Ring.inverse (uW A B)
  have hd : ∀ i < 9, PowerSeries.coeff i (uW A B * d) = 0 := by
    intro i hi
    have : uW A B * d = uW A B * invUw A B - 1 := by
      dsimp [d]
      rw [mul_sub, hmul]
    rw [this]
    exact uW_mul_invUw_sub_one_support A B i hi
  have hdz : ∀ i < 9, PowerSeries.coeff i d = 0 :=
    coeff_eq_zero_of_mul_eq_zero_of_lt (f := uW A B) (d := d) (N := 9)
      (uW_constantCoeff A B) hd
  have hzi := hdz n hn
  rw [map_sub] at hzi
  exact sub_eq_zero.mp hzi

noncomputable def ratioSeries (A B : R) : PowerSeries R :=
  uT A B * Ring.inverse (uW A B)

lemma coeff_ratioSeries_of_lt_nine (A B : R) {n : ℕ} (hn : n < 9) :
    PowerSeries.coeff n (ratioSeries A B) =
      PowerSeries.coeff n (uTP A B * invUw A B) := by
  let E : PowerSeries R := uT A B - uTP A B
  let D : PowerSeries R := invUw A B - Ring.inverse (uW A B)
  have hE : ∀ i < 9, PowerSeries.coeff i E = 0 := uT_sub_uTP_support A B
  have hD : ∀ i < 9, PowerSeries.coeff i D = 0 := by
    intro i hi
    rw [map_sub, coeff_invUw_eq_inverse A B hi, sub_self]
  have hinv : Ring.inverse (uW A B) = invUw A B - D := by dsimp [D]; ring
  have huT : uT A B = uTP A B + E := by dsimp [E]; ring
  have hratio : ratioSeries A B = uTP A B * invUw A B +
      (E * invUw A B - uTP A B * D - E * D) := by
    rw [ratioSeries, hinv, huT]
    ring
  rw [hratio, map_add, map_sub, map_sub]
  have h1 : PowerSeries.coeff n (E * invUw A B) = 0 :=
    coeff_mul_right_eq_zero_of_support (a := E) (b := invUw A B) (s := 9) (m := n) hE hn
  have h2 : PowerSeries.coeff n (uTP A B * D) = 0 :=
    coeff_mul_eq_zero_of_support (a := uTP A B) (b := D) (s := 0) (t := 9) (m := n)
      (fun _ hj => by omega) hD (by omega)
  have h3 : PowerSeries.coeff n (E * D) = 0 :=
    coeff_mul_right_eq_zero_of_support (a := E) (b := D) (s := 9) (m := n) hE hn
  rw [h1, h2, h3]
  ring

lemma t5_sub_uW4 (A : R) :
    t5 A - uW4 A = algebraMap ℚ R (-1 / 5) * A := by
  dsimp [t5, uW4]
  have hq : (-2 / 5 : ℚ) - (-1 / 5) = -1 / 5 := by norm_num
  calc algebraMap ℚ R (-2 / 5) * A - algebraMap ℚ R (-1 / 5) * A
      = (algebraMap ℚ R (-2 / 5) - algebraMap ℚ R (-1 / 5)) * A := by ring
    _ = algebraMap ℚ R ((-2 / 5 : ℚ) - (-1 / 5)) * A := by rw [← map_sub]
    _ = algebraMap ℚ R (-1 / 5) * A := by rw [hq]

lemma t7_sub_uW6 (B : R) :
    t7 B - uW6 B = algebraMap ℚ R (-1 / 7) * B := by
  dsimp [t7, uW6]
  have hq : (-3 / 7 : ℚ) - (-2 / 7) = -1 / 7 := by norm_num
  calc algebraMap ℚ R (-3 / 7) * B - algebraMap ℚ R (-2 / 7) * B
      = (algebraMap ℚ R (-3 / 7) - algebraMap ℚ R (-2 / 7)) * B := by ring
    _ = algebraMap ℚ R ((-3 / 7 : ℚ) - (-2 / 7)) * B := by rw [← map_sub]
    _ = algebraMap ℚ R (-1 / 7) * B := by rw [hq]

lemma t9_add_uW4sq_sub_uW8_sub_t5uW4 (A : R) :
    t9 A + (uW4 A ^ 2 - uW8 A) - t5 A * uW4 A = algebraMap ℚ R (1 / 75) * A ^ 2 := by
  dsimp [t9, t5, uW4, uW8]
  rw [algebraMap_mul_sq, algebraMap_mul_mul]
  have hq : (2 / 15 : ℚ) + ((-1 / 5 : ℚ) ^ 2 - 2 / 25) - (-2 / 5) * (-1 / 5) = 1 / 75 := by
    norm_num
  have hscalar : algebraMap ℚ R (2 / 15) +
        (algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2)) - algebraMap ℚ R (2 / 25)) -
        algebraMap ℚ R ((-2 / 5 : ℚ) * (-1 / 5)) =
      algebraMap ℚ R (1 / 75) := by
    have h1 : algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2)) - algebraMap ℚ R (2 / 25) =
        algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2) - 2 / 25) := by rw [map_sub]
    have h2 : algebraMap ℚ R (2 / 15) +
        algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2) - 2 / 25) =
        algebraMap ℚ R (2 / 15 + (((-1 / 5 : ℚ) ^ 2) - 2 / 25)) := by rw [map_add]
    have h3 : algebraMap ℚ R (2 / 15 + (((-1 / 5 : ℚ) ^ 2) - 2 / 25)) -
        algebraMap ℚ R ((-2 / 5 : ℚ) * (-1 / 5)) =
        algebraMap ℚ R (2 / 15 + (((-1 / 5 : ℚ) ^ 2) - 2 / 25) - (-2 / 5) * (-1 / 5)) := by
      rw [map_sub]
    rw [h1, h2, h3, hq]
  calc algebraMap ℚ R (2 / 15) * A ^ 2 +
        (algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2)) * A ^ 2 - algebraMap ℚ R (2 / 25) * A ^ 2) -
        algebraMap ℚ R ((-2 / 5 : ℚ) * (-1 / 5)) * A ^ 2
      = (algebraMap ℚ R (2 / 15) +
          (algebraMap ℚ R (((-1 / 5 : ℚ) ^ 2)) - algebraMap ℚ R (2 / 25)) -
          algebraMap ℚ R ((-2 / 5 : ℚ) * (-1 / 5))) * A ^ 2 := by ring
    _ = algebraMap ℚ R (1 / 75) * A ^ 2 := by rw [hscalar]

noncomputable def ratioApprox (A B : R) : PowerSeries R :=
  1 + PowerSeries.C (algebraMap ℚ R (-1 / 5) * A) * PowerSeries.X ^ 4 +
    PowerSeries.C (algebraMap ℚ R (-1 / 7) * B) * PowerSeries.X ^ 6 +
    PowerSeries.C (algebraMap ℚ R (1 / 75) * A ^ 2) * PowerSeries.X ^ 8

lemma coeff_ratioApprox (A B : R) (n : ℕ) :
    PowerSeries.coeff n (ratioApprox A B) =
      (if n = 0 then 1 else 0) + (if n = 4 then algebraMap ℚ R (-1 / 5) * A else 0) +
        (if n = 6 then algebraMap ℚ R (-1 / 7) * B else 0) +
        (if n = 8 then algebraMap ℚ R (1 / 75) * A ^ 2 else 0) := by
  dsimp [ratioApprox]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

lemma uTP_mul_invUw_eq_ratioApprox_add (A B : R) :
    ∃ Q : PowerSeries R, uTP A B * invUw A B = ratioApprox A B + PowerSeries.X ^ 10 * Q := by
  let At : PowerSeries R := PowerSeries.C (t5 A)
  let Bt : PowerSeries R := PowerSeries.C (t7 B)
  let Ct : PowerSeries R := PowerSeries.C (t9 A)
  let a : PowerSeries R := PowerSeries.C (uW4 A)
  let b : PowerSeries R := PowerSeries.C (uW6 B)
  let c : PowerSeries R := PowerSeries.C (uW8 A)
  let d : PowerSeries R := a * a - c
  let Q : PowerSeries R := (-At * b - Bt * a) +
    (At * d - Bt * b - Ct * a) * PowerSeries.X ^ 2 +
    (Bt * d - Ct * b) * PowerSeries.X ^ 4 + Ct * d * PowerSeries.X ^ 6
  refine ⟨Q, ?_⟩
  have h4 : PowerSeries.C (algebraMap ℚ R (-1 / 5) * A) = At - a := by
    rw [← t5_sub_uW4]
    dsimp [At, a]
    rw [map_sub]
  have h6 : PowerSeries.C (algebraMap ℚ R (-1 / 7) * B) = Bt - b := by
    rw [← t7_sub_uW6]
    dsimp [Bt, b]
    rw [map_sub]
  have h8 : PowerSeries.C (algebraMap ℚ R (1 / 75) * A ^ 2) = Ct + d - At * a := by
    rw [← t9_add_uW4sq_sub_uW8_sub_t5uW4]
    dsimp [Ct, At, a, d, c]
    rw [map_sub, map_add, map_sub]
    rw [map_pow, map_mul]
    ring
  rw [invUw_eq_alt]
  dsimp [uTP, ratioApprox]
  rw [h4, h6, h8]
  dsimp [At, Bt, Ct, a, b, c, d, Q]
  ring

lemma uTP_mul_invUw_coeff_eq_ratioApprox (A B : R) {n : ℕ} (hn : n < 10) :
    PowerSeries.coeff n (uTP A B * invUw A B) =
      PowerSeries.coeff n (ratioApprox A B) := by
  obtain ⟨Q, hQ⟩ := uTP_mul_invUw_eq_ratioApprox_add A B
  rw [hQ, map_add]
  have hQ10 : PowerSeries.coeff n (PowerSeries.X ^ 10 * Q) = 0 :=
    coeff_X_pow_mul_eq_zero_of_lt (f := Q) (k := 10) (s := 0) (m := n)
      (fun j hj => (Nat.not_lt_zero j hj).elim) (by omega)
  rw [hQ10, add_zero]

lemma ratioSeries_coeff_eq_ratioApprox (A B : R) {n : ℕ} (hn : n < 9) :
    PowerSeries.coeff n (ratioSeries A B) = PowerSeries.coeff n (ratioApprox A B) := by
  rw [coeff_ratioSeries_of_lt_nine A B hn,
    uTP_mul_invUw_coeff_eq_ratioApprox A B (by omega)]

lemma ratioSeries_sub_one_support (A B : R) :
    ∀ i < 4, PowerSeries.coeff i (ratioSeries A B - 1) = 0 := by
  intro i hi
  rw [map_sub, ratioSeries_coeff_eq_ratioApprox A B (by omega), coeff_ratioApprox,
    PowerSeries.coeff_one]
  have h4 : i ≠ 4 := by omega
  have h6 : i ≠ 6 := by omega
  have h8 : i ≠ 8 := by omega
  simp only [h4, h6, h8, ↓reduceIte, add_zero]
  split_ifs <;> ring

noncomputable def wpRegular (A B : R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff (n + 2) (ratioSeries A B - 1))

lemma X_sq_mul_wpRegular (A B : R) :
    PowerSeries.X ^ 2 * wpRegular A B = ratioSeries A B - 1 := by
  have h := eq_X_pow_mul_mk_of_coeff_lt_zero (f := ratioSeries A B - 1) (k := 2)
    (fun i hi => ratioSeries_sub_one_support A B i (by omega))
  exact h.symm

lemma wSub_support_three (A B : R) :
    ∀ i < 3, PowerSeries.coeff i (wSub A B) = 0 := by
  apply coeff_subst_eq_zero_of_lt_of_coeff_eq_zero (f := wSeries A B) (g := formalExpT A B) (k := 3)
  · exact wSeries_coeff_lt_three A B
  · exact formalExpT_constantCoeff A B

lemma wSub_eq_X_cube_mul_uW (A B : R) :
    wSub A B = PowerSeries.X ^ 3 * uW A B :=
  eq_X_pow_mul_mk_of_coeff_lt_zero (f := wSub A B) (k := 3) (wSub_support_three A B)

theorem wpRegular_eq (A B : R) :
    PowerSeries.X ^ 2 * formalExpT A B =
      wSub A B * (1 + PowerSeries.X ^ 2 * wpRegular A B) := by
  have huW_unit : IsUnit (uW A B) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [uW_constantCoeff]
      exact isUnit_one)
  have hinv : uW A B * Ring.inverse (uW A B) = 1 :=
    Ring.mul_inverse_cancel (uW A B) huW_unit
  rw [formalExpT_eq_X_mul_uT, wSub_eq_X_cube_mul_uW, X_sq_mul_wpRegular]
  have hone : 1 + (ratioSeries A B - 1) = ratioSeries A B := by ring
  rw [hone]
  dsimp [ratioSeries]
  calc PowerSeries.X ^ 2 * (PowerSeries.X * uT A B)
      = PowerSeries.X ^ 3 * uT A B := by ring
    _ = PowerSeries.X ^ 3 * uT A B * (uW A B * Ring.inverse (uW A B)) := by
          rw [hinv, mul_one]
    _ = PowerSeries.X ^ 3 * uW A B * (uT A B * Ring.inverse (uW A B)) := by ring

lemma wpRegular_coeff_0 (A B : R) : PowerSeries.coeff 0 (wpRegular A B) = 0 := by
  rw [wpRegular, PowerSeries.coeff_mk, show (0 : ℕ) + 2 = 2 by norm_num, map_sub,
    ratioSeries_coeff_eq_ratioApprox A B (by norm_num : 2 < 9), coeff_ratioApprox,
    PowerSeries.coeff_one]
  norm_num

lemma wpRegular_coeff_1 (A B : R) : PowerSeries.coeff 1 (wpRegular A B) = 0 := by
  rw [wpRegular, PowerSeries.coeff_mk, show (1 : ℕ) + 2 = 3 by norm_num, map_sub,
    ratioSeries_coeff_eq_ratioApprox A B (by norm_num : 3 < 9), coeff_ratioApprox,
    PowerSeries.coeff_one]
  norm_num

lemma wpRegular_coeff_2 (A B : R) :
    PowerSeries.coeff 2 (wpRegular A B) = algebraMap ℚ R (-1 / 5) * A := by
  rw [wpRegular, PowerSeries.coeff_mk, show (2 : ℕ) + 2 = 4 by norm_num, map_sub,
    ratioSeries_coeff_eq_ratioApprox A B (by norm_num : 4 < 9), coeff_ratioApprox,
    PowerSeries.coeff_one]
  simp only [show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 6 by norm_num,
    show (4 : ℕ) ≠ 8 by norm_num, ↓reduceIte, zero_add, sub_zero]
  ring

lemma wpRegular_coeff_3 (A B : R) : PowerSeries.coeff 3 (wpRegular A B) = 0 := by
  rw [wpRegular, PowerSeries.coeff_mk, show (3 : ℕ) + 2 = 5 by norm_num, map_sub,
    ratioSeries_coeff_eq_ratioApprox A B (by norm_num : 5 < 9), coeff_ratioApprox,
    PowerSeries.coeff_one]
  norm_num

lemma wpRegular_coeff_4 (A B : R) :
    PowerSeries.coeff 4 (wpRegular A B) = algebraMap ℚ R (-1 / 7) * B := by
  rw [wpRegular, PowerSeries.coeff_mk, show (4 : ℕ) + 2 = 6 by norm_num, map_sub,
    ratioSeries_coeff_eq_ratioApprox A B (by norm_num : 6 < 9), coeff_ratioApprox,
    PowerSeries.coeff_one]
  simp only [show (6 : ℕ) ≠ 0 by norm_num, show (6 : ℕ) ≠ 4 by norm_num,
    show (6 : ℕ) ≠ 8 by norm_num,
    ↓reduceIte, add_zero, zero_add, sub_zero]

lemma wpRegular_coeff_5 (A B : R) : PowerSeries.coeff 5 (wpRegular A B) = 0 := by
  rw [wpRegular, PowerSeries.coeff_mk, show (5 : ℕ) + 2 = 7 by norm_num, map_sub,
    ratioSeries_coeff_eq_ratioApprox A B (by norm_num : 7 < 9), coeff_ratioApprox,
    PowerSeries.coeff_one]
  norm_num

lemma wpRegular_coeff_6 (A B : R) :
    PowerSeries.coeff 6 (wpRegular A B) = algebraMap ℚ R (1 / 75) * A ^ 2 := by
  rw [wpRegular, PowerSeries.coeff_mk, show (6 : ℕ) + 2 = 8 by norm_num, map_sub,
    ratioSeries_coeff_eq_ratioApprox A B (by norm_num : 8 < 9), coeff_ratioApprox,
    PowerSeries.coeff_one]
  simp only [show (8 : ℕ) ≠ 0 by norm_num, show (8 : ℕ) ≠ 4 by norm_num,
    show (8 : ℕ) ≠ 6 by norm_num,
    ↓reduceIte, add_zero, zero_add, sub_zero]

end RatioWP

/-! ## Part 3D. Normalized Weierstrass sigma power series -/

section SigmaSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
lemma coeff_mul_eq_coeff_zero_mul_coeff_of_support {f g : PowerSeries R} {m : ℕ}
    (hf : ∀ i < m, PowerSeries.coeff i f = 0) :
    PowerSeries.coeff m (g * f) = PowerSeries.coeff 0 g * PowerSeries.coeff m f := by
  rw [PowerSeries.coeff_mul]
  have hmem : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp
  have hsum := Finset.sum_eq_single (s := Finset.HasAntidiagonal.antidiagonal m) (a := (0, m))
    (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 f)
    (fun p hp hne => by
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h2 : p.2 < m := by
        by_cases h : p.2 = m
        · have h1 : p.1 = 0 := by omega
          exact absurd (Prod.ext h1 h) hne
        · omega
      rw [hf p.2 h2, mul_zero])
    (fun hnot => absurd hmem hnot)
  exact hsum

omit [Algebra ℚ R] in
lemma coeff_mul_second_derivative_formula (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (f * PowerSeries.derivative (PowerSeries.derivative f)) =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k f *
          (PowerSeries.coeff (m - k + 2) f *
            (((m - k + 2 : ℕ) : R) * ((m - k + 1 : ℕ) : R))) := by
  rw [PowerSeries.coeff_mul]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (fun i j => PowerSeries.coeff i f *
        PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.derivative f))) p.1 p.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f *
      PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.derivative f))) m]
  apply Finset.sum_congr rfl
  intro k hk
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  have hsub : m - k + 1 + 1 = m - k + 2 := by omega
  have hcast1 : ((↑(m - k + 1) : R) + 1) = ((m - k + 2 : ℕ) : R) := by
    rw [show m - k + 2 = (m - k + 1) + 1 by omega]
    push_cast
    ring
  have hcast2 : ((↑(m - k) : R) + 1) = ((m - k + 1 : ℕ) : R) := by
    rw [show m - k + 1 = (m - k) + 1 by omega]
    push_cast
    ring
  rw [hsub, hcast1, hcast2]
  ring

omit [Algebra ℚ R] in
lemma coeff_mul_second_derivative_split (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (f * PowerSeries.derivative (PowerSeries.derivative f)) =
      (∑ k ∈ Finset.range m,
        PowerSeries.coeff (k + 1) f *
          (PowerSeries.coeff (m - k + 1) f *
            (((m - k + 1 : ℕ) : R) * ((m - k : ℕ) : R)))) +
      PowerSeries.coeff 0 f * (((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) *
        PowerSeries.coeff (m + 2) f := by
  rw [coeff_mul_second_derivative_formula, Finset.sum_range_succ']
  have h0 : PowerSeries.coeff 0 f *
      (PowerSeries.coeff (m - 0 + 2) f *
        (((m - 0 + 2 : ℕ) : R) * ((m - 0 + 1 : ℕ) : R))) =
      PowerSeries.coeff 0 f * (((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) *
        PowerSeries.coeff (m + 2) f := by
    simp only [Nat.sub_zero]
    ring
  rw [h0]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k < m := Finset.mem_range.mp hk
  have h1 : m - (k + 1) + 2 = m - k + 1 := by omega
  have h2 : m - (k + 1) + 1 = m - k := by omega
  rw [h1, h2]

noncomputable def sigmaLogPart (A B : R) : PowerSeries R :=
  integratePS (integratePS (-(wpRegular A B)))

noncomputable def sigmaExp (A B : R) : PowerSeries R :=
  (PowerSeries.exp R).subst (sigmaLogPart A B)

noncomputable def weierstrassSigma (A B : R) : PowerSeries R :=
  PowerSeries.X * sigmaExp A B

lemma constantCoeff_sigmaLogPart (A B : R) :
    PowerSeries.constantCoeff (sigmaLogPart A B) = 0 :=
  constantCoeff_integratePS _

lemma derivative_sigmaLogPart (A B : R) :
    PowerSeries.derivative (sigmaLogPart A B) = integratePS (-(wpRegular A B)) :=
  derivative_integratePS _

lemma derivative_derivative_sigmaLogPart (A B : R) :
    PowerSeries.derivative (PowerSeries.derivative (sigmaLogPart A B)) = -(wpRegular A B) := by
  rw [derivative_sigmaLogPart, derivative_integratePS]

lemma derivative_sigmaExp (A B : R) :
    PowerSeries.derivative (sigmaExp A B) =
      sigmaExp A B * integratePS (-(wpRegular A B)) := by
  have hs : PowerSeries.HasSubst (sigmaLogPart A B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_sigmaLogPart A B)
  unfold sigmaExp
  rw [PowerSeries.derivative_subst hs, PowerSeries.derivative_exp, derivative_sigmaLogPart]

lemma derivative_derivative_sigmaExp (A B : R) :
    PowerSeries.derivative (PowerSeries.derivative (sigmaExp A B)) =
      sigmaExp A B * ((integratePS (-(wpRegular A B))) ^ 2 - wpRegular A B) := by
  rw [derivative_sigmaExp]
  calc PowerSeries.derivative (sigmaExp A B * integratePS (-(wpRegular A B)))
      = sigmaExp A B * PowerSeries.derivative (integratePS (-(wpRegular A B))) +
          integratePS (-(wpRegular A B)) * PowerSeries.derivative (sigmaExp A B) := by
        simp [smul_eq_mul]
    _ = sigmaExp A B * (-(wpRegular A B)) +
          integratePS (-(wpRegular A B)) * (sigmaExp A B * integratePS (-(wpRegular A B))) := by
        rw [derivative_integratePS, derivative_sigmaExp]
    _ = sigmaExp A B * ((integratePS (-(wpRegular A B))) ^ 2 - wpRegular A B) := by ring

theorem weierstrassSigma_ode (A B : R) :
    PowerSeries.X ^ 2 *
        (PowerSeries.derivative (weierstrassSigma A B) ^ 2 -
          weierstrassSigma A B *
            PowerSeries.derivative (PowerSeries.derivative (weierstrassSigma A B))) =
      (1 + PowerSeries.X ^ 2 * wpRegular A B) * (weierstrassSigma A B) ^ 2 := by
  have hsig : weierstrassSigma A B = PowerSeries.X * sigmaExp A B := rfl
  have hd1 : PowerSeries.derivative (weierstrassSigma A B) =
      sigmaExp A B + PowerSeries.X * PowerSeries.derivative (sigmaExp A B) := by
    rw [hsig]
    have h := Derivation.leibniz (PowerSeries.derivative (R := R)) PowerSeries.X (sigmaExp A B)
    rw [smul_eq_mul, smul_eq_mul, PowerSeries.derivative_X, mul_one] at h
    rw [h, add_comm]
  have hd2 : PowerSeries.derivative (PowerSeries.derivative (weierstrassSigma A B)) =
      2 * PowerSeries.derivative (sigmaExp A B) +
        PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative (sigmaExp A B)) := by
    rw [hd1, map_add]
    have h := Derivation.leibniz (PowerSeries.derivative (R := R)) PowerSeries.X
      (PowerSeries.derivative (sigmaExp A B))
    rw [smul_eq_mul, smul_eq_mul, PowerSeries.derivative_X, mul_one] at h
    rw [h]
    ring
  rw [hd2, hd1, hsig, derivative_derivative_sigmaExp, derivative_sigmaExp]
  ring

/-! ### Coefficients of the sigma exponential -/

lemma algebraMap_mul_rat_mul (q r : ℚ) (A : R) :
    (algebraMap ℚ R q * A) * algebraMap ℚ R r = algebraMap ℚ R (q * r) * A := by
  calc (algebraMap ℚ R q * A) * algebraMap ℚ R r
      = (algebraMap ℚ R q * algebraMap ℚ R r) * A := by ring
    _ = algebraMap ℚ R (q * r) * A := by rw [← map_mul]

lemma algebraMap_mul_rat_mul_sq (q r : ℚ) (A : R) :
    (algebraMap ℚ R q * A ^ 2) * algebraMap ℚ R r = algebraMap ℚ R (q * r) * A ^ 2 := by
  calc (algebraMap ℚ R q * A ^ 2) * algebraMap ℚ R r
      = (algebraMap ℚ R q * algebraMap ℚ R r) * A ^ 2 := by ring
    _ = algebraMap ℚ R (q * r) * A ^ 2 := by rw [← map_mul]

lemma eq_zero_of_mul_succ_eq_zero (k : ℕ) {x : R} (h : x * ((k : R) + 1) = 0) : x = 0 := by
  have hcancel := algebraMap_inv_mul_natCast_succ (R := R) k
  have hcast : ((k : R) + 1) = ((k + 1 : ℕ) : R) := by push_cast; ring
  calc x = x * (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * ((k + 1 : ℕ) : R)) := by
        rw [hcancel, mul_one]
    _ = (x * ((k + 1 : ℕ) : R)) * algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) := by ring
    _ = (x * ((k : R) + 1)) * algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) := by rw [hcast]
    _ = 0 := by rw [h, zero_mul]

lemma eq_mul_inv_of_mul_succ_eq (k : ℕ) {x y : R} (h : x * ((k : R) + 1) = y) :
    x = y * algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) := by
  have hcancel := algebraMap_inv_mul_natCast_succ (R := R) k
  have hcast : ((k : R) + 1) = ((k + 1 : ℕ) : R) := by push_cast; ring
  calc x = x * (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * ((k + 1 : ℕ) : R)) := by
        rw [hcancel, mul_one]
    _ = (x * ((k + 1 : ℕ) : R)) * algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) := by ring
    _ = (x * ((k : R) + 1)) * algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) := by rw [hcast]
    _ = y * algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) := by rw [h]

noncomputable def sigmaG (A B : R) : PowerSeries R :=
  integratePS (-(wpRegular A B))

lemma g_coeff_0 (A B : R) : PowerSeries.coeff 0 (sigmaG A B) = 0 :=
  coeff_zero_integratePS _

lemma g_constantCoeff (A B : R) : PowerSeries.constantCoeff (sigmaG A B) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact g_coeff_0 A B

lemma g_coeff_1 (A B : R) : PowerSeries.coeff 1 (sigmaG A B) = 0 := by
  rw [sigmaG, show (1 : ℕ) = 0 + 1 by norm_num, coeff_succ_integratePS, map_neg,
    wpRegular_coeff_0]
  norm_num

lemma g_coeff_2 (A B : R) : PowerSeries.coeff 2 (sigmaG A B) = 0 := by
  rw [sigmaG, show (2 : ℕ) = 1 + 1 by norm_num, coeff_succ_integratePS, map_neg,
    wpRegular_coeff_1]
  norm_num

lemma g_coeff_3 (A B : R) :
    PowerSeries.coeff 3 (sigmaG A B) = algebraMap ℚ R (1 / 15) * A := by
  rw [sigmaG, show (3 : ℕ) = 2 + 1 by norm_num, coeff_succ_integratePS, map_neg,
    wpRegular_coeff_2]
  have hneg : -(algebraMap ℚ R (-1 / 5) * A) = algebraMap ℚ R (1 / 5) * A := by
    rw [show (1 / 5 : ℚ) = -(-1 / 5) by norm_num, map_neg]
    ring
  rw [hneg, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

lemma g_coeff_4 (A B : R) : PowerSeries.coeff 4 (sigmaG A B) = 0 := by
  rw [sigmaG, show (4 : ℕ) = 3 + 1 by norm_num, coeff_succ_integratePS, map_neg,
    wpRegular_coeff_3]
  norm_num

lemma g_coeff_5 (A B : R) :
    PowerSeries.coeff 5 (sigmaG A B) = algebraMap ℚ R (1 / 35) * B := by
  rw [sigmaG, show (5 : ℕ) = 4 + 1 by norm_num, coeff_succ_integratePS, map_neg,
    wpRegular_coeff_4]
  have hneg : -(algebraMap ℚ R (-1 / 7) * B) = algebraMap ℚ R (1 / 7) * B := by
    rw [show (1 / 7 : ℚ) = -(-1 / 7) by norm_num, map_neg]
    ring
  rw [hneg, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

lemma g_coeff_6 (A B : R) : PowerSeries.coeff 6 (sigmaG A B) = 0 := by
  rw [sigmaG, show (6 : ℕ) = 5 + 1 by norm_num, coeff_succ_integratePS, map_neg,
    wpRegular_coeff_5]
  norm_num

lemma g_coeff_7 (A B : R) :
    PowerSeries.coeff 7 (sigmaG A B) = algebraMap ℚ R (-1 / 525) * A ^ 2 := by
  rw [sigmaG, show (7 : ℕ) = 6 + 1 by norm_num, coeff_succ_integratePS, map_neg,
    wpRegular_coeff_6]
  have hneg : -(algebraMap ℚ R (1 / 75) * A ^ 2) = algebraMap ℚ R (-1 / 75) * A ^ 2 := by
    rw [show (-1 / 75 : ℚ) = -(1 / 75) by norm_num, map_neg]
    ring
  rw [hneg, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

lemma sigmaG_support_three (A B : R) :
    ∀ i < 3, PowerSeries.coeff i (sigmaG A B) = 0 := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact g_coeff_0 A B
  · exact g_coeff_1 A B
  · exact g_coeff_2 A B

lemma sigmaExp_coeff_0 (A B : R) : PowerSeries.coeff 0 (sigmaExp A B) = 1 := by
  have hc : PowerSeries.constantCoeff (sigmaExp A B) = 1 := by
    unfold sigmaExp
    change MvPowerSeries.constantCoeff (PowerSeries.subst (sigmaLogPart A B) (PowerSeries.exp R)) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_sigmaLogPart A B)]
    simp [PowerSeries.constantCoeff_exp]
  rw [PowerSeries.coeff_zero_eq_constantCoeff, hc]

lemma sigmaExp_constantCoeff (A B : R) : PowerSeries.constantCoeff (sigmaExp A B) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact sigmaExp_coeff_0 A B

lemma coeff_derivative_sigmaExp (A B : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (sigmaExp A B) * ((n : R) + 1) =
      PowerSeries.coeff n (sigmaExp A B * sigmaG A B) := by
  rw [← PowerSeries.coeff_derivative (sigmaExp A B) n]
  rw [derivative_sigmaExp]
  rfl

omit [Algebra ℚ R] in
lemma coeff_mul_sigmaG_range (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) p.1 p.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n]

lemma sigmaExp_coeff_1 (A B : R) : PowerSeries.coeff 1 (sigmaExp A B) = 0 := by
  have h := coeff_derivative_sigmaExp A B 0
  have hz : PowerSeries.coeff 0 (sigmaExp A B * sigmaG A B) = 0 := by
    rw [coeff_mul_eq_zero_of_support (a := sigmaExp A B) (b := sigmaG A B) (s := 0) (t := 3)
      (m := 0) (fun j hj => (Nat.not_lt_zero j hj).elim) (sigmaG_support_three A B) (by norm_num)]
  rw [hz] at h
  exact eq_zero_of_mul_succ_eq_zero 0 h

lemma sigmaExp_coeff_2 (A B : R) : PowerSeries.coeff 2 (sigmaExp A B) = 0 := by
  have h := coeff_derivative_sigmaExp A B 1
  have hz : PowerSeries.coeff 1 (sigmaExp A B * sigmaG A B) = 0 := by
    rw [coeff_mul_eq_zero_of_support (a := sigmaExp A B) (b := sigmaG A B) (s := 0) (t := 3)
      (m := 1) (fun j hj => (Nat.not_lt_zero j hj).elim) (sigmaG_support_three A B) (by norm_num)]
  rw [hz] at h
  exact eq_zero_of_mul_succ_eq_zero 1 h

lemma sigmaExp_coeff_3 (A B : R) : PowerSeries.coeff 3 (sigmaExp A B) = 0 := by
  have h := coeff_derivative_sigmaExp A B 2
  have hz : PowerSeries.coeff 2 (sigmaExp A B * sigmaG A B) = 0 := by
    rw [coeff_mul_eq_zero_of_support (a := sigmaExp A B) (b := sigmaG A B) (s := 0) (t := 3)
      (m := 2) (fun j hj => (Nat.not_lt_zero j hj).elim) (sigmaG_support_three A B) (by norm_num)]
  rw [hz] at h
  exact eq_zero_of_mul_succ_eq_zero 2 h

lemma sigmaExp_coeff_4 (A B : R) :
    PowerSeries.coeff 4 (sigmaExp A B) = algebraMap ℚ R (1 / 60) * A := by
  have h := coeff_derivative_sigmaExp A B 3
  have hprod : PowerSeries.coeff 3 (sigmaExp A B * sigmaG A B) =
      algebraMap ℚ R (1 / 15) * A := by
    rw [coeff_mul_sigmaG_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [sigmaExp_constantCoeff, sigmaExp_coeff_1, sigmaExp_coeff_2, sigmaExp_coeff_3,
      g_constantCoeff, g_coeff_1, g_coeff_2, g_coeff_3]
    ring
  rw [hprod] at h
  have hu := eq_mul_inv_of_mul_succ_eq 3 h
  rw [hu, algebraMap_mul_rat_mul]
  congr 1
  norm_num

lemma sigmaExp_coeff_5 (A B : R) : PowerSeries.coeff 5 (sigmaExp A B) = 0 := by
  have h := coeff_derivative_sigmaExp A B 4
  have hprod : PowerSeries.coeff 4 (sigmaExp A B * sigmaG A B) = 0 := by
    rw [coeff_mul_sigmaG_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [sigmaExp_constantCoeff, sigmaExp_coeff_1, sigmaExp_coeff_2, sigmaExp_coeff_3,
      sigmaExp_coeff_4, g_constantCoeff, g_coeff_1, g_coeff_2, g_coeff_3, g_coeff_4]
    ring
  rw [hprod] at h
  exact eq_zero_of_mul_succ_eq_zero 4 h

lemma sigmaExp_coeff_6 (A B : R) :
    PowerSeries.coeff 6 (sigmaExp A B) = algebraMap ℚ R (1 / 210) * B := by
  have h := coeff_derivative_sigmaExp A B 5
  have hprod : PowerSeries.coeff 5 (sigmaExp A B * sigmaG A B) =
      algebraMap ℚ R (1 / 35) * B := by
    rw [coeff_mul_sigmaG_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [sigmaExp_constantCoeff, sigmaExp_coeff_1, sigmaExp_coeff_2, sigmaExp_coeff_3,
      sigmaExp_coeff_4, sigmaExp_coeff_5, g_constantCoeff, g_coeff_1, g_coeff_2, g_coeff_3,
      g_coeff_4, g_coeff_5]
    ring
  rw [hprod] at h
  have hu := eq_mul_inv_of_mul_succ_eq 5 h
  rw [hu, algebraMap_mul_rat_mul]
  congr 1
  norm_num

lemma sigmaExp_coeff_7 (A B : R) : PowerSeries.coeff 7 (sigmaExp A B) = 0 := by
  have h := coeff_derivative_sigmaExp A B 6
  have hprod : PowerSeries.coeff 6 (sigmaExp A B * sigmaG A B) = 0 := by
    rw [coeff_mul_sigmaG_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [sigmaExp_constantCoeff, sigmaExp_coeff_1, sigmaExp_coeff_2, sigmaExp_coeff_3,
      sigmaExp_coeff_4, sigmaExp_coeff_5, sigmaExp_coeff_6,
      g_constantCoeff, g_coeff_1, g_coeff_2, g_coeff_3, g_coeff_4, g_coeff_5, g_coeff_6]
    ring
  rw [hprod] at h
  exact eq_zero_of_mul_succ_eq_zero 6 h

lemma sigmaExp_coeff_8 (A B : R) :
    PowerSeries.coeff 8 (sigmaExp A B) = algebraMap ℚ R (-1 / 10080) * A ^ 2 := by
  have h := coeff_derivative_sigmaExp A B 7
  have hprod : PowerSeries.coeff 7 (sigmaExp A B * sigmaG A B) =
      algebraMap ℚ R (-1 / 1260) * A ^ 2 := by
    rw [coeff_mul_sigmaG_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [sigmaExp_constantCoeff, sigmaExp_coeff_1, sigmaExp_coeff_2, sigmaExp_coeff_3,
      sigmaExp_coeff_4, sigmaExp_coeff_5, sigmaExp_coeff_6, sigmaExp_coeff_7,
      g_constantCoeff, g_coeff_1, g_coeff_2, g_coeff_3, g_coeff_4, g_coeff_5, g_coeff_6, g_coeff_7]
    have hscalar : algebraMap ℚ R (-1 / 525) +
        algebraMap ℚ R (1 / 60) * algebraMap ℚ R (1 / 15) =
        -(algebraMap ℚ R (1 / 1260)) := by
      rw [← map_neg, ← map_mul, ← map_add]
      congr 1
      norm_num
    have h1 : algebraMap ℚ R (-1 / 525) * A ^ 2 +
        (algebraMap ℚ R (1 / 60) * A) * (algebraMap ℚ R (1 / 15) * A) =
        -(algebraMap ℚ R (1 / 1260) * A ^ 2) := by
      calc algebraMap ℚ R (-1 / 525) * A ^ 2 +
            (algebraMap ℚ R (1 / 60) * A) * (algebraMap ℚ R (1 / 15) * A)
          = (algebraMap ℚ R (-1 / 525) +
              algebraMap ℚ R (1 / 60) * algebraMap ℚ R (1 / 15)) * A ^ 2 := by ring
        _ = -(algebraMap ℚ R (1 / 1260)) * A ^ 2 := by rw [hscalar]
        _ = -(algebraMap ℚ R (1 / 1260) * A ^ 2) := by ring
    simpa only [one_mul, zero_mul, mul_zero, add_zero] using h1
  rw [hprod] at h
  have hu := eq_mul_inv_of_mul_succ_eq 7 h
  rw [hu, algebraMap_mul_rat_mul_sq]
  congr 1
  norm_num

lemma weierstrassSigma_coeff_0 (A B : R) :
    PowerSeries.coeff 0 (weierstrassSigma A B) = 0 := by
  rw [weierstrassSigma, PowerSeries.coeff_zero_X_mul]

lemma weierstrassSigma_coeff_1 (A B : R) :
    PowerSeries.coeff 1 (weierstrassSigma A B) = 1 := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_0]

lemma weierstrassSigma_coeff_2 (A B : R) :
    PowerSeries.coeff 2 (weierstrassSigma A B) = 0 := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_1]

lemma weierstrassSigma_coeff_3 (A B : R) :
    PowerSeries.coeff 3 (weierstrassSigma A B) = 0 := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_2]

lemma weierstrassSigma_coeff_4 (A B : R) :
    PowerSeries.coeff 4 (weierstrassSigma A B) = 0 := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_3]

lemma weierstrassSigma_coeff_5 (A B : R) :
    PowerSeries.coeff 5 (weierstrassSigma A B) = algebraMap ℚ R (1 / 60) * A := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_4]

lemma weierstrassSigma_coeff_6 (A B : R) :
    PowerSeries.coeff 6 (weierstrassSigma A B) = 0 := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_5]

lemma weierstrassSigma_coeff_7 (A B : R) :
    PowerSeries.coeff 7 (weierstrassSigma A B) = algebraMap ℚ R (1 / 210) * B := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_6]

lemma weierstrassSigma_coeff_8 (A B : R) :
    PowerSeries.coeff 8 (weierstrassSigma A B) = 0 := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_7]

lemma weierstrassSigma_coeff_9 (A B : R) :
    PowerSeries.coeff 9 (weierstrassSigma A B) =
      algebraMap ℚ R (-1 / 10080) * A ^ 2 := by
  rw [weierstrassSigma, PowerSeries.coeff_succ_X_mul, sigmaExp_coeff_8]

theorem weierstrassSigma_coeffs (A B : R) :
    PowerSeries.coeff 0 (weierstrassSigma A B) = 0 ∧
      PowerSeries.coeff 1 (weierstrassSigma A B) = 1 ∧
      PowerSeries.coeff 2 (weierstrassSigma A B) = 0 ∧
      PowerSeries.coeff 3 (weierstrassSigma A B) = 0 ∧
      PowerSeries.coeff 4 (weierstrassSigma A B) = 0 ∧
      PowerSeries.coeff 5 (weierstrassSigma A B) = algebraMap ℚ R (1 / 60) * A ∧
      PowerSeries.coeff 6 (weierstrassSigma A B) = 0 ∧
      PowerSeries.coeff 7 (weierstrassSigma A B) = algebraMap ℚ R (1 / 210) * B ∧
      PowerSeries.coeff 8 (weierstrassSigma A B) = 0 ∧
      PowerSeries.coeff 9 (weierstrassSigma A B) =
        algebraMap ℚ R (-1 / 10080) * A ^ 2 :=
  ⟨weierstrassSigma_coeff_0 A B, weierstrassSigma_coeff_1 A B, weierstrassSigma_coeff_2 A B,
    weierstrassSigma_coeff_3 A B, weierstrassSigma_coeff_4 A B, weierstrassSigma_coeff_5 A B,
    weierstrassSigma_coeff_6 A B, weierstrassSigma_coeff_7 A B, weierstrassSigma_coeff_8 A B,
    weierstrassSigma_coeff_9 A B⟩

omit [Algebra ℚ R] in
lemma sigma_ode_mul_X_iff {σ u r : PowerSeries R} (hσ : σ = PowerSeries.X * u) :
    PowerSeries.X ^ 2 * (PowerSeries.derivative σ ^ 2 -
        σ * PowerSeries.derivative (PowerSeries.derivative σ)) =
      (1 + PowerSeries.X ^ 2 * r) * σ ^ 2 ↔
    (PowerSeries.derivative u) ^ 2 -
        u * PowerSeries.derivative (PowerSeries.derivative u) = r * u ^ 2 := by
  subst hσ
  have hd1 : PowerSeries.derivative (PowerSeries.X * u) =
      u + PowerSeries.X * PowerSeries.derivative u := by
    have h := Derivation.leibniz (PowerSeries.derivative (R := R)) PowerSeries.X u
    rw [smul_eq_mul, smul_eq_mul, PowerSeries.derivative_X, mul_one] at h
    rw [h, add_comm]
  have hd2 : PowerSeries.derivative (PowerSeries.derivative (PowerSeries.X * u)) =
      2 * PowerSeries.derivative u +
        PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative u) := by
    rw [hd1, map_add]
    have h := Derivation.leibniz (PowerSeries.derivative (R := R)) PowerSeries.X
      (PowerSeries.derivative u)
    rw [smul_eq_mul, smul_eq_mul, PowerSeries.derivative_X, mul_one] at h
    rw [h]
    ring
  rw [hd2, hd1]
  have hdiff : PowerSeries.X ^ 2 * ((u + PowerSeries.X * PowerSeries.derivative u) ^ 2 -
        PowerSeries.X * u * (2 * PowerSeries.derivative u +
          PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative u))) -
      (1 + PowerSeries.X ^ 2 * r) * (PowerSeries.X * u) ^ 2 =
      PowerSeries.X ^ 4 * ((PowerSeries.derivative u) ^ 2 -
        u * PowerSeries.derivative (PowerSeries.derivative u) - r * u ^ 2) := by ring
  constructor
  · intro hEq
    have hzero : PowerSeries.X ^ 4 * ((PowerSeries.derivative u) ^ 2 -
        u * PowerSeries.derivative (PowerSeries.derivative u) - r * u ^ 2) = 0 := by
      rw [← hdiff, hEq, sub_self]
    have hcancel : (PowerSeries.derivative u) ^ 2 -
        u * PowerSeries.derivative (PowerSeries.derivative u) - r * u ^ 2 = 0 :=
      PowerSeries.X_pow_mul_cancel (k := 4) (by simpa using hzero)
    exact sub_eq_zero.mp hcancel
  · intro h
    have hzero : (PowerSeries.derivative u) ^ 2 -
        u * PowerSeries.derivative (PowerSeries.derivative u) - r * u ^ 2 = 0 :=
      sub_eq_zero.mpr h
    rw [← sub_eq_zero, hdiff, hzero, mul_zero]

lemma ode_solution_unique {u v r : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 1) (hv0 : PowerSeries.coeff 0 v = 1)
    (hu1 : PowerSeries.coeff 1 u = 0) (hv1 : PowerSeries.coeff 1 v = 0)
    (hu : (PowerSeries.derivative u) ^ 2 -
        u * PowerSeries.derivative (PowerSeries.derivative u) = r * u ^ 2)
    (hv : (PowerSeries.derivative v) ^ 2 -
        v * PowerSeries.derivative (PowerSeries.derivative v) = r * v ^ 2) :
    u = v := by
  let w : PowerSeries R := u - v
  have hlin : (PowerSeries.derivative u + PowerSeries.derivative v) *
        PowerSeries.derivative w -
      PowerSeries.derivative (PowerSeries.derivative u) * w -
      v * PowerSeries.derivative (PowerSeries.derivative w) -
      r * (u + v) * w = 0 := by
    dsimp [w]
    simp only [map_sub]
    linear_combination (norm := ring) hu - hv
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn2 : n < 2
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · rw [hu0, hv0]
      · rw [hu1, hv1]
    · have hn2' : 2 ≤ n := by omega
      let m := n - 2
      have hmn : n = m + 2 := by omega
      have hw_below : ∀ i < n, PowerSeries.coeff i w = 0 := by
        intro i hi
        dsimp [w]
        rw [map_sub, ih i hi, sub_self]
      have hlin_m := congrArg (PowerSeries.coeff m) hlin
      -- show coeff m (v * w'') = a * w_n and all other terms 0
      have hw''_support : ∀ i < m, PowerSeries.coeff i
          (PowerSeries.derivative (PowerSeries.derivative w)) = 0 := by
        intro i hi
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
        have hlt : i + 2 < n := by omega
        have hw := hw_below (i + 2) hlt
        rw [hw]
        ring
      have hvw'' : PowerSeries.coeff m (v * PowerSeries.derivative (PowerSeries.derivative w)) =
          PowerSeries.coeff 0 v * PowerSeries.coeff m
            (PowerSeries.derivative (PowerSeries.derivative w)) :=
        coeff_mul_eq_coeff_zero_mul_coeff_of_support hw''_support
      have hcoeff_w'' : PowerSeries.coeff m
          (PowerSeries.derivative (PowerSeries.derivative w)) =
          (((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) * PowerSeries.coeff n w := by
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
        have hstep : m + 1 + 1 = n := by omega
        rw [hstep]
        have hc1 : (((m + 1 : ℕ) : R) + 1) = ((m + 2 : ℕ) : R) := by push_cast; ring
        have hc2 : ((m : R) + 1) = ((m + 1 : ℕ) : R) := by push_cast; ring
        rw [hc1, hc2, hmn]
        ring
      have hterm1 : PowerSeries.coeff m ((PowerSeries.derivative u + PowerSeries.derivative v) *
          PowerSeries.derivative w) = 0 := by
        have hw'_supp : ∀ i < n - 1, PowerSeries.coeff i (PowerSeries.derivative w) = 0 := by
          intro i hi
          rw [PowerSeries.coeff_derivative]
          have hlt : i + 1 < n := by omega
          rw [hw_below (i + 1) hlt]
          ring
        exact coeff_mul_eq_zero_of_support (s := 0) (t := n - 1) (m := m)
          (fun j hj => (Nat.not_lt_zero j hj).elim) hw'_supp (by omega)
      have hterm2 : PowerSeries.coeff m
          (PowerSeries.derivative (PowerSeries.derivative u) * w) = 0 :=
        coeff_mul_eq_zero_of_support (s := 0) (t := n) (m := m)
          (fun j hj => (Nat.not_lt_zero j hj).elim) hw_below (by omega)
      have hterm4 : PowerSeries.coeff m (r * (u + v) * w) = 0 :=
        coeff_mul_eq_zero_of_support (s := 0) (t := n) (m := m)
          (fun j hj => (Nat.not_lt_zero j hj).elim) hw_below (by omega)
      rw [map_sub, map_sub, map_sub] at hlin_m
      rw [hterm1, hterm2, hterm4, hvw'', hcoeff_w'', hv0, one_mul] at hlin_m
      rw [map_zero] at hlin_m
      have hmul : PowerSeries.coeff n w * (((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) = 0 := by
        linear_combination (norm := ring) -hlin_m
      have hinv : (((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) *
          (algebraMap ℚ R (((m + 2 : ℕ) : ℚ)⁻¹) *
            algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹)) = 1 := by
        have h1 := algebraMap_inv_mul_natCast_succ (R := R) (m + 1)
        have h2 := algebraMap_inv_mul_natCast_succ (R := R) m
        calc (((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) *
              (algebraMap ℚ R (((m + 2 : ℕ) : ℚ)⁻¹) *
                algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹))
            = (algebraMap ℚ R (((m + 2 : ℕ) : ℚ)⁻¹) * ((m + 2 : ℕ) : R)) *
                (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R)) := by ring
          _ = 1 := by rw [h1, h2, one_mul]
      have hwzero : PowerSeries.coeff n w = 0 := by
        calc PowerSeries.coeff n w =
              PowerSeries.coeff n w * ((((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) *
                (algebraMap ℚ R (((m + 2 : ℕ) : ℚ)⁻¹) *
                  algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹))) := by rw [hinv, mul_one]
          _ = (PowerSeries.coeff n w * (((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R))) *
                (algebraMap ℚ R (((m + 2 : ℕ) : ℚ)⁻¹) *
                  algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹)) := by ring
          _ = 0 := by rw [hmul, zero_mul]
      have hsub : PowerSeries.coeff n (u - v) = 0 := by simpa [w] using hwzero
      rw [map_sub] at hsub
      exact sub_eq_zero.mp hsub

theorem weierstrassSigma_exists_unique (A B : R) :
    ∃! σ : PowerSeries R,
      PowerSeries.coeff 0 σ = 0 ∧ PowerSeries.coeff 1 σ = 1 ∧
        PowerSeries.coeff 2 σ = 0 ∧
        PowerSeries.X ^ 2 * (PowerSeries.derivative σ ^ 2 -
            σ * PowerSeries.derivative (PowerSeries.derivative σ)) =
          (1 + PowerSeries.X ^ 2 * wpRegular A B) * σ ^ 2 := by
  refine ⟨weierstrassSigma A B,
    ⟨weierstrassSigma_coeff_0 A B, weierstrassSigma_coeff_1 A B,
      weierstrassSigma_coeff_2 A B, weierstrassSigma_ode A B⟩, ?_⟩
  intro σ hσ
  rcases hσ with ⟨hσ0, hσ1, hσ2, hode⟩
  let uσ : PowerSeries R := divX σ
  have hσ_eq : σ = PowerSeries.X * uσ := by
    have h := eq_X_pow_mul_mk_of_coeff_lt_zero (f := σ) (k := 1) (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      exact hσ0)
    simpa [uσ, divX, pow_one] using h
  have huσ0 : PowerSeries.coeff 0 uσ = 1 := by
    dsimp [uσ]
    rw [divX, PowerSeries.coeff_mk, zero_add, hσ1]
  have huσ1 : PowerSeries.coeff 1 uσ = 0 := by
    dsimp [uσ]
    rw [divX, PowerSeries.coeff_mk, show (1 : ℕ) + 1 = 2 by norm_num, hσ2]
  have hode_uσ := (sigma_ode_mul_X_iff (σ := σ) (u := uσ) (r := wpRegular A B) hσ_eq).mp hode
  have hsig_eq : weierstrassSigma A B = PowerSeries.X * sigmaExp A B := rfl
  have hode_uSig : (PowerSeries.derivative (sigmaExp A B)) ^ 2 -
      sigmaExp A B * PowerSeries.derivative (PowerSeries.derivative (sigmaExp A B)) =
      wpRegular A B * (sigmaExp A B) ^ 2 := by
    rw [derivative_derivative_sigmaExp, derivative_sigmaExp]
    ring
  have hsigExp0 : PowerSeries.coeff 0 (sigmaExp A B) = 1 := sigmaExp_coeff_0 A B
  have hsigExp1 : PowerSeries.coeff 1 (sigmaExp A B) = 0 := sigmaExp_coeff_1 A B
  have hsigma_exp : σ = weierstrassSigma A B := by
    have hu_eq := ode_solution_unique (u := uσ) (v := sigmaExp A B) (r := wpRegular A B)
      huσ0 hsigExp0 huσ1 hsigExp1 hode_uσ hode_uSig
    rw [hσ_eq, hsig_eq, hu_eq]
  exact hsigma_exp

end SigmaSeries

/-! ## Part 4. Complex curve-identification scaling and S-duality -/

section ComplexCurveScaling

noncomputable def u256 : ℂ := (((2 : ℝ) ^ ((2 : ℝ) / 3)) : ℝ)

lemma u256_pow_twelve : u256 ^ 12 = 256 := by
  have h : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 12 = (256 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have h8 : (2 : ℝ) / 3 * (12 : ℕ) = (8 : ℝ) := by norm_num
    rw [h8]
    norm_num
  rw [u256, ← Complex.ofReal_pow, h]
  norm_num

def scaleUHP (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨((ℓ : ℝ) : ℂ) * (τ : ℂ), by
    rw [Complex.im_ofReal_mul]
    exact mul_pos (Nat.cast_pos.mpr hℓ) τ.im_pos⟩

lemma coe_scaleUHP (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : UpperHalfPlane) :
    (scaleUHP ℓ hℓ τ : ℂ) = (ℓ : ℂ) * (τ : ℂ) := rfl

noncomputable def qLogDiv (q : ℂ) : ℂ := Complex.log q / (2 * ↑Real.pi * Complex.I)

lemma qLogDiv_im (q : ℂ) :
    (qLogDiv q).im = -Real.log ‖q‖ / (2 * Real.pi) := by
  unfold qLogDiv
  rw [Complex.div_im]
  have hns : Complex.normSq (2 * ↑Real.pi * Complex.I) = (2 * Real.pi) ^ 2 := by
    rw [show (2 * ↑Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    ring
  rw [hns]
  have hre : (Complex.log q).re = Real.log ‖q‖ := Complex.log_re q
  have him : (Complex.log q).im = q.arg := Complex.log_im q
  have hwre : (2 * ↑Real.pi * Complex.I : ℂ).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_im, Complex.I_re]
  have hwim : (2 * ↑Real.pi * Complex.I : ℂ).im = 2 * Real.pi := by
    simp [Complex.mul_im, Complex.ofReal_re, Complex.I_im]
  rw [hre, him, hwre, hwim]
  field_simp
  ring

lemma qLogDiv_im_pos (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) : 0 < (qLogDiv q).im := by
  rw [qLogDiv_im]
  exact div_pos (by linarith [Real.log_neg hq0 hq1]) (by positivity)

noncomputable def tauOfQ (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) : UpperHalfPlane :=
  ⟨qLogDiv q, qLogDiv_im_pos q hq0 hq1⟩

lemma qParam_tauOfQ (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Function.Periodic.qParam 1 (tauOfQ q hq0 hq1 : ℂ) = q := by
  have hqne : q ≠ 0 := norm_ne_zero_iff.mp hq0.ne'
  have hden : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  change Complex.exp (2 * ↑Real.pi * Complex.I * qLogDiv q / (1 : ℂ)) = q
  dsimp [qLogDiv]
  rw [div_one, mul_div_cancel₀ _ hden, Complex.exp_log hqne]

noncomputable def curveEqTau (τ : UpperHalfPlane) : WeierstrassCurve ℂ :=
  shortCurve (-(u256 ^ 4 / 48) * ModularForm.E₄ τ) (-(u256 ^ 6 / 864) * ModularForm.E₆ τ)

noncomputable def curveEq (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) : WeierstrassCurve ℂ :=
  curveEqTau (tauOfQ q hq0 hq1)

noncomputable def curveEqIsogTau (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : UpperHalfPlane) : WeierstrassCurve ℂ :=
  shortCurve ((ℓ : ℂ) ^ 4 * (curveEqTau (scaleUHP ℓ hℓ τ)).a₄)
    ((ℓ : ℂ) ^ 6 * (curveEqTau (scaleUHP ℓ hℓ τ)).a₆)

noncomputable def curveEqIsog (ℓ : ℕ) (hℓ : 0 < ℓ) (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    WeierstrassCurve ℂ :=
  curveEqIsogTau ℓ hℓ (tauOfQ q hq0 hq1)

theorem curveEqTau_delta (τ : UpperHalfPlane) :
    (curveEqTau τ).Δ = 256 * ModularForm.discriminant τ := by
  rw [curveEqTau, shortCurve_delta, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  have hu := u256_pow_twelve
  have h4 : (u256 ^ 4) ^ 3 = 256 := by rw [← pow_mul, show 4 * 3 = 12 by norm_num, hu]
  have h6 : (u256 ^ 6) ^ 2 = 256 := by rw [← pow_mul, show 6 * 2 = 12 by norm_num, hu]
  have hE4 : (-(u256 ^ 4 / 48 : ℂ) * ModularForm.E₄ τ) ^ 3 =
      -(256 / 48 ^ 3) * ModularForm.E₄ τ ^ 3 := by
    rw [show (-(u256 ^ 4 / 48 : ℂ) * ModularForm.E₄ τ) ^ 3 =
      -((u256 ^ 4) ^ 3) / 48 ^ 3 * ModularForm.E₄ τ ^ 3 by ring]
    rw [h4]
    norm_num
  have hE6 : (-(u256 ^ 6 / 864 : ℂ) * ModularForm.E₆ τ) ^ 2 =
      256 / 864 ^ 2 * ModularForm.E₆ τ ^ 2 := by
    rw [show (-(u256 ^ 6 / 864 : ℂ) * ModularForm.E₆ τ) ^ 2 =
      (u256 ^ 6) ^ 2 / 864 ^ 2 * ModularForm.E₆ τ ^ 2 by ring]
    rw [h6]
  rw [hE4, hE6]
  field_simp
  ring

theorem curveEqIsogTau_delta (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : UpperHalfPlane) :
    (curveEqIsogTau ℓ hℓ τ).Δ =
      (ℓ : ℂ) ^ 12 * (curveEqTau (scaleUHP ℓ hℓ τ)).Δ := by
  have hleft : (curveEqIsogTau ℓ hℓ τ).Δ =
      -16 * (4 * ((ℓ : ℂ) ^ 4 * (curveEqTau (scaleUHP ℓ hℓ τ)).a₄) ^ 3 +
        27 * ((ℓ : ℂ) ^ 6 * (curveEqTau (scaleUHP ℓ hℓ τ)).a₆) ^ 2) :=
    shortCurve_delta _ _
  have hright : (curveEqTau (scaleUHP ℓ hℓ τ)).Δ =
      -16 * (4 * (curveEqTau (scaleUHP ℓ hℓ τ)).a₄ ^ 3 +
        27 * (curveEqTau (scaleUHP ℓ hℓ τ)).a₆ ^ 2) :=
    shortCurve_delta _ _
  rw [hleft, hright]
  set a := (curveEqTau (scaleUHP ℓ hℓ τ)).a₄
  set b := (curveEqTau (scaleUHP ℓ hℓ τ)).a₆
  exact (show -16 * (4 * ((ℓ : ℂ) ^ 4 * a) ^ 3 + 27 * ((ℓ : ℂ) ^ 6 * b) ^ 2) =
      (ℓ : ℂ) ^ 12 * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) by ring)

lemma discriminant_periodic : Function.Periodic
    (ModularForm.discriminant ∘ (⇑UpperHalfPlane.ofComplex)) (1 : ℝ) := by
  have h := SlashInvariantFormClass.periodic_comp_ofComplex
    (f := CuspForm.discriminant) (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range)
    (k := 12) one_mem_strictPeriods_SL
  simpa [CuspForm.coe_discriminant] using h

theorem curveEq_delta (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (curveEq q hq0 hq1).Δ = 256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
  rw [curveEq, curveEqTau_delta]
  have heq := UpperHalfPlane.eq_cuspFunction (f := ModularForm.discriminant)
    (tauOfQ q hq0 hq1) (by norm_num : (1 : ℝ) ≠ 0) discriminant_periodic
  rw [qParam_tauOfQ q hq0 hq1] at heq
  exact congrArg (fun x : ℂ => 256 * x) heq.symm

theorem curveEq_delta_eq_qProd (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (curveEq q hq0 hq1).Δ =
      256 * (q * ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24) := by
  rw [curveEq_delta]
  congr 1
  have hball : q ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball]
    simpa using hq1
  exact ModularForm.discriminant_cuspFunction_eqOn hball

theorem curveEq_delta_ne_zero (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (curveEq q hq0 hq1).Δ ≠ 0 := by
  rw [curveEq, curveEqTau_delta]
  exact mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero _)

theorem curveEq_isogeny_delta (ℓ : ℕ) (hℓ : 0 < ℓ) (q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (curveEqIsog ℓ hℓ q hq0 hq1).Δ =
      (ℓ : ℂ) ^ 12 * (256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ)) := by
  let τ := tauOfQ q hq0 hq1
  have hqparam : Function.Periodic.qParam 1 (scaleUHP ℓ hℓ τ : ℂ) = q ^ ℓ := by
    have hle : Function.Periodic.qParam 1 (scaleUHP ℓ hℓ τ : ℂ) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ ℓ := by
      unfold Function.Periodic.qParam
      change Complex.exp (2 * ↑Real.pi * Complex.I * (((ℓ : ℝ) : ℂ) * (τ : ℂ)) / (1 : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / (1 : ℂ)) ^ ℓ
      rw [div_one, div_one]
      have hcong : 2 * ↑Real.pi * Complex.I * (((ℓ : ℝ) : ℂ) * (τ : ℂ)) =
          ((ℓ : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (τ : ℂ)) := by push_cast; ring
      rw [hcong, Complex.exp_nat_mul]
    rw [hle]
    dsimp [τ]
    rw [qParam_tauOfQ q hq0 hq1]
  have heq := UpperHalfPlane.eq_cuspFunction (f := ModularForm.discriminant)
    (scaleUHP ℓ hℓ τ) (by norm_num : (1 : ℝ) ≠ 0) discriminant_periodic
  rw [hqparam] at heq
  calc (curveEqIsog ℓ hℓ q hq0 hq1).Δ
      = (ℓ : ℂ) ^ 12 * (curveEqTau (scaleUHP ℓ hℓ τ)).Δ := by
        rw [curveEqIsog]; exact curveEqIsogTau_delta ℓ hℓ τ
    _ = (ℓ : ℂ) ^ 12 * (256 * ModularForm.discriminant (scaleUHP ℓ hℓ τ)) := by
        rw [curveEqTau_delta]
    _ = (ℓ : ℂ) ^ 12 * (256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ)) := by
        rw [← heq]

theorem curveEq_isogeny_delta_ne_zero (ℓ : ℕ) (hℓ : 0 < ℓ) (q : ℂ)
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (curveEqIsog ℓ hℓ q hq0 hq1).Δ ≠ 0 := by
  rw [curveEqIsog, curveEqIsogTau_delta, curveEqTau_delta]
  exact mul_ne_zero (pow_ne_zero 12 (Nat.cast_ne_zero.mpr hℓ.ne'))
    (mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero _))

lemma discriminant_S_apply (z : UpperHalfPlane) :
    ModularForm.discriminant (ModularGroup.S • z) = (z : ℂ) ^ 12 * ModularForm.discriminant z := by
  have h := congrFun ModularForm.discriminant_S_invariant z
  rw [SlashInvariantForm.slash_S_apply] at h
  rw [← UpperHalfPlane.modular_S_smul] at h
  have hz : (z : ℂ) ≠ 0 := by
    intro h0
    have h0im : (z : ℂ).im = 0 := by simp [h0]
    exact (ne_of_gt (show 0 < (z : ℂ).im from z.im_pos)) h0im
  have hzpow : (z : ℂ) ^ (-12 : ℤ) = ((z : ℂ) ^ 12)⁻¹ := by
    norm_num [zpow_neg]
  rw [hzpow] at h
  have hz12 : (z : ℂ) ^ 12 ≠ 0 := pow_ne_zero 12 hz
  calc ModularForm.discriminant (ModularGroup.S • z)
      = (ModularForm.discriminant (ModularGroup.S • z) * ((z : ℂ) ^ 12)⁻¹) * (z : ℂ) ^ 12 := by
        field_simp [hz12]
    _ = ModularForm.discriminant z * (z : ℂ) ^ 12 := by rw [h]
    _ = (z : ℂ) ^ 12 * ModularForm.discriminant z := by ring

lemma coe_modular_S_smul (z : UpperHalfPlane) :
    ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]
  exact inv_neg

theorem discriminant_S_scaleUHP (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : UpperHalfPlane) :
    ModularForm.discriminant (ModularGroup.S • scaleUHP ℓ hℓ τ) =
      ((ℓ : ℂ) * (τ : ℂ)) ^ 12 * ModularForm.discriminant (scaleUHP ℓ hℓ τ) := by
  rw [discriminant_S_apply, coe_scaleUHP]

end ComplexCurveScaling

end ClassicalEllipticModular.FormalLogSigma
