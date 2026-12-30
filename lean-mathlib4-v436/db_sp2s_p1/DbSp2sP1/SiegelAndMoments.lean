import Mathlib

/-!
# DB-Sp2s P1 — Siegel S_1 reduction and degree-2/4 moment extraction

1. `min_Q_ge_sqrt3_div_2_of_svp_and_abs_ge_one` (exact SVP + |Ω₁₁| ≥ 1 ⇒ min Q ≥ √3/2).
2. `det_drop_of_abs_omega11_lt_one` (exact S_1 flip determinant drop).
3. Exact central finite-difference stencils for d²f/dx², d²f/dxdy and d⁴f/dx⁴.
4. Exact binomial moment counts `MomentIndex s 2/4` = `Nat.choose (s + 2) 2` / `Nat.choose (s + 4) 4`.
-/

namespace DbSp2sP1

open Polynomial MvPolynomial

open Polynomial MvPolynomial

/-! Section 1 -/
theorem min_Q_ge_sqrt3_div_2_of_svp_and_abs_ge_one
    {s : ℕ} [NeZero s]
    (Y : Matrix (Fin s) (Fin s) ℝ) (X : Matrix (Fin s) (Fin s) ℝ)
    (hX : |X 0 0| ≤ 1 / 2)
    (hΩ : (X 0 0) ^ 2 + (Y 0 0) ^ 2 ≥ 1)
    (hY0 : 0 ≤ Y 0 0)
    (hsvp : ∀ k : Fin s → ℤ, k ≠ 0 →
      ∑ i, ∑ j, (k i : ℝ) * Y i j * (k j : ℝ) ≥ Y 0 0) :
    ∀ k : Fin s → ℤ, k ≠ 0 →
      ∑ i, ∑ j, (k i : ℝ) * Y i j * (k j : ℝ) ≥ Real.sqrt 3 / 2 := by
  intro k hk
  have hQk := hsvp k hk
  have hx := abs_le.mp hX
  have hx2 : (X 0 0) ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
  have hy2 : (3 / 4 : ℝ) ≤ (Y 0 0) ^ 2 := by linarith
  have hy_ge : Real.sqrt 3 / 2 ≤ Y 0 0 := by
    have hsq : Real.sqrt (3 / 4 : ℝ) ≤ Real.sqrt ((Y 0 0) ^ 2) := Real.sqrt_le_sqrt hy2
    have hsq_y : Real.sqrt ((Y 0 0) ^ 2) = Y 0 0 := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hY0]
    have hsq34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [show (3 / 4 : ℝ) = 3 * (1 / 2) ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    linarith
  exact le_trans hy_ge hQk

/-! Section 2 -/
theorem det_drop_of_abs_omega11_lt_one
    (X11 Y11 detY : ℝ) (hY : 0 < Y11)
    (hΩ : X11 ^ 2 + Y11 ^ 2 < 1) (hdet : 0 < detY) :
    Y11 < Y11 / (X11 ^ 2 + Y11 ^ 2) ∧
    detY < detY / (X11 ^ 2 + Y11 ^ 2) ∧
    1 / (detY / (X11 ^ 2 + Y11 ^ 2)) < 1 / detY := by
  have hΩpos : 0 < X11 ^ 2 + Y11 ^ 2 := by nlinarith [sq_nonneg X11, sq_pos_of_pos hY]
  have hYlt : Y11 < Y11 / (X11 ^ 2 + Y11 ^ 2) := by
    rw [lt_div_iff₀ hΩpos]
    nlinarith
  have hdetlt : detY < detY / (X11 ^ 2 + Y11 ^ 2) := by
    rw [lt_div_iff₀ hΩpos]
    nlinarith
  exact ⟨hYlt, hdetlt, one_div_lt_one_div_of_lt hdet hdetlt⟩

/-! Section 3: univariate finite differences -/
noncomputable def centralSecondDiff (h : ℝ) (f : ℝ[X]) (x : ℝ) : ℝ :=
  (f.eval (x + h) - 2 * f.eval x + f.eval (x - h)) / h ^ 2

private lemma eval_sum_derivative_iterate {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (k : ℕ) :
    (Polynomial.derivative^[k]) (∑ i ∈ s, g i) = ∑ i ∈ s, (Polynomial.derivative^[k]) (g i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Function.iterate_succ_apply']

private lemma centralSecondDiff_sum {ι : Type*} (h x : ℝ) (s : Finset ι) (g : ι → ℝ[X]) :
    centralSecondDiff h (∑ i ∈ s, g i) x = ∑ i ∈ s, centralSecondDiff h (g i) x := by
  simp only [centralSecondDiff, Polynomial.eval_finsetSum]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_div]

private lemma centralSecondDiff_monomial (a : ℝ) (n : ℕ) (hn : n ≤ 4) {h : ℝ} (hh : h ≠ 0)
    (x : ℝ) :
    centralSecondDiff h (Polynomial.C a * Polynomial.X ^ n) x
      = ((Polynomial.derivative^[2]) (Polynomial.C a * Polynomial.X ^ n)).eval x
        + h ^ 2 / 12 * ((Polynomial.derivative^[4]) (Polynomial.C a * Polynomial.X ^ n)).eval x := by
  interval_cases n <;>
    rw [centralSecondDiff, div_eq_iff (pow_ne_zero 2 hh)] <;>
    simp [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial] <;>
    ring

theorem centralSecondDiff_eq_of_natDegree_le_four
    (f : ℝ[X]) (hf : f.natDegree ≤ 4) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centralSecondDiff h f x
      = ((Polynomial.derivative^[2]) f).eval x
        + h ^ 2 / 12 * ((Polynomial.derivative^[4]) f).eval x := by
  have hrep : f = ∑ i ∈ Finset.range 5, Polynomial.C (f.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' f (by omega)
  rw [hrep, centralSecondDiff_sum, eval_sum_derivative_iterate, eval_sum_derivative_iterate]
  simp only [Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact centralSecondDiff_monomial (f.coeff i) i (by have := Finset.mem_range.mp hi; omega) hh x

theorem centralSecondDiff_eq_deriv2_of_natDegree_le_three
    (f : ℝ[X]) (hf : f.natDegree ≤ 3) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centralSecondDiff h f x = ((Polynomial.derivative^[2]) f).eval x := by
  rw [centralSecondDiff_eq_of_natDegree_le_four f (by omega) hh x]
  have h4 : (Polynomial.derivative^[4]) f = 0 :=
    Polynomial.iterate_derivative_eq_zero (by omega : f.natDegree < 4)
  rw [h4]
  simp

noncomputable def centralFourthDiff (h : ℝ) (f : ℝ[X]) (x : ℝ) : ℝ :=
  (f.eval (x + 2 * h) - 4 * f.eval (x + h) + 6 * f.eval x
    - 4 * f.eval (x - h) + f.eval (x - 2 * h)) / h ^ 4

private lemma centralFourthDiff_sum {ι : Type*} (h x : ℝ) (s : Finset ι) (g : ι → ℝ[X]) :
    centralFourthDiff h (∑ i ∈ s, g i) x = ∑ i ∈ s, centralFourthDiff h (g i) x := by
  simp only [centralFourthDiff, Polynomial.eval_finsetSum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_div]

private lemma centralFourthDiff_monomial (a : ℝ) (n : ℕ) (hn : n ≤ 6) {h : ℝ} (hh : h ≠ 0)
    (x : ℝ) :
    centralFourthDiff h (Polynomial.C a * Polynomial.X ^ n) x
      = ((Polynomial.derivative^[4]) (Polynomial.C a * Polynomial.X ^ n)).eval x
        + h ^ 2 / 6 * ((Polynomial.derivative^[6]) (Polynomial.C a * Polynomial.X ^ n)).eval x := by
  interval_cases n <;>
    rw [centralFourthDiff, div_eq_iff (pow_ne_zero 4 hh)] <;>
    simp [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial] <;>
    ring

theorem centralFourthDiff_eq_of_natDegree_le_six
    (f : ℝ[X]) (hf : f.natDegree ≤ 6) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centralFourthDiff h f x
      = ((Polynomial.derivative^[4]) f).eval x
        + h ^ 2 / 6 * ((Polynomial.derivative^[6]) f).eval x := by
  have hrep : f = ∑ i ∈ Finset.range 7, Polynomial.C (f.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' f (by omega)
  rw [hrep, centralFourthDiff_sum, eval_sum_derivative_iterate, eval_sum_derivative_iterate]
  simp only [Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact centralFourthDiff_monomial (f.coeff i) i (by have := Finset.mem_range.mp hi; omega) hh x

theorem centralFourthDiff_eq_deriv4_of_natDegree_le_five
    (f : ℝ[X]) (hf : f.natDegree ≤ 5) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centralFourthDiff h f x = ((Polynomial.derivative^[4]) f).eval x := by
  rw [centralFourthDiff_eq_of_natDegree_le_six f (by omega) hh x]
  have h6 : (Polynomial.derivative^[6]) f = 0 :=
    Polynomial.iterate_derivative_eq_zero (by omega : f.natDegree < 6)
  rw [h6]
  simp

open Polynomial MvPolynomial

noncomputable def mixedCentralDiff (h : ℝ) (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  (MvPolynomial.eval ![x + h, y + h] f
    - MvPolynomial.eval ![x + h, y - h] f
    - MvPolynomial.eval ![x - h, y + h] f
    + MvPolynomial.eval ![x - h, y - h] f) / (4 * h ^ 2)

noncomputable def pderivXY (f : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)

noncomputable def mixedFourthTerm (f : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)))
    + MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f)))

private lemma monomial_fin2_eq (m : Fin 2 →₀ ℕ) (c : ℝ) :
    MvPolynomial.monomial m c
      = MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i
    fin_cases i <;> simp
  rw [hm, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial]
  simp

private lemma pderiv_zero_monomial (c : ℝ) (a b : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2)) ^ a * (MvPolynomial.X (1 : Fin 2)) ^ b)
      = MvPolynomial.C (c * (a : ℝ)) * (MvPolynomial.X (0 : Fin 2)) ^ (a - 1)
          * (MvPolynomial.X (1 : Fin 2)) ^ b := by
  simp
  ring

private lemma pderiv_one_monomial (c : ℝ) (a b : ℕ) :
    MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2)) ^ a * (MvPolynomial.X (1 : Fin 2)) ^ b)
      = MvPolynomial.C (c * (b : ℝ)) * (MvPolynomial.X (0 : Fin 2)) ^ a
          * (MvPolynomial.X (1 : Fin 2)) ^ (b - 1) := by
  simp
  ring

private lemma mixedCentralDiff_sum {ι : Type*} (h x y : ℝ) (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℝ) :
    mixedCentralDiff h (∑ i ∈ s, g i) x y
      = ∑ i ∈ s, mixedCentralDiff h (g i) x y := by
  simp only [mixedCentralDiff, MvPolynomial.eval_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_div]

private lemma pderiv_finset_sum {ι : Type*} (i : Fin 2) (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (∑ j ∈ s, g j)
      = ∑ j ∈ s, MvPolynomial.pderiv i (g j) :=
  map_sum (MvPolynomial.pderiv i) g s

private lemma pderivXY_sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin 2) ℝ) :
    pderivXY (∑ j ∈ s, g j) = ∑ j ∈ s, pderivXY (g j) := by
  simp only [pderivXY, pderiv_finset_sum]

private lemma mixedFourthTerm_sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin 2) ℝ) :
    mixedFourthTerm (∑ j ∈ s, g j) = ∑ j ∈ s, mixedFourthTerm (g j) := by
  simp only [mixedFourthTerm, pderiv_finset_sum, Finset.sum_add_distrib]

private lemma mixedCentralDiff_monomial_le_four (a b : ℕ) (hab : a + b ≤ 4) (c : ℝ)
    {h : ℝ} (hh : h ≠ 0) (x y : ℝ) :
    mixedCentralDiff h (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) x y
      = MvPolynomial.eval ![x, y]
          (pderivXY (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b))
        + h ^ 2 / 6 * MvPolynomial.eval ![x, y]
          (mixedFourthTerm (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) := by
  simp only [mixedFourthTerm, pderivXY, pderiv_one_monomial, pderiv_zero_monomial]
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;>
    simp [mixedCentralDiff] <;>
    first | omega | (rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh))]; ring)


theorem mixedCentralDiff_eq_of_totalDegree_le_four
    (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ 4)
    {h : ℝ} (hh : h ≠ 0) (x y : ℝ) :
    mixedCentralDiff h f x y
      = MvPolynomial.eval ![x, y] (pderivXY f)
        + h ^ 2 / 6 * MvPolynomial.eval ![x, y] (mixedFourthTerm f) := by
  have hrep : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) :=
    MvPolynomial.as_sum f
  conv_lhs => rw [hrep]
  rw [mixedCentralDiff_sum]
  conv_rhs =>
    rw [hrep]
    rw [pderivXY_sum, MvPolynomial.eval_sum]
    rw [mixedFourthTerm_sum, MvPolynomial.eval_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmdeg : m.sum (fun _ e => e) ≤ 4 := (MvPolynomial.le_totalDegree hm).trans hf
  have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)]
    simp [Fin.sum_univ_two]
  have hab : m 0 + m 1 ≤ 4 := by omega
  simp only [monomial_fin2_eq]
  exact mixedCentralDiff_monomial_le_four (m 0) (m 1) hab (f.coeff m) hh x y

abbrev ExactBounded (s d : ℕ) (k : Fin (d + 1)) :=
  { α : Fin s → Fin (d + 1) // ∑ i, (α i : ℕ) = (k : ℕ) }

/-- A moment index is a total order `k ≤ d` together with a multi-index of order `k`. -/
abbrev MomentIndex (s d : ℕ) := Σ k : Fin (d + 1), ExactBounded s d k

private lemma le_sum_of_fintype {s : ℕ} (f : Fin s → ℕ) (i : Fin s) :
    f i ≤ ∑ j, f j := by
  simpa using Finset.single_le_sum (s := Finset.univ) (f := f)
    (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)

private noncomputable def symEquivExactBounded (s d : ℕ) (k : Fin (d + 1)) :
    Sym (Fin s) k ≃ ExactBounded s d k where
  toFun sym :=
    let P := Sym.equivNatSumOfFintype (Fin s) k sym
    ⟨fun i => ⟨P.1 i, by
      have hi := le_sum_of_fintype P.1 i
      have hk : (∑ j, P.1 j) = (k : ℕ) := P.2
      have hk' : (k : ℕ) < d + 1 := k.isLt
      omega⟩, by
      simpa using P.2⟩
  invFun α :=
    (Sym.equivNatSumOfFintype (Fin s) k).symm
      ⟨fun i => (α.1 i : ℕ), by simpa using α.2⟩
  left_inv sym := by
    apply (Sym.equivNatSumOfFintype (Fin s) k).injective
    ext i
    simp
  right_inv α := by
    ext i
    simp

private lemma card_exactBounded (s d : ℕ) (k : Fin (d + 1)) :
    Fintype.card (ExactBounded s d k) = s.multichoose (k : ℕ) := by
  rw [← Fintype.card_congr (symEquivExactBounded s d k)]
  rw [Sym.card_sym_eq_multichoose]
  simp

theorem card_momentIndex (s d : ℕ) :
    Fintype.card (MomentIndex s d) = Nat.choose (s + d) d := by
  rw [Fintype.card_sigma]
  simp only [card_exactBounded]
  rw [Fin.sum_univ_eq_sum_range (fun k => s.multichoose k) (d + 1)]
  rw [Nat.sum_range_multichoose (n := d) (k := s)]
  simpa [add_comm] using (Nat.choose_symm_of_eq_add (n := s + d) (a := s) (b := d) rfl)

theorem card_momentIndex_two (s : ℕ) :
    Fintype.card (MomentIndex s 2) = Nat.choose (s + 2) 2 :=
  card_momentIndex s 2

theorem card_momentIndex_four (s : ℕ) :
    Fintype.card (MomentIndex s 4) = Nat.choose (s + 4) 4 :=
  card_momentIndex s 4

private lemma mixedFourthTerm_monomial_eq_zero_le_three (a b : ℕ) (hab : a + b ≤ 3) (c : ℝ) :
    mixedFourthTerm (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) = 0 := by
  simp only [mixedFourthTerm, pderiv_one_monomial, pderiv_zero_monomial]
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | simp

theorem mixedCentralDiff_eq_of_totalDegree_le_three
    (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ 3)
    {h : ℝ} (hh : h ≠ 0) (x y : ℝ) :
    mixedCentralDiff h f x y = MvPolynomial.eval ![x, y] (pderivXY f) := by
  rw [mixedCentralDiff_eq_of_totalDegree_le_four f (by omega) hh x y]
  have hzero : mixedFourthTerm f = 0 := by
    have hrep : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) :=
      MvPolynomial.as_sum f
    conv_lhs => rw [hrep]
    rw [mixedFourthTerm_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have hmdeg : m.sum (fun _ e => e) ≤ 3 := (MvPolynomial.le_totalDegree hm).trans hf
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)]
      simp [Fin.sum_univ_two]
    have hab : m 0 + m 1 ≤ 3 := by omega
    simp only [monomial_fin2_eq]
    exact mixedFourthTerm_monomial_eq_zero_le_three (m 0) (m 1) hab (f.coeff m)
  rw [hzero]
  simp

/-! Section 5: Relaxed Siegel domain & multi-flip polynomial termination -/

/-- Relaxed Siegel lower bound: exact shortest vector `v₁ = e₁`, `|X₀₀| ≤ 1/2`, and
    `|Ω₀₀|² = X₀₀² + Y₀₀² ≥ α²` (for `α > 1/2`) imply `Q_Y(k) ≥ √(α² - 1/4)` for all `k ≠ 0`. -/
theorem min_Q_ge_of_svp_and_abs_ge_alpha
    {s : ℕ} [NeZero s]
    (Y : Matrix (Fin s) (Fin s) ℝ) (X : Matrix (Fin s) (Fin s) ℝ)
    (α : ℝ) (hα : 1 / 2 < α)
    (hX : |X 0 0| ≤ 1 / 2)
    (hΩ : (X 0 0) ^ 2 + (Y 0 0) ^ 2 ≥ α ^ 2)
    (hY0 : 0 ≤ Y 0 0)
    (hsvp : ∀ k : Fin s → ℤ, k ≠ 0 →
      ∑ i, ∑ j, (k i : ℝ) * Y i j * (k j : ℝ) ≥ Y 0 0) :
    ∀ k : Fin s → ℤ, k ≠ 0 →
      ∑ i, ∑ j, (k i : ℝ) * Y i j * (k j : ℝ) ≥ Real.sqrt (α ^ 2 - 1 / 4) := by
  intro k hk
  have hQk := hsvp k hk
  have hx := abs_le.mp hX
  have hx2 : (X 0 0) ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
  have hy2 : α ^ 2 - 1 / 4 ≤ (Y 0 0) ^ 2 := by linarith
  have hpos : 0 ≤ α ^ 2 - 1 / 4 := by nlinarith
  have hy_ge : Real.sqrt (α ^ 2 - 1 / 4) ≤ Y 0 0 := by
    have hsq : Real.sqrt (α ^ 2 - 1 / 4) ≤ Real.sqrt ((Y 0 0) ^ 2) := Real.sqrt_le_sqrt hy2
    have hsq_y : Real.sqrt ((Y 0 0) ^ 2) = Y 0 0 := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hY0]
    linarith
  exact le_trans hy_ge hQk

/-- Concrete relaxed Siegel threshold `α = 15/16`: `Q_Y(k) ≥ √161 / 16 > 3/4` for all `k ≠ 0`. -/
theorem min_Q_ge_relaxed_15_16
    {s : ℕ} [NeZero s]
    (Y : Matrix (Fin s) (Fin s) ℝ) (X : Matrix (Fin s) (Fin s) ℝ)
    (hX : |X 0 0| ≤ 1 / 2)
    (hΩ : (X 0 0) ^ 2 + (Y 0 0) ^ 2 ≥ (15 / 16 : ℝ) ^ 2)
    (hY0 : 0 ≤ Y 0 0)
    (hsvp : ∀ k : Fin s → ℤ, k ≠ 0 →
      ∑ i, ∑ j, (k i : ℝ) * Y i j * (k j : ℝ) ≥ Y 0 0) :
    ∀ k : Fin s → ℤ, k ≠ 0 →
      ∑ i, ∑ j, (k i : ℝ) * Y i j * (k j : ℝ) ≥ Real.sqrt 161 / 16 ∧
      ∑ i, ∑ j, (k i : ℝ) * Y i j * (k j : ℝ) > 3 / 4 := by
  intro k hk
  have hbase := min_Q_ge_of_svp_and_abs_ge_alpha Y X (15 / 16) (by norm_num) hX hΩ hY0 hsvp k hk
  have hsq161 : Real.sqrt ((15 / 16 : ℝ) ^ 2 - 1 / 4) = Real.sqrt 161 / 16 := by
    rw [show (15 / 16 : ℝ) ^ 2 - 1 / 4 = 161 * (1 / 16 : ℝ) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 161), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    ring
  have hgt : (3 / 4 : ℝ) < Real.sqrt 161 / 16 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have : (12 : ℝ) = Real.sqrt 144 := by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 144) (by norm_num : (144 : ℝ) < 161)]
  rw [hsq161] at hbase
  exact ⟨hbase, lt_of_lt_of_le hgt hbase⟩

/-- Inductive determinant growth across `T` relaxed `S₁` flips with `|Ω₀₀(t)|² ≤ α²`. -/
theorem siegel_s1_det_growth_pow
    (α : ℝ) (hα0 : 0 < α)
    (T : ℕ) (detY : ℕ → ℝ)
    (hstep : ∀ t < T, detY t / α ^ 2 ≤ detY (t + 1)) :
    detY 0 * (1 / α ^ 2) ^ T ≤ detY T := by
  induction T with
  | zero => simp
  | succ n ih =>
      have hprev := ih (fun t ht => hstep t (by omega))
      have hlast := hstep n (by omega)
      have hα2 : 0 ≤ (1 / α ^ 2 : ℝ) := by positivity
      have hmul : detY 0 * (1 / α ^ 2) ^ n * (1 / α ^ 2) ≤ detY n * (1 / α ^ 2) :=
        mul_le_mul_of_nonneg_right hprev hα2
      rw [pow_succ, ← mul_assoc]
      calc detY 0 * (1 / α ^ 2) ^ n * (1 / α ^ 2)
          ≤ detY n * (1 / α ^ 2) := hmul
        _ = detY n / α ^ 2 := by ring
        _ ≤ detY (n + 1) := hlast

/-- Logarithmic flip-count bound for `T` relaxed `S₁` flips bounded above by `U`. -/
theorem siegel_s1_flip_count_bound
    (α U : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (T : ℕ) (detY : ℕ → ℝ)
    (hd0 : 0 < detY 0) (hU : 0 < U)
    (hstep : ∀ t < T, detY t / α ^ 2 ≤ detY (t + 1))
    (hupper : detY T ≤ U) :
    (T : ℝ) * (2 * Real.log (1 / α)) ≤ Real.log (U / detY 0) := by
  have hgrow := siegel_s1_det_growth_pow α hα0 T detY hstep
  have hle : detY 0 * (1 / α ^ 2) ^ T ≤ U := le_trans hgrow hupper
  have hratio : (1 / α ^ 2) ^ T ≤ U / detY 0 := by
    rw [le_div_iff₀ hd0]
    linarith
  have hpos : 0 < (1 / α ^ 2) ^ T := by positivity
  have hlog := Real.log_le_log hpos hratio
  rw [Real.log_pow] at hlog
  have h2log : Real.log (1 / α ^ 2) = 2 * Real.log (1 / α) := by
    rw [show (1 / α ^ 2 : ℝ) = (1 / α) ^ 2 by ring, Real.log_pow]
    norm_num
  rwa [h2log] at hlog

/-- Determinant upper bound from Hermite's inequality `λ₁(Y_T⁻¹)^s ≤ γ^s / det(Y_T)` and `λ₁ ≥ μ`. -/
theorem det_upper_of_hermite_and_lambda_min
    (s : ℕ) (μ γ lam1 detYt : ℝ)
    (hμ : 0 < μ) (hdet : 0 < detYt)
    (hlam : μ ≤ lam1)
    (hherm : lam1 ^ s ≤ γ ^ s / detYt) :
    detYt ≤ (γ / μ) ^ s := by
  have hμs : μ ^ s ≤ lam1 ^ s := pow_le_pow_left₀ (le_of_lt hμ) hlam s
  have h1 : μ ^ s ≤ γ ^ s / detYt := le_trans hμs hherm
  rw [le_div_iff₀ hdet] at h1
  rw [div_pow, le_div_iff₀ (pow_pos hμ s)]
  linarith

/-- Explicit polynomial-in-bit-length `S₁` flip bound at threshold `α = 15/16`:
    `T ≤ 8 * (s * log(γ/μ) - log(det Y₀))`. -/
theorem siegel_s1_flip_count_15_16
    (s : ℕ) (μ γ lam1 : ℝ)
    (T : ℕ) (detY : ℕ → ℝ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hd0 : 0 < detY 0) (hdT : 0 < detY T)
    (hlam : μ ≤ lam1)
    (hherm : lam1 ^ s ≤ γ ^ s / detY T)
    (hstep : ∀ t < T, detY t / (15 / 16 : ℝ) ^ 2 ≤ detY (t + 1)) :
    (T : ℝ) ≤ 8 * ((s : ℝ) * Real.log (γ / μ) - Real.log (detY 0)) := by
  have hU := det_upper_of_hermite_and_lambda_min s μ γ lam1 (detY T) hμ hdT hlam hherm
  have hUpos : 0 < (γ / μ) ^ s := by positivity
  have hlog_bound := siegel_s1_flip_count_bound (15 / 16) ((γ / μ) ^ s)
    (by norm_num) (by norm_num) T detY hd0 hUpos hstep hU
  have hlog_split : Real.log ((γ / μ) ^ s / detY 0) =
      (s : ℝ) * Real.log (γ / μ) - Real.log (detY 0) := by
    rw [Real.log_div (ne_of_gt hUpos) (ne_of_gt hd0), Real.log_pow]
  rw [hlog_split] at hlog_bound
  have hstep_log : (1 / 16 : ℝ) ≤ Real.log (16 / 15 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 / 16 by norm_num)
    have hinv : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15 : ℝ) := by
      rw [show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have h2log : (1 / 8 : ℝ) ≤ 2 * Real.log (1 / (15 / 16 : ℝ)) := by
    rw [show (1 / (15 / 16 : ℝ) : ℝ) = 16 / 15 by norm_num]
    linarith
  have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hmul : (T : ℝ) * (1 / 8 : ℝ) ≤ (T : ℝ) * (2 * Real.log (1 / (15 / 16 : ℝ))) :=
    mul_le_mul_of_nonneg_left h2log hTnn
  linarith

end DbSp2sP1
