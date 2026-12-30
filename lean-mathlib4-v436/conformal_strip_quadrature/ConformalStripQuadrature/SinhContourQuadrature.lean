import ConformalStripQuadrature.JacobiEllipticStrip

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Polynomial Complex

namespace ConformalStripQuadrature.SinhContourQuadrature

open ConformalStripQuadrature.JacobiEllipticStrip

/-! ## 1. Unconditional Legendre Polynomials and Gauss–Legendre Rule -/

/-- Rodrigues' formula for the Legendre polynomial of degree `n`. -/
noncomputable def legendrePoly (n : ℕ) : Polynomial ℝ :=
  ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) •
    ((Polynomial.derivative : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ)^[n] ((Polynomial.X ^ 2 - 1) ^ n))

private lemma natDegree_X_sq_sub_one : ((Polynomial.X ^ 2 - (1 : ℝ[X]))).natDegree = 2 := by
  have h : (Polynomial.X ^ 2 - (1 : ℝ[X])) = Polynomial.X ^ 2 - Polynomial.C (1 : ℝ) := by simp
  rw [h, Polynomial.natDegree_X_pow_sub_C]

private lemma leadingCoeff_X_sq_sub_one : (Polynomial.X ^ 2 - (1 : ℝ[X])).leadingCoeff = 1 := by
  have h : (Polynomial.X ^ 2 - (1 : ℝ[X])) = Polynomial.X ^ 2 - Polynomial.C (1 : ℝ) := by simp
  rw [h, Polynomial.leadingCoeff_X_pow_sub_C (by norm_num)]

private lemma natDegree_Q (n : ℕ) : (((Polynomial.X ^ 2 - 1) ^ n : ℝ[X])).natDegree = 2 * n := by
  rw [Polynomial.natDegree_pow, natDegree_X_sq_sub_one]
  ring

private lemma leadingCoeff_Q (n : ℕ) : (((Polynomial.X ^ 2 - 1) ^ n : ℝ[X])).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff_pow, leadingCoeff_X_sq_sub_one, one_pow]

private lemma natDegree_leadingCoeff_iterate_derivative
    (p : Polynomial ℝ) (d : ℕ) (hd : p.natDegree = d) (hlc : 0 < p.leadingCoeff) :
    ∀ k ≤ d, (Polynomial.derivative^[k] p).natDegree = d - k ∧
      0 < (Polynomial.derivative^[k] p).leadingCoeff := by
  intro k hk
  induction k with
  | zero => simpa using And.intro hd hlc
  | succ k ih =>
    have hkd : k ≤ d := by omega
    obtain ⟨hdeg, hlc'⟩ := ih hkd
    have hpos : 0 < d - k := by omega
    set q : Polynomial ℝ := Polynomial.derivative^[k] p
    have hqdeg : q.natDegree = d - k := hdeg
    have hqne : q.natDegree ≠ 0 := by omega
    have hderdeg : (Polynomial.derivative q).degree = ↑((d - k) - 1) := by
      rw [Polynomial.degree_derivative hqne]
      rw [hqdeg]
    have hdernat : (Polynomial.derivative q).natDegree = (d - k) - 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some hderdeg
    have hderlc : 0 < (Polynomial.derivative q).leadingCoeff := by
      rw [Polynomial.leadingCoeff_derivative, hqdeg]
      exact mul_pos hlc' (by exact_mod_cast hpos)
    have hiter : Polynomial.derivative^[k + 1] p = Polynomial.derivative q := by
      simp [q, Function.iterate_succ_apply']
    rw [hiter]
    exact ⟨by omega, hderlc⟩

private lemma iterate_derivative_Q_natDegree (n : ℕ) :
    (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).natDegree = n := by
  have h := (natDegree_leadingCoeff_iterate_derivative ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)
    (2 * n) (natDegree_Q n) (by rw [leadingCoeff_Q]; norm_num) n (by omega)).1
  simpa [show 2 * n - n = n by omega] using h

private lemma iterate_derivative_Q_leadingCoeff_pos (n : ℕ) :
    0 < (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).leadingCoeff := by
  have h := (natDegree_leadingCoeff_iterate_derivative ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)
    (2 * n) (natDegree_Q n) (by rw [leadingCoeff_Q]; norm_num) n (by omega)).2
  simpa [show 2 * n - n = n by omega] using h

theorem legendrePoly_natDegree (n : ℕ) : (legendrePoly n).natDegree = n := by
  unfold legendrePoly
  rw [Polynomial.smul_eq_C_mul]
  have hc : ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) ≠ 0 := by positivity
  rw [Polynomial.natDegree_C_mul hc]
  exact iterate_derivative_Q_natDegree n

theorem legendrePoly_leadingCoeff_pos (n : ℕ) : 0 < (legendrePoly n).leadingCoeff := by
  unfold legendrePoly
  rw [Polynomial.smul_eq_C_mul]
  have hcpos : 0 < (1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by positivity
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact mul_pos hcpos (iterate_derivative_Q_leadingCoeff_pos n)

theorem legendrePoly_ne_zero (n : ℕ) : legendrePoly n ≠ 0 := by
  intro h
  have := legendrePoly_leadingCoeff_pos n
  rw [h, Polynomial.leadingCoeff_zero] at this
  exact lt_irrefl _ this

/-! ### Vanishing of derivatives at `±1` and orthogonality -/

private lemma X_sub_C_dvd_pow_of_dvd {p : ℝ[X]} {c : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hdvd : (Polynomial.X - Polynomial.C c) ^ m ∣ p) :
    (Polynomial.X - Polynomial.C c) ^ (m - 1) ∣ Polynomial.derivative p := by
  obtain ⟨q, rfl⟩ := hdvd
  have hderiv : Polynomial.derivative ((Polynomial.X - Polynomial.C c) ^ m * q) =
      Polynomial.C (m : ℝ) * (Polynomial.X - Polynomial.C c) ^ (m - 1) * q +
        (Polynomial.X - Polynomial.C c) ^ m * Polynomial.derivative q := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]
  have hpow : (Polynomial.X - Polynomial.C c) ^ m =
      (Polynomial.X - Polynomial.C c) ^ (m - 1) * (Polynomial.X - Polynomial.C c) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  refine ⟨Polynomial.C (m : ℝ) * q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative q, ?_⟩
  rw [hderiv, hpow]
  ring_nf

private lemma pow_dvd_iterate_derivative_Q_one (n k : ℕ) (hk : k ≤ n) :
    (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (n - k) ∣
      Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) := by
  induction k with
  | zero =>
    have hfac : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n *
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ n := by
      have h1 : (Polynomial.X ^ 2 - 1 : ℝ[X]) =
          (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
        simp only [map_neg, map_one]
        ring
      rw [h1, mul_pow]
    rw [Function.iterate_zero_apply, hfac]
    simp
  | succ k ih =>
    have hkn : k < n := by omega
    have hdvd := ih (by omega)
    have hm : 1 ≤ n - k := by omega
    have hder := X_sub_C_dvd_pow_of_dvd hm hdvd
    have hiter : Polynomial.derivative^[k + 1] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
        Polynomial.derivative (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)) := by
      rw [Function.iterate_succ_apply']
    rw [hiter]
    have heq : n - (k + 1) = (n - k) - 1 := by omega
    rwa [heq]

private lemma pow_dvd_iterate_derivative_Q_neg_one (n k : ℕ) (hk : k ≤ n) :
    (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (n - k) ∣
      Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) := by
  induction k with
  | zero =>
    have hfac : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n *
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ n := by
      have h1 : (Polynomial.X ^ 2 - 1 : ℝ[X]) =
          (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
        simp only [map_neg, map_one]
        ring
      rw [h1, mul_pow]
    rw [Function.iterate_zero_apply, hfac]
    simp
  | succ k ih =>
    have hkn : k < n := by omega
    have hdvd := ih (by omega)
    have hm : 1 ≤ n - k := by omega
    have hder := X_sub_C_dvd_pow_of_dvd hm hdvd
    have hiter : Polynomial.derivative^[k + 1] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
        Polynomial.derivative (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)) := by
      rw [Function.iterate_succ_apply']
    rw [hiter]
    have heq : n - (k + 1) = (n - k) - 1 := by omega
    rwa [heq]

private lemma eval_iterate_derivative_Q_one (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval 1 = 0 := by
  have hdvd := pow_dvd_iterate_derivative_Q_one n k hk.le
  have hpos : 1 ≤ n - k := by omega
  have hdvd1 : (Polynomial.X - Polynomial.C (1 : ℝ)) ∣
      Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) := by
    have h := pow_dvd_pow (Polynomial.X - Polynomial.C (1 : ℝ)) hpos
    rw [pow_one] at h
    exact dvd_trans h hdvd
  exact (Polynomial.dvd_iff_isRoot.mp hdvd1)

private lemma eval_iterate_derivative_Q_neg_one (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval (-1) = 0 := by
  have hdvd := pow_dvd_iterate_derivative_Q_neg_one n k hk.le
  have hpos : 1 ≤ n - k := by omega
  have hdvd1 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ∣
      Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) := by
    have h := pow_dvd_pow (Polynomial.X - Polynomial.C (-1 : ℝ)) hpos
    rw [pow_one] at h
    exact dvd_trans h hdvd
  exact (Polynomial.dvd_iff_isRoot.mp hdvd1)

private lemma integral_poly_derivative_mul (f g : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, (Polynomial.derivative f).eval x * g.eval x) =
      f.eval 1 * g.eval 1 - f.eval (-1) * g.eval (-1) -
        ∫ x in (-1 : ℝ)..1, f.eval x * (Polynomial.derivative g).eval x := by
  have hfi : IntervalIntegrable (fun x : ℝ => (Polynomial.derivative f).eval x) volume (-1) 1 :=
    (Polynomial.continuous (Polynomial.derivative f)).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun x : ℝ => (Polynomial.derivative g).eval x) volume (-1) 1 :=
    (Polynomial.continuous (Polynomial.derivative g)).intervalIntegrable _ _
  have hsum := intervalIntegral.integral_deriv_mul_eq_sub
    (u := fun x : ℝ => f.eval x) (v := fun x : ℝ => g.eval x)
    (u' := fun x : ℝ => (Polynomial.derivative f).eval x)
    (v' := fun x : ℝ => (Polynomial.derivative g).eval x)
    (fun x _ => Polynomial.hasDerivAt f x) (fun x _ => Polynomial.hasDerivAt g x) hfi hgi
  have h1 : IntervalIntegrable
      (fun x : ℝ => (Polynomial.derivative f).eval x * g.eval x) volume (-1) 1 :=
    ((Polynomial.continuous (Polynomial.derivative f)).mul (Polynomial.continuous g)).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun x : ℝ => f.eval x * (Polynomial.derivative g).eval x) volume (-1) 1 :=
    ((Polynomial.continuous f).mul (Polynomial.continuous (Polynomial.derivative g))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2] at hsum
  linarith

private lemma integral_iterate_derivative_Q_mul_eq_zero {n : ℕ} (q : ℝ[X]) (hq : q.natDegree < n) :
    (∫ x in (-1 : ℝ)..1,
      ((Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x) * q.eval x) = 0 := by
  set Q : ℝ[X] := (Polynomial.X ^ 2 - 1) ^ n
  have hstep : ∀ j ≤ n,
      (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n] Q).eval x * q.eval x) =
        (-1 : ℝ) ^ j * ∫ x in (-1 : ℝ)..1,
          (Polynomial.derivative^[n - j] Q).eval x * (Polynomial.derivative^[j] q).eval x := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjn : j < n := by omega
      have hprev := ih (by omega)
      set F : ℝ[X] := Polynomial.derivative^[n - (j + 1)] Q
      set G : ℝ[X] := Polynomial.derivative^[j] q
      have hF : Polynomial.derivative F = Polynomial.derivative^[n - j] Q := by
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
      have hG : Polynomial.derivative G = Polynomial.derivative^[j + 1] q := by
        rw [Function.iterate_succ_apply']
      have hb1 : F.eval 1 = 0 := by
        have hlt : n - (j + 1) < n := by omega
        simpa [F] using eval_iterate_derivative_Q_one n (n - (j + 1)) hlt
      have hb2 : F.eval (-1) = 0 := by
        have hlt : n - (j + 1) < n := by omega
        simpa [F] using eval_iterate_derivative_Q_neg_one n (n - (j + 1)) hlt
      have hibp := integral_poly_derivative_mul F G
      rw [hF, hG, hb1, hb2] at hibp
      have hsign : (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ j * (-1) := by rw [pow_succ]
      rw [hprev, hibp, hsign]
      simp only [zero_mul, zero_sub]
      ring
  have hn := hstep n le_rfl
  have hqzero : Polynomial.derivative^[n] q = 0 := Polynomial.iterate_derivative_eq_zero hq
  have hsimp : (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n - n] Q).eval x *
      (Polynomial.derivative^[n] q).eval x) = 0 := by
    simp [hqzero]
  rw [hn, hsimp, mul_zero]

theorem legendrePoly_isLegendreOrth (n : ℕ) : IsLegendreOrth n (legendrePoly n) := by
  refine ⟨legendrePoly_natDegree n, ?_⟩
  intro q hq
  unfold legendrePoly
  rw [Polynomial.smul_eq_C_mul]
  have hfun : (fun x : ℝ => (Polynomial.C ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
        (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n))).eval x * q.eval x) =
      fun x : ℝ => ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
        ((Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x * q.eval x) := by
    ext x
    simp [mul_assoc]
  rw [hfun, intervalIntegral.integral_const_mul]
  have hzero := integral_iterate_derivative_Q_mul_eq_zero q hq
  rw [hzero, mul_zero]

/-! ### Existence of `n` distinct roots in `(-1, 1)` -/

private lemma iterate_derivative_succ_eq (p : ℝ[X]) (k : ℕ) :
    Polynomial.derivative^[k + 1] p = Polynomial.derivative (Polynomial.derivative^[k] p) := by
  rw [Function.iterate_succ_apply']

private lemma roots_induction (n : ℕ) :
    ∀ k ≤ n, ∃ S : Finset ℝ, S.card = k ∧ (∀ x ∈ S, x ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ x ∈ S, (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x = 0) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨∅, by simp, ?_, ?_⟩
    · intro x hx; simp at hx
    · intro x hx; simp at hx
  | succ k ih =>
    have hkn : k < n := by omega
    obtain ⟨S, hScard, hS_mem, hS_roots⟩ := ih (by omega)
    let T : Finset ℝ := insert (-1 : ℝ) (insert (1 : ℝ) S)
    have hnot_neg : (-1 : ℝ) ∉ S := by
      intro h; have hmem := hS_mem (-1) h; linarith [hmem.1]
    have hnot_one : (1 : ℝ) ∉ S := by
      intro h; have hmem := hS_mem (1) h; linarith [hmem.2]
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    have hTcard : T.card = k + 2 := by
      dsimp [T]
      rw [Finset.card_insert_of_notMem (by simp [hnot_neg, hne]),
          Finset.card_insert_of_notMem hnot_one, hScard]
    let pts : Fin (k + 2) ↪o ℝ := T.orderEmbOfFin hTcard
    have hpts_mem : ∀ i, pts i ∈ T := fun i => Finset.orderEmbOfFin_mem T hTcard i
    have hT_ge : ∀ x ∈ T, (-1 : ℝ) ≤ x := by
      intro x hx
      simp only [T, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxS
      · norm_num
      · norm_num
      · have := (hS_mem x hxS).1; linarith
    have hT_le : ∀ x ∈ T, x ≤ (1 : ℝ) := by
      intro x hx
      simp only [T, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxS
      · norm_num
      · norm_num
      · have := (hS_mem x hxS).2; linarith
    have hpts_zero : pts (0 : Fin (k + 2)) = -1 := by
      have hmem : (-1 : ℝ) ∈ Set.range pts := by
        rw [Finset.range_orderEmbOfFin T hTcard]
        simp [T]
      obtain ⟨i₀, hi₀⟩ := hmem
      have hle : pts (0 : Fin (k + 2)) ≤ pts i₀ :=
        pts.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      rw [hi₀] at hle
      have hge : (-1 : ℝ) ≤ pts (0 : Fin (k + 2)) := hT_ge _ (hpts_mem 0)
      linarith
    have hpts_last : pts (Fin.last (k + 1)) = 1 := by
      have hmem : (1 : ℝ) ∈ Set.range pts := by
        rw [Finset.range_orderEmbOfFin T hTcard]
        simp [T]
      obtain ⟨i₁, hi₁⟩ := hmem
      have hle : pts i₁ ≤ pts (Fin.last (k + 1)) := pts.monotone (Fin.le_last i₁)
      rw [hi₁] at hle
      have hle' : pts (Fin.last (k + 1)) ≤ 1 := hT_le _ (hpts_mem _)
      linarith
    have hpts_roots : ∀ i, (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval (pts i) = 0 := by
      intro i
      have hmem := hpts_mem i
      simp only [T, Finset.mem_insert] at hmem
      rcases hmem with h | h | h
      · rw [h]; exact eval_iterate_derivative_Q_neg_one n k hkn
      · rw [h]; exact eval_iterate_derivative_Q_one n k hkn
      · exact hS_roots (pts i) h
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval y)
          ((Polynomial.derivative^[k + 1] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x) x := by
      intro x
      have h := Polynomial.hasDerivAt (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)) x
      rwa [← iterate_derivative_succ_eq] at h
    have hroll : ∀ i : Fin (k + 1),
        ∃ c ∈ Set.Ioo (pts i.castSucc) (pts i.succ),
          (Polynomial.derivative^[k + 1] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval c = 0 := by
      intro i
      have hab : pts i.castSucc < pts i.succ :=
        pts.strictMono (Fin.castSucc_lt_succ)
      refine exists_hasDerivAt_eq_zero
        (f := fun x : ℝ => (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x)
        (f' := fun x : ℝ => (Polynomial.derivative^[k + 1] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x)
        hab ?_ ?_ ?_
      · exact (Polynomial.continuous _).continuousOn
      · rw [hpts_roots i.castSucc, hpts_roots i.succ]
      · intro x _
        exact hderiv x
    let y : Fin (k + 1) → ℝ := fun i => Classical.choose (hroll i)
    have hy_mem : ∀ i, y i ∈ Set.Ioo (pts i.castSucc) (pts i.succ) :=
      fun i => (Classical.choose_spec (hroll i)).1
    have hy_root : ∀ i,
        (Polynomial.derivative^[k + 1] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval (y i) = 0 :=
      fun i => (Classical.choose_spec (hroll i)).2
    have hy_strict : StrictMono y := by
      intro i j hij
      have hile : i.succ ≤ j.castSucc := by
        exact Fin.le_iff_val_le_val.mpr (by
          have := Fin.lt_def.mp hij
          exact Nat.succ_le_of_lt this)
      have h1 : y i < pts i.succ := (hy_mem i).2
      have h2 : pts i.succ ≤ pts j.castSucc := pts.monotone hile
      have h3 : pts j.castSucc < y j := (hy_mem j).1
      linarith
    let S' : Finset ℝ := Finset.univ.image y
    have hS'card : S'.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hy_strict.injective, Finset.card_univ, Fintype.card_fin]
    have hS'_mem : ∀ z ∈ S', z ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro z hz
      simp only [S', Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      have h0 : (0 : Fin (k + 2)) ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      have h0' : pts (0 : Fin (k + 2)) ≤ pts i.castSucc := pts.monotone h0
      have hlast : i.succ ≤ Fin.last (k + 1) := Fin.le_last _
      have hlast' : pts i.succ ≤ pts (Fin.last (k + 1)) := pts.monotone hlast
      rw [hpts_zero] at h0'
      rw [hpts_last] at hlast'
      exact ⟨by linarith [(hy_mem i).1], by linarith [(hy_mem i).2]⟩
    have hS'_roots : ∀ z ∈ S',
        (Polynomial.derivative^[k + 1] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval z = 0 := by
      intro z hz
      simp only [S', Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hy_root i
    exact ⟨S', hS'card, hS'_mem, hS'_roots⟩

theorem legendrePoly_exists_roots (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ j, (legendrePoly n).eval (x j) = 0 := by
  obtain ⟨S, hScard, hS_mem, hS_roots⟩ := roots_induction n n le_rfl
  let x : Fin n ↪o ℝ := S.orderEmbOfFin hScard
  refine ⟨x, x.strictMono, ?_, ?_⟩
  · intro j
    exact hS_mem (x j) (Finset.orderEmbOfFin_mem S hScard j)
  · intro j
    unfold legendrePoly
    rw [Polynomial.smul_eq_C_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hS_roots (x j) (Finset.orderEmbOfFin_mem S hScard j), mul_zero]

private lemma chebyshev_T2_integral :
    (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval t) = -2 / 3 := by
  rw [chebyshev_T_integral_eq 2 (by norm_num)]
  norm_num

private lemma chebyshev_T2_eval_zero :
    (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval 0 = -1 := by
  have h := congrArg (Polynomial.eval 0) (Polynomial.Chebyshev.T_two ℝ)
  simp

/-! ### Unconditional Gauss–Legendre Rule -/

/-- **Unconditional Gauss–Legendre rule**: for every `n ≥ 1`, there exist `n` strictly
increasing nodes `x : Fin n → ℝ` in `(-1, 1)` and positive weights `w : Fin n → ℝ` summing
to `2`, exact on all polynomials of degree `< 2 * n`, and satisfying the uniform
`32/15` Chebyshev mode bound for all `k ≥ 2 * n`. -/
theorem exists_gaussLegendre_rule {n : ℕ} (hn : 1 ≤ n) :
    ∃ x w : Fin n → ℝ,
      StrictMono x ∧
      (∀ j : Fin n, x j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ j : Fin n, 0 < w j) ∧
      (∑ j : Fin n, w j = 2) ∧
      (∀ q : ℝ[X], q.natDegree < 2 * n →
        (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * q.eval (x j)) ∧
      (∀ k : ℕ, 2 * n ≤ k →
        ‖(∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
          ∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)‖ ≤ 32 / 15) := by
  have hn0 : 0 < n := by omega
  obtain ⟨x, hx_mono, hx_mem, hx_roots⟩ := legendrePoly_exists_roots n
  let w : Fin n → ℝ := fun j => ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t
  have hP : IsLegendreOrth n (legendrePoly n) := legendrePoly_isLegendreOrth n
  have hx_inj : Function.Injective x := hx_mono.injective
  obtain ⟨hexact, hwpos, hwsum⟩ := gauss_legendre_exact hn0 (legendrePoly n) hP x hx_inj hx_roots
  refine ⟨x, w, hx_mono, hx_mem, hwpos, hwsum, hexact, ?_⟩
  intro k hk
  have hxIcc : ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1 := fun j =>
    ⟨(hx_mem j).1.le, (hx_mem j).2.le⟩
  have hTval : ∀ j : Fin n, |(Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 1 := by
    intro j
    have hxc : ∃ θ : ℝ, Real.cos θ = x j :=
      ⟨Real.arccos (x j), Real.cos_arccos (hxIcc j).1 (hxIcc j).2⟩
    obtain ⟨θ, hθ⟩ := hxc
    rw [← hθ]
    have hc := Polynomial.Chebyshev.T_real_cos (θ := θ) (n := (k : ℤ))
    simp only [Int.cast_natCast] at hc
    rw [hc]
    exact Real.abs_cos_le_one _
  have hIn : |∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 2 :=
    pos_weight_quad_norm_le_two w (fun j => (Polynomial.Chebyshev.T ℝ k).eval (x j))
      (fun j => (hwpos j).le) hwsum hTval
  have hIn_norm : ‖∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)‖ ≤ 2 := by
    simpa [Real.norm_eq_abs] using hIn
  by_cases hkeven : Even k
  · by_cases hk4 : 4 ≤ k
    · have hI : |∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t| ≤ 2 / 15 :=
        chebyshev_T_integral_abs_le_two_fifteenths hk4 hkeven
      have hnorm : ‖(∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
          ∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)‖ ≤ 32 / 15 := by
        have h := abs_sub (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t)
          (∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j))
        rw [Real.norm_eq_abs]
        linarith
      exact hnorm
    · have hk2 : k = 2 := by
        rcases hkeven with ⟨m, hm⟩
        omega
      have hn1 : n = 1 := by omega
      subst hk2
      subst hn1
      have hw0 : w 0 = 2 := by
        simpa only [Fin.sum_univ_one] using hwsum
      have hx0 : x 0 = 0 := by
        have hq : (Polynomial.X : ℝ[X]).natDegree < 2 * 1 := by
          rw [Polynomial.natDegree_X]; norm_num
        have hex := hexact Polynomial.X hq
        simp only [Polynomial.eval_X] at hex
        rw [Fin.sum_univ_one] at hex
        have hint : (∫ t in (-1 : ℝ)..1, t) = 0 := by
          rw [integral_id]; norm_num
        rw [hint] at hex
        exact (mul_eq_zero.mp hex.symm).resolve_left (ne_of_gt (hwpos 0))
      have hT2 : (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval (x 0) = -1 := by
        rw [hx0]
        exact chebyshev_T2_eval_zero
      have hsum2 : (∑ j : Fin 1, w j * (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval (x j)) = -2 := by
        rw [Fin.sum_univ_one, hw0, hT2]
        norm_num
      rw [chebyshev_T2_integral, hsum2]
      norm_num
  · have hk1 : k ≠ 1 := by omega
    have hI0 : (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) = 0 := by
      rw [chebyshev_T_integral_eq k hk1]
      simp [hkeven]
    rw [hI0, zero_sub, norm_neg]
    have h32 : (2 : ℝ) ≤ 32 / 15 := by norm_num
    linarith

/-! ## 2. Bernstein Ellipse Geometry, Fourier/Laurent Bridge, Chebyshev Expansion -/

private lemma ellipseA_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < ellipseA ρ := by
  unfold ellipseA
  have h1 : 0 < ρ⁻¹ := inv_pos.mpr (by linarith)
  linarith

private lemma ellipseB_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < ellipseB ρ := by
  unfold ellipseB
  have h1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  linarith

private lemma ellipseA_gt_one {ρ : ℝ} (hρ : 1 < ρ) : 1 < ellipseA ρ := by
  unfold ellipseA
  have hρpos : 0 < ρ := by linarith
  have h : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by
    field_simp [hρpos.ne']
    ring
  have hpos : 0 < (ρ - 1) ^ 2 / ρ := div_pos (sq_pos_of_pos (by linarith)) hρpos
  linarith

private lemma ellipseA_mono {s ρ : ℝ} (hs : 1 ≤ s) (hsρ : s ≤ ρ) :
    ellipseA s ≤ ellipseA ρ := by
  have hspos : 0 < s := by linarith
  have hρpos : 0 < ρ := by linarith
  have hdiff : ellipseA ρ - ellipseA s = (ρ - s) * (1 - 1 / (ρ * s)) / 2 := by
    unfold ellipseA
    field_simp [hspos.ne', hρpos.ne']
    ring
  have h1 : 0 ≤ 1 - 1 / (ρ * s) := by
    have hle : 1 / (ρ * s) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have h2 : 0 ≤ (ρ - s) * (1 - 1 / (ρ * s)) / 2 :=
    div_nonneg (mul_nonneg (by linarith) h1) (by norm_num)
  linarith

private lemma ellipseB_le {s ρ : ℝ} (hs : 1 ≤ s) (hsρ : s ≤ ρ) :
    ellipseB s ≤ ellipseB ρ := by
  have hspos : 0 < s := by linarith
  have hρpos : 0 < ρ := by linarith
  have hdiff : ellipseB ρ - ellipseB s = (ρ - s) * (1 + 1 / (ρ * s)) / 2 := by
    unfold ellipseB
    field_simp [hspos.ne', hρpos.ne']
    ring
  have h1 : 0 ≤ 1 + 1 / (ρ * s) := by
    have hpos : 0 ≤ 1 / (ρ * s) := div_nonneg zero_le_one (by positivity)
    linarith
  have h2 : 0 ≤ (ρ - s) * (1 + 1 / (ρ * s)) / 2 :=
    div_nonneg (mul_nonneg (by linarith) h1) (by norm_num)
  linarith

private lemma ellipseB_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ ellipseB s := by
  unfold ellipseB
  have hspos : 0 < s := by linarith
  have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  linarith

private lemma isOpen_bernsteinInterior {ρ : ℝ} (hρ : 1 < ρ) :
    IsOpen (bernsteinInterior ρ) := by
  have hb : 0 < ellipseB ρ := ellipseB_pos hρ
  have hset : bernsteinInterior ρ =
      {z : ℂ | (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 < 1} := by
    ext z
    change (0 < ellipseB ρ ∧ _) ↔ _
    simp [hb]
  rw [hset]
  have hcont : Continuous (fun z : ℂ =>
      (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2) :=
    (Continuous.pow (Continuous.div_const Complex.continuous_re _) 2).add
      (Continuous.pow (Continuous.div_const Complex.continuous_im _) 2)
  exact isOpen_lt hcont continuous_const

private lemma closure_bernsteinInterior_eq {ρ : ℝ} (hρ : 1 < ρ) :
    closure (bernsteinInterior ρ) =
      {z : ℂ | 0 < ellipseB ρ ∧
        (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 ≤ 1} := by
  have hb : 0 < ellipseB ρ := ellipseB_pos hρ
  have hcont : Continuous (fun z : ℂ =>
      (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2) :=
    (Continuous.pow (Continuous.div_const Complex.continuous_re _) 2).add
      (Continuous.pow (Continuous.div_const Complex.continuous_im _) 2)
  have hclosed : IsClosed {z : ℂ | 0 < ellipseB ρ ∧
      (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 ≤ 1} := by
    have hset : {z : ℂ | 0 < ellipseB ρ ∧
        (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 ≤ 1} =
        {z : ℂ | (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 ≤ 1} := by
      ext z
      change (0 < ellipseB ρ ∧ _) ↔ _
      simp [hb]
    rw [hset]
    exact isClosed_le hcont continuous_const
  apply Set.Subset.antisymm
  · have hsub : bernsteinInterior ρ ⊆ {z : ℂ | 0 < ellipseB ρ ∧
        (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 ≤ 1} := by
      intro z hz
      exact ⟨hz.1, le_of_lt hz.2⟩
    exact hclosed.closure_subset_iff.mpr hsub
  · intro z hz
    have hmul_mem : ∀ n : ℕ,
        (((1 - (1 : ℝ) / (n + 1) : ℝ) : ℂ) * z) ∈ bernsteinInterior ρ := by
      intro n
      have hcpos : 0 ≤ 1 - (1 : ℝ) / (n + 1) := by
        have hle : (1 : ℝ) / (n + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          norm_num
        linarith
      have hclt : 1 - (1 : ℝ) / (n + 1) < 1 := by
        have hpos : 0 < (1 : ℝ) / (n + 1) := by positivity
        linarith
      refine ⟨hb, ?_⟩
      have hre : (((1 - (1 : ℝ) / (n + 1) : ℝ) : ℂ) * z).re =
          (1 - (1 : ℝ) / (n + 1)) * z.re := by
        rw [Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        ring
      have him : (((1 - (1 : ℝ) / (n + 1) : ℝ) : ℂ) * z).im =
          (1 - (1 : ℝ) / (n + 1)) * z.im := by
        rw [Complex.mul_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre, him]
      have hcalc : (((1 - (1 : ℝ) / (n + 1)) * z.re) / ellipseA ρ) ^ 2 +
          (((1 - (1 : ℝ) / (n + 1)) * z.im) / ellipseB ρ) ^ 2 =
          (1 - (1 : ℝ) / (n + 1)) ^ 2 *
            ((z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2) := by
        ring
      rw [hcalc]
      have hc2 : (1 - (1 : ℝ) / (n + 1)) ^ 2 < 1 := by
        nlinarith [hcpos, hclt, sq_nonneg (1 - (1 : ℝ) / (n + 1))]
      calc (1 - (1 : ℝ) / (n + 1)) ^ 2 *
            ((z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2)
          ≤ (1 - (1 : ℝ) / (n + 1)) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hz.2 (sq_nonneg _)
        _ = (1 - (1 : ℝ) / (n + 1)) ^ 2 := mul_one _
        _ < 1 := hc2
    have htend : Tendsto (fun n : ℕ => (((1 - (1 : ℝ) / (n + 1) : ℝ) : ℂ) * z))
        atTop (𝓝 z) := by
      have hreal : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h1
      have hcomplex : Tendsto (fun n : ℕ => ((1 - (1 : ℝ) / (n + 1) : ℝ) : ℂ))
          atTop (𝓝 (1 : ℂ)) := by
        have h := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp hreal
        change Tendsto (fun n : ℕ => ((1 - (1 : ℝ) / (n + 1) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) at h
        exact h
      have := hcomplex.mul (tendsto_const_nhds (x := z))
      simpa [one_mul] using this
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmul_mem)

private lemma isBounded_bernsteinInterior {ρ : ℝ} (hρ : 1 < ρ) :
    Bornology.IsBounded (bernsteinInterior ρ) := by
  have ha : 0 < ellipseA ρ := ellipseA_pos hρ
  have hb : 0 < ellipseB ρ := ellipseB_pos hρ
  have hsub : bernsteinInterior ρ ⊆
      Metric.closedBall (0 : ℂ) (ellipseA ρ + ellipseB ρ) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum : (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 < 1 := hz.2
    have hx_sq : (z.re / ellipseA ρ) ^ 2 < 1 := by
      nlinarith [sq_nonneg (z.im / ellipseB ρ)]
    have hy_sq : (z.im / ellipseB ρ) ^ 2 < 1 := by
      nlinarith [sq_nonneg (z.re / ellipseA ρ)]
    have hx_abs : |z.re| < ellipseA ρ := by
      have h1 : (|z.re| / ellipseA ρ) ^ 2 < 1 := by
        simpa [div_pow, sq_abs] using hx_sq
      have h2 : |z.re| / ellipseA ρ < 1 := by
        nlinarith [div_nonneg (abs_nonneg z.re) ha.le]
      exact (div_lt_one ha).mp h2
    have hy_abs : |z.im| < ellipseB ρ := by
      have h1 : (|z.im| / ellipseB ρ) ^ 2 < 1 := by
        simpa [div_pow, sq_abs] using hy_sq
      have h2 : |z.im| / ellipseB ρ < 1 := by
        nlinarith [div_nonneg (abs_nonneg z.im) hb.le]
      exact (div_lt_one hb).mp h2
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ ellipseA ρ + ellipseB ρ := by linarith
  exact Metric.isBounded_closedBall.subset hsub

private lemma cos_mem_bernsteinInterior {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) :
    ((Real.cos θ : ℝ) : ℂ) ∈ bernsteinInterior ρ := by
  have ha : 1 < ellipseA ρ := ellipseA_gt_one hρ
  have hapos : 0 < ellipseA ρ := by linarith
  have hb : 0 < ellipseB ρ := ellipseB_pos hρ
  refine ⟨hb, ?_⟩
  have hcos2 : Real.cos θ ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have h1 : Real.cos θ ^ 2 / ellipseA ρ ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hapos)]
    nlinarith
  have hcalc : ((((Real.cos θ : ℝ) : ℂ)).re / ellipseA ρ) ^ 2 +
      ((((Real.cos θ : ℝ) : ℂ)).im / ellipseB ρ) ^ 2 =
      Real.cos θ ^ 2 / ellipseA ρ ^ 2 := by
    rw [Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcalc]
  exact h1

private lemma bernsteinEllipse_eq {ρ : ℝ} (hρ : 1 < ρ) :
    bernsteinEllipse ρ = {z : ℂ | (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 = 1} := by
  have ha : 0 < ellipseA ρ := ellipseA_pos hρ
  have hb : 0 < ellipseB ρ := ellipseB_pos hρ
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    have hre : (bernsteinParam ρ θ).re = ellipseA ρ * Real.cos θ := by
      simp only [bernsteinParam, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (bernsteinParam ρ θ).im = ellipseB ρ * Real.sin θ := by
      simp only [bernsteinParam, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simp only [Set.mem_ofPred_eq]
    rw [hre, him]
    field_simp [ha.ne', hb.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · intro hz
    set u : ℝ := z.re / ellipseA ρ
    set v : ℝ := z.im / ellipseB ρ
    have huv : u ^ 2 + v ^ 2 = 1 := by simpa [u, v] using hz
    have hnorm : ‖(u : ℂ) + (v : ℂ) * I‖ = 1 := by
      rw [Complex.norm_add_mul_I, huv, Real.sqrt_one]
    let w : ℂ := (u : ℂ) + (v : ℂ) * I
    let θ : ℝ := w.arg
    have hw : w = Complex.exp ((θ : ℂ) * I) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hnorm] at h
      simpa [θ] using h.symm
    have hre : Real.cos θ = u := by
      have h := congrArg Complex.re hw
      simp only [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im, w] at h
      linarith
    have him : Real.sin θ = v := by
      have h := congrArg Complex.im hw
      simp only [Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im, w] at h
      linarith
    refine ⟨θ, ?_⟩
    apply Complex.ext
    · simp only [bernsteinParam, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, u]
      ring_nf
      rw [mul_comm (ellipseA ρ) z.re, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
    · simp only [bernsteinParam, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, him, v]
      ring_nf
      rw [mul_comm (ellipseB ρ) z.im, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]

private lemma frontier_bernsteinInterior_subset_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    frontier (bernsteinInterior ρ) ⊆ bernsteinEllipse ρ := by
  intro z hz
  have hopen := isOpen_bernsteinInterior hρ
  have hzcl : z ∈ closure (bernsteinInterior ρ) := frontier_subset_closure hz
  have hzS : 0 < ellipseB ρ ∧ (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 ≤ 1 := by
    have := hzcl
    rw [closure_bernsteinInterior_eq hρ] at this
    exact this
  have hznot : z ∉ bernsteinInterior ρ := by
    have h := hz
    rw [← closure_sdiff_interior, hopen.interior_eq] at h
    exact h.2
  have hnotlt : ¬ ((z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 < 1) := by
    intro hlt
    exact hznot ⟨hzS.1, hlt⟩
  have hfeq : (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 = 1 :=
    le_antisymm hzS.2 (le_of_not_gt hnotlt)
  rw [bernsteinEllipse_eq hρ]
  exact hfeq

private lemma joukowsky_mem_closure_bernsteinInterior {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ}
    (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ ρ) :
    joukowsky w ∈ closure (bernsteinInterior ρ) := by
  have hAρ : 0 < ellipseA ρ := ellipseA_pos hρ
  have hb : 0 < ellipseB ρ := ellipseB_pos hρ
  set s : ℝ := ‖w‖
  have hspos : 0 < s := by linarith
  let θ : ℝ := w.arg
  have hw_eq : circleMap 0 s θ = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    simp only [circleMap, zero_add, s, θ]
    exact h
  rw [← hw_eq, joukowsky_circleMap hspos.ne' θ, closure_bernsteinInterior_eq hρ]
  refine ⟨hb, ?_⟩
  have hre : (bernsteinParam s θ).re = ellipseA s * Real.cos θ := by
    simp only [bernsteinParam, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (bernsteinParam s θ).im = ellipseB s * Real.sin θ := by
    simp only [bernsteinParam, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]
  have hAs : 0 ≤ ellipseA s := by
    unfold ellipseA
    have hinv : 0 < s⁻¹ := inv_pos.mpr hspos
    linarith
  have hBs : 0 ≤ ellipseB s := ellipseB_nonneg (by simpa [s] using hw1)
  have hAle : ellipseA s ≤ ellipseA ρ := ellipseA_mono (by simpa [s] using hw1) (by simpa [s] using hw2)
  have hBle : ellipseB s ≤ ellipseB ρ := ellipseB_le (by simpa [s] using hw1) (by simpa [s] using hw2)
  have hratioA : (ellipseA s * Real.cos θ / ellipseA ρ) ^ 2 ≤ Real.cos θ ^ 2 := by
    have h1 : ellipseA s / ellipseA ρ ≤ 1 := (div_le_one hAρ).mpr hAle
    have h2 : 0 ≤ ellipseA s / ellipseA ρ := div_nonneg hAs hAρ.le
    have h3 : (ellipseA s / ellipseA ρ) ^ 2 ≤ 1 := by nlinarith
    have hrew : ellipseA s * Real.cos θ / ellipseA ρ =
        (ellipseA s / ellipseA ρ) * Real.cos θ := by ring
    rw [hrew, mul_pow]
    calc (ellipseA s / ellipseA ρ) ^ 2 * Real.cos θ ^ 2
        ≤ 1 * Real.cos θ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = Real.cos θ ^ 2 := one_mul _
  have hratioB : (ellipseB s * Real.sin θ / ellipseB ρ) ^ 2 ≤ Real.sin θ ^ 2 := by
    have h1 : ellipseB s / ellipseB ρ ≤ 1 := (div_le_one hb).mpr hBle
    have h2 : 0 ≤ ellipseB s / ellipseB ρ := div_nonneg hBs hb.le
    have h3 : (ellipseB s / ellipseB ρ) ^ 2 ≤ 1 := by nlinarith
    have hrew : ellipseB s * Real.sin θ / ellipseB ρ =
        (ellipseB s / ellipseB ρ) * Real.sin θ := by ring
    rw [hrew, mul_pow]
    calc (ellipseB s / ellipseB ρ) ^ 2 * Real.sin θ ^ 2
        ≤ 1 * Real.sin θ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = Real.sin θ ^ 2 := one_mul _
  nlinarith [hratioA, hratioB, Real.sin_sq_add_cos_sq θ]

private lemma differentiableAt_joukowsky {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ joukowsky w := by
  unfold joukowsky
  exact (differentiableAt_id.add (differentiableAt_inv hw)).div_const 2

private lemma joukowskyLaurentCoeff_eq_of_holo {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ}
    (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (k : ℤ) :
    joukowskyLaurentCoeff f 1 k = joukowskyLaurentCoeff f ρ k := by
  have hdiff : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ →
      DifferentiableAt ℂ (fun w : ℂ => f (joukowsky w) * w ^ (-k - 1)) w := by
    intro w hw1 hw2
    have hwne : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw1
      norm_num at hw1
    have hj : joukowsky w ∈ U := hcl (joukowsky_mem_closure_bernsteinInterior hρ hw1 hw2)
    have hf_at : DifferentiableAt ℂ f (joukowsky w) := hf.differentiableAt (hU.mem_nhds hj)
    exact (hf_at.comp w (differentiableAt_joukowsky hwne)).mul
      (differentiableAt_zpow.mpr (Or.inl hwne))
  have hcirc : (∮ w in C(0, 1), f (joukowsky w) * w ^ (-k - 1)) =
      ∮ w in C(0, ρ), f (joukowsky w) * w ^ (-k - 1) := by
    refine (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (c := 0) (r := 1) (R := ρ) (s := ∅) (by norm_num) hρ.le Set.countable_empty ?_ ?_).symm
    · intro w hw
      have hw1 : 1 ≤ ‖w‖ := by
        have := hw.2
        simpa [Metric.mem_ball, dist_zero_right] using this
      have hw2 : ‖w‖ ≤ ρ := by
        have := hw.1
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      exact (hdiff w hw1 hw2).continuousAt.continuousWithinAt
    · intro w hw
      have hw1 : 1 ≤ ‖w‖ := by
        have := hw.1.2
        exact le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using this)
      have hw2 : ‖w‖ ≤ ρ := by
        have := hw.1.1
        exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using this)
      exact hdiff w hw1 hw2
  unfold joukowskyLaurentCoeff
  rw [hcirc]

private lemma norm_le_of_mem_closure_bernsteinInterior {ρ M : ℝ} (hρ : 1 < ρ)
    {U : Set ℂ} (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M) :
    ∀ z ∈ closure (bernsteinInterior ρ), ‖f z‖ ≤ M := by
  have hDiff : DiffContOnCl ℂ f (bernsteinInterior ρ) :=
    DiffContOnCl.mk (hf.mono (Set.Subset.trans subset_closure hcl))
      (hf.continuousOn.mono hcl)
  have hfront : ∀ z ∈ frontier (bernsteinInterior ρ), ‖f z‖ ≤ M :=
    fun z hz => hbd z (frontier_bernsteinInterior_subset_bernsteinEllipse hρ hz)
  exact fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_bernsteinInterior hρ) hDiff hfront hz

private lemma joukowskyLaurentCoeff_one_norm_le {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M) (k : ℤ) :
    ‖joukowskyLaurentCoeff f 1 k‖ ≤ M * ρ ^ (-(k.natAbs : ℤ)) := by
  have hρpos : 0 < ρ := by linarith
  have hbd' : ∀ θ : ℝ, ‖f (bernsteinParam ρ θ)‖ ≤ M := fun θ =>
    hbd (bernsteinParam ρ θ) ⟨θ, rfl⟩
  have hnonneg : ∀ j : ℤ, 0 ≤ j →
      ‖joukowskyLaurentCoeff f 1 j‖ ≤ M * ρ ^ (-j) := by
    intro j hj
    rw [joukowskyLaurentCoeff_eq_of_holo hρ hU hcl hf j]
    exact joukowskyLaurentCoeff_norm_le hρpos hM hbd' j
  by_cases hk : 0 ≤ k
  · have hnat : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    have := hnonneg k hk
    rwa [hnat]
  · have hkneg : k < 0 := by omega
    have hpos : 0 ≤ -k := by omega
    have hnat : (k.natAbs : ℤ) = -k := by
      exact Int.ofNat_natAbs_of_nonpos (le_of_lt hkneg)
    have h1 : ‖joukowskyLaurentCoeff f 1 k‖ = ‖joukowskyLaurentCoeff f 1 (-k)‖ := by
      conv_lhs => rw [show k = -(-k) by ring]
      rw [joukowskyLaurentCoeff_unit_neg f (-k)]
    rw [h1]
    have hb := hnonneg (-k) hpos
    rw [hnat]
    exact hb

private lemma zpow_neg_natAbs {ρ : ℝ} (n : ℤ) :
    ρ ^ (-(n.natAbs : ℤ)) = (ρ⁻¹) ^ n.natAbs := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma summable_inv_pow_natAbs {ρ : ℝ} (hρ : 1 < ρ) :
    Summable (fun n : ℤ => (ρ⁻¹) ^ n.natAbs) := by
  have hρpos : 0 < ρ := by linarith
  have hr0 : 0 ≤ ρ⁻¹ := le_of_lt (inv_pos.mpr hρpos)
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hs : Summable (fun n : ℕ => (ρ⁻¹) ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using hs
  · simpa using hs

private instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma continuous_circleComposite {ρ : ℝ} (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hcl : closure (bernsteinInterior ρ) ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    Continuous (fun θ : ℝ => f ((Real.cos θ : ℝ) : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hmem : ((Real.cos θ : ℝ) : ℂ) ∈ U :=
    hcl (subset_closure (cos_mem_bernsteinInterior hρ θ))
  have hf_at : ContinuousAt f ((Real.cos θ : ℝ) : ℂ) :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hmem))
  have hof : ContinuousAt Complex.ofReal (Real.cos θ) := Complex.continuous_ofReal.continuousAt
  exact (hf_at.comp hof).comp Real.continuous_cos.continuousAt

private noncomputable def circleFunc (f : ℂ → ℂ)
    (hcont : Continuous (fun θ : ℝ => f ((Real.cos θ : ℝ) : ℂ))) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨AddCircle.liftIoc (2 * Real.pi) 0 (fun θ : ℝ => f ((Real.cos θ : ℝ) : ℂ)),
    AddCircle.liftIoc_zero_continuous
      (by simp only [Real.cos_zero, Real.cos_two_pi])
      hcont.continuousOn⟩

private lemma circleFunc_coe_apply_all (f : ℂ → ℂ)
    (hcont : Continuous (fun θ : ℝ => f ((Real.cos θ : ℝ) : ℂ))) (θ : ℝ) :
    circleFunc f hcont (θ : AddCircle (2 * Real.pi)) = f ((Real.cos θ : ℝ) : ℂ) := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by positivity
  let g : ℝ → ℂ := fun x => f ((Real.cos x : ℝ) : ℂ)
  have hper : Function.Periodic g p := by
    intro x
    simp only [g, p]
    rw [Real.cos_add_two_pi]
  let m : ℤ := toIocDiv hp 0 θ
  let y : ℝ := θ - m • p
  have hy : y ∈ Set.Ioc 0 p := by
    simpa [m, y] using sub_toIocDiv_zsmul_mem_Ioc hp 0 θ
  have hyθ : (y : AddCircle p) = (θ : AddCircle p) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    simp only [y]
    ring
  calc circleFunc f hcont (θ : AddCircle (2 * Real.pi))
      = circleFunc f hcont (y : AddCircle p) := by rw [hyθ]
    _ = g y := by
        change AddCircle.liftIoc p 0 g (y : AddCircle p) = g y
        exact AddCircle.liftIoc_zero_coe_apply hy
    _ = g θ := by
        have hshift : y + m • p = θ := by
          simp [y]
        rw [← hshift, hper.zsmul m y]
    _ = f ((Real.cos θ : ℝ) : ℂ) := rfl

private lemma joukowskyLaurentCoeff_one_eq_integral (f : ℂ → ℂ) (n : ℤ) :
    joukowskyLaurentCoeff f 1 n =
      ((2 * (Real.pi : ℂ))⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(n : ℂ) * (θ : ℂ) * I) * f ((Real.cos θ : ℝ) : ℂ) := by
  unfold joukowskyLaurentCoeff circleIntegral
  have hcircle : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 1) θ •
          (f (joukowsky (circleMap 0 1 θ)) * (circleMap 0 1 θ) ^ (-n - 1))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        I * (Complex.exp (-(n : ℂ) * (θ : ℂ) * I) * f ((Real.cos θ : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [deriv_circleMap]
    have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * I) := by simp [circleMap]
    have hj : joukowsky (circleMap 0 1 θ) = ((Real.cos θ : ℝ) : ℂ) := by
      rw [joukowsky_circleMap (ρ := 1) one_ne_zero θ]
      simp [bernsteinParam, ellipseA, ellipseB]
    rw [hj, hcm]
    simp only [smul_eq_mul]
    rw [← Complex.exp_int_mul]
    have hp : Complex.exp ((θ : ℂ) * I) *
        Complex.exp ((((-n - 1 : ℤ) : ℂ)) * ((θ : ℂ) * I)) =
        Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp ((θ : ℂ) * I) * I *
          (f ((Real.cos θ : ℝ) : ℂ) *
            Complex.exp ((((-n - 1 : ℤ) : ℂ)) * ((θ : ℂ) * I)))
        = I * ((Complex.exp ((θ : ℂ) * I) *
            Complex.exp ((((-n - 1 : ℤ) : ℂ)) * ((θ : ℂ) * I))) *
              f ((Real.cos θ : ℝ) : ℂ)) := by ring
      _ = I * (Complex.exp (-(n : ℂ) * (θ : ℂ) * I) * f ((Real.cos θ : ℝ) : ℂ)) := by
            rw [hp]
  rw [hcircle, intervalIntegral.integral_const_mul]
  have hscalar : (2 * (Real.pi : ℂ) * I)⁻¹ * I = (2 * (Real.pi : ℂ))⁻¹ := by
    rw [mul_inv, mul_inv, Complex.inv_I]
    have hI : (-I) * I = 1 := by
      rw [neg_mul, Complex.I_mul_I]
      ring
    rw [mul_assoc, hI, mul_one]
  rw [← mul_assoc, hscalar]

private lemma fourierCoeff_circleFunc_eq_integral (f : ℂ → ℂ)
    (hcont : Continuous (fun θ : ℝ => f ((Real.cos θ : ℝ) : ℂ))) (n : ℤ) :
    fourierCoeff (circleFunc f hcont) n =
      ((2 * (Real.pi : ℂ))⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(n : ℂ) * (θ : ℂ) * I) * f ((Real.cos θ : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (circleFunc f hcont) n 0]
  rw [zero_add]
  have hint : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (fourier (-n)) (x : AddCircle (2 * Real.pi)) •
        circleFunc f hcont (x : AddCircle (2 * Real.pi))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(n : ℂ) * (θ : ℂ) * I) * f ((Real.cos θ : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [fourier_coe_apply, circleFunc_coe_apply_all f hcont θ]
    simp only [smul_eq_mul]
    congr 1
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [← hint, Complex.real_smul]
  congr 1
  push_cast
  rw [one_div]

private lemma fourierCoeff_circleFunc_eq_joukowskyLaurentCoeff (f : ℂ → ℂ)
    (hcont : Continuous (fun θ : ℝ => f ((Real.cos θ : ℝ) : ℂ))) (n : ℤ) :
    fourierCoeff (circleFunc f hcont) n = joukowskyLaurentCoeff f 1 n := by
  rw [fourierCoeff_circleFunc_eq_integral f hcont n, joukowskyLaurentCoeff_one_eq_integral f n]

private lemma summable_fourierCoeff_circleFunc {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M) :
    Summable (fourierCoeff (circleFunc f (continuous_circleComposite hρ hU hcl hf))) := by
  set g := circleFunc f (continuous_circleComposite hρ hU hcl hf)
  have hbound : ∀ n : ℤ, ‖fourierCoeff g n‖ ≤ M * (ρ⁻¹) ^ n.natAbs := by
    intro n
    rw [fourierCoeff_circleFunc_eq_joukowskyLaurentCoeff,
      ← zpow_neg_natAbs n]
    exact joukowskyLaurentCoeff_one_norm_le hρ hM hU hcl hf hbd n
  have hsum : Summable (fun n : ℤ => M * (ρ⁻¹) ^ n.natAbs) := by
    exact (summable_inv_pow_natAbs hρ).mul_left M
  have hnorm : Summable (fun n : ℤ => ‖fourierCoeff g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hsum
  exact Summable.of_norm hnorm

/-! ### Chebyshev expansion and ATAP Thm. 19.3 -/

private lemma norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  have h : ‖(r : ℂ)‖ ^ 2 = |r| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    ring
  nlinarith [norm_nonneg (r : ℂ), abs_nonneg r]

private lemma chebyshev_T_eval_abs_le_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    |(Polynomial.Chebyshev.T ℝ k).eval t| ≤ 1 := by
  have hxc : ∃ θ : ℝ, Real.cos θ = t :=
    ⟨Real.arccos t, Real.cos_arccos ht.1 ht.2⟩
  obtain ⟨θ, hθ⟩ := hxc
  rw [← hθ]
  have hc := Polynomial.Chebyshev.T_real_cos (θ := θ) (n := (k : ℤ))
  simp only [Int.cast_natCast] at hc
  rw [hc]
  exact Real.abs_cos_le_one _

private lemma chebyshevCoeff_norm_le_of_holo {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M) (k : ℕ) :
    ‖chebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
  have hcpos : ‖joukowskyLaurentCoeff f 1 (k : ℤ)‖ ≤ M * ρ ^ (-(k : ℤ)) := by
    have := joukowskyLaurentCoeff_one_norm_le hρ hM hU hcl hf hbd (k : ℤ)
    simpa using this
  unfold chebyshevCoeff
  split_ifs with hk
  · subst hk
    have h0 : ‖joukowskyLaurentCoeff f 1 (0 : ℤ)‖ ≤ M := by
      have := joukowskyLaurentCoeff_one_norm_le hρ hM hU hcl hf hbd (0 : ℤ)
      simpa using this
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    nlinarith
  · have hneg : ‖joukowskyLaurentCoeff f 1 (-(k : ℤ))‖ ≤ M * ρ ^ (-(k : ℤ)) := by
      have := joukowskyLaurentCoeff_one_norm_le hρ hM hU hcl hf hbd (-(k : ℤ))
      simpa [Int.natAbs_neg] using this
    calc ‖joukowskyLaurentCoeff f 1 (k : ℤ) + joukowskyLaurentCoeff f 1 (-(k : ℤ))‖
        ≤ ‖joukowskyLaurentCoeff f 1 (k : ℤ)‖ + ‖joukowskyLaurentCoeff f 1 (-(k : ℤ))‖ :=
          norm_add_le _ _
      _ ≤ M * ρ ^ (-(k : ℤ)) + M * ρ ^ (-(k : ℤ)) := add_le_add hcpos hneg
      _ = 2 * M * ρ ^ (-(k : ℤ)) := by ring

private lemma fourier_coe_apply_two_pi (n : ℤ) (θ : ℝ) :
    (fourier n) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (((n : ℝ) * θ : ℝ) * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma exp_I_add_exp_neg_I (x : ℝ) :
    Complex.exp ((x : ℂ) * I) + Complex.exp (-((x : ℂ) * I)) =
      2 * (Real.cos x : ℂ) := by
  have hpos : Complex.exp ((x : ℂ) * I) = Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * I :=
    Complex.exp_mul_I (x : ℂ)
  have hneg : Complex.exp (-((x : ℂ) * I)) =
      Complex.cos (x : ℂ) - Complex.sin (x : ℂ) * I := by
    have h : -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hpos, hneg]
  have hcos : Complex.cos (x : ℂ) = (Real.cos x : ℂ) := (Complex.ofReal_cos x).symm
  rw [hcos]
  ring

private lemma fourier_pair_eq (f : ℂ → ℂ)
    (hcont : Continuous (fun θ : ℝ => f ((Real.cos θ : ℝ) : ℂ))) (θ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    fourierCoeff (circleFunc f hcont) (m : ℤ) * fourier (m : ℤ) (θ : AddCircle (2 * Real.pi)) +
    fourierCoeff (circleFunc f hcont) (-(m : ℤ)) *
      fourier (-(m : ℤ)) (θ : AddCircle (2 * Real.pi)) =
    chebyshevCoeff f m * (((Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) : ℝ) : ℂ) := by
  have hsym : joukowskyLaurentCoeff f 1 (-(m : ℤ)) = joukowskyLaurentCoeff f 1 (m : ℤ) :=
    joukowskyLaurentCoeff_unit_neg f (m : ℤ)
  have hch : chebyshevCoeff f m =
      joukowskyLaurentCoeff f 1 (m : ℤ) + joukowskyLaurentCoeff f 1 (-(m : ℤ)) := by
    unfold chebyshevCoeff
    simp [show m ≠ 0 by omega]
  have hfour_pos : fourier (m : ℤ) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * I) := by
    rw [fourier_coe_apply_two_pi]
    congr 1
  have hfour_neg : fourier (-(m : ℤ)) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (-((((m : ℝ) * θ : ℝ) : ℂ) * I)) := by
    rw [fourier_coe_apply_two_pi]
    congr 1
    push_cast
    ring
  have hT : (((Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) : ℝ) : ℂ) =
      (Real.cos ((m : ℝ) * θ) : ℂ) := by
    have h := Polynomial.Chebyshev.T_real_cos (θ := θ) (n := (m : ℤ))
    simp only [Int.cast_natCast] at h
    exact congrArg (fun r : ℝ => (r : ℂ)) h
  rw [fourierCoeff_circleFunc_eq_joukowskyLaurentCoeff,
    fourierCoeff_circleFunc_eq_joukowskyLaurentCoeff, hch, hsym, hfour_pos, hfour_neg, hT]
  rw [← mul_add, exp_I_add_exp_neg_I ((m : ℝ) * θ)]
  ring

private lemma tsum_chebyshev_eq_of_mem_Icc {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (∑' k : ℕ, chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)) = f (t : ℂ) := by
  have hcont := continuous_circleComposite hρ hU hcl hf
  have hsumF : Summable (fourierCoeff (circleFunc f hcont)) :=
    summable_fourierCoeff_circleFunc hρ hM hU hcl hf hbd
  let θ : ℝ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
  let x : AddCircle (2 * Real.pi) := (θ : AddCircle (2 * Real.pi))
  let F : ℤ → ℂ := fun n => fourierCoeff (circleFunc f hcont) n * fourier n x
  have hfour_norm : ∀ n : ℤ, ‖fourier n x‖ = 1 := by
    intro n
    change ‖fourier n (θ : AddCircle (2 * Real.pi))‖ = 1
    rw [fourier_coe_apply_two_pi]
    exact Complex.norm_exp_ofReal_mul_I _
  have hFsum : Summable F := by
    have hsum_norm : Summable (fun n : ℤ => ‖fourierCoeff (circleFunc f hcont) n‖) := hsumF.norm
    have hnorm : Summable (fun n : ℤ => ‖F n‖) := by
      refine hsum_norm.congr fun n => ?_
      simp only [F, norm_mul, hfour_norm n, mul_one]
    exact Summable.of_norm hnorm
  have hpoint : HasSum F (circleFunc f hcont x) := by
    have h := has_pointwise_sum_fourier_series_of_summable hsumF x
    simpa [F, smul_eq_mul] using h
  have hgx : circleFunc f hcont x = f (t : ℂ) := by
    change circleFunc f hcont (θ : AddCircle (2 * Real.pi)) = f (t : ℂ)
    rw [circleFunc_coe_apply_all f hcont θ, hcos]
  let a : ℕ → ℂ := fun k => chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)
  have ha_summable : Summable a := by
    have hbound : ∀ k : ℕ, ‖a k‖ ≤ 2 * M * (ρ⁻¹) ^ k := by
      intro k
      dsimp [a]
      rw [norm_mul]
      have hT : ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_ofReal_eq_abs]
        exact chebyshev_T_eval_abs_le_one ht k
      calc ‖chebyshevCoeff f k‖ * ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖
          ≤ ‖chebyshevCoeff f k‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
        _ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
              simpa using chebyshevCoeff_norm_le_of_holo hρ hM hU hcl hf hbd k
        _ = 2 * M * (ρ⁻¹) ^ k := by
              have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
              rw [hpow]
    have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (inv_pos.mpr (by linarith)))
        (inv_lt_one_of_one_lt₀ hρ)
    have hsum0 : Summable (fun k : ℕ => 2 * M * (ρ⁻¹) ^ k) := hgeom.mul_left (2 * M)
    have hsum_norm : Summable (fun k : ℕ => ‖a k‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg (a k)) hbound hsum0
    exact Summable.of_norm hsum_norm
  have hinj1 : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := by
    intro a b h
    have h' : (a : ℤ) = (b : ℤ) := by linarith
    exact_mod_cast h'
  have hinj2 : Function.Injective (fun k : ℕ => -((k : ℤ) + 1)) := by
    intro a b h
    have h' : (a : ℤ) = (b : ℤ) := by linarith
    exact_mod_cast h'
  have hF1 : Summable (fun k : ℕ => F ((k : ℤ) + 1)) := hFsum.comp_injective hinj1
  have hF2 : Summable (fun k : ℕ => F (-((k : ℤ) + 1))) := hFsum.comp_injective hinj2
  have hF0 : F 0 = a 0 := by
    change fourierCoeff (circleFunc f hcont) 0 * fourier 0 x =
      chebyshevCoeff f 0 * (((Polynomial.Chebyshev.T ℝ 0).eval t : ℝ) : ℂ)
    have hc0 : fourierCoeff (circleFunc f hcont) 0 = chebyshevCoeff f 0 := by
      rw [fourierCoeff_circleFunc_eq_joukowskyLaurentCoeff]
      unfold chebyshevCoeff
      simp
    have hfour0 : fourier 0 x = 1 := by
      change fourier 0 (θ : AddCircle (2 * Real.pi)) = 1
      rw [fourier_coe_apply_two_pi]
      simp
    have hT0 : (Polynomial.Chebyshev.T ℝ 0).eval t = 1 := by
      rw [Polynomial.Chebyshev.T_zero]
      simp
    rw [hc0, hfour0, hT0]
    simp
  have hpair : ∀ k : ℕ, F ((k : ℤ) + 1) + F (-((k : ℤ) + 1)) = a (k + 1) := by
    intro k
    have h := fourier_pair_eq f hcont θ (k + 1) (by omega)
    rw [hcos] at h
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast1] at h
    change fourierCoeff (circleFunc f hcont) ((k : ℤ) + 1) * fourier ((k : ℤ) + 1) x +
      fourierCoeff (circleFunc f hcont) (-((k : ℤ) + 1)) * fourier (-((k : ℤ) + 1)) x =
      chebyshevCoeff f (k + 1) * (((Polynomial.Chebyshev.T ℝ (k + 1)).eval t : ℝ) : ℂ)
    exact h
  have hpair_tsum : (∑' k : ℕ, (F ((k : ℤ) + 1) + F (-((k : ℤ) + 1)))) =
      (∑' k : ℕ, F ((k : ℤ) + 1)) + (∑' k : ℕ, F (-((k : ℤ) + 1))) :=
    (hF1.hasSum.add hF2.hasSum).tsum_eq
  have hpair_alt : (∑' k : ℕ, a (k + 1)) =
      (∑' k : ℕ, F ((k : ℤ) + 1)) + (∑' k : ℕ, F (-((k : ℤ) + 1))) := by
    rw [← hpair_tsum]
    exact tsum_congr fun k => (hpair k).symm
  have hsplit := tsum_of_add_one_of_neg_add_one hF1 hF2
  calc
    (∑' k : ℕ, a k) = a 0 + ∑' k : ℕ, a (k + 1) := ha_summable.tsum_eq_zero_add
    _ = F 0 + ((∑' k : ℕ, F ((k : ℤ) + 1)) + (∑' k : ℕ, F (-((k : ℤ) + 1)))) := by
          rw [hpair_alt, ← hF0]
    _ = (∑' k : ℕ, F ((k : ℤ) + 1)) + F 0 + (∑' k : ℕ, F (-((k : ℤ) + 1))) := by ring
    _ = ∑' n : ℤ, F n := hsplit.symm
    _ = circleFunc f hcont x := hpoint.tsum_eq
    _ = f (t : ℂ) := hgx

private lemma chebyshev_series_hasSum_of_mem_Icc {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ))
      (f (t : ℂ)) := by
  have hsum : Summable (fun k : ℕ =>
      chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)) := by
    have hbound : ∀ k : ℕ,
        ‖chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖ ≤
          2 * M * (ρ⁻¹) ^ k := by
      intro k
      rw [norm_mul]
      have hT : ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_ofReal_eq_abs]
        exact chebyshev_T_eval_abs_le_one ht k
      calc ‖chebyshevCoeff f k‖ * ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖
          ≤ ‖chebyshevCoeff f k‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
        _ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
              simpa using chebyshevCoeff_norm_le_of_holo hρ hM hU hcl hf hbd k
        _ = 2 * M * (ρ⁻¹) ^ k := by
              have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
              rw [hpow]
    have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (inv_pos.mpr (by linarith)))
        (inv_lt_one_of_one_lt₀ hρ)
    have hsum0 : Summable (fun k : ℕ => 2 * M * (ρ⁻¹) ^ k) := hgeom.mul_left (2 * M)
    have hsum_norm : Summable (fun k : ℕ =>
        ‖chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖) :=
      Summable.of_nonneg_of_le
        (fun k => norm_nonneg (chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)))
        hbound hsum0
    exact Summable.of_norm hsum_norm
  rw [← tsum_chebyshev_eq_of_mem_Icc hρ hM hU hcl hf hbd ht]
  exact hsum.hasSum

private lemma chebyshev_series_tendstoUniformlyOn {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M) :
    TendstoUniformlyOn
      (fun N : ℕ => fun t : ℝ => ∑ k ∈ Finset.range N,
        chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ))
      (fun t : ℝ => f (t : ℂ)) atTop (Set.Icc (-1 : ℝ) 1) := by
  have hρpos : 0 < ρ := by linarith
  have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
    summable_geometric_of_lt_one (le_of_lt (inv_pos.mpr hρpos)) (inv_lt_one_of_one_lt₀ hρ)
  have hu : Summable (fun k : ℕ => 2 * M * (ρ⁻¹) ^ k) := hgeom.mul_left (2 * M)
  have hfu : ∀ k : ℕ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖ ≤
        2 * M * (ρ⁻¹) ^ k := by
    intro k t ht
    rw [norm_mul]
    have hT : ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_ofReal_eq_abs]
      exact chebyshev_T_eval_abs_le_one ht k
    have hc := chebyshevCoeff_norm_le_of_holo hρ hM hU hcl hf hbd k
    have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
    rw [hpow] at hc
    calc ‖chebyshevCoeff f k‖ * ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖
        ≤ ‖chebyshevCoeff f k‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
      _ ≤ 2 * M * (ρ⁻¹) ^ k := by simpa using hc
  have hunif := tendstoUniformlyOn_tsum_nat_eventually (u := fun k : ℕ => 2 * M * (ρ⁻¹) ^ k)
    hu (Filter.Eventually.of_forall hfu)
  refine hunif.congr_right ?_
  intro t ht
  exact tsum_chebyshev_eq_of_mem_Icc hρ hM hU hcl hf hbd ht

private lemma hasSum_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (h : ∀ j ∈ s, HasSum (f j) (a j)) :
    HasSum (fun k => ∑ j ∈ s, f j k) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h1 := h j (Finset.mem_insert_self j s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hsum := h1.add h2
    simpa [Finset.sum_insert hj] using hsum

private lemma quadrature_chebyshev_mode_error_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * n ≤ k)
    (x w : Fin n → ℝ) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j : Fin n, w j = 2)
    (hx_exact : ∀ q : ℝ[X], q.natDegree < 2 * n →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * q.eval (x j)) :
    |(∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
      ∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 32 / 15 := by
  have hxIcc : ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1 := fun j =>
    ⟨(hx_mem j).1.le, (hx_mem j).2.le⟩
  have hTval : ∀ j : Fin n, |(Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 1 :=
    fun j => chebyshev_T_eval_abs_le_one (hxIcc j) k
  have hIn : |∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 2 :=
    pos_weight_quad_norm_le_two w (fun j => (Polynomial.Chebyshev.T ℝ k).eval (x j))
      (fun j => (hw_pos j).le) hw_sum hTval
  by_cases heven : Even k
  · by_cases hk4 : 4 ≤ k
    · have hI : |∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t| ≤ 2 / 15 :=
        chebyshev_T_integral_abs_le_two_fifteenths hk4 heven
      have h := abs_sub
        (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t)
        (∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j))
      linarith
    · have hk2 : k = 2 := by
        rcases heven with ⟨m, hm⟩
        omega
      have hn1 : n = 1 := by omega
      subst hk2
      subst hn1
      have hw0 : w 0 = 2 := by simpa only [Fin.sum_univ_one] using hw_sum
      have hx0 : x 0 = 0 := by
        have hq : (Polynomial.X : ℝ[X]).natDegree < 2 * 1 := by
          rw [Polynomial.natDegree_X]; norm_num
        have hex := hx_exact Polynomial.X hq
        simp only [Polynomial.eval_X] at hex
        rw [Fin.sum_univ_one] at hex
        have hint : (∫ t in (-1 : ℝ)..1, t) = 0 := by rw [integral_id]; norm_num
        rw [hint] at hex
        exact (mul_eq_zero.mp hex.symm).resolve_left (ne_of_gt (hw_pos 0))
      have hT2 : (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval (x 0) = -1 := by
        rw [hx0]; exact chebyshev_T2_eval_zero
      have hsum2 : (∑ j : Fin 1, w j * (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval (x j)) = -2 := by
        rw [Fin.sum_univ_one, hw0, hT2]; norm_num
      rw [chebyshev_T2_integral, hsum2]; norm_num
  · have hk1 : k ≠ 1 := by omega
    have hI0 : (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) = 0 := by
      rw [chebyshev_T_integral_eq k hk1]
      simp [heven]
    have hE : (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
        ∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j) =
        -(∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)) := by
      rw [hI0]; ring
    rw [hE, abs_neg]
    have h32 : (2 : ℝ) ≤ 32 / 15 := by norm_num
    linarith

private lemma tsum_geometric_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑' k : ℕ, if N ≤ k then r ^ k else 0) = r ^ N * (1 - r)⁻¹ := by
  have hsum : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hgeom : (∑' k : ℕ, r ^ k) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  let g : ℕ → ℕ → ℝ := fun N k => if N ≤ k then r ^ k else 0
  have hg_summable : ∀ N, Summable (fun k => g N k) := by
    intro N
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
    · dsimp [g]; split_ifs <;> positivity
    · dsimp [g]; split_ifs with h
      · exact le_rfl
      · exact pow_nonneg hr0 k
  have hshift : ∀ N : ℕ, 1 ≤ N →
      (∑' k : ℕ, g N k) = r * (∑' k : ℕ, g (N - 1) k) := by
    intro N hN
    have h0 := (hg_summable N).tsum_eq_zero_add
    have hg0 : g N 0 = 0 := by
      dsimp [g]; rw [ite_eq_right (by omega : ¬ N ≤ 0)]
    rw [h0, hg0, zero_add]
    have hcongr : ∀ k : ℕ, g N (k + 1) = g (N - 1) k * r := by
      intro k
      dsimp [g]
      by_cases hk : N - 1 ≤ k
      · have hk' : N ≤ k + 1 := by omega
        rw [ite_eq_left hk', ite_eq_left hk, pow_succ]
      · have hk' : ¬ N ≤ k + 1 := by omega
        rw [ite_eq_right hk', ite_eq_right hk, zero_mul]
    rw [tsum_congr hcongr, tsum_mul_right, mul_comm]
  have hmain : ∀ N : ℕ, (∑' k : ℕ, g N k) = r ^ N * (1 - r)⁻¹ := by
    intro N
    induction N with
    | zero =>
      have : (∑' k : ℕ, g 0 k) = ∑' k : ℕ, r ^ k := by
        exact tsum_congr fun k => by simp [g]
      rw [this, hgeom, pow_zero, one_mul]
    | succ N ih =>
      rw [hshift (N + 1) (by omega), Nat.add_sub_cancel, ih, pow_succ]
      ring
  exact hmain N

private lemma geom_tail_eq {ρ : ℝ} (hρ : 1 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    (ρ⁻¹) ^ (2 * n) * (1 - ρ⁻¹)⁻¹ = 1 / ((ρ - 1) * ρ ^ (2 * n - 1)) := by
  have hρpos : 0 < ρ := by linarith
  have hsub : 1 - ρ⁻¹ = (ρ - 1) / ρ := by field_simp [hρpos.ne']
  rw [hsub, inv_div]
  have hpow : ρ ^ (2 * n) = ρ ^ (2 * n - 1) * ρ := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
    rw [pow_succ]
  rw [inv_pow, one_div, hpow]
  field_simp [hρpos.ne', (sub_pos.mpr hρ).ne']

/-- **Unconditional ATAP Theorem 19.3 bound** for Gauss–Legendre quadrature:
    for any `n ≥ 1`, `ρ > 1`, `M ≥ 0`, holomorphic `f` on an open set containing
    `closure (bernsteinInterior ρ)` with `‖f‖ ≤ M` on `E_ρ`, and any `n`-node rule
    exact on degree `< 2n` with positive weights summing to `2`, the quadrature error is
    `≤ (64/15) * M / ((ρ - 1) * ρ ^ (2n - 1))`. -/
theorem atap_thm193_unconditional
    {n : ℕ} (hn : 1 ≤ n) {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hcl : closure (bernsteinInterior ρ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ w ∈ bernsteinEllipse ρ, ‖f w‖ ≤ M)
    (x w : Fin n → ℝ)
    (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hw_pos : ∀ j, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 2)
    (hx_exact : ∀ q : ℝ[X], q.natDegree < 2 * n →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * q.eval (x j)) :
    ‖(∫ t in (-1 : ℝ)..1, f (t : ℂ)) -
      ∑ j : Fin n, (w j : ℂ) * f (x j : ℂ)‖ ≤
      (64 / 15) * M / ((ρ - 1) * ρ ^ (2 * n - 1)) := by
  have hρpos : 0 < ρ := by linarith
  have hcont := continuous_circleComposite hρ hU hcl hf
  let Fint : ℕ → ℝ → ℂ := fun k t =>
    chebyshevCoeff f k * (((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)
  have hcontFint : ∀ k : ℕ, Continuous (fun t : ℝ => Fint k t) := by
    intro k
    exact continuous_const.mul (Complex.continuous_ofReal.comp (Polynomial.continuous _))
  let E : ℕ → ℝ := fun k =>
    (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
      ∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)
  -- Integral side: interchange the Chebyshev series and the integral.
  have hF_int : ∀ k : ℕ, Integrable (fun t : ℝ => Fint k t)
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    intro k
    have hci : IntervalIntegrable (fun t : ℝ => Fint k t) volume (-1) 1 :=
      (hcontFint k).intervalIntegrable _ _
    unfold IntervalIntegrable at hci
    exact hci.1
  have hF_sum : Summable (fun k : ℕ =>
      ∫ t : ℝ, ‖Fint k t‖ ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
    have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (inv_pos.mpr hρpos)) (inv_lt_one_of_one_lt₀ hρ)
    have hbound_sum : Summable (fun k : ℕ => 4 * M * (ρ⁻¹) ^ k) :=
      hgeom.mul_left (4 * M)
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hbound_sum
    · rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => norm_nonneg _)
    · rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hc : 2 * M * (ρ⁻¹) ^ k = 2 * M * ρ ^ (-(k : ℤ)) := by
        have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
        rw [hpow]
      have hT : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖Fint k t‖ ≤ 2 * M * (ρ⁻¹) ^ k := by
        intro t ht
        dsimp [Fint]
        rw [norm_mul]
        have hTv : ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖ ≤ 1 := by
          rw [norm_ofReal_eq_abs]
          exact chebyshev_T_eval_abs_le_one ht k
        have hc' := chebyshevCoeff_norm_le_of_holo hρ hM hU hcl hf hbd k
        have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
        rw [hpow] at hc'
        calc ‖chebyshevCoeff f k‖ * ‖(((Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖
            ≤ ‖chebyshevCoeff f k‖ * 1 := mul_le_mul_of_nonneg_left hTv (norm_nonneg _)
          _ ≤ 2 * M * (ρ⁻¹) ^ k := by simpa using hc'
      have hIntNorm : IntervalIntegrable (fun t : ℝ => ‖Fint k t‖) volume (-1) 1 :=
        (hcontFint k).norm.intervalIntegrable _ _
      have hIntConst : IntervalIntegrable (fun _ : ℝ => 2 * M * (ρ⁻¹) ^ k) volume (-1) 1 :=
        intervalIntegrable_const
      have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        hIntNorm hIntConst hT
      have hconst : (∫ t in (-1 : ℝ)..1, 2 * M * (ρ⁻¹) ^ k) = 4 * M * (ρ⁻¹) ^ k := by
        rw [intervalIntegral.integral_const]
        norm_num
        ring
      linarith
  have hInt_tsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hseries_eq : ∀ t ∈ Set.Ioc (-1 : ℝ) 1,
      (∑' k : ℕ, Fint k t) = f (t : ℂ) := by
    intro t ht
    exact tsum_chebyshev_eq_of_mem_Icc hρ hM hU hcl hf hbd ⟨ht.1.le, ht.2⟩
  have hcongr_int : (∫ t : ℝ, (∑' k : ℕ, Fint k t)
      ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1))) =
      ∫ t : ℝ, f (t : ℂ) ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hseries_eq
  have hterm_int : ∀ k : ℕ,
      (∫ t : ℝ, Fint k t ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1))) =
        chebyshevCoeff f k * ((∫ t in (-1 : ℝ)..1,
          (Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ) := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    dsimp [Fint]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hInt_eq : (∫ t in (-1 : ℝ)..1, f (t : ℂ)) =
      ∑' k : ℕ, chebyshevCoeff f k * ((∫ t in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [← hcongr_int, ← hInt_tsum]
    exact tsum_congr hterm_int
  have hInt_summable : Summable (fun k : ℕ =>
      chebyshevCoeff f k * ((∫ t in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)) := by
    have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (inv_pos.mpr hρpos)) (inv_lt_one_of_one_lt₀ hρ)
    have hbound_sum : Summable (fun k : ℕ => 4 * M * (ρ⁻¹) ^ k) :=
      hgeom.mul_left (4 * M)
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_ hbound_sum)
    intro k
    rw [norm_mul]
    have hI : ‖((∫ t in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖ ≤ 2 := by
      rw [norm_ofReal_eq_abs]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (-1 : ℝ)) (b := 1) (C := 1)
        (f := fun t : ℝ => (Polynomial.Chebyshev.T ℝ k).eval t)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := by
            have ht' : t ∈ Set.Ioc (-1 : ℝ) 1 := by
              simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
            exact ⟨ht'.1.le, ht'.2⟩
          exact chebyshev_T_eval_abs_le_one htIcc k)
      rw [Real.norm_eq_abs] at hb
      norm_num at hb
      exact hb
    have hc := chebyshevCoeff_norm_le_of_holo hρ hM hU hcl hf hbd k
    have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
    rw [hpow] at hc
    calc ‖chebyshevCoeff f k‖ * ‖((∫ t in (-1 : ℝ)..1,
            (Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ)‖
        ≤ ‖chebyshevCoeff f k‖ * 2 := mul_le_mul_of_nonneg_left hI (norm_nonneg _)
      _ ≤ 4 * M * (ρ⁻¹) ^ k := by nlinarith
  have hInt_hasSum := hInt_summable.hasSum
  rw [← hInt_eq] at hInt_hasSum
  -- Quadrature side: finite sum of pointwise Chebyshev series.
  have hQuad_hasSum : HasSum (fun k : ℕ =>
      chebyshevCoeff f k * ((∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j) : ℝ) : ℂ))
      (∑ j : Fin n, (w j : ℂ) * f (x j : ℂ)) := by
    have hpt : ∀ j : Fin n,
        HasSum (fun k : ℕ => (w j : ℂ) * (chebyshevCoeff f k *
          (((Polynomial.Chebyshev.T ℝ k).eval (x j) : ℝ) : ℂ))) ((w j : ℂ) * f (x j : ℂ)) := by
      intro j
      have hxIcc : x j ∈ Set.Icc (-1 : ℝ) 1 := ⟨(hx_mem j).1.le, (hx_mem j).2.le⟩
      exact (chebyshev_series_hasSum_of_mem_Icc hρ hM hU hcl hf hbd hxIcc).mul_left (w j : ℂ)
    have hsum := hasSum_finset_sum (s := Finset.univ) (fun j _ => hpt j)
    have hterm : ∀ k : ℕ,
        (∑ j : Fin n, (w j : ℂ) * (chebyshevCoeff f k *
          (((Polynomial.Chebyshev.T ℝ k).eval (x j) : ℝ) : ℂ))) =
        chebyshevCoeff f k * ((∑ j : Fin n,
          w j * (Polynomial.Chebyshev.T ℝ k).eval (x j) : ℝ) : ℂ) := by
      intro k
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 := hsum.congr_fun (fun k => (hterm k).symm)
    exact h2
  -- Error series.
  have hErr_hasSum : HasSum (fun k : ℕ => chebyshevCoeff f k * ((E k : ℝ) : ℂ))
      ((∫ t in (-1 : ℝ)..1, f (t : ℂ)) - ∑ j : Fin n, (w j : ℂ) * f (x j : ℂ)) := by
    have hsub := hInt_hasSum.sub hQuad_hasSum
    have heq : (fun k : ℕ => chebyshevCoeff f k * ((E k : ℝ) : ℂ)) =
        fun k : ℕ => chebyshevCoeff f k * ((∫ t in (-1 : ℝ)..1,
          (Polynomial.Chebyshev.T ℝ k).eval t : ℝ) : ℂ) -
          chebyshevCoeff f k * ((∑ j : Fin n,
            w j * (Polynomial.Chebyshev.T ℝ k).eval (x j) : ℝ) : ℂ) := by
      funext k
      dsimp [E]
      push_cast
      ring
    rw [heq]
    exact hsub
  -- Termwise error bound.
  have hE_zero : ∀ k : ℕ, k < 2 * n → E k = 0 := by
    intro k hk
    have hdeg : (Polynomial.Chebyshev.T ℝ k).natDegree < 2 * n := by
      rw [Polynomial.Chebyshev.natDegree_T]
      simpa using hk
    exact sub_eq_zero.mpr (hx_exact (Polynomial.Chebyshev.T ℝ k) hdeg)
  have hE_bound : ∀ k : ℕ, 2 * n ≤ k → |E k| ≤ 32 / 15 :=
    fun k hk => quadrature_chebyshev_mode_error_le hn hk x w hx_mem hw_pos hw_sum hx_exact
  let B : ℕ → ℝ := fun k =>
    if 2 * n ≤ k then (64 / 15) * M * ρ ^ (-(k : ℤ)) else 0
  have hterm_bound : ∀ k : ℕ, ‖chebyshevCoeff f k * ((E k : ℝ) : ℂ)‖ ≤ B k := by
    intro k
    by_cases hk : 2 * n ≤ k
    · dsimp [B]
      rw [ite_eq_left hk, norm_mul, norm_ofReal_eq_abs]
      have hc := chebyshevCoeff_norm_le_of_holo hρ hM hU hcl hf hbd k
      have hE := hE_bound k hk
      calc ‖chebyshevCoeff f k‖ * |E k|
          ≤ (2 * M * ρ ^ (-(k : ℤ))) * (32 / 15) :=
            mul_le_mul hc hE (abs_nonneg _) (by positivity)
        _ = (64 / 15) * M * ρ ^ (-(k : ℤ)) := by ring
    · have hklt : k < 2 * n := by omega
      dsimp [B]
      rw [ite_eq_right hk]
      rw [hE_zero k hklt]
      simp
  have hB_summable : Summable B := by
    have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (inv_pos.mpr hρpos)) (inv_lt_one_of_one_lt₀ hρ)
    have hbound_sum : Summable (fun k : ℕ => (64 / 15) * M * (ρ⁻¹) ^ k) :=
      hgeom.mul_left ((64 / 15) * M)
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hbound_sum
    · dsimp [B]; split_ifs <;> positivity
    · dsimp [B]
      split_ifs with hk
      · have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
        rw [hpow]
      · positivity
  have hErr_summable : Summable (fun k : ℕ =>
      ‖chebyshevCoeff f k * ((E k : ℝ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm_bound hB_summable
  have htsum_bound : (∑' k : ℕ, ‖chebyshevCoeff f k * ((E k : ℝ) : ℂ)‖) ≤ ∑' k : ℕ, B k :=
    Summable.tsum_le_tsum hterm_bound hErr_summable hB_summable
  have hB_tsum : (∑' k : ℕ, B k) =
      (64 / 15) * M / ((ρ - 1) * ρ ^ (2 * n - 1)) := by
    have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (inv_pos.mpr hρpos)) (inv_lt_one_of_one_lt₀ hρ)
    have hB_eq : ∀ k : ℕ, B k =
        (if 2 * n ≤ k then (ρ⁻¹) ^ k else 0) * ((64 / 15) * M) := by
      intro k
      dsimp [B]
      split_ifs with hk
      · have hpow : ρ ^ (-(k : ℤ)) = (ρ⁻¹) ^ k := by simp
        rw [hpow]; ring
      · ring
    rw [tsum_congr hB_eq]
    have htail_sum : Summable (fun k : ℕ => if 2 * n ≤ k then (ρ⁻¹) ^ k else 0) := by
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
      · split_ifs <;> positivity
      · split_ifs with hk
        · exact le_rfl
        · exact pow_nonneg (le_of_lt (inv_pos.mpr hρpos)) k
    rw [tsum_mul_right, tsum_geometric_tail (le_of_lt (inv_pos.mpr hρpos))
      (inv_lt_one_of_one_lt₀ hρ) (2 * n)]
    rw [geom_tail_eq hρ hn]
    ring
  calc
    ‖(∫ t in (-1 : ℝ)..1, f (t : ℂ)) - ∑ j : Fin n, (w j : ℂ) * f (x j : ℂ)‖
        = ‖∑' k : ℕ, chebyshevCoeff f k * ((E k : ℝ) : ℂ)‖ := by
            rw [← hErr_hasSum.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖chebyshevCoeff f k * ((E k : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hErr_summable
    _ ≤ ∑' k : ℕ, B k := htsum_bound
    _ = (64 / 15) * M / ((ρ - 1) * ρ ^ (2 * n - 1)) := hB_tsum

/-! ## 3. Sinh Contour Integral and Gauss–Legendre Quadrature Error -/

/-- The integrand of the `sinh`-contour representation, with the removable
singularity at `u = 0` filled in by its continuous value. -/
def sinhContourIntegrand (y z : ℝ) (h : ℂ → ℂ) (u : ℂ) : ℂ :=
  if u = 0 then ((2 * y * z : ℝ) : ℂ) * h 0
  else Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2) *
       Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * u * (z : ℂ)) /
       Complex.sinh ((Real.pi : ℂ) * u) * h u

private noncomputable def sinhRatio (y z : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then ((2 * y * z : ℝ) : ℂ)
  else Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * u * (z : ℂ)) /
       Complex.sinh ((Real.pi : ℂ) * u)

private lemma sinhContourIntegrand_eq (y z : ℝ) (h : ℂ → ℂ) (u : ℂ) :
    sinhContourIntegrand y z h u =
      Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2) * sinhRatio y z u * h u := by
  unfold sinhContourIntegrand sinhRatio
  by_cases hu : u = 0
  · simp [hu]
  · rw [ite_eq_right hu, ite_eq_right hu]
    ring_nf

private lemma norm_sq_sinh_pi_mul (u : ℂ) :
    ‖Complex.sinh ((Real.pi : ℂ) * u)‖ ^ 2 =
      Real.sinh (Real.pi * u.re) ^ 2 + Real.sin (Real.pi * u.im) ^ 2 := by
  have hdecomp : (Real.pi : ℂ) * u =
      (((Real.pi * u.re : ℝ) : ℂ) + ((Real.pi * u.im : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.add_re, Complex.mul_im]
    · simp [Complex.mul_im, Complex.add_im, Complex.mul_re]
  set a : ℝ := Real.pi * u.re
  set b : ℝ := Real.pi * u.im
  have hz : Complex.sinh ((Real.pi : ℂ) * u) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) +
        ((Real.cosh a * Real.sin b : ℝ) : ℂ) * I := by
    rw [hdecomp]
    have hsa : Complex.sinh ((a : ℝ) : ℂ) = (Real.sinh a : ℂ) := (Complex.ofReal_sinh a).symm
    have hca : Complex.cosh ((a : ℝ) : ℂ) = (Real.cosh a : ℂ) := (Complex.ofReal_cosh a).symm
    have hcb : Complex.cosh (((b : ℝ) : ℂ) * I) = (Real.cos b : ℂ) := by
      rw [Complex.cosh_mul_I, Complex.ofReal_cos]
    have hsb : Complex.sinh (((b : ℝ) : ℂ) * I) = Complex.sin (b : ℂ) * I := by
      rw [Complex.sinh_mul_I]
    have hsin : Complex.sin (b : ℂ) = (Real.sin b : ℂ) := (Complex.ofReal_sin b).symm
    rw [Complex.sinh_add, hsa, hcb, hca, hsb, hsin]
    push_cast
    ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hcos := Real.sin_sq_add_cos_sq b
  have hcosh := Real.cosh_sq_sub_sinh_sq a
  nlinarith

private lemma sinh_pi_mul_ne_zero {u : ℂ} (hu_im : |u.im| < 1) (hu : u ≠ 0) :
    Complex.sinh ((Real.pi : ℂ) * u) ≠ 0 := by
  intro hzero
  have hsq := norm_sq_sinh_pi_mul u
  have hnorm : ‖Complex.sinh ((Real.pi : ℂ) * u)‖ = 0 := by simp [hzero]
  rw [hnorm] at hsq
  have hsin_sq : Real.sin (Real.pi * u.im) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sinh (Real.pi * u.re)),
      sq_nonneg (Real.sin (Real.pi * u.im))]
  have hsinh_sq : Real.sinh (Real.pi * u.re) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sinh (Real.pi * u.re)),
      sq_nonneg (Real.sin (Real.pi * u.im))]
  have hsin_zero : Real.sin (Real.pi * u.im) = 0 := sq_eq_zero_iff.mp hsin_sq
  have hsinh_zero : Real.sinh (Real.pi * u.re) = 0 := sq_eq_zero_iff.mp hsinh_sq
  have hπim_abs : |Real.pi * u.im| < Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, abs_nonneg u.im]
  have hπim_eq : Real.pi * u.im = 0 := by
    have h_lt : -Real.pi < Real.pi * u.im ∧ Real.pi * u.im < Real.pi := by
      rw [← abs_lt]
      exact hπim_abs
    exact (Real.sin_eq_zero_iff_of_lt_of_lt h_lt.1 h_lt.2).mp hsin_zero
  have him_zero : u.im = 0 := (mul_eq_zero.mp hπim_eq).resolve_left Real.pi_ne_zero
  have hπre_eq : Real.pi * u.re = 0 := by
    by_contra hne
    exact (Real.sinh_ne_zero.mpr hne) hsinh_zero
  have hre_zero : u.re = 0 := (mul_eq_zero.mp hπre_eq).resolve_left Real.pi_ne_zero
  apply hu
  apply Complex.ext <;> simp [hre_zero, him_zero]

private lemma tendsto_scale_nhdsNE_zero {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun u : ℂ => c * u) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  have hcont_fun : Continuous (fun u : ℂ => c * u) := by fun_prop
  have hcont : Tendsto (fun u : ℂ => c * u) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using hcont_fun.tendsto (0 : ℂ)
  have h1 : Tendsto (fun u : ℂ => c * u) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    hcont.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact mul_ne_zero hc hu

private lemma tendsto_sin_mul_slope (A : ℂ) :
    Tendsto (fun u : ℂ => u⁻¹ * Complex.sin (A * u)) (𝓝[≠] (0 : ℂ)) (𝓝 A) := by
  by_cases hA : A = 0
  · subst A
    have hzero : (fun u : ℂ => u⁻¹ * Complex.sin (0 * u)) = fun _ => (0 : ℂ) := by
      funext u; simp
    rw [hzero]
    exact tendsto_const_nhds
  · have hscale := tendsto_scale_nhdsNE_zero hA
    have hcomp : Tendsto (fun u : ℂ => Complex.sin (A * u) / (A * u))
        (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
      Complex.tendsto_sin_div_nhdsNE_zero.comp hscale
    have hmul : Tendsto (fun u : ℂ => A * (Complex.sin (A * u) / (A * u)))
        (𝓝[≠] (0 : ℂ)) (𝓝 (A * 1)) :=
      tendsto_const_nhds.mul hcomp
    have hlim : Tendsto (fun u : ℂ => A * (Complex.sin (A * u) / (A * u)))
        (𝓝[≠] (0 : ℂ)) (𝓝 A) := by simpa using hmul
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    have hAu : A * u ≠ 0 := mul_ne_zero hA hu0
    field_simp [hA, hu0, hAu]

private lemma tendsto_sinh_mul_slope (P : ℂ) (hP : P ≠ 0) :
    Tendsto (fun u : ℂ => u⁻¹ * Complex.sinh (P * u)) (𝓝[≠] (0 : ℂ)) (𝓝 P) := by
  have hc : P * Complex.I ≠ 0 := mul_ne_zero hP Complex.I_ne_zero
  have hscale := tendsto_scale_nhdsNE_zero hc
  have hcomp : Tendsto (fun u : ℂ => Complex.sin ((P * I) * u) / ((P * I) * u))
      (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
    Complex.tendsto_sin_div_nhdsNE_zero.comp hscale
  have hratio : Tendsto (fun u : ℂ => Complex.sinh (P * u) / (P * u))
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    have hPu : P * u ≠ 0 := mul_ne_zero hP hu0
    rw [show (P * I) * u = (P * u) * I by ring, Complex.sin_mul_I]
    field_simp [hPu, Complex.I_ne_zero]
  have hmul : Tendsto (fun u : ℂ => P * (Complex.sinh (P * u) / (P * u)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (P * 1)) :=
    tendsto_const_nhds.mul hratio
  have hlim : Tendsto (fun u : ℂ => P * (Complex.sinh (P * u) / (P * u)))
      (𝓝[≠] (0 : ℂ)) (𝓝 P) := by simpa using hmul
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  have hPu : P * u ≠ 0 := mul_ne_zero hP hu0
  field_simp [hPu, hu0]

private lemma sinhRatio_tendsto_zero (y z : ℝ) :
    Tendsto (sinhRatio y z) (𝓝[≠] (0 : ℂ)) (𝓝 ((2 * y * z : ℝ) : ℂ)) := by
  let A : ℂ := ((2 * Real.pi * y * z : ℝ) : ℂ)
  let P : ℂ := (Real.pi : ℂ)
  have hPne : P ≠ 0 := by
    dsimp [P]
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hAdiv : A / P = ((2 * y * z : ℝ) : ℂ) := by
    dsimp [A, P]
    rw [← Complex.ofReal_div]
    congr 1
    field_simp [Real.pi_ne_zero]
  have hslope_sin := tendsto_sin_mul_slope A
  have hslope_sinh := tendsto_sinh_mul_slope P hPne
  have hquot : Tendsto
      (fun u : ℂ => (u⁻¹ * Complex.sin (A * u)) / (u⁻¹ * Complex.sinh (P * u)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (A / P)) :=
    hslope_sin.div hslope_sinh hPne
  have hcongr : (fun u : ℂ => (u⁻¹ * Complex.sin (A * u)) / (u⁻¹ * Complex.sinh (P * u)))
      =ᶠ[𝓝[≠] (0 : ℂ)] (fun u : ℂ => Complex.sin (A * u) / Complex.sinh (P * u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    by_cases hs : Complex.sinh (P * u) = 0
    · simp [hs]
    · field_simp [hu0, hs]
  have hratio : Tendsto (fun u : ℂ => Complex.sin (A * u) / Complex.sinh (P * u))
      (𝓝[≠] (0 : ℂ)) (𝓝 (A / P)) := hquot.congr' hcongr
  rw [hAdiv] at hratio
  have hcongr2 : (fun u : ℂ => Complex.sin (A * u) / Complex.sinh (P * u))
      =ᶠ[𝓝[≠] (0 : ℂ)] sinhRatio y z := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    unfold sinhRatio
    rw [ite_eq_right hu0]
    have harg : A * u = 2 * (Real.pi : ℂ) * (y : ℂ) * u * (z : ℂ) := by
      dsimp [A]; push_cast; ring
    have hP : P = (Real.pi : ℂ) := rfl
    rw [harg, hP]
  exact hratio.congr' hcongr2

private lemma isOpen_strip_im_one : IsOpen {u : ℂ | |u.im| < 1} := by
  have hcont : Continuous (fun u : ℂ => |u.im|) :=
    continuous_abs.comp Complex.continuous_im
  exact isOpen_lt hcont continuous_const

private lemma sinhRatio_differentiableOn_strip (y z : ℝ) :
    DifferentiableOn ℂ (sinhRatio y z) {u : ℂ | |u.im| < 1} := by
  have hs : {u : ℂ | |u.im| < 1} ∈ 𝓝 (0 : ℂ) := by
    exact isOpen_strip_im_one.mem_nhds (by simp)
  have hcont : ContinuousAt (sinhRatio y z) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [sinhRatio] using sinhRatio_tendsto_zero y z
  have hdiff : DifferentiableOn ℂ (sinhRatio y z) ({u : ℂ | |u.im| < 1} \ {0}) := by
    intro u hu
    have hu_ne : u ≠ 0 := hu.2
    have hquot_diff : DifferentiableAt ℂ
        (fun v : ℂ => Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * v * (z : ℂ)) /
           Complex.sinh ((Real.pi : ℂ) * v)) u := by
      have hsin : DifferentiableAt ℂ
          (fun v : ℂ => Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * v * (z : ℂ))) u := by
        have hlin : DifferentiableAt ℂ
            (fun v : ℂ => 2 * (Real.pi : ℂ) * (y : ℂ) * v * (z : ℂ)) u := by
          fun_prop
        exact (Complex.differentiableAt_sin).comp u hlin
      have hsinh : DifferentiableAt ℂ
          (fun v : ℂ => Complex.sinh ((Real.pi : ℂ) * v)) u := by
        have hlin : DifferentiableAt ℂ (fun v : ℂ => (Real.pi : ℂ) * v) u := by
          simpa using (differentiableAt_id (x := u)).const_mul (Real.pi : ℂ)
        exact (Complex.differentiableAt_sinh).comp u hlin
      exact hsin.div hsinh (sinh_pi_mul_ne_zero hu.1 hu_ne)
    have hAt : DifferentiableAt ℂ (sinhRatio y z) u := by
      refine hquot_diff.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hu_ne] with v hv
      unfold sinhRatio
      rw [ite_eq_right hv]
    exact hAt.differentiableWithinAt
  exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp ⟨hdiff, hcont⟩

/-- The filled-in `sinh`-contour integrand is holomorphic on the strip
`|Im u| < 1` whenever `h` is. -/
theorem sinhContourIntegrand_differentiableOn_strip
    {y z : ℝ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {u : ℂ | |u.im| < 1}) :
    DifferentiableOn ℂ (sinhContourIntegrand y z h) {u : ℂ | |u.im| < 1} := by
  have hexp : DifferentiableOn ℂ (fun u : ℂ =>
      Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2))
      {u : ℂ | |u.im| < 1} := by
    apply DifferentiableOn.cexp
    have hpoly : Differentiable ℂ (fun u : ℂ =>
        -(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2) := by fun_prop
    exact hpoly.differentiableOn
  have hratio := sinhRatio_differentiableOn_strip y z
  have heq : sinhContourIntegrand y z h =
      fun u : ℂ => Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2) *
        sinhRatio y z u * h u := by
    funext u
    exact sinhContourIntegrand_eq y z h u
  rw [heq]
  exact (hexp.mul hratio).mul hh

private lemma norm_sin_complex_mul_le_exp (a : ℝ) (u : ℂ) :
    ‖Complex.sin ((a : ℂ) * u)‖ ≤ Real.exp (|a| * |u.im|) := by
  let z : ℂ := (a : ℂ) * u
  have hdef : Complex.sin z =
      (Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2 := rfl
  rw [show (a : ℂ) * u = z from rfl, hdef]
  have hre1 : (-z * I).re = a * u.im := by
    simp [z, Complex.mul_re, Complex.mul_im]
  have hre2 : (z * I).re = -(a * u.im) := by
    simp [z, Complex.mul_re, Complex.mul_im]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp (a * u.im) := by
    rw [Complex.norm_exp, hre1]
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-(a * u.im)) := by
    rw [Complex.norm_exp, hre2]
  have hbig : ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ ≤
      Real.exp (a * u.im) + Real.exp (-(a * u.im)) := by
    calc ‖Complex.exp (-z * I) - Complex.exp (z * I)‖
        ≤ ‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖ := norm_sub_le _ _
      _ = Real.exp (a * u.im) + Real.exp (-(a * u.im)) := by rw [h1, h2]
  have hnorm_eq : ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖ =
      ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2 := by
    rw [norm_div, norm_mul]
    simp
  rw [hnorm_eq]
  refine le_trans (div_le_div_of_nonneg_right hbig (by norm_num)) ?_
  have ht : a * u.im ≤ |a * u.im| := le_abs_self _
  have htn : -(a * u.im) ≤ |a * u.im| := neg_le_abs _
  have h1le : Real.exp (a * u.im) ≤ Real.exp |a * u.im| := Real.exp_le_exp.mpr ht
  have h2le : Real.exp (-(a * u.im)) ≤ Real.exp |a * u.im| := Real.exp_le_exp.mpr htn
  have habs : |a * u.im| = |a| * |u.im| := abs_mul a u.im
  rw [habs] at h1le h2le
  linarith

private lemma norm_sinh_pi_mul_ge_half {u : ℂ} (hu : (1 / 2 : ℝ) ≤ ‖u‖)
    (him : |u.im| ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖Complex.sinh ((Real.pi : ℂ) * u)‖ := by
  have hsq := norm_sq_sinh_pi_mul u
  have hnorm_sq : (1 / 4 : ℝ) ≤ ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg u]
  have hreim : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have htarget : (1 / 4 : ℝ) ≤ Real.sinh (Real.pi * u.re) ^ 2 +
      Real.sin (Real.pi * u.im) ^ 2 := by
    by_cases hcase : (1 / 4 : ℝ) ≤ |u.im|
    · have hsin_abs : (1 / 2 : ℝ) ≤ |Real.sin (Real.pi * u.im)| := by
        have hxabs : |Real.pi * u.im| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        have hj := Real.mul_abs_le_abs_sin (x := Real.pi * u.im) hxabs
        have h2 : 2 / Real.pi * |Real.pi * u.im| = 2 * |u.im| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          field_simp [Real.pi_ne_zero]
        rw [h2] at hj
        nlinarith
      have hsin_sq : (1 / 4 : ℝ) ≤ Real.sin (Real.pi * u.im) ^ 2 := by
        have h := sq_abs (Real.sin (Real.pi * u.im))
        nlinarith [abs_nonneg (Real.sin (Real.pi * u.im))]
      nlinarith [sq_nonneg (Real.sinh (Real.pi * u.re))]
    · have him_lt : |u.im| < 1 / 4 := lt_of_not_ge hcase
      have him_sq : u.im ^ 2 < 1 / 16 := by
        have h : |u.im| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          nlinarith [abs_nonneg u.im]
        rw [sq_abs] at h
        norm_num at h
        exact h
      have hre_sq : (3 / 16 : ℝ) < u.re ^ 2 := by nlinarith
      have hre_abs : (1 / 4 : ℝ) < |u.re| := by
        have hsq_abs : |u.re| ^ 2 = u.re ^ 2 := sq_abs u.re
        nlinarith [abs_nonneg u.re]
      have hsinh_abs : (1 / 2 : ℝ) ≤ |Real.sinh (Real.pi * u.re)| := by
        have hval : |Real.sinh (Real.pi * u.re)| =
            Real.sinh (Real.pi * |u.re|) := by
          rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
        have hge : Real.pi * |u.re| ≤ Real.sinh (Real.pi * |u.re|) :=
          (Real.self_le_sinh_iff).mpr (by positivity)
        have hgt : (1 / 2 : ℝ) < Real.pi * |u.re| := by
          nlinarith [Real.pi_gt_three]
        linarith
      have hsinh_sq : (1 / 4 : ℝ) ≤ Real.sinh (Real.pi * u.re) ^ 2 := by
        have h := sq_abs (Real.sinh (Real.pi * u.re))
        nlinarith [abs_nonneg (Real.sinh (Real.pi * u.re))]
      nlinarith [sq_nonneg (Real.sin (Real.pi * u.im))]
  have hsq' : (1 / 4 : ℝ) ≤ ‖Complex.sinh ((Real.pi : ℂ) * u)‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (Complex.sinh ((Real.pi : ℂ) * u))]

private lemma norm_exp_quad_le {y : ℝ} {u : ℂ} (him : |u.im| ≤ 1 / 2) :
    ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2)‖ ≤
      Real.exp (Real.pi * y ^ 2 / 4) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2).re =
      -(Real.pi * y ^ 2 * (u.re ^ 2 - u.im ^ 2)) := by
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  rw [hre]
  have him_sq : u.im ^ 2 ≤ 1 / 4 := by
    have h : |u.im| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg u.im]
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hfac : 0 ≤ 1 / 4 - u.im ^ 2 + u.re ^ 2 := by
    nlinarith [sq_nonneg u.re]
  have hmain : 0 ≤ Real.pi * y ^ 2 * (1 / 4 - u.im ^ 2 + u.re ^ 2) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg y)) hfac
  have hdiff : -(Real.pi * y ^ 2 * (u.re ^ 2 - u.im ^ 2)) +
      Real.pi * y ^ 2 * (1 / 4 - u.im ^ 2 + u.re ^ 2) = Real.pi * y ^ 2 / 4 := by
    ring
  linarith

private lemma norm_sinhRatio_le_closedBall {y z : ℝ} (hy : 0 < y) :
    ∀ u ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖sinhRatio y z u‖ ≤ 2 * Real.exp (Real.pi * y * |z|) := by
  have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ {u : ℂ | |u.im| < 1} := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have him := Complex.abs_im_le_norm u
    have : |u.im| ≤ 1 / 2 := le_trans him hu
    change |u.im| < 1
    linarith
  have hdiffClosed : DifferentiableOn ℂ (sinhRatio y z) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
    (sinhRatio_differentiableOn_strip y z).mono hsub
  have hDiffCont : DiffContOnCl ℂ (sinhRatio y z) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
    DiffContOnCl.mk hdiffClosed (by
      rw [Metric.closure_closedBall]
      exact hdiffClosed.continuousOn)
  have hfront : ∀ u ∈ frontier (Metric.closedBall (0 : ℂ) (1 / 2)),
      ‖sinhRatio y z u‖ ≤ 2 * Real.exp (Real.pi * y * |z|) := by
    intro u hu
    rw [frontier_closedBall (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hnorm : ‖u‖ = 1 / 2 := hu
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have him : |u.im| ≤ 1 / 2 := by
      calc |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
        _ = 1 / 2 := hnorm
    have hden := norm_sinh_pi_mul_ge_half (u := u) (by linarith [hnorm]) him
    have hnum := norm_sin_complex_mul_le_exp (2 * Real.pi * y * z) u
    have hAabs : |2 * Real.pi * y * z| = 2 * Real.pi * y * |z| := by
      calc |2 * Real.pi * y * z| = |2| * |Real.pi| * |y| * |z| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ = 2 * Real.pi * y * |z| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
              abs_of_pos hy]
    have hExpLe : Real.exp (|2 * Real.pi * y * z| * |u.im|) ≤
        Real.exp (Real.pi * y * |z|) := by
      apply Real.exp_le_exp.mpr
      rw [hAabs]
      have hcoef : 0 ≤ 2 * Real.pi * y * |z| := by positivity
      have hmul := mul_le_mul_of_nonneg_left him hcoef
      have hhalf : 2 * Real.pi * y * |z| * (1 / 2) = Real.pi * y * |z| := by ring
      linarith
    have hnum' : ‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * u * (z : ℂ))‖ ≤
        Real.exp (Real.pi * y * |z|) := by
      have harg : ((2 * Real.pi * y * z : ℝ) : ℂ) * u =
          2 * (Real.pi : ℂ) * (y : ℂ) * u * (z : ℂ) := by push_cast; ring
      rw [← harg]
      exact le_trans hnum hExpLe
    unfold sinhRatio
    rw [ite_eq_right hu_ne, norm_div]
    have hdenpos : 0 < ‖Complex.sinh ((Real.pi : ℂ) * u)‖ :=
      lt_of_lt_of_le (by norm_num) hden
    rw [div_le_iff₀ hdenpos]
    have hstep : Real.exp (Real.pi * y * |z|) ≤
        (2 * Real.exp (Real.pi * y * |z|)) * ‖Complex.sinh ((Real.pi : ℂ) * u)‖ := by
      have hm := mul_le_mul_of_nonneg_left hden
        (by positivity : 0 ≤ 2 * Real.exp (Real.pi * y * |z|))
      have hcalc : 2 * Real.exp (Real.pi * y * |z|) * (1 / 2) =
          Real.exp (Real.pi * y * |z|) := by ring
      linarith
    linarith
  intro u hu
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (1 / 2 : ℝ)))
    hDiffCont hfront ?_
  rw [Metric.closure_closedBall]
  simpa [Metric.mem_closedBall, dist_zero_right] using hu

private lemma norm_sinhRatio_le {y z : ℝ} (hy : 0 < y) {u : ℂ}
    (him : |u.im| ≤ 1 / 2) :
    ‖sinhRatio y z u‖ ≤ 2 * Real.exp (Real.pi * y * |z|) := by
  by_cases hball : ‖u‖ ≤ 1 / 2
  · exact norm_sinhRatio_le_closedBall hy u
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hball)
  · have hnorm : (1 / 2 : ℝ) ≤ ‖u‖ := le_of_lt (not_le.mp hball)
    have hne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hden := norm_sinh_pi_mul_ge_half hnorm him
    have hnum := norm_sin_complex_mul_le_exp (2 * Real.pi * y * z) u
    have hAabs : |2 * Real.pi * y * z| = 2 * Real.pi * y * |z| := by
      calc |2 * Real.pi * y * z| = |2| * |Real.pi| * |y| * |z| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ = 2 * Real.pi * y * |z| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
              abs_of_pos hy]
    have hExpLe : Real.exp (|2 * Real.pi * y * z| * |u.im|) ≤
        Real.exp (Real.pi * y * |z|) := by
      apply Real.exp_le_exp.mpr
      rw [hAabs]
      have hcoef : 0 ≤ 2 * Real.pi * y * |z| := by positivity
      have hmul := mul_le_mul_of_nonneg_left him hcoef
      have hhalf : 2 * Real.pi * y * |z| * (1 / 2) = Real.pi * y * |z| := by ring
      linarith
    have hnum' : ‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * u * (z : ℂ))‖ ≤
        Real.exp (Real.pi * y * |z|) := by
      have harg : ((2 * Real.pi * y * z : ℝ) : ℂ) * u =
          2 * (Real.pi : ℂ) * (y : ℂ) * u * (z : ℂ) := by push_cast; ring
      rw [← harg]
      exact le_trans hnum hExpLe
    unfold sinhRatio
    rw [ite_eq_right hne, norm_div]
    have hdpos : 0 < ‖Complex.sinh ((Real.pi : ℂ) * u)‖ :=
      lt_of_lt_of_le (by norm_num) hden
    rw [div_le_iff₀ hdpos]
    have hstep := mul_le_mul_of_nonneg_left hden
      (by positivity : 0 ≤ 2 * Real.exp (Real.pi * y * |z|))
    have hcalc : 2 * Real.exp (Real.pi * y * |z|) * (1 / 2) =
        Real.exp (Real.pi * y * |z|) := by ring
    linarith

/-- Uniform strip bound constant for `sinhContourIntegrand` (independent of
`Re u`, hence independent of `U`). -/
noncomputable def M_sinh (_U y z M_h : ℝ) : ℝ :=
  2 * M_h * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)

/-- Uniform bound on the full horizontal half-strip `|Im u| ≤ 1/2`. -/
theorem sinhContourIntegrand_strip_bound
    {U y z M_h : ℝ} {h : ℂ → ℂ}
    (_hU : 1 ≤ U) (hy : 0 < y) (_hMh : 0 ≤ M_h)
    (hbd : ∀ u : ℂ, |u.im| ≤ 1 / 2 → ‖h u‖ ≤ M_h) :
    ∀ u : ℂ, |u.im| ≤ 1 / 2 →
      ‖sinhContourIntegrand y z h u‖ ≤ M_sinh U y z M_h := by
  intro u hu
  rw [sinhContourIntegrand_eq y z h u, norm_mul, norm_mul]
  have h1 := norm_exp_quad_le (y := y) hu
  have h2 := norm_sinhRatio_le (y := y) (z := z) hy hu
  have h3 := hbd u hu
  have hprod1 : ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2)‖ *
      ‖sinhRatio y z u‖ ≤
      Real.exp (Real.pi * y ^ 2 / 4) * (2 * Real.exp (Real.pi * y * |z|)) := by
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_of_lt (Real.exp_pos _))
  have hprod2 : ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2)‖ *
      ‖sinhRatio y z u‖ * ‖h u‖ ≤
      (Real.exp (Real.pi * y ^ 2 / 4) * (2 * Real.exp (Real.pi * y * |z|))) * M_h := by
    exact mul_le_mul hprod1 h3 (norm_nonneg _) (by positivity)
  calc ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * u ^ 2)‖ *
        ‖sinhRatio y z u‖ * ‖h u‖
      ≤ (Real.exp (Real.pi * y ^ 2 / 4) * (2 * Real.exp (Real.pi * y * |z|))) * M_h :=
          hprod2
    _ = M_sinh U y z M_h := by
        unfold M_sinh
        rw [Real.exp_add]
        ring

private lemma exp_div_four_le_sinh {t : ℝ} (ht : 1 ≤ t) :
    (1 / 4 : ℝ) * Real.exp t ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have hexp_ge : Real.exp 1 ≤ Real.exp t := Real.exp_le_exp.mpr ht
  have h2 : (2 : ℝ) < Real.exp t := lt_of_lt_of_le Real.exp_one_gt_two hexp_ge
  have hexp_neg_le : Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ (by linarith)
  linarith

private lemma norm_real_sin_arg_le_one (y u z : ℝ) :
    ‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ))‖ ≤ 1 := by
  have harg : 2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ) =
      ((2 * Real.pi * y * u * z : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_sin, norm_ofReal_eq_abs]
  exact Real.abs_sin_le_one _

private lemma norm_sinhContourIntegrand_real_le
    {y z M_h u : ℝ} (hu : 1 ≤ u) (_hMh : 0 ≤ M_h)
    (hbound : ‖h (u : ℂ)‖ ≤ M_h) :
    ‖sinhContourIntegrand y z h (u : ℂ)‖ ≤
      4 * M_h * Real.exp (-Real.pi * y ^ 2 * u ^ 2 - Real.pi * u) := by
  have hupos : 0 < u := by linarith
  have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hupos)
  have hratio : sinhRatio y z (u : ℂ) =
      Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ)) /
        Complex.sinh ((Real.pi : ℂ) * (u : ℂ)) := by
    unfold sinhRatio
    rw [ite_eq_right hne]
  rw [sinhContourIntegrand_eq y z h (u : ℂ), hratio]
  rw [norm_mul, norm_mul, norm_div]
  have hexp_norm : ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * (u : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * y ^ 2 * u ^ 2) := by
    rw [Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * (y : ℂ) ^ 2 * (u : ℂ) ^ 2).re =
        -Real.pi * y ^ 2 * u ^ 2 := by
      simp [Complex.mul_re, Complex.mul_im, pow_two]
    rw [hre]
  have hsin_lt : ‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ))‖ ≤ 1 :=
    norm_real_sin_arg_le_one y u z
  have hsinh_norm : ‖Complex.sinh ((Real.pi : ℂ) * (u : ℂ))‖ =
      Real.sinh (Real.pi * u) := by
    have harg : (Real.pi : ℂ) * (u : ℂ) = ((Real.pi * u : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_sinh, norm_ofReal_eq_abs]
    exact abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
  have ht1 : 1 ≤ Real.pi * u := by nlinarith [Real.pi_gt_three, hu]
  have hsinh_ge : (1 / 4 : ℝ) * Real.exp (Real.pi * u) ≤ Real.sinh (Real.pi * u) :=
    exp_div_four_le_sinh ht1
  have hsinh_pos : 0 < Real.sinh (Real.pi * u) :=
    lt_of_lt_of_le (by positivity) hsinh_ge
  have hC_nonneg : 0 ≤ 4 * Real.exp (-Real.pi * u) := by positivity
  have hprod_ge : (1 : ℝ) ≤ (4 * Real.exp (-Real.pi * u)) * Real.sinh (Real.pi * u) := by
    have hm := mul_le_mul_of_nonneg_left hsinh_ge hC_nonneg
    have hcancel : Real.exp (-Real.pi * u) * Real.exp (Real.pi * u) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    have hcalc : (4 * Real.exp (-Real.pi * u)) * ((1 / 4 : ℝ) * Real.exp (Real.pi * u)) = 1 := by
      calc (4 * Real.exp (-Real.pi * u)) * ((1 / 4 : ℝ) * Real.exp (Real.pi * u))
          = Real.exp (-Real.pi * u) * Real.exp (Real.pi * u) := by ring
        _ = 1 := hcancel
    linarith
  have hratio_le : ‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ))‖ /
      Real.sinh (Real.pi * u) ≤ 4 * Real.exp (-Real.pi * u) := by
    rw [div_le_iff₀ hsinh_pos]
    exact le_trans hsin_lt hprod_ge
  rw [hexp_norm, hsinh_norm]
  have hprod1 : Real.exp (-Real.pi * y ^ 2 * u ^ 2) *
      (‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ))‖ /
        Real.sinh (Real.pi * u)) ≤
      Real.exp (-Real.pi * y ^ 2 * u ^ 2) * (4 * Real.exp (-Real.pi * u)) :=
    mul_le_mul_of_nonneg_left hratio_le (le_of_lt (Real.exp_pos _))
  have hprod2 : Real.exp (-Real.pi * y ^ 2 * u ^ 2) *
      (‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ))‖ /
        Real.sinh (Real.pi * u)) * ‖h (u : ℂ)‖ ≤
      (Real.exp (-Real.pi * y ^ 2 * u ^ 2) * (4 * Real.exp (-Real.pi * u))) * M_h := by
    exact mul_le_mul hprod1 hbound (norm_nonneg _) (by positivity)
  calc (Real.exp (-Real.pi * y ^ 2 * u ^ 2) *
        (‖Complex.sin (2 * (Real.pi : ℂ) * (y : ℂ) * (u : ℂ) * (z : ℂ))‖ /
          Real.sinh (Real.pi * u))) * ‖h (u : ℂ)‖
      ≤ (Real.exp (-Real.pi * y ^ 2 * u ^ 2) * (4 * Real.exp (-Real.pi * u))) * M_h :=
          hprod2
    _ = 4 * M_h * Real.exp (-Real.pi * y ^ 2 * u ^ 2 - Real.pi * u) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring_nf

/-- Tail integrability and exponential tail bound for the real-axis restriction
of `sinhContourIntegrand`. -/
theorem sinhContourIntegrand_tail_bound
    {U y z M_h : ℝ} {h : ℂ → ℂ}
    (hU : 1 ≤ U) (hy : 0 < y) (hMh : 0 ≤ M_h)
    (hh : DifferentiableOn ℂ h {u : ℂ | |u.im| < 1})
    (hbd : ∀ u : ℝ, 0 < u → ‖h (u : ℂ)‖ ≤ M_h) :
    IntegrableOn (fun u : ℝ => sinhContourIntegrand y z h (u : ℂ)) (Set.Ioi 0) ∧
    ‖∫ u in Set.Ioi U, sinhContourIntegrand y z h (u : ℂ)‖ ≤
      (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) := by
  let F : ℝ → ℂ := fun u => sinhContourIntegrand y z h (u : ℂ)
  have hcont_strip : ContinuousOn (sinhContourIntegrand y z h) {u : ℂ | |u.im| < 1} :=
    (sinhContourIntegrand_differentiableOn_strip (y := y) (z := z) hh).continuousOn
  have hcontF : Continuous F := by
    dsimp [F]
    exact hcont_strip.comp_continuous Complex.continuous_ofReal (fun u => by simp)
  have hInt01 : IntegrableOn F (Set.Icc (0 : ℝ) 1) := hcontF.integrableOn_Icc
  have hInt0_1 : IntegrableOn F (Set.Ioc (0 : ℝ) 1) :=
    hInt01.mono_set (by intro u hu; exact ⟨le_of_lt hu.1, hu.2⟩)
  have hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (hcontF.continuousOn.mono (Set.subset_univ (Set.Ioi (1 : ℝ)))).aestronglyMeasurable
      measurableSet_Ioi
  have hExpInt : Integrable (fun u : ℝ => Real.exp ((-Real.pi) * u))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 1
  have hgInt : Integrable (fun u : ℝ => (4 * M_h) * Real.exp ((-Real.pi) * u))
      (volume.restrict (Set.Ioi (1 : ℝ))) := hExpInt.const_mul (4 * M_h)
  have hbound_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖F u‖ ≤ (4 * M_h) * Real.exp ((-Real.pi) * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := le_of_lt hu
    have hpos : 0 < u := by linarith
    have hb := norm_sinhContourIntegrand_real_le (y := y) (z := z) (M_h := M_h)
      (u := u) hu1 hMh (hbd u hpos)
    change ‖sinhContourIntegrand y z h (u : ℂ)‖ ≤ _
    have hexp_le : Real.exp (-Real.pi * y ^ 2 * u ^ 2 - Real.pi * u) ≤
        Real.exp ((-Real.pi) * u) := by
      apply Real.exp_le_exp.mpr
      have hnonneg : 0 ≤ Real.pi * y ^ 2 * u ^ 2 := by positivity
      nlinarith
    calc ‖sinhContourIntegrand y z h (u : ℂ)‖
        ≤ 4 * M_h * Real.exp (-Real.pi * y ^ 2 * u ^ 2 - Real.pi * u) := hb
      _ ≤ 4 * M_h * Real.exp ((-Real.pi) * u) := by
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hInt1 : IntegrableOn F (Set.Ioi (1 : ℝ)) :=
    Integrable.mono' hgInt hmeas hbound_ae
  have hIntIoi0 : IntegrableOn F (Set.Ioi (0 : ℝ)) := by
    have hUint := hInt0_1.union hInt1
    rwa [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] at hUint
  have hTail : ‖∫ u in Set.Ioi U, F u‖ ≤
      (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) := by
    have hnormInt : ‖∫ u in Set.Ioi U, F u‖ ≤ ∫ u in Set.Ioi U, ‖F u‖ := by
      simpa using (MeasureTheory.norm_integral_le_integral_norm (f := F)
        (μ := volume.restrict (Set.Ioi U)))
    have hboundU : ∀ u ∈ Set.Ioi (U : ℝ),
        ‖F u‖ ≤ (4 * M_h * Real.exp (-Real.pi * y ^ 2 * U ^ 2)) *
          Real.exp ((-Real.pi) * u) := by
      intro u hu
      have huU : U ≤ u := le_of_lt hu
      have hu1 : 1 ≤ u := le_trans hU huU
      have hpos : 0 < u := by linarith
      have hb := norm_sinhContourIntegrand_real_le (y := y) (z := z) (M_h := M_h)
        (u := u) hu1 hMh (hbd u hpos)
      change ‖sinhContourIntegrand y z h (u : ℂ)‖ ≤ _
      have hexp_le : Real.exp (-Real.pi * y ^ 2 * u ^ 2 - Real.pi * u) ≤
          Real.exp (-Real.pi * y ^ 2 * U ^ 2 + (-Real.pi) * u) := by
        apply Real.exp_le_exp.mpr
        have hcoef : 0 ≤ Real.pi * y ^ 2 := by positivity
        have hsq : U ^ 2 ≤ u ^ 2 := by nlinarith
        have hdiff : 0 ≤ Real.pi * y ^ 2 * (u ^ 2 - U ^ 2) :=
          mul_nonneg hcoef (by linarith)
        nlinarith
      calc ‖sinhContourIntegrand y z h (u : ℂ)‖
          ≤ 4 * M_h * Real.exp (-Real.pi * y ^ 2 * u ^ 2 - Real.pi * u) := hb
        _ ≤ 4 * M_h * Real.exp (-Real.pi * y ^ 2 * U ^ 2 + (-Real.pi) * u) := by
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (4 * M_h * Real.exp (-Real.pi * y ^ 2 * U ^ 2)) *
            Real.exp ((-Real.pi) * u) := by
            rw [Real.exp_add]
            ring
    have hIntFN : IntegrableOn (fun u => ‖F u‖) (Set.Ioi U) :=
      (hIntIoi0.mono_set (fun u hu => lt_trans (by linarith : (0 : ℝ) < U) hu)).norm
    have hIntRHS : IntegrableOn (fun u => (4 * M_h * Real.exp (-Real.pi * y ^ 2 * U ^ 2)) *
        Real.exp ((-Real.pi) * u)) (Set.Ioi U) :=
      (integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) U).const_mul _
    have hmono : ∫ u in Set.Ioi U, ‖F u‖ ≤
        ∫ u in Set.Ioi U, (4 * M_h * Real.exp (-Real.pi * y ^ 2 * U ^ 2)) *
          Real.exp ((-Real.pi) * u) :=
      MeasureTheory.setIntegral_mono_on hIntFN hIntRHS measurableSet_Ioi hboundU
    have hcalc : ∫ u in Set.Ioi U, (4 * M_h * Real.exp (-Real.pi * y ^ 2 * U ^ 2)) *
          Real.exp ((-Real.pi) * u) =
        (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) := by
      have hIntVal : ∫ u in Set.Ioi U, Real.exp ((-Real.pi) * u) =
          Real.exp (-Real.pi * U) / Real.pi := by
        rw [integral_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) U]
        rw [show (-Real.pi) * U = -(Real.pi * U) by ring]
        field_simp [Real.pi_ne_zero]
      rw [MeasureTheory.integral_const_mul, hIntVal]
      have hexp_combine : Real.exp (-Real.pi * y ^ 2 * U ^ 2) *
          Real.exp (-Real.pi * U) =
          Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hexp_combine]
      field_simp [Real.pi_ne_zero]
    calc ‖∫ u in Set.Ioi U, F u‖
        ≤ ∫ u in Set.Ioi U, ‖F u‖ := hnormInt
      _ ≤ ∫ u in Set.Ioi U, (4 * M_h * Real.exp (-Real.pi * y ^ 2 * U ^ 2)) *
          Real.exp ((-Real.pi) * u) := hmono
      _ = (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) := hcalc
  exact ⟨by simpa [F] using hIntIoi0, by simpa [F] using hTail⟩

private lemma one_lt_rho_of_one_le {U : ℝ} (hU : 1 ≤ U) :
    1 < 1 / U + Real.sqrt (1 + 1 / U ^ 2) := by
  have hUpos : 0 < U := by linarith
  have ha_pos : 0 < 1 / U := by positivity
  have hfrac : 0 < 1 / U ^ 2 := by positivity
  have hsqrt_gt : 1 < Real.sqrt (1 + 1 / U ^ 2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    rw [one_pow]
    exact lt_add_of_pos_right 1 hfrac
  linarith

private lemma ellipseB_rho_eq {U : ℝ} (hU : 1 ≤ U) :
    ellipseB (1 / U + Real.sqrt (1 + 1 / U ^ 2)) = 1 / U := by
  set a : ℝ := 1 / U with ha
  set s : ℝ := Real.sqrt (1 + 1 / U ^ 2) with hs
  have hsq : s ^ 2 = 1 + a ^ 2 := by
    rw [hs, ha, Real.sq_sqrt (by positivity)]
    ring
  have hmul : (a + s) * (s - a) = 1 := by
    calc (a + s) * (s - a) = s ^ 2 - a ^ 2 := by ring
      _ = 1 := by rw [hsq]; ring
  have hinv : (a + s)⁻¹ = s - a := inv_eq_of_mul_eq_one_right hmul
  have hρeq : a + s = 1 / U + Real.sqrt (1 + 1 / U ^ 2) := by rw [ha, hs]
  rw [← hρeq]
  unfold ellipseB
  rw [hinv]
  ring

private lemma abs_im_le_of_mem_bernsteinEllipse
    {ρ U : ℝ} (hB : ellipseB ρ = 1 / U) (hBpos : 0 < ellipseB ρ)
    {w : ℂ} (hw : w ∈ bernsteinEllipse ρ) :
    |w.im| ≤ 1 / U := by
  rcases hw with ⟨θ, rfl⟩
  have him : (bernsteinParam ρ θ).im = ellipseB ρ * Real.sin θ := by
    unfold bernsteinParam
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  rw [him]
  calc |ellipseB ρ * Real.sin θ| = ellipseB ρ * |Real.sin θ| := by
        rw [abs_mul, abs_of_pos hBpos]
    _ ≤ ellipseB ρ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hBpos.le
    _ = 1 / U := by rw [mul_one, hB]

private lemma abs_im_le_of_mem_closure_bernsteinInterior
    {ρ U : ℝ} (hρ : 1 < ρ) (hB : ellipseB ρ = 1 / U) (hBpos : 0 < ellipseB ρ)
    {w : ℂ} (hw : w ∈ closure (bernsteinInterior ρ)) :
    |w.im| ≤ 1 / U := by
  rw [closure_bernsteinInterior_eq hρ] at hw
  have hineq : (w.im / ellipseB ρ) ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ (w.re / ellipseA ρ) ^ 2 := sq_nonneg _
    nlinarith [hw.2]
  have hdiv_abs : |w.im / ellipseB ρ| ≤ 1 := by
    have hsq : |w.im / ellipseB ρ| ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [sq_abs]
      simpa using hineq
    nlinarith [abs_nonneg (w.im / ellipseB ρ)]
  have hleft : |w.im / ellipseB ρ| * ellipseB ρ = |w.im| := by
    rw [abs_div, abs_of_pos hBpos]
    exact div_mul_cancel₀ |w.im| hBpos.ne'
  have hle := mul_le_mul_of_nonneg_right hdiv_abs hBpos.le
  rw [hleft] at hle
  calc |w.im| ≤ 1 * ellipseB ρ := hle
    _ = 1 / U := by rw [one_mul, hB]

/-- **Gauss–Legendre error bound for the `sinh`-contour integral**. -/
theorem gaussLegendre_sinh_contour_error_bound
    {M_t : ℕ} (hMt : 10 ≤ M_t)
    {U y z M_h : ℝ} (hU : 1 ≤ U) (hy : 0 < y) (hMh : 0 ≤ M_h)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {u : ℂ | |u.im| < 1})
    (hbd : ∀ u : ℂ, |u.im| ≤ 1 / 2 → ‖h u‖ ≤ M_h)
    (x w : Fin M_t → ℝ)
    (hx_mem : ∀ j : Fin M_t, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hw_pos : ∀ j : Fin M_t, 0 < w j)
    (hw_sum : ∑ j : Fin M_t, w j = 2)
    (hx_exact : ∀ q : ℝ[X], q.natDegree < 2 * M_t →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin M_t, w j * q.eval (x j)) :
    let ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2)
    ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z h (u : ℂ)) -
      ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
        sinhContourIntegrand y z h (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
      (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
      (U / 2) * (64 / 15) *
        (2 * M_h * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ (2 * M_t - 1)) := by
  dsimp only
  set ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2) with hρdef
  have hUpos : 0 < U := by linarith
  have hρ_one : 1 < ρ := by rw [hρdef]; exact one_lt_rho_of_one_le hU
  have hρ_pos : 0 < ρ := by linarith
  have hEllipseB : ellipseB ρ = 1 / U := by
    rw [hρdef]
    exact ellipseB_rho_eq hU
  have hBpos : 0 < ellipseB ρ := ellipseB_pos hρ_one
  let phi : ℂ → ℂ := fun t => ((U / 2 : ℝ) : ℂ) * (t + 1)
  let F : ℝ → ℂ := fun u => sinhContourIntegrand y z h (u : ℂ)
  let g : ℂ → ℂ := fun t => sinhContourIntegrand y z h (phi t)
  have htail := sinhContourIntegrand_tail_bound (U := U) (y := y) (z := z) (M_h := M_h)
    (h := h) hU hy hMh hh (fun u hu => hbd (u : ℂ) (by simp))
  have hIntF : IntegrableOn F (Set.Ioi (0 : ℝ)) := by simpa [F] using htail.1
  have hTailN : ‖∫ u in Set.Ioi U, F u‖ ≤
      (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) := by
    simpa [F] using htail.2
  have hphi_cont : Continuous phi := by
    dsimp [phi]
    fun_prop
  have hphi_im (t : ℂ) : (phi t).im = (U / 2) * t.im := by
    dsimp [phi]
    rw [Complex.mul_im]
    simp
  have hphi_real (t : ℝ) : phi (t : ℂ) = (((U / 2) * (t + 1) : ℝ) : ℂ) := by
    dsimp [phi]
    push_cast
    ring
  let Uset : Set ℂ := {t : ℂ | |(phi t).im| < 1}
  have hopen : IsOpen Uset := by
    have hcont : Continuous (fun t : ℂ => |(phi t).im|) :=
      continuous_abs.comp (Complex.continuous_im.comp hphi_cont)
    exact isOpen_lt hcont continuous_const
  have hcl : closure (bernsteinInterior ρ) ⊆ Uset := by
    intro w hw
    have himw : |w.im| ≤ 1 / U :=
      abs_im_le_of_mem_closure_bernsteinInterior hρ_one hEllipseB hBpos hw
    dsimp [Uset]
    rw [hphi_im w, abs_mul, abs_of_pos (by linarith : 0 < U / 2)]
    calc (U / 2) * |w.im| ≤ (U / 2) * (1 / U) :=
          mul_le_mul_of_nonneg_left himw (by linarith)
      _ = 1 / 2 := by field_simp [hUpos.ne']
      _ < 1 := by norm_num
  have hbase_diff := sinhContourIntegrand_differentiableOn_strip (y := y) (z := z) hh
  have hg_diff : DifferentiableOn ℂ g Uset := by
    have hphi_diff : DifferentiableOn ℂ phi Uset :=
      (differentiableOn_id.add (differentiableOn_const (1 : ℂ))).const_mul ((U / 2 : ℝ) : ℂ)
    exact hbase_diff.comp hphi_diff (fun t ht => ht)
  let M_g : ℝ := 2 * M_h * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)
  have hM_g_nonneg : 0 ≤ M_g := by
    dsimp [M_g]
    positivity
  have hbd_g : ∀ w ∈ bernsteinEllipse ρ, ‖g w‖ ≤ M_g := by
    intro w hw
    have himw : |w.im| ≤ 1 / U :=
      abs_im_le_of_mem_bernsteinEllipse hEllipseB hBpos hw
    have him_phi : |(phi w).im| ≤ 1 / 2 := by
      rw [hphi_im w, abs_mul, abs_of_pos (by linarith : 0 < U / 2)]
      calc (U / 2) * |w.im| ≤ (U / 2) * (1 / U) :=
            mul_le_mul_of_nonneg_left himw (by linarith)
        _ = 1 / 2 := by field_simp [hUpos.ne']
    have hb := sinhContourIntegrand_strip_bound (U := U) (y := y) (z := z) (M_h := M_h)
      (h := h) hU hy hMh hbd (phi w) him_phi
    dsimp [g, M_g, M_sinh] at hb ⊢
    exact hb
  have hatap := atap_thm193_unconditional (n := M_t) (by omega) (ρ := ρ) (M := M_g)
    hρ_one hM_g_nonneg hopen hcl hg_diff hbd_g x w hx_mem hw_pos hw_sum hx_exact
  have hIocInt : IntegrableOn F (Set.Ioc (0 : ℝ) U) :=
    hIntF.mono_set (by intro u hu; exact hu.1)
  have hIoiUInt : IntegrableOn F (Set.Ioi U) :=
    hIntF.mono_set (by intro u hu; exact lt_trans hUpos hu)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) U) (Set.Ioi U) := by
    rw [Set.disjoint_left]
    intro a ha hb
    exact not_lt_of_ge ha.2 hb
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), F u) =
      (∫ u in Set.Ioc (0 : ℝ) U, F u) + ∫ u in Set.Ioi U, F u := by
    rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hIocInt hIoiUInt,
      Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ U)]
  have hchange : (∫ u in (0 : ℝ)..U, F u) =
      ((U / 2 : ℝ) : ℂ) * ∫ t in (-1 : ℝ)..1, g (t : ℂ) := by
    have hsm := intervalIntegral.smul_integral_comp_mul_add
      (f := F) (a := (-1 : ℝ)) (b := 1) (c := U / 2) (d := U / 2)
    have hfun : (fun t : ℝ => F ((U / 2) * t + U / 2)) = fun t : ℝ => g (t : ℂ) := by
      funext t
      dsimp [F, g, phi]
      have harg : (((U / 2) * t + U / 2 : ℝ) : ℂ) =
          ((U / 2 : ℝ) : ℂ) * ((t : ℂ) + 1) := by push_cast; ring
      rw [harg]
    have h0 : (U / 2) * (-1) + U / 2 = (0 : ℝ) := by ring
    have hU2 : (U / 2) * 1 + U / 2 = U := by ring
    rw [hfun, h0, hU2, Complex.real_smul] at hsm
    exact hsm.symm
  have hsum_eq : (∑ j : Fin M_t, (w j : ℂ) *
      sinhContourIntegrand y z h (((U / 2) * (x j + 1) : ℝ) : ℂ)) =
      ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    dsimp [g]
    rw [hphi_real (x j)]
  have hdecomp :
      (∫ u in Set.Ioi (0 : ℝ), F u) -
        ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ) =
      (∫ u in Set.Ioi U, F u) +
        ((U / 2 : ℝ) : ℂ) *
          ((∫ t in (-1 : ℝ)..1, g (t : ℂ)) -
            ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ)) := by
    rw [hsplit, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ U), hchange]
    ring
  rw [hsum_eq]
  change ‖(∫ u in Set.Ioi (0 : ℝ), F u) -
    ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ)‖ ≤ _
  calc
    ‖(∫ u in Set.Ioi (0 : ℝ), F u) -
        ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ)‖
        = ‖(∫ u in Set.Ioi U, F u) +
            ((U / 2 : ℝ) : ℂ) *
              ((∫ t in (-1 : ℝ)..1, g (t : ℂ)) -
                ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ))‖ := by
            rw [hdecomp]
    _ ≤ ‖∫ u in Set.Ioi U, F u‖ +
          ‖((U / 2 : ℝ) : ℂ) *
            ((∫ t in (-1 : ℝ)..1, g (t : ℂ)) -
              ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ))‖ := norm_add_le _ _
    _ = ‖∫ u in Set.Ioi U, F u‖ +
          (U / 2) * ‖(∫ t in (-1 : ℝ)..1, g (t : ℂ)) -
            ∑ j : Fin M_t, (w j : ℂ) * g (x j : ℂ)‖ := by
            congr 1
            rw [norm_mul, norm_ofReal_eq_abs]
            rw [abs_of_nonneg (by linarith : 0 ≤ U / 2)]
    _ ≤ (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
          (U / 2) * ((64 / 15) * M_g / ((ρ - 1) * ρ ^ (2 * M_t - 1))) := by
            have hq := mul_le_mul_of_nonneg_left hatap (by linarith : 0 ≤ U / 2)
            exact add_le_add hTailN hq
    _ = (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
          (U / 2) * (64 / 15) *
            (2 * M_h * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
            ((ρ - 1) * ρ ^ (2 * M_t - 1)) := by
            dsimp [M_g]
            ring

/-- Specialization for `M_t ≥ 10` and `h ≡ 1`, with the weakened denominator
`(ρ - 1) * ρ ^ 19`. -/
theorem gaussLegendre_sinh_contour_error_bound_ge_ten
    {M_t : ℕ} (hMt : 10 ≤ M_t)
    {U y z : ℝ} (hU : 1 ≤ U) (hy : 0 < y)
    (x w : Fin M_t → ℝ)
    (hx_mem : ∀ j : Fin M_t, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hw_pos : ∀ j : Fin M_t, 0 < w j)
    (hw_sum : ∑ j : Fin M_t, w j = 2)
    (hx_exact : ∀ q : ℝ[X], q.natDegree < 2 * M_t →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin M_t, w j * q.eval (x j)) :
    let ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2)
    ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z (fun _ => 1) (u : ℂ)) -
      ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
        sinhContourIntegrand y z (fun _ => 1) (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
      (4 / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
      (U / 2) * (64 / 15) *
        (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ 19) := by
  dsimp only
  set ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2) with hρdef
  have h1diff : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) {u : ℂ | |u.im| < 1} :=
    differentiableOn_const _
  have h1bd : ∀ u : ℂ, |u.im| ≤ 1 / 2 → ‖(1 : ℂ)‖ ≤ 1 := by
    intro u hu
    norm_num
  have hgen := gaussLegendre_sinh_contour_error_bound (M_t := M_t) hMt (U := U) (y := y)
    (z := z) (M_h := 1) hU hy (by norm_num) (h := fun _ : ℂ => 1) h1diff h1bd
    x w hx_mem hw_pos hw_sum hx_exact
  have hρ_one : 1 < ρ := by rw [hρdef]; exact one_lt_rho_of_one_le hU
  have hρ_pos : 0 < ρ := by linarith
  have hpow_le : ρ ^ 19 ≤ ρ ^ (2 * M_t - 1) := by
    apply pow_le_pow_right₀ (le_of_lt hρ_one)
    omega
  have hden_le : (ρ - 1) * ρ ^ 19 ≤ (ρ - 1) * ρ ^ (2 * M_t - 1) :=
    mul_le_mul_of_nonneg_left hpow_le (by linarith)
  have hden_pos : 0 < (ρ - 1) * ρ ^ 19 :=
    mul_pos (by linarith) (pow_pos hρ_pos 19)
  have hnum_nonneg : 0 ≤ (64 / 15 : ℝ) *
      (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) := by positivity
  have hquot_le : (64 / 15 : ℝ) *
        (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ (2 * M_t - 1)) ≤
      (64 / 15 : ℝ) *
        (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ 19) :=
    div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have hscale := mul_le_mul_of_nonneg_left hquot_le (by linarith [hU] : 0 ≤ U / 2)
  have hgen' : ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z (fun _ => 1) (u : ℂ)) -
      ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
        sinhContourIntegrand y z (fun _ => 1) (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
      (4 / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
      (U / 2) * ((64 / 15) *
        (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ (2 * M_t - 1))) := by
    have hEq : (4 * (1 : ℝ) / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
        (U / 2) * (64 / 15) * (2 * 1 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
          ((ρ - 1) * ρ ^ (2 * M_t - 1)) =
        (4 / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
        (U / 2) * ((64 / 15) * (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
          ((ρ - 1) * ρ ^ (2 * M_t - 1))) := by
      ring
    rw [← hEq]
    exact hgen
  calc
    ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z (fun _ => 1) (u : ℂ)) -
      ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
        sinhContourIntegrand y z (fun _ => 1) (((U / 2) * (x j + 1) : ℝ) : ℂ)‖
        ≤ (4 / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
          (U / 2) * ((64 / 15) *
            (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
            ((ρ - 1) * ρ ^ (2 * M_t - 1))) := hgen'
    _ ≤ (4 / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
          (U / 2) * ((64 / 15) *
            (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
            ((ρ - 1) * ρ ^ 19)) := by
          exact add_le_add (le_refl _) hscale
    _ = (4 / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
          (U / 2) * (64 / 15) *
            (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
            ((ρ - 1) * ρ ^ 19) := by
          ring

end ConformalStripQuadrature.SinhContourQuadrature
