import Mathlib
import WinRigorousLean.Piece1And3Schedule
import WinRigorousLean.Piece2AndFiniteBW1

/-!
# Unconditional Closure of `Piece3GLHyp` via Genuine Gauss–Legendre Quadrature

This module proves `Piece3GLHyp B eps1 lam M` unconditionally for all
`B ≥ 16`, `ε₁ ∈ (0, 1/4]`, `λ ∈ (0, 1]`, and `M ≥ 2` using genuine `n`-point
Gauss–Legendre quadrature derived from `Polynomial.shiftedLegendre`:

1. **Gauss–Legendre nodes and weights on `[-1, 1]`:**
   Orthogonality of `shiftedLegendre n` on `[0, 1]` from Rodrigues' formula
   (`Polynomial.factorial_mul_shiftedLegendre_eq`), existence of `n` distinct
   simple roots strictly in `(0, 1)`, symmetry via `shiftedLegendre_eval_symm`,
   exactness for polynomials of degree `< 2 * n`, strict positivity of weights,
   `∑ w_j = 2`, and vanishing on odd functions.
2. **Chebyshev series strip bound:**
   For any entire `g : ℂ → ℂ` bounded by `M` on the Bernstein ellipse
   `{cos(θ - i r) | θ ∈ ℝ}`, periodic contour shifting via differentiation under
   the integral sign yields `‖fourierCoeff (g ∘ cos) m‖ ≤ M * exp(-|m| * r)`,
   hence the `(2.01 / 1)` Gauss–Legendre remainder bound for all `n ≥ 10`.
3. **Genuine Piece-3 instantiation (`piece3GL_unconditional`):**
   Combines the cutoff branch (`piece3_cutoff_err_le`), `y = 0` vanishing,
   exponential-integral tail bound on `[t_b, ∞)`, and `n`-point Gauss–Legendre
   quadrature on `[0, t_b]` with `d₃ = 0.62` and `norm_piece2_integrand_strip_le`
   to inhabit `Piece3GLHyp B eps1 lam M` with zero custom axioms.
-/

namespace WinRigorousLean.Piece3GLClosure

open MeasureTheory Set Real Polynomial Filter
open scoped BigOperators Topology
open WinRigorousLean.Piece1And3Schedule
open WinRigorousLean.Piece2AndFiniteBW1

/-! ## 1. Shifted Legendre Orthogonality and Gauss–Legendre Quadrature -/

/-- The `n`-th shifted Legendre polynomial over `ℝ`. -/
noncomputable def shiftedLegendreR (n : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

lemma natDegree_shiftedLegendreR (n : ℕ) : (shiftedLegendreR n).natDegree = n := by
  unfold shiftedLegendreR
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_shiftedLegendre]

lemma shiftedLegendreR_ne_zero (n : ℕ) : shiftedLegendreR n ≠ 0 := by
  unfold shiftedLegendreR
  intro h
  have h0 : Polynomial.shiftedLegendre n = 0 :=
    Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by simpa using h)
  have hcoeff := Polynomial.coeff_shiftedLegendre n n
  rw [h0, Polynomial.coeff_zero] at hcoeff
  have hpos : (0 : ℤ) < (n + n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  have hmul : ((-1 : ℤ) ^ n) * (n.choose n : ℤ) * ((n + n).choose n : ℤ) ≠ 0 := by
    simp only [Nat.choose_self, Nat.cast_one, mul_one]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (ne_of_gt hpos)
  exact hmul hcoeff.symm

lemma shiftedLegendreR_eval_symm (n : ℕ) (x : ℝ) :
    (shiftedLegendreR n).eval x = (-1 : ℝ) ^ n * (shiftedLegendreR n).eval (1 - x) := by
  have h := Polynomial.shiftedLegendre_eval_symm n x
  have hev : ∀ y : ℝ, Polynomial.aeval y (Polynomial.shiftedLegendre n) =
      (shiftedLegendreR n).eval y := fun y => by
    unfold shiftedLegendreR
    rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  rwa [hev x, hev (1 - x)] at h

private lemma map_iterate_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (k : ℕ) (p : R[X]) :
    (Polynomial.derivative^[k] p).map f = Polynomial.derivative^[k] (p.map f) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, Polynomial.derivative_map]

lemma shiftedLegendreR_rodrigues (n : ℕ) :
    Polynomial.C (n.factorial : ℝ) * shiftedLegendreR n =
      Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, map_iterate_derivative] at h
  have h1 : Polynomial.map (Int.castRingHom ℝ) (n.factorial : ℤ[X]) = Polynomial.C (n.factorial : ℝ) := by
    simp
  have h2 : Polynomial.map (Int.castRingHom ℝ) (Polynomial.X ^ n * (1 - Polynomial.X : ℤ[X]) ^ n) =
      Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n := by
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  rw [h1, h2] at h
  exact h

/-- For `k ≤ n`, `X^(n-k) * (1 - X)^(n-k)` divides `D^k (X^n * (1 - X)^n)`. -/
private lemma dvd_iterate_deriv_beta (n : ℕ) :
    ∀ k : ℕ, k ≤ n →
      (Polynomial.X ^ (n - k) * (1 - Polynomial.X : ℝ[X]) ^ (n - k)) ∣
        Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨r, hr⟩ := ih hk'
    set m : ℕ := n - (k + 1)
    have hsub : n - k = m + 1 := by omega
    rw [Function.iterate_succ_apply', hr, hsub]
    refine ⟨Polynomial.C ((m + 1 : ℕ) : ℝ) * (1 - 2 * Polynomial.X) * r +
        Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative r, ?_⟩
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
    have hdX : Polynomial.derivative (Polynomial.X ^ (m + 1) : ℝ[X]) =
        Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ m := by
      rw [Polynomial.derivative_X_pow]; simp
    have hd1X : Polynomial.derivative ((1 - Polynomial.X : ℝ[X]) ^ (m + 1)) =
        -Polynomial.C ((m + 1 : ℕ) : ℝ) * (1 - Polynomial.X) ^ m := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X]
      simp; ring
    rw [hdX, hd1X, pow_succ Polynomial.X m, pow_succ (1 - Polynomial.X) m]
    ring

/-- Polynomial integration by parts on `[0, 1]` when `p(0) = p(1) = 0`. -/
private lemma integral_poly_deriv_mul {p q : ℝ[X]} (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) :
    ∫ t in (0 : ℝ)..1, (Polynomial.derivative p).eval t * q.eval t =
      -∫ t in (0 : ℝ)..1, p.eval t * (Polynomial.derivative q).eval t := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => p.eval x * q.eval x)
        ((Polynomial.derivative p).eval t * q.eval t +
          p.eval t * (Polynomial.derivative q).eval t) t := fun t _ =>
    (p.hasDerivAt t).mul (q.hasDerivAt t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at hftc
  rw [h0, h1] at hftc
  linarith

/-- Orthogonality of `shiftedLegendreR n` against all polynomials of degree `< n` on `[0, 1]`. -/
theorem shiftedLegendreR_orthogonal (n : ℕ) {Q : ℝ[X]} (hQ : Q.natDegree < n) :
    ∫ t in (0 : ℝ)..1, (shiftedLegendreR n).eval t * Q.eval t = 0 := by
  set P := Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n
  have hibp : ∀ k : ℕ, k ≤ n → ∀ q : ℝ[X],
      ∫ t in (0 : ℝ)..1, (Polynomial.derivative^[k] P).eval t * q.eval t =
        (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, P.eval t * (Polynomial.derivative^[k] q).eval t := by
    intro k
    induction k with
    | zero => intro _ q; simp
    | succ k ih =>
      intro hk q
      rw [Function.iterate_succ_apply']
      obtain ⟨r, hr⟩ := dvd_iterate_deriv_beta n k (Nat.le_of_succ_le hk)
      have hpos : 0 < n - k := by omega
      have hev0 : (Polynomial.derivative^[k] P).eval 0 = 0 := by
        rw [hr, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, zero_pow (Nat.ne_of_gt hpos), zero_mul, zero_mul]
      have hev1 : (Polynomial.derivative^[k] P).eval 1 = 0 := by
        rw [hr, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
          zero_pow (Nat.ne_of_gt hpos), mul_zero, zero_mul]
      rw [integral_poly_deriv_mul hev0 hev1, ih (Nat.le_of_succ_le hk) (Polynomial.derivative q)]
      rw [Function.iterate_succ_apply, pow_succ]; ring
  have hQ0 : Polynomial.derivative^[n] Q = 0 :=
    Polynomial.iterate_derivative_eq_zero hQ
  have hmain := hibp n le_rfl Q
  rw [hQ0] at hmain
  simp only [Polynomial.eval_zero, mul_zero, intervalIntegral.integral_zero] at hmain
  have hfac := congrArg (fun p : ℝ[X] => ∫ t in (0 : ℝ)..1, p.eval t * Q.eval t)
    (shiftedLegendreR_rodrigues n)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc] at hfac
  rw [intervalIntegral.integral_const_mul] at hfac
  rw [hmain] at hfac
  have hfnz : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact (mul_eq_zero.mp hfac).resolve_left hfnz

/-- A nonzero real polynomial whose roots in `(0, 1)` all have even multiplicity
has constant sign on `[0, 1]`. -/
private lemma poly_const_sign_of_even_mult {F : ℝ[X]} (hF : F ≠ 0)
    (heven : ∀ x ∈ Ioo (0 : ℝ) 1, Even (F.rootMultiplicity x)) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ F.eval t) ∨ (∀ t ∈ Icc (0 : ℝ) 1, F.eval t ≤ 0) := by
  classical
  -- Factor out all roots in (0, 1) with their exact multiplicity
  let S : Finset ℝ := F.roots.toFinset.filter (fun x => x ∈ Ioo (0 : ℝ) 1)
  let D : ℝ[X] := ∏ x ∈ S, (Polynomial.X - Polynomial.C x) ^ (F.rootMultiplicity x)
  have hD_dvd : D ∣ F := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
    · intro x hx
      rw [← Polynomial.le_rootMultiplicity_iff hF]
  obtain ⟨G, hFG⟩ := hD_dvd
  have hD_nn : ∀ t : ℝ, 0 ≤ D.eval t := fun t => by
    dsimp [D]
    rw [Polynomial.eval_prod]
    refine Finset.prod_nonneg fun x hx => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact (heven x (Finset.mem_filter.mp hx).2).pow_nonneg _
  have hG_no_root : ∀ x ∈ Ioo (0 : ℝ) 1, G.eval x ≠ 0 := by
    intro x hx hGx
    have hD_ne : D ≠ 0 := by
      dsimp [D]
      exact Finset.prod_ne_zero_iff.mpr fun a _ =>
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)
    have hG_ne : G ≠ 0 := fun h => hF (by rw [hFG, h, mul_zero])
    have hx_mem : x ∈ S := by
      have hFx : F.eval x = 0 := by rw [hFG, Polynomial.eval_mul, hGx, mul_zero]
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr hFx), hx⟩
    have hm_G : 1 ≤ G.rootMultiplicity x :=
      (Polynomial.rootMultiplicity_pos hG_ne).mpr hGx
    have hm_D : F.rootMultiplicity x ≤ D.rootMultiplicity x := by
      rw [Polynomial.le_rootMultiplicity_iff hD_ne]
      exact Finset.dvd_prod_of_mem _ hx_mem
    have hmult : F.rootMultiplicity x = D.rootMultiplicity x + G.rootMultiplicity x := by
      rw [hFG, Polynomial.rootMultiplicity_mul (mul_ne_zero hD_ne hG_ne)]
    omega
  have hG_sign : (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ G.eval x) ∨ (∀ x ∈ Ioo (0 : ℝ) 1, G.eval x ≤ 0) := by
    by_contra h
    push Not at h
    obtain ⟨⟨x1, hx1, hneg⟩, ⟨x2, hx2, hpos⟩⟩ := h
    rcases le_or_gt x1 x2 with hle | hlt
    · have h0 : (0 : ℝ) ∈ Icc (G.eval x1) (G.eval x2) := ⟨hneg.le, hpos.le⟩
      obtain ⟨c, hc, hGc⟩ := intermediate_value_Icc hle G.continuous.continuousOn h0
      exact hG_no_root c ⟨lt_of_lt_of_le hx1.1 hc.1, lt_of_le_of_lt hc.2 hx2.2⟩ hGc
    · have h0 : (0 : ℝ) ∈ Icc (G.eval x1) (G.eval x2) := ⟨hneg.le, hpos.le⟩
      obtain ⟨c, hc, hGc⟩ := intermediate_value_Icc' hlt.le G.continuous.continuousOn h0
      exact hG_no_root c ⟨lt_of_lt_of_le hx2.1 hc.1, lt_of_le_of_lt hc.2 hx1.2⟩ hGc
  rcases hG_sign with hpos | hneg
  · left
    have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F.eval x := fun x hx => by
      rw [hFG, Polynomial.eval_mul]; exact mul_nonneg (hD_nn x) (hpos x hx)
    intro t ht
    have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact le_on_closure hIoo continuousOn_const F.continuous.continuousOn hcl
  · right
    have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, F.eval x ≤ 0 := fun x hx => by
      rw [hFG, Polynomial.eval_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hD_nn x) (hneg x hx)
    intro t ht
    have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact le_on_closure hIoo F.continuous.continuousOn continuousOn_const hcl

/-- `shiftedLegendreR n` has exactly `n` distinct simple roots in `(0, 1)`. -/
theorem shiftedLegendreR_roots_Ioo (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, (shiftedLegendreR n).eval (r i) = 0) ∧
      (∀ i, r (Fin.rev i) = 1 - r i) := by
  classical
  set P := shiftedLegendreR n
  have hP_ne : P ≠ 0 := shiftedLegendreR_ne_zero n
  let S : Finset ℝ := P.roots.toFinset.filter (fun x => x ∈ Ioo (0 : ℝ) 1 ∧ Odd (P.rootMultiplicity x))
  have hScard_le : S.card ≤ n := by
    calc S.card ≤ P.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = n := natDegree_shiftedLegendreR n
  have hScard_eq : S.card = n := by
    by_contra hne
    have hlt : S.card < n := lt_of_le_of_ne hScard_le hne
    let Q : ℝ[X] := ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
    have hQ_deg : Q.natDegree = S.card := by
      rw [Polynomial.natDegree_prod _ _ (fun s _ => Polynomial.X_sub_C_ne_zero s)]
      simp
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => Polynomial.X_sub_C_ne_zero s
    have horth : ∫ t in (0 : ℝ)..1, (P * Q).eval t = 0 := by
      have h := shiftedLegendreR_orthogonal n (hQ_deg ▸ hlt)
      simpa only [Polynomial.eval_mul] using h
    have heven : ∀ x ∈ Ioo (0 : ℝ) 1, Even ((P * Q).rootMultiplicity x) := by
      intro x hx
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hP_ne hQ_ne)]
      have hQm : Q.rootMultiplicity x = if x ∈ S then 1 else 0 := by
        by_cases hxS : x ∈ S
        · rw [ite_eq_left hxS]
          have hdvd1 : (Polynomial.X - Polynomial.C x) ∣ Q := Finset.dvd_prod_of_mem _ hxS
          have hndvd2 : ¬ (Polynomial.X - Polynomial.C x) ^ 2 ∣ Q := by
            intro h2
            have hQeq : Q = (Polynomial.X - Polynomial.C x) * ∏ s ∈ S.erase x, (Polynomial.X - Polynomial.C s) :=
              (Finset.mul_prod_erase S _ hxS).symm
            rw [hQeq, pow_two] at h2
            have hsub := (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero x)).mp h2
            obtain ⟨t, ht⟩ := hsub
            have hev := congrArg (Polynomial.eval x) ht
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              sub_self, zero_mul, Polynomial.eval_prod] at hev
            have hne_p : ∏ s ∈ S.erase x, (x - s) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hs).1)
            exact hne_p hev
          have hge : 1 ≤ Q.rootMultiplicity x := by
            rw [Polynomial.le_rootMultiplicity_iff hQ_ne, pow_one]; exact hdvd1
          have hlt2 : Q.rootMultiplicity x < 2 := by
            by_contra h2; exact hndvd2 ((Polynomial.le_rootMultiplicity_iff hQ_ne).mp (Nat.le_of_not_lt h2))
          exact Nat.eq_of_le_of_lt_succ hge hlt2
        · rw [ite_eq_right hxS]
          refine Polynomial.rootMultiplicity_eq_zero ?_
          change Q.eval x ≠ 0
          rw [Polynomial.eval_prod]
          exact Finset.prod_ne_zero_iff.mpr fun s hs => by
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact sub_ne_zero.mpr fun he => hxS (he ▸ hs)
      rw [hQm]
      by_cases hxS : x ∈ S
      · rw [ite_eq_left hxS]
        exact (Finset.mem_filter.mp hxS).2.2.add_one
      · rw [ite_eq_right hxS, add_zero]
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        have hm_pos : 0 < P.rootMultiplicity x := hodd.pos
        have hroot : P.eval x = 0 := (Polynomial.rootMultiplicity_pos hP_ne).mp hm_pos
        exact hxS (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot), hx, hodd⟩)
    have hconst := poly_const_sign_of_even_mult (mul_ne_zero hP_ne hQ_ne) heven
    have hzero_on : ∀ t ∈ Icc (0 : ℝ) 1, (P * Q).eval t = 0 := by
      have hpos_contra : ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) →
          ∫ t in (0 : ℝ)..1, f t = 0 → ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
        intro f hf hnn hi t ht
        by_contra hne
        have hpos : 0 < f t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
        have hgt := intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hf.continuousOn
          (fun s hs => hnn s ⟨hs.1.le, hs.2⟩) ⟨t, ht, hpos⟩
        linarith
      rcases hconst with hnn | hnp
      · exact hpos_contra (fun t => (P * Q).eval t) (P * Q).continuous hnn horth
      · have horth' : ∫ t in (0 : ℝ)..1, -(P * Q).eval t = 0 := by
          rw [intervalIntegral.integral_neg, horth, neg_zero]
        have h := hpos_contra (fun t => -(P * Q).eval t) (P * Q).continuous.neg
          (fun t ht => neg_nonneg.mpr (hnp t ht)) horth'
        intro t ht; linarith [h t ht]
    have hcard_inf : (Icc (0 : ℝ) 1).Finite := by
      refine (P * Q).roots.toFinset.finite_toSet.subset fun t ht => ?_
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hP_ne hQ_ne)).mpr (hzero_on t ht))
    exact Set.Icc_infinite (by norm_num : (0 : ℝ) < 1) hcard_inf
  -- Extract sorted enumeration of S
  let e : Fin n ↪o ℝ := S.orderEmbOfFin hScard_eq
  have he_mem : ∀ i : Fin n, e i ∈ S := fun i => S.orderEmbOfFin_mem hScard_eq i
  have hS_all : ∀ x : ℝ, x ∈ S ↔ x ∈ Ioo (0 : ℝ) 1 ∧ P.eval x = 0 := by
    intro x
    constructor
    · intro hx
      exact ⟨(Finset.mem_filter.mp hx).2.1,
        (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)⟩
    · rintro ⟨hxI, hx0⟩
      by_contra hnot
      have hcard_gt : n < (insert x S).card := by rw [Finset.card_insert_of_notMem hnot, hScard_eq]; omega
      have hsub : insert x S ⊆ P.roots.toFinset := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hx0)
        · exact (Finset.mem_filter.mp hyS).1
      have hle : (insert x S).card ≤ n :=
        (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' P).trans_eq (natDegree_shiftedLegendreR n)))
      omega
  refine ⟨e, e.strictMono, fun i => ((hS_all _).mp (he_mem i)).1,
    fun i => ((hS_all _).mp (he_mem i)).2, ?_⟩
  -- Symmetry: 1 - e is an order-preserving bijection Fin n → S, hence equals e ∘ Fin.rev
  let eRev : Fin n → ℝ := fun i => 1 - e (Fin.rev i)
  have heRev_mem : ∀ i, eRev i ∈ S := fun i => by
    rw [hS_all]
    have hi := (hS_all _).mp (he_mem (Fin.rev i))
    refine ⟨⟨by linarith [hi.1.2], by linarith [hi.1.1]⟩, ?_⟩
    rw [shiftedLegendreR_eval_symm n (1 - e (Fin.rev i)), sub_sub_cancel, hi.2, mul_zero]
  have heRev_mono : StrictMono eRev := fun i j hij => by
    dsimp [eRev]
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    linarith [e.strictMono hrev]
  have heRev_emb : (OrderEmbedding.ofStrictMono eRev heRev_mono : Fin n ↪o ℝ) = e := by
    ext i
    exact congr_fun (Finset.orderEmbOfFin_unique hScard_eq heRev_mem heRev_mono) i
  intro i
  have h := congrArg (fun f : Fin n ↪o ℝ => f (Fin.rev i)) heRev_emb
  dsimp [eRev] at h
  rw [Fin.rev_rev] at h
  exact h.symm

/-- Canonical Gauss–Legendre nodes and weights on `[-1, 1]` for `n ≥ 1`. -/
noncomputable def glNodes01 (n : ℕ) (hn : 1 ≤ n) : Fin n → ℝ :=
  (shiftedLegendreR_roots_Ioo n hn).choose

/-- Gauss–Legendre nodes `v_j ∈ (-1, 1)` on `[-1, 1]`. -/
noncomputable def glNode (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : ℝ :=
  2 * glNodes01 n hn i - 1

/-- Lagrange basis polynomial at the `i`-th root on `[0, 1]`. -/
noncomputable def glLagrange01 (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C ((glNodes01 n hn i - glNodes01 n hn j)⁻¹) *
      (Polynomial.X - Polynomial.C (glNodes01 n hn j))

/-- Gauss–Legendre weights `W_j > 0` on `[-1, 1]` (`∑ W_j = 2`). -/
noncomputable def glWeight (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, (glLagrange01 n hn i).eval t

lemma glNode_mem_Ioo {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : glNode n hn i ∈ Ioo (-1 : ℝ) 1 := by
  have h := (shiftedLegendreR_roots_Ioo n hn).choose_spec.2.1 i
  dsimp [glNode, glNodes01]; constructor <;> linarith [h.1, h.2]

lemma glNode_symm {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    glNode n hn (Fin.rev i) = -glNode n hn i := by
  have h := (shiftedLegendreR_roots_Ioo n hn).choose_spec.2.2.2 i
  dsimp [glNode, glNodes01]; linarith

private lemma glLagrange01_eval_node {n : ℕ} (hn : 1 ≤ n) (i k : Fin n) :
    (glLagrange01 n hn i).eval (glNodes01 n hn k) = if k = i then 1 else 0 := by
  dsimp [glLagrange01]
  rw [Polynomial.eval_prod]
  have hmono := (shiftedLegendreR_roots_Ioo n hn).choose_spec.1
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : glNodes01 n hn k - glNodes01 n hn j ≠ 0 :=
      sub_ne_zero.mpr (hmono.injective.ne (Ne.symm (Finset.mem_erase.mp hj).1))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact inv_mul_cancel₀ hne
  · rw [ite_eq_right hki]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
    simp

private lemma glLagrange01_natDegree_lt {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (glLagrange01 n hn i).natDegree < n := by
  dsimp [glLagrange01]
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hle : (∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((glNodes01 n hn i - glNodes01 n hn j)⁻¹) *
        (Polynomial.X - Polynomial.C (glNodes01 n hn j))).natDegree ≤ (Finset.univ.erase i).card := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i,
            (Polynomial.C ((glNodes01 n hn i - glNodes01 n hn j)⁻¹) *
              (Polynomial.X - Polynomial.C (glNodes01 n hn j))).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
      _ = (Finset.univ.erase i).card := by simp
  omega

/-- Exactness of `n`-point Gauss–Legendre quadrature on `[-1, 1]` for polynomials of degree `< 2n`. -/
theorem gl_exact_poly {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.natDegree < 2 * n) :
    ∫ v in (-1 : ℝ)..1, p.eval v = ∑ i : Fin n, glWeight n hn i * p.eval (glNode n hn i) := by
  -- Reduce to [0, 1] via v = 2t - 1
  set q : ℝ[X] := p.comp (2 * Polynomial.X - 1)
  have hq_deg : q.natDegree < 2 * n := by
    calc q.natDegree ≤ p.natDegree * (2 * Polynomial.X - 1 : ℝ[X]).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ p.natDegree * 1 := by
          gcongr
          calc (2 * Polynomial.X - 1 : ℝ[X]).natDegree
              ≤ max (2 * Polynomial.X : ℝ[X]).natDegree (1 : ℝ[X]).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by
                apply max_le
                · rw [show (2 : ℝ[X]) = Polynomial.C (2 : ℝ) by exact_mod_cast rfl]
                  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
                · simp
      _ < 2 * n := by simpa using hp
  have hsub : ∫ v in (-1 : ℝ)..1, p.eval v = 2 * ∫ t in (0 : ℝ)..1, q.eval t := by
    have h := intervalIntegral.integral_comp_mul_sub (f := fun v => p.eval v)
      (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (d := 1) two_ne_zero
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at h
    have hqeq : ∀ t : ℝ, q.eval t = p.eval (2 * t - 1) := fun t => by
      dsimp [q]; rw [Polynomial.eval_comp]; simp
    simp_rw [hqeq]
    rw [h]; ring
  -- Euclidean division of q by shiftedLegendreR n
  set P := shiftedLegendreR n
  have hP_deg : P.natDegree = n := natDegree_shiftedLegendreR n
  have hP_ne : P ≠ 0 := shiftedLegendreR_ne_zero n
  set quot := q / P
  set rem := q % P
  have hdiv : P * quot + rem = q := by rw [mul_comm, EuclideanDomain.div_add_mod']
  have hrem_deg : rem.natDegree < n := by
    by_cases h0 : rem = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.degree_mod_lt q hP_ne
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hP_ne, hP_deg] at this
      exact_mod_cast this
  have hquot_deg : quot.natDegree < n := by
    by_cases h0 : quot = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have hPq_ne : P * quot ≠ 0 := mul_ne_zero hP_ne h0
      have hdeg_eq : (P * quot).natDegree = (q - rem).natDegree := by
        congr 1; exact eq_sub_of_add_eq hdiv
      rw [Polynomial.natDegree_mul hP_ne h0, hP_deg] at hdeg_eq
      have hle : (q - rem).natDegree < 2 * n :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le q rem) (max_lt hq_deg (by omega))
      omega
  -- Lagrange interpolation identity for rem
  have hrem_eq : rem = ∑ i : Fin n, Polynomial.C (rem.eval (glNodes01 n hn i)) * glLagrange01 n hn i := by
    set d := rem - ∑ i : Fin n, Polynomial.C (rem.eval (glNodes01 n hn i)) * glLagrange01 n hn i
    by_contra hne
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
    have hd_deg : d.natDegree < n := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hrem_deg ?_)
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      have hlt_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (Polynomial.C (rem.eval (glNodes01 n hn i)) * glLagrange01 n hn i).natDegree < n :=
        fun i _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (glLagrange01_natDegree_lt hn i)
      exact (Finset.sup_lt_iff (by omega : 0 < n)).mpr hlt_i
    have hroots : Finset.univ.image (glNodes01 n hn) ⊆ d.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd_ne).mpr ?_)
      change d.eval (glNodes01 n hn k) = 0
      dsimp [d]
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, glLagrange01_eval_node, mul_ite, mul_one, mul_zero]
      simp
    have hmono := (shiftedLegendreR_roots_Ioo n hn).choose_spec.1
    have hcard : n ≤ d.natDegree := by
      calc n = (Finset.univ.image (glNodes01 n hn)).card := by
            change n = (Finset.univ.image (shiftedLegendreR_roots_Ioo n hn).choose).card
            rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
        _ ≤ d.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ d.roots.card := Multiset.toFinset_card_le _
        _ ≤ d.natDegree := Polynomial.card_roots' d
    omega
  have hint_q : ∫ t in (0 : ℝ)..1, q.eval t =
      ∑ i : Fin n, (∫ t in (0 : ℝ)..1, (glLagrange01 n hn i).eval t) * q.eval (glNodes01 n hn i) := by
    have h1 : ∫ t in (0 : ℝ)..1, q.eval t = ∫ t in (0 : ℝ)..1, rem.eval t := by
      have : ∀ t : ℝ, q.eval t = P.eval t * quot.eval t + rem.eval t := fun t => by
        rw [← hdiv, Polynomial.eval_add, Polynomial.eval_mul]
      simp_rw [this]
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        shiftedLegendreR_orthogonal n hquot_deg, zero_add]
    rw [h1]
    have h2 : ∫ t in (0 : ℝ)..1, rem.eval t =
        ∑ i : Fin n, rem.eval (glNodes01 n hn i) * ∫ t in (0 : ℝ)..1, (glLagrange01 n hn i).eval t := by
      conv_lhs => rw [hrem_eq]
      have hfn : ∀ t : ℝ, (∑ i : Fin n, Polynomial.C (rem.eval (glNodes01 n hn i)) *
          glLagrange01 n hn i).eval t =
          ∑ i : Fin n, rem.eval (glNodes01 n hn i) * (glLagrange01 n hn i).eval t := fun t => by
        rw [Polynomial.eval_finsetSum]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
      simp_rw [hfn]
      have hsum_int : ∀ (s : Finset (Fin n)),
          ∫ t in (0 : ℝ)..1, ∑ i ∈ s, rem.eval (glNodes01 n hn i) * (glLagrange01 n hn i).eval t =
            ∑ i ∈ s, ∫ t in (0 : ℝ)..1, rem.eval (glNodes01 n hn i) * (glLagrange01 n hn i).eval t := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _), ih]
      rw [hsum_int Finset.univ]
      refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hPr : P.eval (glNodes01 n hn i) = 0 :=
      (shiftedLegendreR_roots_Ioo n hn).choose_spec.2.2.1 i
    have hqr : q.eval (glNodes01 n hn i) = rem.eval (glNodes01 n hn i) := by
      rw [← hdiv, Polynomial.eval_add, Polynomial.eval_mul, hPr, zero_mul, zero_add]
    rw [hqr, mul_comm]
  rw [hsub, hint_q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hqv : q.eval (glNodes01 n hn i) = p.eval (glNode n hn i) := by
    dsimp [q, glNode]; rw [Polynomial.eval_comp]; simp
  rw [hqv]; dsimp [glWeight]; ring

lemma glWeight_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : 0 < glWeight n hn i := by
  set L := glLagrange01 n hn i
  have hdeg : (L ^ 2).natDegree < 2 * n := by
    rw [Polynomial.natDegree_pow]
    have hL : L.natDegree < n := glLagrange01_natDegree_lt hn i
    omega
  have hsq_eval : ∀ t : ℝ, (L ^ 2).eval t = (L.eval t) ^ 2 := fun t => by simp [Polynomial.eval_pow]
  have h01_eq : ∫ t in (0 : ℝ)..1, (L.eval t) ^ 2 = ∫ t in (0 : ℝ)..1, (L ^ 2).eval t := by
    simp_rw [hsq_eval]
  -- Evaluate via exactness of scaled polynomial on [-1, 1]
  set p : ℝ[X] := (L ^ 2).comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1))
  have hp_deg : p.natDegree < 2 * n := by
    calc p.natDegree ≤ (L ^ 2).natDegree * (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ (L ^ 2).natDegree * 1 := by
          gcongr
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_add_le _ _).trans (by simp))
      _ < 2 * n := by simpa using hdeg
  have hsum_eq : ∑ j : Fin n, glWeight n hn j * p.eval (glNode n hn j) = glWeight n hn i := by
    have hev : ∀ j : Fin n, p.eval (glNode n hn j) = if j = i then 1 else 0 := fun j => by
      dsimp [p, glNode]; rw [Polynomial.eval_comp]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      have harg : (1 / 2 : ℝ) * (2 * glNodes01 n hn j - 1 + 1) = glNodes01 n hn j := by ring
      rw [harg, Polynomial.eval_pow, glLagrange01_eval_node]
      split_ifs <;> norm_num
    simp_rw [hev, mul_ite, mul_one, mul_zero]; simp
  have hint_eq : ∫ v in (-1 : ℝ)..1, p.eval v = 2 * ∫ t in (0 : ℝ)..1, (L.eval t) ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_add (f := fun t => (L.eval t) ^ 2)
      (a := (-1 : ℝ)) (b := 1) (c := (1 / 2 : ℝ)) (d := 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have hpeq : ∀ v : ℝ, p.eval v = (L.eval ((1 / 2 : ℝ) * v + 1 / 2)) ^ 2 := fun v => by
      dsimp [p]; rw [Polynomial.eval_comp, Polynomial.eval_pow]; simp; ring_nf
    simp_rw [hpeq]; rw [h]; norm_num
  rw [← hsum_eq, ← gl_exact_poly hn hp_deg, hint_eq]
  refine mul_pos two_pos ?_
  refine intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun t _ => sq_nonneg _) ?_
  refine ⟨glNodes01 n hn i, ?_, ?_⟩
  · have h := (shiftedLegendreR_roots_Ioo n hn).choose_spec.2.1 i
    exact ⟨h.1.le, h.2.le⟩
  · rw [glLagrange01_eval_node, ite_eq_left rfl]; norm_num

lemma glWeight_sum {n : ℕ} (hn : 1 ≤ n) : ∑ i : Fin n, glWeight n hn i = 2 := by
  have h := gl_exact_poly hn (p := (1 : ℝ[X])) (by simp; omega)
  simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

lemma glWeight_symm {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    glWeight n hn (Fin.rev i) = glWeight n hn i := by
  have hsym := (shiftedLegendreR_roots_Ioo n hn).choose_spec.2.2.2
  have hLeq : ∀ t : ℝ, (glLagrange01 n hn (Fin.rev i)).eval (1 - t) = (glLagrange01 n hn i).eval t := by
    intro t
    dsimp [glLagrange01]
    rw [Polynomial.eval_prod, Polynomial.eval_prod]
    refine Finset.prod_bij (fun j _ => Fin.rev j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      intro h; exact hj (by simpa using congrArg Fin.rev h)
    · intro a _ b _ h; exact Fin.rev_injective h
    · intro b hb
      refine ⟨Fin.rev b, ?_, Fin.rev_rev b⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
      intro h; exact hb (by simpa using congrArg Fin.rev h)
    · intro j _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      have hri : glNodes01 n hn (Fin.rev i) = 1 - glNodes01 n hn i := hsym i
      have hrj : glNodes01 n hn (Fin.rev j) = 1 - glNodes01 n hn j := hsym j
      have h1 : glNodes01 n hn (Fin.rev i) - glNodes01 n hn j =
          -(glNodes01 n hn i - glNodes01 n hn (Fin.rev j)) := by
        have := hsym (Fin.rev j); rw [Fin.rev_rev] at this; linarith
      have h2 : 1 - t - glNodes01 n hn j = -(t - glNodes01 n hn (Fin.rev j)) := by
        have := hsym (Fin.rev j); rw [Fin.rev_rev] at this; linarith
      rw [h1, h2, inv_neg, neg_mul_neg]
  dsimp [glWeight]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (glLagrange01 n hn (Fin.rev i)).eval t) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun t _ => hLeq t

lemma gl_odd_vanish {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : ∀ v, f (-v) = -f v) :
    ∑ i : Fin n, glWeight n hn i * f (glNode n hn i) = 0 := by
  have hneg : ∑ i : Fin n, glWeight n hn i * f (glNode n hn i) =
      -(∑ i : Fin n, glWeight n hn i * f (glNode n hn i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => Fin.rev i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun b _ => ⟨Fin.rev b, Finset.mem_univ _, Fin.rev_rev b⟩) fun i _ => ?_
    rw [glWeight_symm, glNode_symm, hf]; ring
  linarith

/-! ## 2. Chebyshev Integrals and Periodic Strip Gauss–Legendre Error Bound -/

lemma integral_chebyshevT_odd {m : ℕ} (hm : Odd m) :
    ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v = 0 := by
  have hodd : ∀ v : ℝ, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-v) =
      -(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v := fun v => by
    rw [Polynomial.Chebyshev.T_eval_neg]
    have hpow : (m : ℤ).negOnePow = -1 := by
      rw [Int.negOnePow_def, zpow_natCast]
      rcases hm with ⟨k, rfl⟩
      simp [pow_add, pow_mul]
    rw [hpow]; simp
  have h1 := intervalIntegral.integral_comp_neg
    (f := fun v : ℝ => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at h1
  have h2 : ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-v) =
      -(∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) := by
    simp_rw [hodd]; exact intervalIntegral.integral_neg
  linarith

lemma integral_chebyshevT_even {k : ℕ} (hk : 1 ≤ k) :
    ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval v =
      -2 / (((2 * k : ℕ) : ℝ) ^ 2 - 1) := by
  set m : ℕ := 2 * k
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hsub : ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.sin θ := by
    have hch := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi)
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (g := fun v => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (Real.continuous_sin.neg.continuousOn)
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).continuous
    simp only [Real.cos_zero, Real.cos_pi, mul_neg, intervalIntegral.integral_neg] at hch
    have hsym := intervalIntegral.integral_symm (μ := MeasureTheory.volume)
      (f := fun v => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) (-1 : ℝ) 1
    rw [hsym] at hch
    have hT : ∀ θ : ℝ, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ =
        Real.cos ((m : ℝ) * θ) * Real.sin θ := fun θ => by
      have := Polynomial.Chebyshev.T_real_cos θ (m : ℤ)
      rw [this]; push_cast; rfl
    have heq : ∫ θ in (0 : ℝ)..Real.pi, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ =
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.sin θ :=
      intervalIntegral.integral_congr fun θ _ => hT θ
    dsimp only [Function.comp_def] at hch
    linarith
  rw [hsub]
  have htrig : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.sin θ =
      (1 / 2 : ℝ) * (Real.sin (((m : ℝ) + 1) * θ) - Real.sin (((m : ℝ) - 1) * θ)) := fun θ => by
    rw [show ((m : ℝ) + 1) * θ = (m : ℝ) * θ + θ by ring,
      show ((m : ℝ) - 1) * θ = (m : ℝ) * θ - θ by ring,
      Real.sin_add, Real.sin_sub]
    ring
  simp_rw [htrig]
  have hmp : (m : ℝ) + 1 ≠ 0 := by linarith
  have hmm : (m : ℝ) - 1 ≠ 0 := by linarith
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * (-Real.cos (((m : ℝ) + 1) * u) / ((m : ℝ) + 1) +
        Real.cos (((m : ℝ) - 1) * u) / ((m : ℝ) - 1)))
        ((1 / 2 : ℝ) * (Real.sin (((m : ℝ) + 1) * θ) - Real.sin (((m : ℝ) - 1) * θ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun u : ℝ => -Real.cos (((m : ℝ) + 1) * u) / ((m : ℝ) + 1))
        (Real.sin (((m : ℝ) + 1) * θ)) θ := by
      have hc := (Real.hasDerivAt_cos (((m : ℝ) + 1) * θ)).comp θ ((hasDerivAt_id θ).const_mul ((m : ℝ) + 1))
      exact ((hc.neg).div_const ((m : ℝ) + 1)).congr_deriv (by field_simp [hmp])
    have h2 : HasDerivAt (fun u : ℝ => Real.cos (((m : ℝ) - 1) * u) / ((m : ℝ) - 1))
        (-Real.sin (((m : ℝ) - 1) * θ)) θ := by
      have hc := (Real.hasDerivAt_cos (((m : ℝ) - 1) * θ)).comp θ ((hasDerivAt_id θ).const_mul ((m : ℝ) - 1))
      exact (hc.div_const ((m : ℝ) - 1)).congr_deriv (by field_simp [hmm])
    exact (h1.add h2).const_mul (1 / 2 : ℝ) |>.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcos_p : Real.cos (((m : ℝ) + 1) * Real.pi) = -1 := by
    dsimp [m]; push_cast
    rw [show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hcos_m : Real.cos (((m : ℝ) - 1) * Real.pi) = -1 := by
    dsimp [m]; push_cast
    rw [show (2 * (k : ℝ) - 1) * Real.pi = -Real.pi + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi]
  rw [hcos_p, hcos_m, mul_zero, mul_zero, Real.cos_zero]
  have hden : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hmp, hmm, hden]; ring

lemma abs_integral_sub_gl_chebyshevT_le {n : ℕ} (hn : 10 ≤ n) {m : ℕ} (hm : 2 * n ≤ m)
    (heven : Even m) :
    |(∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) -
      ∑ i : Fin n, glWeight n (by omega) i * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (glNode n (by omega) i)| ≤
      201 / 100 := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  rw [show k + k = 2 * k by omega]
  rw [integral_chebyshevT_even hk]
  have hT_le : ∀ v : ℝ, v ∈ Ioo (-1 : ℝ) 1 → |(Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval v| ≤ 1 := by
    intro v hv
    have hcos : Real.cos (Real.arccos v) = v := Real.cos_arccos hv.1.le hv.2.le
    rw [← hcos, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have hsum_le : |∑ i : Fin n, glWeight n (by omega) i *
      (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (glNode n (by omega) i)| ≤ 2 := by
    calc |∑ i : Fin n, glWeight n (by omega) i *
            (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (glNode n (by omega) i)|
        ≤ ∑ i : Fin n, |glWeight n (by omega) i *
            (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (glNode n (by omega) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, glWeight n (by omega) i * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_pos (glWeight_pos (by omega) i)]
          exact mul_le_mul_of_nonneg_left (hT_le _ (glNode_mem_Ioo (by omega) i))
            (glWeight_pos (by omega) i).le
      _ = 2 := by simp only [mul_one]; exact glWeight_sum (by omega)
  have hm20 : 20 ≤ 2 * k := by omega
  have hfac := chebyshev_gl_coeff_factor_le hm20
  have hden_pos : 0 < ((2 * k : ℕ) : ℝ) ^ 2 - 1 := by
    have : (20 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hm20
    nlinarith
  have hI_le : |-2 / (((2 * k : ℕ) : ℝ) ^ 2 - 1)| ≤ 2 / (((2 * k : ℕ) : ℝ) ^ 2 - 1) := by
    rw [abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos hden_pos]
  calc |-2 / (((2 * k : ℕ) : ℝ) ^ 2 - 1) -
          ∑ i : Fin n, glWeight n (by omega) i *
            (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (glNode n (by omega) i)|
      ≤ |-2 / (((2 * k : ℕ) : ℝ) ^ 2 - 1)| +
          |∑ i : Fin n, glWeight n (by omega) i *
            (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (glNode n (by omega) i)| := abs_sub _ _
    _ ≤ 2 / (((2 * k : ℕ) : ℝ) ^ 2 - 1) + 2 := add_le_add hI_le hsum_le
    _ ≤ 201 / 100 := hfac

private lemma hasDerivAt_comp_sub_mul_I {H : ℂ → ℂ} (hH : Differentiable ℂ H) (θ s' : ℝ) :
    HasDerivAt (fun t : ℝ => H ((θ : ℂ) - (t : ℂ) * Complex.I))
      (-Complex.I * deriv H ((θ : ℂ) - (s' : ℂ) * Complex.I)) s' := by
  have hlin : HasDerivAt (fun t : ℝ => (θ : ℂ) - (t : ℂ) * Complex.I) (-Complex.I) s' :=
    ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_sub (θ : ℂ)).congr_deriv (by simp)
  exact ((hH ((θ : ℂ) - (s' : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
    |>.comp_hasDerivAt s' hlin).congr_deriv (by simp [smul_eq_mul, mul_comm])

private lemma hasDerivAt_comp_ofReal_sub {H : ℂ → ℂ} (hH : Differentiable ℂ H) (s θ : ℝ) :
    HasDerivAt (fun t : ℝ => H ((t : ℂ) - (s : ℂ) * Complex.I))
      (deriv H ((θ : ℂ) - (s : ℂ) * Complex.I)) θ := by
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) - (s : ℂ) * Complex.I) 1 θ :=
    (Complex.ofRealCLM.hasDerivAt.sub_const _).congr_deriv (by simp)
  exact ((hH ((θ : ℂ) - (s : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
    |>.comp_hasDerivAt θ hlin).congr_deriv (by simp [smul_eq_mul])

/-- Periodic strip contour shift: for any entire `g : ℂ → ℂ`, `r ≥ 0`, `m : ℕ`,
`∫_0^{2π} g(cos θ) e^{-i m θ} dθ = ∫_0^{2π} g(cos(θ - i r)) e^{-i m (θ - i r)} dθ`. -/
theorem periodic_strip_shift {g : ℂ → ℂ} (hg : Differentiable ℂ g) (m : ℤ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (Complex.cos (θ : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (m : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I)) := by
  let F : ℂ → ℂ := fun z => g (Complex.cos z) * Complex.exp (-Complex.I * (m : ℂ) * z)
  have hF_diff : Differentiable ℂ F :=
    (hg.comp Complex.differentiable_cos).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul _))
  have hF_per : ∀ z : ℂ, F (z + 2 * Real.pi) = F z := fun z => by
    dsimp [F]
    rw [Complex.cos_add_two_pi, mul_add, Complex.exp_add]
    have h1 : Complex.exp (-Complex.I * (m : ℂ) * (2 * Real.pi)) = 1 := by
      rw [show -Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ)) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, mul_one]
  let φ : ℝ → ℂ := fun s =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((θ : ℂ) - (s : ℂ) * Complex.I)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hcont_d : Continuous (fun p : ℝ × ℝ =>
        -Complex.I * deriv F ((p.2 : ℂ) - (p.1 : ℂ) * Complex.I)) := by
      have hd_cont : Continuous (deriv F) :=
        (hF_diff.contDiff (n := ⊤)).continuous_deriv (by simp)
      exact continuous_const.mul (hd_cont.comp (by fun_prop))
    have hcompact : IsCompact (Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hcont_d.continuousOn
    have hF_meas : ∀ᶠ (s' : ℝ) in nhds s,
        MeasureTheory.AEStronglyMeasurable (fun θ : ℝ => F ((θ : ℂ) - (s' : ℂ) * Complex.I))
          (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
      Filter.Eventually.of_forall fun s' =>
        (hF_diff.continuous.comp (by fun_prop : Continuous fun θ : ℝ =>
          (θ : ℂ) - (s' : ℂ) * Complex.I)).aestronglyMeasurable
    have hF_int : IntervalIntegrable (fun θ : ℝ => F ((θ : ℂ) - (s : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      (hF_diff.continuous.comp (by fun_prop : Continuous fun θ : ℝ =>
        (θ : ℂ) - (s : ℂ) * Complex.I)).intervalIntegrable _ _
    have hF'_meas : MeasureTheory.AEStronglyMeasurable
        (fun θ : ℝ => -Complex.I * deriv F ((θ : ℂ) - (s : ℂ) * Complex.I))
        (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
      (hcont_d.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hbound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) → ∀ s' ∈ Icc (s - 1) (s + 1),
        ‖-Complex.I * deriv F ((θ : ℂ) - (s' : ℂ) * Complex.I)‖ ≤ B :=
      Filter.Eventually.of_forall fun θ hθ s' hs' => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        exact hB (s', θ) ⟨hs', hθ.1.le, hθ.2⟩
    have hderiv_pt : ∀ (θ s' : ℝ),
        HasDerivAt (fun t : ℝ => F ((θ : ℂ) - (t : ℂ) * Complex.I))
          (-Complex.I * deriv F ((θ : ℂ) - (s' : ℂ) * Complex.I)) s' :=
      fun θ s' => hasDerivAt_comp_sub_mul_I hF_diff θ s'
    have hhas := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ)
      (F := fun (s' : ℝ) (θ : ℝ) => F ((θ : ℂ) - (s' : ℂ) * Complex.I))
      (F' := fun (s' : ℝ) (θ : ℝ) => -Complex.I * deriv F ((θ : ℂ) - (s' : ℂ) * Complex.I))
      (bound := fun _ => B) (x₀ := s) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (s := Icc (s - 1) (s + 1))
      (Icc_mem_nhds (by linarith) (by linarith))
      hF_meas hF_int hF'_meas hbound intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ s' _ => hderiv_pt θ s')
    have hval : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -Complex.I * deriv F ((θ : ℂ) - (s : ℂ) * Complex.I) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have hftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv F ((θ : ℂ) - (s : ℂ) * Complex.I) =
          F ((2 * Real.pi : ℝ) - (s : ℂ) * Complex.I) - F ((0 : ℝ) - (s : ℂ) * Complex.I) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun θ : ℝ => F ((θ : ℂ) - (s : ℂ) * Complex.I))
          (f' := fun θ : ℝ => deriv F ((θ : ℂ) - (s : ℂ) * Complex.I))
          (a := (0 : ℝ)) (b := 2 * Real.pi)
          (fun θ _ => hasDerivAt_comp_ofReal_sub hF_diff s θ)
          (((hF_diff.contDiff (n := ⊤)).continuous_deriv (by simp)).comp
            (by fun_prop : Continuous fun t : ℝ => (t : ℂ) - (s : ℂ) * Complex.I) |>.intervalIntegrable _ _)
      rw [hftc]
      have hper : F ((2 * Real.pi : ℝ) - (s : ℂ) * Complex.I) = F ((0 : ℝ) - (s : ℂ) * Complex.I) := by
        have := hF_per (-(s : ℂ) * Complex.I)
        push_cast at this ⊢
        simpa [sub_eq_add_neg, add_comm] using this
      rw [hper, sub_self, mul_zero]
    exact hval ▸ hhas.2
  have hconst : ∀ s : ℝ, φ s = φ 0 := fun s =>
    is_const_of_deriv_eq_zero (fun t => (hφ_deriv t).differentiableAt) (fun t => (hφ_deriv t).deriv) s 0
  have h := (hconst r).symm
  simpa [φ, F] using h

lemma fourierCoeff_cos_even [Fact (0 < 2 * Real.pi)]
    (fC : C(AddCircle (2 * Real.pi), ℂ)) {g : ℂ → ℂ}
    (hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = g (Complex.cos θ)) (m : ℤ) :
    fourierCoeff fC (-m) = fourierCoeff fC m := by
  rw [fourierCoeff_eq_intervalIntegral fC (-m) 0, fourierCoeff_eq_intervalIntegral fC m 0]
  simp only [zero_add, one_div, Complex.real_smul]
  refine congrArg ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ·) ?_
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => fourier (-m) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi)))
    (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [hfC_apply, hfC_apply, show ((2 * Real.pi - θ : ℝ) : ℂ) = 2 * Real.pi - (θ : ℂ) by push_cast; ring,
    Complex.cos_two_pi_sub]
  congr 1
  rw [fourier_coe_apply, fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * (Real.pi : ℂ) * Complex.I * ((- -m : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

lemma fourierCoeff_cos_im_zero [Fact (0 < 2 * Real.pi)]
    (fC : C(AddCircle (2 * Real.pi), ℂ)) {g : ℂ → ℂ}
    (hreal : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (g v).im = 0)
    (hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = g (Complex.cos θ)) (m : ℤ) :
    (fourierCoeff fC m).im = 0 := by
  have hconj : star (fourierCoeff fC m) = fourierCoeff fC m := by
    rw [fourierCoeff_eq_intervalIntegral fC m 0, zero_add, one_div, Complex.real_smul, Complex.star_def,
      map_mul, Complex.conj_ofReal]
    refine congrArg ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ·) ?_
    simp only [smul_eq_mul]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hcc := Complex.conjCLE.integral_comp_comm
      (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
      (fun t : ℝ => fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi)))
    rw [show (starRingEnd ℂ) (∫ t in Ioc (0 : ℝ) (2 * Real.pi),
          fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi))) =
        Complex.conjCLE (∫ t in Ioc (0 : ℝ) (2 * Real.pi),
          fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi))) from rfl,
      ← hcc]
    simp_rw [Complex.conjCLE_apply]
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => (starRingEnd ℂ) (fourier (-m) (t : AddCircle (2 * Real.pi)) * fC (t : AddCircle (2 * Real.pi))))
      (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hfC_apply, hfC_apply, map_mul]
    have hgr : (starRingEnd ℂ) (g (Complex.cos ((2 * Real.pi - t : ℝ) : ℂ))) = g (Complex.cos (t : ℂ)) := by
      rw [show Complex.cos ((2 * Real.pi - t : ℝ) : ℂ) = Complex.cos (t : ℂ) by
        rw [show ((2 * Real.pi - t : ℝ) : ℂ) = 2 * Real.pi - (t : ℂ) by push_cast; ring, Complex.cos_two_pi_sub]]
      rw [← Complex.ofReal_cos]
      have him := hreal (Real.cos t) ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
      exact Complex.ext (by simp) (by simp only [Complex.conj_im, him, neg_zero])
    have hfr : (starRingEnd ℂ) (fourier (-m) ((2 * Real.pi - t : ℝ) : AddCircle (2 * Real.pi))) =
        fourier (-m) (t : AddCircle (2 * Real.pi)) := by
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      rw [show (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) *
            ((2 * Real.pi - t : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
          ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) by
              simp [Complex.conj_I, map_ofNat]; push_cast; field_simp [Real.pi_ne_zero]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [hfr, hgr]
  have := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

lemma fourierCoeff_cos_norm_le [Fact (0 < 2 * Real.pi)]
    (fC : C(AddCircle (2 * Real.pi), ℂ)) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = g (Complex.cos θ))
    {M r : ℝ} (hbd : ∀ θ : ℝ, ‖g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤ M)
    (m : ℤ) :
    ‖fourierCoeff fC m‖ ≤ M * Real.exp (-(|m| : ℝ) * r) := by
  have hnn_bd : ∀ k : ℕ, ‖fourierCoeff fC (k : ℤ)‖ ≤ M * Real.exp (-(k : ℝ) * r) := fun k => by
    have hf1 : fourierCoeff fC (k : ℤ) = (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)) *
            Complex.exp (-Complex.I * (k : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I)) := by
      rw [fourierCoeff_eq_intervalIntegral fC (k : ℤ) 0, zero_add, one_div, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]
      refine congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) ?_
      have hsh := periodic_strip_shift hg (k : ℤ) r
      push_cast at hsh
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans hsh
      rw [hfC_apply θ, fourier_coe_apply, smul_eq_mul, mul_comm]
      congr 2; push_cast; field_simp [Real.pi_ne_zero]
    rw [hf1, norm_mul, norm_div, norm_one, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [Complex.norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
    have hint_bd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (k : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤
        (M * Real.exp (-(k : ℝ) * r)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * (k : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I)).re = -(k : ℝ) * r := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hbd θ) (Real.exp_pos _).le
    rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hint_bd
    calc (1 / (2 * Real.pi)) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)) *
              Complex.exp (-Complex.I * (k : ℂ) * ((θ : ℂ) - (r : ℂ) * Complex.I))‖
        ≤ (1 / (2 * Real.pi)) * (M * Real.exp (-(k : ℝ) * r) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = M * Real.exp (-(k : ℝ) * r) := by field_simp [Real.pi_ne_zero]
  cases m with
  | ofNat k =>
    simpa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using hnn_bd k
  | negSucc k =>
    have hm : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hm, fourierCoeff_cos_even fC hfC_apply ((k + 1 : ℕ) : ℤ),
      Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]
    exact hnn_bd (k + 1)

lemma cheb_series_pointwise [Fact (0 < 2 * Real.pi)]
    (fC : C(AddCircle (2 * Real.pi), ℂ)) {g : ℂ → ℂ}
    (hreal : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (g v).im = 0)
    (hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = g (Complex.cos θ))
    (hsum_coeff : Summable (fourierCoeff fC)) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    (g v).re = (fourierCoeff fC 0).re +
      ∑' k : ℕ, (2 * (fourierCoeff fC ((k + 1 : ℕ) : ℤ)).re) *
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v := by
  set θ := Real.arccos v
  have hcos : Real.cos θ = v := Real.cos_arccos hv.1 hv.2
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (θ : AddCircle (2 * Real.pi))
  have hpt_re := Complex.reCLM.hasSum hpt
  simp only [Complex.reCLM_apply, hfC_apply θ] at hpt_re
  rw [show (g (Complex.cos θ)).re = (g v).re by rw [← Complex.ofReal_cos, hcos]] at hpt_re
  have hsum_re := hpt_re.summable
  have hsimp_term : ∀ m : ℤ, (fourierCoeff fC m • fourier m (θ : AddCircle (2 * Real.pi))).re =
      (fourierCoeff fC m).re * Real.cos ((m : ℝ) * θ) := fun m => by
    rw [smul_eq_mul, fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      fourierCoeff_cos_im_zero fC hreal hfC_apply m]
    ring
  rw [← hpt_re.tsum_eq]
  have hsp := tsum_of_nat_of_neg_add_one
    (f := fun m : ℤ => (fourierCoeff fC m • fourier m (θ : AddCircle (2 * Real.pi))).re)
    (hsum_re.comp_injective Nat.cast_injective)
    (hsum_re.comp_injective fun a b h => by omega)
  rw [hsp]
  have hpos_sp := (hsum_re.comp_injective Nat.cast_injective).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Function.comp_apply, Nat.cast_zero, hsimp_term,
    Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hpos_sp
  have hneg_eq : ∑' k : ℕ, (fourierCoeff fC (-(k + 1 : ℤ)) • fourier (-(k + 1 : ℤ)) (θ : AddCircle (2 * Real.pi))).re =
      ∑' k : ℕ, (fourierCoeff fC ((k + 1 : ℕ) : ℤ)).re * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v := by
    refine tsum_congr fun k => ?_
    rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by omega, hsimp_term, fourierCoeff_cos_even fC hfC_apply ((k + 1 : ℕ) : ℤ),
      Int.cast_neg, neg_mul, Real.cos_neg, ← hcos, Polynomial.Chebyshev.T_real_cos]
  have hpos_eq : ∑' k : ℕ, (fourierCoeff fC ((k + 1 : ℕ) : ℤ) • fourier ((k + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi))).re =
      ∑' k : ℕ, (fourierCoeff fC ((k + 1 : ℕ) : ℤ)).re * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v := by
    refine tsum_congr fun k => ?_
    rw [hsimp_term, ← hcos, Polynomial.Chebyshev.T_real_cos]
  have htwo : ∑' k : ℕ, (2 * (fourierCoeff fC ((k + 1 : ℕ) : ℤ)).re) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v =
      2 * ∑' k : ℕ, (fourierCoeff fC ((k + 1 : ℕ) : ℤ)).re * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v := by
    rw [← tsum_mul_left]; refine tsum_congr fun k => by ring
  have hpos_sp' : ∑' i : ℕ, (fourierCoeff fC (i : ℤ) • fourier (i : ℤ) (θ : AddCircle (2 * Real.pi))).re =
      (fourierCoeff fC 0).re + ∑' k : ℕ, (fourierCoeff fC ((k + 1 : ℕ) : ℤ) • fourier ((k + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi))).re := by
    simpa only [hsimp_term] using hpos_sp.symm
  rw [hpos_sp', hpos_eq, hneg_eq, htwo]; ring

/-- Uniform Chebyshev GL error bound for an entire function bounded by `M` on the Bernstein
ellipse `{cos(θ - i r)}`. -/
theorem entire_chebyshev_gl_error_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (g v).im = 0)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hbd : ∀ θ : ℝ, ‖g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤ M)
    {n : ℕ} (hn : 10 ≤ n) :
    |(∫ v in (-1 : ℝ)..1, (g v).re) -
      ∑ i : Fin n, glWeight n (by omega) i * (g (glNode n (by omega) i)).re| ≤
      (201 / 100 : ℝ) * (2 * M * Real.exp (-2 * (n : ℝ) * r) / (1 - Real.exp (-2 * r))) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let fC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => g (Complex.cos θ)),
      AddCircle.liftIoc_zero_continuous (by simp [Complex.cos_two_pi])
        (hg.continuous.comp (Complex.continuous_cos.comp Complex.continuous_ofReal)).continuousOn⟩
  have hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = g (Complex.cos θ) := by
    intro θ
    have hper : Function.Periodic (fun t : ℝ => g (Complex.cos t)) (2 * Real.pi) := fun t => by
      simp [Complex.cos_add_two_pi]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ - (k : ℝ) * (2 * Real.pi) ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨Int.ceil (θ / (2 * Real.pi)) - 1, ?_, ?_⟩
      · have := Int.ceil_lt_add_one (θ / (2 * Real.pi)); push_cast
        have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [div_mul_cancel₀ θ h2p.ne']
      · have := Int.le_ceil (θ / (2 * Real.pi)); push_cast
        have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [div_mul_cancel₀ θ h2p.ne']
    have hcoe : (θ : AddCircle (2 * Real.pi)) = ((θ - (k : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
      conv_lhs => rw [show θ = (θ - (k : ℝ) * (2 * Real.pi)) + k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring]
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    change AddCircle.liftIoc (2 * Real.pi) 0 (fun t => g (Complex.cos t)) (θ : AddCircle (2 * Real.pi)) = _
    rw [hcoe, AddCircle.liftIoc_zero_coe_apply hk]
    have hpk := hper.int_mul k (θ - (k : ℝ) * (2 * Real.pi))
    simpa [sub_add_cancel] using hpk.symm
  have hcoeff_bd : ∀ m : ℤ, ‖fourierCoeff fC m‖ ≤ M * Real.exp (-(|m| : ℝ) * r) :=
    fourierCoeff_cos_norm_le fC hg hfC_apply hbd
  have hsum_coeff : Summable (fourierCoeff fC) := by
    set q : ℝ := Real.exp (-r)
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt1
    have hdom : Summable (fun m : ℤ => M * q ^ m.natAbs) := by
      refine (Summable.of_nat_of_neg_add_one
        (hgeom.congr fun k => by simp)
        ((hgeom.comp_injective Nat.succ_injective).congr fun k => by
          rw [Function.comp_apply, Int.natAbs_neg, show ((k : ℤ) + 1).natAbs = k + 1 by omega])).mul_left M
    refine Summable.of_norm_bounded hdom fun m => ?_
    have heq : Real.exp (-(|m| : ℝ) * r) = q ^ m.natAbs := by
      dsimp [q]; rw [← Real.exp_nat_mul]; congr 1
      have : (m.natAbs : ℝ) = |(m : ℝ)| := by
        rw [← Int.cast_abs]
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs m)
      rw [this]; ring
    exact (hcoeff_bd m).trans_eq (by rw [heq])
  let c : ℕ → ℝ := fun k => (fourierCoeff fC (k : ℤ)).re
  have hc_bd : ∀ k : ℕ, |c k| ≤ M * Real.exp (-(k : ℝ) * r) := fun k =>
    (Complex.abs_re_le_norm _).trans (by simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using hcoeff_bd (k : ℤ))
  have hcsum_nat : Summable (fun k : ℕ => |c k|) := by
    have hdom : Summable (fun k : ℕ => M * (Real.exp (-r)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left M
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hdom
    exact (hc_bd k).trans_eq (by rw [← Real.exp_nat_mul]; congr 2; ring)
  have hrep : ∀ v ∈ Icc (-1 : ℝ) 1,
      (g v).re = c 0 + ∑' k : ℕ, (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v :=
    fun v hv => cheb_series_pointwise fC hreal hfC_apply hsum_coeff hv
  -- Swap integral and GL sum with the uniformly convergent Chebyshev series
  let E : ℕ → ℝ := fun m =>
    (∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) -
      ∑ i : Fin n, glWeight n (by omega) i * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (glNode n (by omega) i)
  have hE_le4 : ∀ m : ℕ, |E m| ≤ 4 := fun m => by
    dsimp [E]
    have hTb : ∀ v ∈ Icc (-1 : ℝ) 1, |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v| ≤ 1 := fun v hv => by
      rw [← Real.cos_arccos hv.1 hv.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _
    have hI : |∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v| ≤ 2 := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      calc ∫ v in (-1 : ℝ)..1, |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v|
          ≤ ∫ _v in (-1 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
              fun v hv => hTb v hv
        _ = 2 := by norm_num
    have hQ : |∑ i : Fin n, glWeight n (by omega) i *
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (glNode n (by omega) i)| ≤ 2 := by
      calc _ ≤ ∑ i : Fin n, glWeight n (by omega) i * 1 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul, abs_of_pos (glWeight_pos (by omega) i)]
            exact mul_le_mul_of_nonneg_left (hTb _ (Ioo_subset_Icc_self (glNode_mem_Ioo (by omega) i)))
              (glWeight_pos (by omega) i).le
        _ = 2 := by simp only [mul_one]; exact glWeight_sum (by omega)
    exact (abs_sub _ _).trans (by linarith)
  have hsum_term_L2 : Summable (fun k : ℕ => (2 * |c (k + 1)|)) :=
    (hcsum_nat.comp_injective Nat.succ_injective).mul_left 2
  have hint_swap : ∫ v in (-1 : ℝ)..1, (g v).re =
      2 * c 0 + ∑' k : ℕ, (2 * c (k + 1)) *
        ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v := by
    have hcongr : ∫ v in (-1 : ℝ)..1, (g v).re =
        ∫ v in (-1 : ℝ)..1, (c 0 + ∑' k : ℕ, (2 * c (k + 1)) *
          (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv; exact hrep v hv
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · norm_num
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hts := MeasureTheory.integral_tsum_of_summable_integral_norm
        (μ := volume.restrict (Ioc (-1 : ℝ) 1))
        (F := fun k v => (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval v)
        (fun k =>
          ((by fun_prop : Continuous fun v : ℝ =>
            (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval v).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (by
          refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
            (fun k => ?_) (hsum_term_L2.mul_left 2)
          calc ∫ v in Ioc (-1 : ℝ) 1, ‖(2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval v‖
              ≤ ∫ _v in Ioc (-1 : ℝ) 1, (2 * |c (k + 1)|) := by
                refine setIntegral_mono_on
                  ((((by fun_prop : Continuous fun v : ℝ =>
                    (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval v).continuousOn.integrableOn_compact
                    isCompact_Icc).mono_set Ioc_subset_Icc_self).norm)
                  (continuousOn_const.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
                  measurableSet_Ioc fun v hv => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
                  ← Real.cos_arccos hv.1.le hv.2, Polynomial.Chebyshev.T_real_cos]
                exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
            _ = 2 * (2 * |c (k + 1)|) := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
                ring)
      rw [← hts]
      refine tsum_congr fun k => by
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_const_mul]
    · have hcont_s : ContinuousOn (fun v : ℝ => ∑' k : ℕ, (2 * c (k + 1)) *
          (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) (Icc (-1 : ℝ) 1) :=
        continuousOn_tsum (fun k => (by fun_prop : Continuous _).continuousOn) hsum_term_L2
          fun k v hv => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
              ← Real.cos_arccos hv.1 hv.2, Polynomial.Chebyshev.T_real_cos]
            exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
      exact hcont_s.intervalIntegrable_of_Icc (by norm_num)
  have hgl_swap : ∑ i : Fin n, glWeight n (by omega) i * (g (glNode n (by omega) i)).re =
      2 * c 0 + ∑' k : ℕ, (2 * c (k + 1)) *
        ∑ i : Fin n, glWeight n (by omega) i * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (glNode n (by omega) i) := by
    have h1 : ∀ i : Fin n, (g (glNode n (by omega) i)).re =
        c 0 + ∑' k : ℕ, (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (glNode n (by omega) i) :=
      fun i => hrep _ (Ioo_subset_Icc_self (glNode_mem_Ioo (by omega) i))
    simp_rw [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [glWeight_sum (by omega)]
    congr 1
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ => by
      refine Summable.of_norm_bounded (hsum_term_L2.mul_left (glWeight n (by omega) i)) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (glWeight_pos (by omega) i), abs_mul, abs_mul,
        abs_of_pos two_pos, ← Real.cos_arccos (glNode_mem_Ioo (by omega) i).1.le (glNode_mem_Ioo (by omega) i).2.le,
        Polynomial.Chebyshev.T_real_cos]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _))
        (glWeight_pos (by omega) i).le]
    refine tsum_congr fun k => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_IE : Summable (fun k : ℕ => (2 * c (k + 1)) *
      ∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) :=
    Summable.of_norm_bounded (hsum_term_L2.mul_right 2) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      calc ∫ v in (-1 : ℝ)..1, |(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v|
          ≤ ∫ _v in (-1 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
              fun v hv => by rw [← Real.cos_arccos hv.1 hv.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _
        _ = 2 := by norm_num
  have hsum_QE : Summable (fun k : ℕ => (2 * c (k + 1)) *
      ∑ i : Fin n, glWeight n (by omega) i * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (glNode n (by omega) i)) :=
    Summable.of_norm_bounded (hsum_term_L2.mul_right 2) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ∑ i : Fin n, glWeight n (by omega) i * 1 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul, abs_of_pos (glWeight_pos (by omega) i),
              ← Real.cos_arccos (glNode_mem_Ioo (by omega) i).1.le (glNode_mem_Ioo (by omega) i).2.le,
              Polynomial.Chebyshev.T_real_cos]
            exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (glWeight_pos (by omega) i).le
        _ = 2 := by simp only [mul_one]; exact glWeight_sum (by omega)
  have hdiff_eq : (∫ v in (-1 : ℝ)..1, (g v).re) -
      ∑ i : Fin n, glWeight n (by omega) i * (g (glNode n (by omega) i)).re =
      ∑' k : ℕ, (2 * c (k + 1)) * E (k + 1) := by
    rw [hint_swap, hgl_swap]
    have hsub := hsum_IE.tsum_sub hsum_QE
    have hcomb : ∑' k : ℕ, ((2 * c (k + 1)) *
        (∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) -
      (2 * c (k + 1)) * ∑ i : Fin n, glWeight n (by omega) i *
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (glNode n (by omega) i)) =
      ∑' k : ℕ, (2 * c (k + 1)) * E (k + 1) := by
      refine tsum_congr fun k => by dsimp [E]; ring
    linarith [hsub, hcomb]
  rw [hdiff_eq]
  have hE_zero : ∀ m : ℕ, m < 2 * n ∨ Odd m → E m = 0 := by
    intro m hm
    rcases hm with hlt | hodd
    · dsimp [E]
      have hdeg : (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree < 2 * n := by
        rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hlt
      rw [gl_exact_poly (by omega) hdeg, sub_self]
    · dsimp [E]
      have hodd_eval : ∀ v : ℝ, (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-v) =
          -(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v := fun v => by
        rw [Polynomial.Chebyshev.T_eval_neg]
        have hpow : (m : ℤ).negOnePow = -1 := by
          rw [Int.negOnePow_def, zpow_natCast]
          rcases hodd with ⟨k, rfl⟩
          simp [pow_add, pow_mul]
        rw [hpow]; simp
      have hQ0 : ∑ i : Fin n, glWeight n (by omega) i *
          (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (glNode n (by omega) i) = 0 :=
        gl_odd_vanish (n := n) (Nat.le_trans (by decide) hn)
          (f := fun v => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) hodd_eval
      rw [integral_chebyshevT_odd hodd, hQ0, sub_self]
  have hsum_E : Summable (fun k : ℕ => |(2 * c (k + 1)) * E (k + 1)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => by rw [abs_mul, abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left (hE_le4 (k + 1)) (by positivity))
      (hsum_term_L2.mul_right 4)
  have hq0 : 0 ≤ Real.exp (-2 * r) := (Real.exp_pos _).le
  have hq1 : Real.exp (-2 * r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : Summable (fun k : ℕ =>
      (201 / 100 : ℝ) * (2 * M) * Real.exp (-2 * (n : ℝ) * r) * (Real.exp (-2 * r)) ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htail_bound : ∑' k : ℕ, |(2 * c (k + 1)) * E (k + 1)| ≤
      ∑' j : ℕ, (201 / 100 : ℝ) * (2 * M) * Real.exp (-2 * (n : ℝ) * r) * (Real.exp (-2 * r)) ^ j := by
    have hsp := hsum_E.sum_add_tsum_nat_add (2 * n - 1)
    have hzero_head : ∑ k ∈ Finset.range (2 * n - 1), |(2 * c (k + 1)) * E (k + 1)| = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_range] at hk
        rw [hE_zero (k + 1) (Or.inl (by omega)), mul_zero, abs_zero]
    rw [hzero_head, zero_add] at hsp
    rw [← hsp]
    let t : ℕ → ℝ := fun k => |(2 * c (k + (2 * n - 1) + 1)) * E (k + (2 * n - 1) + 1)|
    have ht_s : Summable t :=
      hsum_E.comp_injective (show Function.Injective (fun k : ℕ => k + (2 * n - 1)) from fun _ _ h => by dsimp only at h; omega)
    have hev_s : Summable (fun j : ℕ => t (2 * j)) :=
      ht_s.comp_injective (show Function.Injective (fun j : ℕ => 2 * j) from fun _ _ h => by dsimp only at h; omega)
    have hodd_s : Summable (fun j : ℕ => t (2 * j + 1)) :=
      ht_s.comp_injective (show Function.Injective (fun j : ℕ => 2 * j + 1) from fun _ _ h => by dsimp only at h; omega)
    have hodd_z : ∑' j : ℕ, t (2 * j + 1) = 0 := by
      have hz : ∀ j : ℕ, t (2 * j + 1) = 0 := fun j => by
        dsimp [t]; rw [hE_zero _ (Or.inr ⟨j + n, by omega⟩), mul_zero, abs_zero]
      simp only [hz, tsum_zero]
    have hshift_eq : ∑' k : ℕ, t k = ∑' j : ℕ, |(2 * c (2 * n + 2 * j)) * E (2 * n + 2 * j)| := by
      have h := (tsum_even_add_odd hev_s hodd_s).symm
      rw [hodd_z, add_zero] at h
      exact h.trans (tsum_congr fun j => by
        dsimp [t]; rw [show 2 * j + (2 * n - 1) + 1 = 2 * n + 2 * j by omega])
    change ∑' k : ℕ, t k ≤ _
    rw [hshift_eq]
    refine (hev_s.congr fun j => by
      dsimp [t]; rw [show 2 * j + (2 * n - 1) + 1 = 2 * n + 2 * j by omega]).tsum_le_tsum (fun j => ?_) hdom
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hE_bd := abs_integral_sub_gl_chebyshevT_le hn (m := 2 * n + 2 * j) (by omega) ⟨n + j, by omega⟩
    have hc_j := hc_bd (2 * n + 2 * j)
    have hexp_eq : Real.exp (-((2 * n + 2 * j : ℕ) : ℝ) * r) =
        Real.exp (-2 * (n : ℝ) * r) * (Real.exp (-2 * r)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc 2 * |c (2 * n + 2 * j)| * |E (2 * n + 2 * j)|
        ≤ 2 * (M * Real.exp (-((2 * n + 2 * j : ℕ) : ℝ) * r)) * (201 / 100) := by
          gcongr
      _ = (201 / 100 : ℝ) * (2 * M) * Real.exp (-2 * (n : ℝ) * r) * (Real.exp (-2 * r)) ^ j := by
          rw [hexp_eq]; ring
  calc |∑' k : ℕ, (2 * c (k + 1)) * E (k + 1)|
      ≤ ∑' k : ℕ, |(2 * c (k + 1)) * E (k + 1)| := by
        have hsn : Summable (fun k : ℕ => ‖(2 * c (k + 1)) * E (k + 1)‖) := by
          simpa only [Real.norm_eq_abs] using hsum_E
        have h := norm_tsum_le_tsum_norm hsn
        simpa only [Real.norm_eq_abs] using h
    _ ≤ ∑' j : ℕ, (201 / 100 : ℝ) * (2 * M) * Real.exp (-2 * (n : ℝ) * r) * (Real.exp (-2 * r)) ^ j := htail_bound
    _ = (201 / 100 : ℝ) * (2 * M) * Real.exp (-2 * (n : ℝ) * r) * (1 - Real.exp (-2 * r))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = (201 / 100 : ℝ) * (2 * M * Real.exp (-2 * (n : ℝ) * r) / (1 - Real.exp (-2 * r))) := by ring

/-! ## 3. Genuine Piece-3 Gauss–Legendre Closure of `Piece3GLHyp` -/

/-- Safe Gauss–Legendre order for Piece 3: adds the `ln 2` margin so GL error `≤ (1/2) e^{-Lhi}`
and tail error `≤ (1/(2 Lhi)) e^{-Lhi} ≤ (1/2) e^{-Lhi}` unconditionally for all `λ ∈ (0, 1]`. -/
noncomputable def piece3NhiSafe (lam y Lhi : ℝ) : ℕ :=
  if Lhi ≤ Real.pi * y ^ 2 then 0
  else
    let tb := Real.log (Lhi / (Real.pi * y ^ 2)) / 2
    let d3 : ℝ := 62 / 100
    let s := 2 * d3 / tb
    let rho3 := s + Real.sqrt (1 + s ^ 2)
    let G3 := piece2Growth lam d3
    max 10 (Nat.ceil ((Lhi + G3 + Real.log ((402 / 100) * tb / (1 - rho3⁻¹ ^ 2))) / (2 * Real.log rho3)))

/-- Genuine Gauss–Legendre numerical approximation to `R_hi(λ, y)`. -/
noncomputable def piece3RhiGL (B eps1 lam : ℝ) (M : ℕ) (y : ℝ) : ℝ :=
  let Lhi := piece3Lhi B eps1 lam y M
  if h : y = 0 ∨ Lhi ≤ Real.pi * y ^ 2 then 0
  else
    let tb := Real.log (Lhi / (Real.pi * y ^ 2)) / 2
    let n := piece3NhiSafe lam y Lhi
    have hn1 : 1 ≤ n := by
      dsimp [n, piece3NhiSafe]; push Not at h; rw [ite_eq_right (not_le_of_gt h.2)]; omega
    cNorm lam * (tb / 2) * ∑ j : Fin n, glWeight n hn1 j *
      Real.exp (-Real.pi * y ^ 2 * Real.exp (tb * (1 + glNode n hn1 j))) *
      Real.sin (2 * Real.pi * lam * y * Real.exp (tb * (1 + glNode n hn1 j) / 2))

/-- **Unconditional Closure of `Piece3GLHyp`:**
for ALL `B ≥ 16`, `ε₁ ∈ (0, 1/4]`, `λ ∈ (0, 1]`, and `M ≥ 2`, the genuine `n`-point
Gauss–Legendre quadrature rule `piece3RhiGL` satisfies
`|R_hi(λ, y) - R_hi^gl(y)| ≤ C_norm(λ) exp(-L_hi(y))` for all `y ∈ ℝ` with `|y| ≤ (M - 1) / 2`. -/
noncomputable def piece3GL_unconditional {B eps1 lam : ℝ} {M : ℕ}
    (hB : 16 ≤ B) (heps0 : 0 < eps1) (heps1 : eps1 ≤ 1 / 4)
    (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) (hM : 2 ≤ M) :
    Piece3GLHyp B eps1 lam M where
  Rhi_num := piece3RhiGL B eps1 lam M
  err_le := by
    intro y _hy
    have hBpos : 0 < B := by linarith
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hc_pos : 0 < cNorm lam := cNorm_pos hlam0
    have hc_lo : 1 / Real.pi ≤ cNorm lam := one_div_pi_le_cNorm hlam0
    set Lhi := piece3Lhi B eps1 lam y M
    have hLhi_ge1 : 1 ≤ Lhi := by
      dsimp [Lhi]; unfold piece3Lhi
      have harg : (10 : ℝ) ≤ 16 * 17 * (116 / 100) * cNorm lam * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 / eps1 := by
        rw [le_div_iff₀ heps0]
        have hpow : (1 : ℝ) ≤ (1 + (M : ℝ) / (2 * B)) ^ 4 :=
          one_le_pow₀ (by linarith [div_nonneg (show 0 ≤ (M : ℝ) by linarith) (by positivity : 0 ≤ 2 * B)])
        have hpi := Real.pi_lt_d6
        have hc3 : (31 / 100 : ℝ) ≤ cNorm lam := le_trans (by rw [le_div_iff₀ Real.pi_pos]; linarith) hc_lo
        have hprod : (31 / 100 : ℝ) * 2 * 1 ≤ cNorm lam * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 := by
          have h1 : (31 / 100 : ℝ) * 2 ≤ cNorm lam * (M : ℝ) := by nlinarith
          have h2 := mul_le_mul h1 hpow zero_le_one (by positivity)
          linarith
        nlinarith
      have hln : (1 : ℝ) ≤ Real.log (16 * 17 * (116 / 100) * cNorm lam * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 / eps1) := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [harg] : (2.7182818286 : ℝ) ≤
            16 * 17 * (116 / 100) * cNorm lam * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 / eps1))
        rwa [Real.log_exp] at this
      linarith [div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg y)) (by norm_num : (0 : ℝ) ≤ 2)]
    unfold piece3RhiGL
    by_cases hcut : y = 0 ∨ Lhi ≤ Real.pi * y ^ 2
    · rw [dite_eq_left hcut]
      rcases hcut with rfl | hge
      · unfold Rhi modulatedFrullaniKernel
        simp; positivity
      · have hy_ne : y ≠ 0 := by intro h0; subst h0; simp at hge; linarith
        exact piece3_cutoff_err_le hlam0 hy_ne hLhi_ge1 hge
    · rw [dite_eq_right hcut]
      push Not at hcut
      obtain ⟨hy_ne, hlt⟩ := hcut
      have ha_pos : 0 < Real.pi * y ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hy_ne)
      set tb := Real.log (Lhi / (Real.pi * y ^ 2)) / 2
      have htb_pos : 0 < tb := div_pos (Real.log_pos ((one_lt_div ha_pos).mpr hlt)) two_pos
      have he2tb : Real.pi * y ^ 2 * Real.exp (2 * tb) = Lhi := by
        dsimp [tb]; rw [show 2 * (Real.log (Lhi / (Real.pi * y ^ 2)) / 2) =
          Real.log (Lhi / (Real.pi * y ^ 2)) by ring, Real.exp_log (div_pos (by linarith) ha_pos)]
        field_simp [ne_of_gt ha_pos]
      set n := piece3NhiSafe lam y Lhi
      have hn_ge10 : 10 ≤ n := by
        dsimp [n, piece3NhiSafe]; rw [ite_eq_right (not_le_of_gt hlt)]; exact le_max_left _ _
      have hn1 : 1 ≤ n := by omega
      -- Split Rhi into [1, exp tb] and (exp tb, ∞)
      set T := Real.exp tb
      have hT_gt1 : 1 < T := Real.one_lt_exp_iff.mpr htb_pos
      have hint := integrableOn_modulatedFrullaniKernel lam hy_ne
      have hsplit : ∫ τ in Ioi (1 : ℝ), modulatedFrullaniKernel lam y τ =
          (∫ τ in (1 : ℝ)..T, modulatedFrullaniKernel lam y τ) +
          (∫ τ in Ioi T, modulatedFrullaniKernel lam y τ) := by
        have hu : Ioi (1 : ℝ) = Ioc (1 : ℝ) T ∪ Ioi T := by
          ext τ; simp only [mem_Ioi, mem_union, mem_Ioc]
          exact ⟨fun h1 => (le_or_gt τ T).elim (fun h => Or.inl ⟨h1, h⟩) Or.inr,
            fun h => h.elim And.left (lt_trans hT_gt1)⟩
        rw [intervalIntegral.integral_of_le hT_gt1.le, hu]
        exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Ioc.mp h1).2 (mem_Ioi.mp h2))
          measurableSet_Ioi (hint.mono_set fun _ h => lt_trans one_pos h.1)
          (hint.mono_set fun _ h => lt_trans (lt_trans one_pos hT_gt1) h)
      -- Tail bound on (T, ∞): ≤ exp(-Lhi) / (2 Lhi) ≤ exp(-Lhi) / 2
      have htail_bd : |∫ τ in Ioi T, modulatedFrullaniKernel lam y τ| ≤ Real.exp (-Lhi) / 2 := by
        have hdom : IntegrableOn (fun τ : ℝ => τ * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / T ^ 2) (Ioi T) := by
          refine integrableOn_Ioi_deriv_of_nonneg (a := T)
            (g := fun τ : ℝ => -Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / (2 * Real.pi * y ^ 2 * T ^ 2))
            (g' := fun τ : ℝ => τ * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / T ^ 2) (l := 0)
            (Continuous.continuousWithinAt (by fun_prop))
            (fun τ _ => by
              have hp : HasDerivAt (fun s : ℝ => -(Real.pi * y ^ 2) * s ^ 2)
                  (-(Real.pi * y ^ 2) * (2 * τ)) τ := by
                simpa using (hasDerivAt_pow 2 τ).const_mul (-(Real.pi * y ^ 2))
              convert (hp.exp.neg).div_const (2 * Real.pi * y ^ 2 * T ^ 2) using 1
              field_simp [ne_of_gt ha_pos, ne_of_gt (Real.exp_pos tb)])
            (fun τ hτ => div_nonneg (mul_nonneg (le_of_lt (lt_trans (Real.exp_pos tb) hτ)) (Real.exp_pos _).le) (sq_nonneg _))
            (by
              have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
                simpa [pow_two] using Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
              simpa using ((Real.tendsto_exp_atBot.comp
                (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq)).neg).div_const _)
        have hdom_eval : ∫ τ in Ioi T, τ * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / T ^ 2 =
            Real.exp (-Lhi) / (2 * Lhi) := by
          have ht := intervalIntegral_tendsto_integral_Ioi T hdom tendsto_id
          have ht' : Tendsto (fun R : ℝ => ∫ τ in T..R, τ * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / T ^ 2)
              atTop (nhds (Real.exp (-Lhi) / (2 * Lhi))) := by
            have hTsq : Real.pi * y ^ 2 * T ^ 2 = Lhi := by
              dsimp [T]; rw [← Real.exp_nat_mul]; simpa using he2tb
            have h0 : Tendsto (fun R : ℝ =>
                (Real.exp (-Lhi) - Real.exp (-(Real.pi * y ^ 2) * R ^ 2)) / (2 * Lhi))
                atTop (nhds (Real.exp (-Lhi) / (2 * Lhi))) := by
              have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
                simpa [pow_two] using Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
              simpa using (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
                (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq))).div_const (2 * Lhi)
            refine h0.congr' ?_
            filter_upwards [eventually_ge_atTop T] with R _
            have hd : ∀ τ ∈ uIcc T R,
                HasDerivAt (fun s : ℝ => -Real.exp (-(Real.pi * y ^ 2) * s ^ 2) / (2 * Lhi))
                  (τ * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / T ^ 2) τ := fun τ _ => by
              have hp : HasDerivAt (fun s : ℝ => -(Real.pi * y ^ 2) * s ^ 2)
                  (-(Real.pi * y ^ 2) * (2 * τ)) τ := by
                simpa using (hasDerivAt_pow 2 τ).const_mul (-(Real.pi * y ^ 2))
              convert (hp.exp.neg).div_const (2 * Lhi) using 1
              rw [← hTsq]; field_simp [ne_of_gt ha_pos, ne_of_gt (Real.exp_pos tb)]
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              (Continuous.intervalIntegrable (by fun_prop) _ _)]
            rw [show -(Real.pi * y ^ 2) * T ^ 2 = -Lhi by linarith [hTsq]]; ring
          exact tendsto_nhds_unique ht ht'
        calc |∫ τ in Ioi T, modulatedFrullaniKernel lam y τ|
            ≤ ∫ τ in Ioi T, |modulatedFrullaniKernel lam y τ| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (modulatedFrullaniKernel lam y)
          _ ≤ ∫ τ in Ioi T, τ * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / T ^ 2 :=
              setIntegral_mono_on ((hint.mono_set fun τ hτ => lt_trans (lt_trans one_pos hT_gt1) hτ).norm)
                hdom measurableSet_Ioi fun τ hτ => by
                  unfold modulatedFrullaniKernel
                  have hτp : 0 < τ := lt_trans (Real.exp_pos tb) hτ
                  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hτp]
                  have hinv : 1 / τ ≤ τ / T ^ 2 :=
                    (div_le_div_iff₀ hτp (sq_pos_of_pos (Real.exp_pos tb))).mpr (by nlinarith [mem_Ioi.mp hτ])
                  calc Real.exp (-Real.pi * τ ^ 2 * y ^ 2) * |Real.sin (2 * Real.pi * lam * τ * y)| / τ
                      ≤ Real.exp (-Real.pi * τ ^ 2 * y ^ 2) * 1 / τ := by
                        gcongr; exact Real.abs_sin_le_one _
                    _ = (1 / τ) * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) := by ring_nf
                    _ ≤ (τ / T ^ 2) * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) :=
                        mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
                    _ = τ * Real.exp (-(Real.pi * y ^ 2) * τ ^ 2) / T ^ 2 := by ring
          _ = Real.exp (-Lhi) / (2 * Lhi) := hdom_eval
          _ ≤ Real.exp (-Lhi) / 2 := div_le_div_of_nonneg_left (Real.exp_pos _).le two_pos (by linarith)
      -- Change variable τ = exp(tb * (1 + v) / 2) on [1, T]
      let g : ℂ → ℂ := fun v =>
        Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * ((tb / 2 : ℂ) * (1 + v))) * (y : ℂ) ^ 2) *
          Complex.sin (2 * (Real.pi : ℂ) * (lam : ℂ) * Complex.exp ((tb / 2 : ℂ) * (1 + v)) * (y : ℂ))
      have hg_diff : Differentiable ℂ g := by
        dsimp [g]; fun_prop
      have hg_real : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (g v).im = 0 := fun v _ => by
        have h : g (v : ℂ) = ((Real.exp (-Real.pi * y ^ 2 * Real.exp (tb * (1 + v))) *
            Real.sin (2 * Real.pi * lam * y * Real.exp (tb * (1 + v) / 2)) : ℝ) : ℂ) := by
          dsimp [g]; push_cast
          have h1 : 2 * ((tb : ℂ) / 2 * (1 + (v : ℂ))) = ((tb * (1 + v) : ℝ) : ℂ) := by push_cast; ring
          have h2 : (tb : ℂ) / 2 * (1 + (v : ℂ)) = ((tb * (1 + v) / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring_nf
        rw [h, Complex.ofReal_im]
      have hg_re : ∀ v : ℝ, (g v).re =
          Real.exp (-Real.pi * y ^ 2 * Real.exp (tb * (1 + v))) *
            Real.sin (2 * Real.pi * lam * y * Real.exp (tb * (1 + v) / 2)) := fun v => by
        have h : g (v : ℂ) = ((Real.exp (-Real.pi * y ^ 2 * Real.exp (tb * (1 + v))) *
            Real.sin (2 * Real.pi * lam * y * Real.exp (tb * (1 + v) / 2)) : ℝ) : ℂ) := by
          dsimp [g]; push_cast
          have h1 : 2 * ((tb : ℂ) / 2 * (1 + (v : ℂ))) = ((tb * (1 + v) : ℝ) : ℂ) := by push_cast; ring
          have h2 : (tb : ℂ) / 2 * (1 + (v : ℂ)) = ((tb * (1 + v) / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring_nf
        rw [h, Complex.ofReal_re]
      have hcv : ∫ τ in (1 : ℝ)..T, modulatedFrullaniKernel lam y τ =
          (tb / 2) * ∫ v in (-1 : ℝ)..1, (g v).re := by
        let φ : ℝ → ℝ := fun v => Real.exp (tb * (1 + v) / 2)
        have hφd : ∀ v ∈ uIcc (-1 : ℝ) 1, HasDerivAt φ ((tb / 2) * φ v) v := fun v _ => by
          have hl : HasDerivAt (fun x : ℝ => tb * (1 + x) / 2) (tb / 2) v :=
            ((((hasDerivAt_id v).const_add 1).const_mul tb).div_const 2).congr_deriv (by ring)
          exact (hl.exp).congr_deriv (by dsimp [φ]; ring)
        let fExt : ℝ → ℝ := fun tau =>
          Real.exp (-Real.pi * tau ^ 2 * y ^ 2) * Real.sin (2 * Real.pi * lam * tau * y) / max 1 tau
        have hfExt_cont : Continuous fExt := by
          dsimp [fExt]
          have hnum : Continuous fun tau : ℝ =>
              Real.exp (-Real.pi * tau ^ 2 * y ^ 2) * Real.sin (2 * Real.pi * lam * tau * y) :=
            (Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_sin.comp (by fun_prop))
          refine hnum.div (continuous_const.max continuous_id) fun tau =>
            ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) tau))
        have hch := intervalIntegral.integral_comp_mul_deriv hφd
          (Continuous.continuousOn (by dsimp [φ]; fun_prop)) hfExt_cont
        have hφ0 : φ (-1) = 1 := by dsimp [φ]; norm_num
        have hφ1 : φ 1 = T := by dsimp [φ, T]; congr 1; ring
        rw [hφ0, hφ1] at hch
        have heq_L : ∫ τ in (1 : ℝ)..T, modulatedFrullaniKernel lam y τ = ∫ τ in (1 : ℝ)..T, fExt τ :=
          intervalIntegral.integral_congr fun τ hτ => by
            rw [uIcc_of_le hT_gt1.le] at hτ; unfold modulatedFrullaniKernel; dsimp [fExt]; rw [max_eq_right hτ.1]
        rw [heq_L, ← hch, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
        rw [hg_re v]; dsimp [fExt, φ]
        have hφge1 : 1 ≤ Real.exp (tb * (1 + v) / 2) := Real.one_le_exp (by nlinarith [hv.1, htb_pos])
        rw [max_eq_right hφge1]
        have hsq : Real.exp (tb * (1 + v) / 2) ^ 2 = Real.exp (tb * (1 + v)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hpos : 0 < Real.exp (tb * (1 + v) / 2) := Real.exp_pos _
        field_simp [ne_of_gt hpos]; rw [hsq]; ring_nf
      -- Bernstein ellipse strip bound with d₃ = 0.62
      set d3 : ℝ := 62 / 100
      set s : ℝ := 2 * d3 / tb
      set rho3 : ℝ := s + Real.sqrt (1 + s ^ 2)
      set r : ℝ := Real.log rho3
      have hs_pos : 0 < s := by positivity
      have hrho3_gt1 : 1 < rho3 := by
        dsimp [rho3]
        have : 1 < Real.sqrt (1 + s ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
        linarith
      have hr_pos : 0 < r := Real.log_pos hrho3_gt1
      have hsinh_r : Real.sinh r = s := by
        rw [Real.sinh_eq, Real.exp_log (by linarith), Real.exp_neg, Real.exp_log (by linarith)]
        have hprod : (s + Real.sqrt (1 + s ^ 2)) * (Real.sqrt (1 + s ^ 2) - s) = 1 := by
          have := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity); nlinarith
        have hinv : rho3⁻¹ = Real.sqrt (1 + s ^ 2) - s := by
          dsimp [rho3]; exact inv_eq_of_mul_eq_one_right hprod
        rw [hinv]; dsimp [rho3]; ring
      have hd3_lt : d3 < Real.pi / 4 := by dsimp [d3]; linarith [Real.pi_gt_d6]
      have hstrip_bd : ∀ θ : ℝ, ‖g (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤
          Real.exp (piece2Growth lam d3) := by
        intro θ
        set tC : ℂ := (tb / 2 : ℂ) * (1 + Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))
        have htim : tC.im = (tb / 2) * (Real.sin θ * Real.sinh r) := by
          dsimp [tC]
          have hcos_im : (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)).im = Real.sin θ * Real.sinh r := by
            rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
            simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
              Complex.mul_im]
          rw [show (tb : ℂ) / 2 = ((tb / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im]
          simp [hcos_im]
        have hη : |tC.im| ≤ d3 := by
          rw [htim, hsinh_r, abs_mul, abs_of_pos (div_pos htb_pos two_pos), abs_mul, abs_of_pos hs_pos]
          dsimp [s]
          have hsimp : tb / 2 * (|Real.sin θ| * (2 * d3 / tb)) = d3 * |Real.sin θ| := by
            field_simp [ne_of_gt htb_pos]
          rw [hsimp]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by norm_num)).trans_eq (mul_one _)
        have hsplit_t : tC = (tC.re : ℂ) + (tC.im : ℂ) * Complex.I := (Complex.re_add_im tC).symm
        change ‖Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * tC) * (y : ℂ) ^ 2) *
          Complex.sin (2 * (Real.pi : ℂ) * (lam : ℂ) * Complex.exp tC * (y : ℂ))‖ ≤ _
        rw [hsplit_t]
        exact norm_piece2_integrand_strip_le hlam0.le (by norm_num) hd3_lt hη
      have hgl_bd := entire_chebyshev_gl_error_le hg_diff hg_real (Real.exp_pos _).le hr_pos hstrip_bd hn_ge10
      have hgl_scaled : (tb / 2) * |(∫ v in (-1 : ℝ)..1, (g v).re) -
          ∑ i : Fin n, glWeight n hn1 i * (g (glNode n hn1 i)).re| ≤ Real.exp (-Lhi) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hgl_bd (div_pos htb_pos two_pos).le
        have hq_eq : Real.exp (-2 * r) = rho3⁻¹ ^ 2 := by
          dsimp [r]; rw [show -2 * Real.log rho3 = ((2 : ℕ) : ℝ) * (-Real.log rho3) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hrho3_gt1)]
        have hden_pos : 0 < 1 - rho3⁻¹ ^ 2 := by
          rw [← hq_eq]; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hr_pos]))
        have hN_lb : (Lhi + piece2Growth lam d3 + Real.log ((402 / 100) * tb / (1 - rho3⁻¹ ^ 2))) /
            (2 * r) ≤ (n : ℝ) := by
          dsimp [n, piece3NhiSafe]; rw [ite_eq_right (not_le_of_gt hlt)]
          exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 10 _)
        have hmul := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hN_lb
        have hexp_n : Real.exp (piece2Growth lam d3) * Real.exp (-2 * (n : ℝ) * r) ≤
            (1 - rho3⁻¹ ^ 2) / ((402 / 100) * tb) * Real.exp (-Lhi) := by
          rw [← Real.exp_add]
          refine (Real.exp_le_exp.mpr (by linarith only [hmul] : piece2Growth lam d3 + -2 * (n : ℝ) * r ≤
            -Lhi - Real.log ((402 / 100) * tb / (1 - rho3⁻¹ ^ 2)))).trans_eq ?_
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log _),
            Real.exp_log (div_pos (mul_pos (by norm_num) htb_pos) hden_pos), inv_div, mul_comm]
        have hrho_ne : rho3 ^ 2 - 1 ≠ 0 := by
          have hsq : 1 < rho3 ^ 2 := by
            have := mul_lt_mul'' hrho3_gt1 hrho3_gt1 zero_le_one zero_le_one
            simpa [pow_two] using this
          exact ne_of_gt (sub_pos.mpr hsq)
        calc (tb / 2) * |(∫ v in (-1 : ℝ)..1, (g v).re) -
                ∑ i : Fin n, glWeight n hn1 i * (g (glNode n hn1 i)).re|
            ≤ (tb / 2) * ((201 / 100) * (2 * Real.exp (piece2Growth lam d3) *
                Real.exp (-2 * (n : ℝ) * r) / (1 - rho3⁻¹ ^ 2))) := by
              rwa [hq_eq] at h1
          _ = ((201 / 100) * tb / (1 - rho3⁻¹ ^ 2)) *
                (Real.exp (piece2Growth lam d3) * Real.exp (-2 * (n : ℝ) * r)) := by ring
          _ ≤ ((201 / 100) * tb / (1 - rho3⁻¹ ^ 2)) *
                ((1 - rho3⁻¹ ^ 2) / ((402 / 100) * tb) * Real.exp (-Lhi)) :=
              mul_le_mul_of_nonneg_left hexp_n (by positivity)
          _ = Real.exp (-Lhi) / 2 := by
              field_simp [ne_of_gt htb_pos, ne_of_gt hden_pos, hrho_ne]; ring
      -- Assemble total bound
      unfold Rhi
      rw [hsplit, hcv]
      have hsum_eq : cNorm lam * ((tb / 2) * ∑ j : Fin n, glWeight n hn1 j * (g (glNode n hn1 j)).re) =
          cNorm lam * (tb / 2) * ∑ j : Fin n, glWeight n hn1 j *
            Real.exp (-Real.pi * y ^ 2 * Real.exp (tb * (1 + glNode n hn1 j))) *
            Real.sin (2 * Real.pi * lam * y * Real.exp (tb * (1 + glNode n hn1 j) / 2)) := by
        rw [mul_assoc]; congr 2; refine Finset.sum_congr rfl fun j _ => by rw [hg_re]; ring
      rw [← hsum_eq, ← mul_sub, abs_mul, abs_of_pos hc_pos]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      calc |((tb / 2) * ∫ v in (-1 : ℝ)..1, (g v).re) + (∫ τ in Ioi T, modulatedFrullaniKernel lam y τ) -
              (tb / 2) * ∑ j : Fin n, glWeight n hn1 j * (g (glNode n hn1 j)).re|
          = |(tb / 2) * ((∫ v in (-1 : ℝ)..1, (g v).re) -
              ∑ j : Fin n, glWeight n hn1 j * (g (glNode n hn1 j)).re) +
              (∫ τ in Ioi T, modulatedFrullaniKernel lam y τ)| := by ring_nf
        _ ≤ |(tb / 2) * ((∫ v in (-1 : ℝ)..1, (g v).re) -
              ∑ j : Fin n, glWeight n hn1 j * (g (glNode n hn1 j)).re)| +
              |∫ τ in Ioi T, modulatedFrullaniKernel lam y τ| := abs_add_le _ _
        _ = (tb / 2) * |(∫ v in (-1 : ℝ)..1, (g v).re) -
              ∑ j : Fin n, glWeight n hn1 j * (g (glNode n hn1 j)).re| +
              |∫ τ in Ioi T, modulatedFrullaniKernel lam y τ| := by
            rw [abs_mul, abs_of_pos (div_pos htb_pos two_pos)]
        _ ≤ Real.exp (-Lhi) / 2 + Real.exp (-Lhi) / 2 := add_le_add hgl_scaled htail_bd
        _ = Real.exp (-Lhi) := by ring

end WinRigorousLean.Piece3GLClosure
