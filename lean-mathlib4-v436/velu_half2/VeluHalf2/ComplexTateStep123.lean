import DbSp2sClean.ThetaEllipticNet
import VeluHalf2.FormalTateS1
import VeluHalf2.FormalGroupJet
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Complex Tate Uniformization, Steps 1–3 of `thm:velu` (Unconditional over `ℂ`)

Proves Steps 1, 2, and 3 of Paper 25 Theorem 3.1 (`thm:velu`, `main.tex:397–453`) unconditionally
over `ℂ` for every `‖q‖ < 1`, `q₈^8 = q`, every odd prime `ℓ ≥ 3`, and every orthogonal integer
kernel matrix `M ∈ M₄(ℤ)` with `M Mᵀ = ℓ I₄`.
-/

namespace VeluHalf2.ComplexTateStep123

open Complex Real Matrix
open scoped Classical
open DbSp2sClean.EllipticNets
open DbSp2sClean.JacobiDerivative
open DbSp2sClean.ThetaEllipticNet
open DbSp2sClean.VeluDiscriminant
open VeluHalf2.FormalTateS1

/-! ## Local arithmetic parity helpers (keeping `omega` strictly linear) -/

private lemma int_sq_emod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rcases Int.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [ht, show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
  · rw [ht, show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega

private lemma int_odd_sq_emod_two (k : ℤ) : (2 * k + 1) ^ 2 % 2 = 1 := by
  rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]; omega

private lemma int_sq_sub_self_emod_two (x : ℤ) : (x ^ 2 - x) % 2 = 0 := by
  have := int_sq_emod_two x; omega

private lemma int_odd_sq_sub_self_emod_two (k : ℤ) : ((2 * k + 1) ^ 2 - (2 * k + 1)) % 2 = 0 :=
  int_sq_sub_self_emod_two (2 * k + 1)

private lemma int_even_sq_sub_one_emod_two (k : ℤ) : ((2 * k + 2) ^ 2 - 1) % 2 = 1 := by
  rw [show (2 * k + 2) ^ 2 - 1 = 2 * (2 * k ^ 2 + 4 * k + 1) + 1 by ring]; omega

private lemma int_odd_sq_sub_one_emod_two (k : ℤ) : ((2 * k + 3) ^ 2 - 1) % 2 = 0 := by
  rw [show (2 * k + 3) ^ 2 - 1 = 2 * (2 * k ^ 2 + 6 * k + 4) by ring]; omega

private lemma tri_succ_pos_of_ne (n : ℤ) (h0 : n ≠ 0) (hm1 : n ≠ -1) :
    (tri (n + 1)).toNat ≠ 0 := by
  have h2 := two_mul_tri (n + 1)
  have hpos : 0 < (n + 1) * n := by
    by_cases h : n < -1
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)
  have heq : (n + 1) * (n + 1 - 1) = (n + 1) * n := by ring
  rw [heq] at h2
  omega

private lemma prod_tsum_four (g : Fin 4 → ℤ → ℂ) (hgi : ∀ i, Summable (fun k => ‖g i k‖)) :
    let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
      { toFun := fun n => ((n 0, n 1), (n 2, n 3))
        invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
        left_inv := fun n => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p with | mk a b => cases a; cases b; rfl }
    (∏ i : Fin 4, ∑' k : ℤ, g i k) = ∑' n : Fin 4 → ℤ, ∏ i : Fin 4, g i (n i) := by
  intro e
  have h01 : (∑' k : ℤ, g 0 k) * (∑' k : ℤ, g 1 k) = ∑' p : ℤ × ℤ, g 0 p.1 * g 1 p.2 :=
    tsum_mul_tsum_of_summable_norm (hgi 0) (hgi 1)
  have h23 : (∑' k : ℤ, g 2 k) * (∑' k : ℤ, g 3 k) = ∑' p : ℤ × ℤ, g 2 p.1 * g 3 p.2 :=
    tsum_mul_tsum_of_summable_norm (hgi 2) (hgi 3)
  have h01n : Summable (fun p : ℤ × ℤ => ‖g 0 p.1 * g 1 p.2‖) :=
    ((hgi 0).mul_of_nonneg (hgi 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun p => by rw [norm_mul]
  have h23n : Summable (fun p : ℤ × ℤ => ‖g 2 p.1 * g 3 p.2‖) :=
    ((hgi 2).mul_of_nonneg (hgi 3) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun p => by rw [norm_mul]
  rw [Fin.prod_univ_four]
  calc (∑' k : ℤ, g 0 k) * (∑' k : ℤ, g 1 k) * (∑' k : ℤ, g 2 k) * (∑' k : ℤ, g 3 k)
      = ((∑' k : ℤ, g 0 k) * (∑' k : ℤ, g 1 k)) * ((∑' k : ℤ, g 2 k) * (∑' k : ℤ, g 3 k)) := by ring
    _ = (∑' p : ℤ × ℤ, g 0 p.1 * g 1 p.2) * (∑' p : ℤ × ℤ, g 2 p.1 * g 3 p.2) := by rw [h01, h23]
    _ = ∑' p : (ℤ × ℤ) × (ℤ × ℤ), (g 0 p.1.1 * g 1 p.1.2) * (g 2 p.2.1 * g 3 p.2.2) :=
        tsum_mul_tsum_of_summable_norm h01n h23n
    _ = ∑' n : Fin 4 → ℤ, (g 0 (n 0) * g 1 (n 1)) * (g 2 (n 2) * g 3 (n 3)) :=
        (e.tsum_eq (fun p => (g 0 p.1.1 * g 1 p.1.2) * (g 2 p.2.1 * g 3 p.2.2))).symm
    _ = ∑' n : Fin 4 → ℤ, ∏ i : Fin 4, g i (n i) :=
        tsum_congr fun n => by rw [Fin.prod_univ_four]; ring

/-! ## Section 1: Odd Theta Series, `thetaU`, and Jacobi Triple Product Link -/

/-- Exact odd theta series matching `main.tex:400` (`n(n+1)/2 = tri (n + 1)`):
`θ(z; q, q₈) = q₈ ∑' n : ℤ, (-1)^n q^{n(n+1)/2} exp(πi(2n+1)z)`. -/
noncomputable def oddThetaSeries (q q8 z : ℂ) : ℂ :=
  q8 * ∑' n : ℤ, altSign n * q ^ (tri (n + 1)).toNat *
    Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z)

/-- Exact link `θ(z; q, q₈) = q₈ e^{πiz} Θ(q e^{2πiz}; q)`. -/
theorem oddThetaSeries_eq_mul_thetaU_q {q : ℂ} (hq0 : q ≠ 0) (q8 z : ℂ) :
    oddThetaSeries q q8 z =
      q8 * Complex.exp (Real.pi * Complex.I * z) *
        thetaU (q * Complex.exp (2 * Real.pi * Complex.I * z)) q := by
  unfold oddThetaSeries thetaU
  rw [mul_assoc]
  refine congrArg (q8 * ·) ?_
  have hpull : Complex.exp (Real.pi * Complex.I * z) *
      (∑' n : ℤ, altSign n * q ^ (tri n).toNat *
        (q * Complex.exp (2 * Real.pi * Complex.I * z)) ^ n) =
      ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * z) *
        (altSign n * q ^ (tri n).toNat *
          (q * Complex.exp (2 * Real.pi * Complex.I * z)) ^ n) := tsum_mul_left.symm
  rw [hpull]
  refine tsum_congr fun n => ?_
  have ht : ((tri n).toNat : ℤ) + n = ((tri (n + 1)).toNat : ℤ) := by
    have h1 := tri_add_one n
    have hn1 : ((tri n).toNat : ℤ) = tri n := Int.toNat_of_nonneg (tri_nonneg n)
    have hn2 : ((tri (n + 1)).toNat : ℤ) = tri (n + 1) := Int.toNat_of_nonneg (tri_nonneg (n + 1))
    omega
  rw [mul_zpow]
  have hqpow : q ^ (tri n).toNat * q ^ n = q ^ (tri (n + 1)).toNat := by
    rw [← zpow_natCast q (tri n).toNat, ← zpow_add₀ hq0, ht, zpow_natCast]
  have hepow : Complex.exp (Real.pi * Complex.I * z) *
      (Complex.exp (2 * Real.pi * Complex.I * z)) ^ n =
      Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring
  calc altSign n * q ^ (tri (n + 1)).toNat *
        Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z)
      = altSign n * (q ^ (tri n).toNat * q ^ n) *
          (Complex.exp (Real.pi * Complex.I * z) * Complex.exp (2 * Real.pi * Complex.I * z) ^ n) := by
        rw [hqpow, hepow]
    _ = Complex.exp (Real.pi * Complex.I * z) *
          (altSign n * q ^ (tri n).toNat *
            (q ^ n * Complex.exp (2 * Real.pi * Complex.I * z) ^ n)) := by ring

/-- Exact link `θ(z; q, q₈) = -q₈ e^{-πiz} Θ(e^{2πiz}; q)` (`main.tex:495`). -/
theorem oddThetaSeries_eq_neg_mul_thetaU {q : ℂ} (hq0 : q ≠ 0) (q8 z : ℂ) :
    oddThetaSeries q q8 z =
      -q8 * Complex.exp (-(Real.pi * Complex.I * z)) *
        thetaU (Complex.exp (2 * Real.pi * Complex.I * z)) q := by
  rw [oddThetaSeries_eq_mul_thetaU_q hq0, thetaU_mul_q hq0 (Complex.exp_ne_zero _)]
  have hexp : Complex.exp (Real.pi * Complex.I * z) *
      (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹ =
      Complex.exp (-(Real.pi * Complex.I * z)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  calc q8 * Complex.exp (Real.pi * Complex.I * z) *
        (-(Complex.exp (2 * Real.pi * Complex.I * z))⁻¹ *
          thetaU (Complex.exp (2 * Real.pi * Complex.I * z)) q)
      = -q8 * (Complex.exp (Real.pi * Complex.I * z) *
          (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹) *
          thetaU (Complex.exp (2 * Real.pi * Complex.I * z)) q := by ring
    _ = -q8 * Complex.exp (-(Real.pi * Complex.I * z)) *
          thetaU (Complex.exp (2 * Real.pi * Complex.I * z)) q := by rw [hexp]

/-- Exact summability of `oddThetaSeries` for every `‖q‖ < 1` and `z ∈ ℂ`. -/
theorem summable_oddThetaSeries {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun n : ℤ =>
      altSign n * q ^ (tri (n + 1)).toNat *
        Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z)) := by
  by_cases hq0 : q = 0
  · subst hq0
    apply summable_of_ne_finset_zero (s := ({-1, 0} : Finset ℤ))
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [zero_pow (tri_succ_pos_of_ne n hn.2 hn.1)]
  have hU_ne : q * Complex.exp (2 * Real.pi * Complex.I * z) ≠ 0 :=
    mul_ne_zero hq0 (Complex.exp_ne_zero _)
  have h := (summable_thetaU hq hU_ne).mul_left (Complex.exp (Real.pi * Complex.I * z))
  refine h.congr fun n => ?_
  have ht : ((tri n).toNat : ℤ) + n = ((tri (n + 1)).toNat : ℤ) := by
    have h1 := tri_add_one n
    have hn1 : ((tri n).toNat : ℤ) = tri n := Int.toNat_of_nonneg (tri_nonneg n)
    have hn2 : ((tri (n + 1)).toNat : ℤ) = tri (n + 1) := Int.toNat_of_nonneg (tri_nonneg (n + 1))
    omega
  rw [mul_zpow]
  have hqpow : q ^ (tri n).toNat * q ^ n = q ^ (tri (n + 1)).toNat := by
    rw [← zpow_natCast q (tri n).toNat, ← zpow_add₀ hq0, ht, zpow_natCast]
  have hepow : Complex.exp (Real.pi * Complex.I * z) *
      (Complex.exp (2 * Real.pi * Complex.I * z)) ^ n =
      Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring
  calc Complex.exp (Real.pi * Complex.I * z) *
        (altSign n * q ^ (tri n).toNat * (q ^ n * Complex.exp (2 * Real.pi * Complex.I * z) ^ n))
      = altSign n * (q ^ (tri n).toNat * q ^ n) *
          (Complex.exp (Real.pi * Complex.I * z) * Complex.exp (2 * Real.pi * Complex.I * z) ^ n) := by ring
    _ = altSign n * q ^ (tri (n + 1)).toNat *
          Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z) := by rw [hqpow, hepow]

private lemma exists_sq_complex (q : ℂ) : ∃ p : ℂ, p ^ 2 = q := by
  by_cases hq0 : q = 0
  · exact ⟨0, by simp [hq0]⟩
  · refine ⟨Complex.exp (Complex.log q / 2), ?_⟩
    rw [sq, ← Complex.exp_add, show Complex.log q / 2 + Complex.log q / 2 = Complex.log q by ring,
      Complex.exp_log hq0]

private lemma multipliable_one_sub_mul_pow_succ {q c : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1 - c * q ^ (n + 1)) := by
  have hsum : Summable (fun n : ℕ => -(c * q ^ (n + 1))) := by
    refine Summable.of_norm ?_
    have hg : Summable (fun n : ℕ => (‖c‖ * ‖q‖) * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖c‖ * ‖q‖)
    refine hg.congr fun n => ?_
    rw [norm_neg, norm_mul, norm_pow, pow_succ]; ring
  have h := Complex.multipliable_one_add_of_summable hsum
  exact h.congr fun n => by ring

/-- **Exact Jacobi triple product identity linking `oddThetaSeries` to `theta1Prod`**:
`θ(z; q, q₈) = i · θ₁(z; q, q₈)` for every `‖q‖ < 1`, `q₈, z ∈ ℂ`! -/
theorem oddThetaSeries_eq_I_mul_theta1Prod {q q8 z : ℂ} (hq : ‖q‖ < 1) :
    oddThetaSeries q q8 z = Complex.I * theta1Prod q q8 z := by
  have hsin_eq : 2 * Complex.I * Complex.sin ((Real.pi : ℂ) * z) =
      Complex.exp (Real.pi * Complex.I * z) *
        (1 - (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹) := by
    have hexp_inv : Complex.exp (Real.pi * Complex.I * z) *
        (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹ =
        Complex.exp (-(Real.pi * Complex.I * z)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    rw [mul_sub, mul_one, hexp_inv, Complex.sin]
    rw [show -((Real.pi : ℂ) * z) * Complex.I = -(Real.pi * Complex.I * z) by ring,
        show (Real.pi : ℂ) * z * Complex.I = Real.pi * Complex.I * z by ring]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    calc 2 * Complex.I *
          ((Complex.exp (-(Real.pi * Complex.I * z)) - Complex.exp (Real.pi * Complex.I * z)) *
            Complex.I / 2)
        = (Complex.I * Complex.I) *
            (Complex.exp (-(Real.pi * Complex.I * z)) - Complex.exp (Real.pi * Complex.I * z)) := by
          ring
      _ = Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-(Real.pi * Complex.I * z)) := by
          rw [Complex.I_mul_I]; ring
  by_cases hq0 : q = 0
  · subst hq0
    unfold oddThetaSeries theta1Prod
    have hprod : (∏' n : ℕ, (1 - (0 : ℂ) ^ (n + 1)) *
        ((1 - Complex.exp (2 * Real.pi * Complex.I * z) * (0 : ℂ) ^ (n + 1)) *
         (1 - Complex.exp (-2 * Real.pi * Complex.I * z) * (0 : ℂ) ^ (n + 1)))) = 1 := by
      have h1 : ∀ n : ℕ, (1 - (0 : ℂ) ^ (n + 1)) *
          ((1 - Complex.exp (2 * Real.pi * Complex.I * z) * (0 : ℂ) ^ (n + 1)) *
           (1 - Complex.exp (-2 * Real.pi * Complex.I * z) * (0 : ℂ) ^ (n + 1))) = 1 := by
        intro n; simp [zero_pow (Nat.succ_ne_zero n)]
      simp_rw [h1, tprod_one]
    have hsum : (∑' n : ℤ, altSign n * (0 : ℂ) ^ (tri (n + 1)).toNat *
        Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z)) =
        Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-(Real.pi * Complex.I * z)) := by
      let f : ℤ → ℂ := fun n => altSign n * (0 : ℂ) ^ (tri (n + 1)).toNat *
        Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z)
      have hf_sum : Summable f := summable_oddThetaSeries (q := 0) (by simp) z
      have hsplit : ∑' n : ℤ, f n = f 0 + ∑' n : ℤ, if n = 0 then 0 else f n :=
        hf_sum.tsum_eq_add_tsum_ite 0
      change ∑' n : ℤ, f n = _
      rw [hsplit]
      have htail : (∑' n : ℤ, if n = 0 then 0 else f n) = f (-1) := by
        rw [tsum_eq_single (-1 : ℤ)]
        · simp
        · intro n hn
          by_cases h0 : n = 0
          · simp [h0]
          · simp [h0, f, zero_pow (tri_succ_pos_of_ne n h0 hn)]
      rw [htail]
      simp only [f, altSign, tri, Int.cast_zero, Int.cast_neg, Int.cast_one,
        zpow_zero, _root_.zpow_neg_one, one_mul, mul_zero, zero_add]
      have h0e : (Real.pi : ℂ) * Complex.I * (2 * 0 + 1) * z = Real.pi * Complex.I * z := by ring
      have hm1e : (Real.pi : ℂ) * Complex.I * (2 * -1 + 1) * z = -(Real.pi * Complex.I * z) := by ring
      simp only [show (0 + 1) * (0 + 1 - 1) / 2 = (0 : ℤ) by norm_num,
        show (-1 + 1) * (-1 + 1 - 1) / 2 = (0 : ℤ) by norm_num,
        Int.toNat_zero, pow_zero, mul_one, h0e, hm1e]
      norm_num; ring
    rw [hprod, mul_one, hsum]
    have hsub : Complex.exp (Real.pi * Complex.I * z) - Complex.exp (-(Real.pi * Complex.I * z)) =
        2 * Complex.I * Complex.sin ((Real.pi : ℂ) * z) := by
      rw [hsin_eq, mul_sub, mul_one, ← Complex.exp_neg, ← Complex.exp_add]; congr 2; ring
    rw [hsub]; ring
  obtain ⟨p, hp⟩ := exists_sq_complex q
  have hp_norm : ‖p‖ < 1 := by
    by_contra hge; push Not at hge
    have : 1 ≤ ‖q‖ := by rw [← hp, norm_pow]; exact one_le_pow₀ hge
    linarith
  have hp0 : p ≠ 0 := fun h => hq0 (by rw [← hp, h]; ring)
  set u : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  set w : ℂ := -(u * p)
  have hw0 : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hu0 hp0)
  have hjtp := jacobi_triple_product (q := p) (w := w) hp_norm hw0
  have hrhs : (∑' m : ℤ, w ^ m * p ^ (m.natAbs ^ 2)) =
      ∑' m : ℤ, altSign m * q ^ (tri (m + 1)).toNat * u ^ m := by
    refine tsum_congr fun m => ?_
    have hexp : ((m.natAbs ^ 2 : ℕ) : ℤ) + m = 2 * ((tri (m + 1)).toNat : ℤ) := by
      have hsq : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by
        rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
      have h1 := two_mul_tri (m + 1)
      have hnn : ((tri (m + 1)).toNat : ℤ) = tri (m + 1) := Int.toNat_of_nonneg (tri_nonneg _)
      rw [hsq, hnn]; linarith [show (m + 1) * (m + 1 - 1) = m ^ 2 + m by ring]
    have hpq : p ^ m * p ^ (m.natAbs ^ 2) = q ^ (tri (m + 1)).toNat := by
      rw [← zpow_natCast p (m.natAbs ^ 2), ← zpow_add₀ hp0, add_comm, hexp,
        _root_.zpow_mul, zpow_ofNat, hp, zpow_natCast]
    have hw_eq : w ^ m = altSign m * u ^ m * p ^ m := by
      dsimp [w, altSign]
      rw [show -(u * p) = (-1 : ℂ) * u * p by ring, mul_zpow, mul_zpow]
    rw [hw_eq]
    calc altSign m * u ^ m * p ^ m * p ^ (m.natAbs ^ 2)
        = altSign m * (p ^ m * p ^ (m.natAbs ^ 2)) * u ^ m := by ring
      _ = altSign m * q ^ (tri (m + 1)).toNat * u ^ m := by rw [hpq]
  have hlhs : (∏' k : ℕ, (1 - p ^ (2 * (k + 1))) * (1 + w * p ^ (2 * k + 1)) *
        (1 + w⁻¹ * p ^ (2 * k + 1))) =
      (1 - u⁻¹) * ∏' k : ℕ, (1 - q ^ (k + 1)) * ((1 - u * q ^ (k + 1)) * (1 - u⁻¹ * q ^ (k + 1))) := by
    have hm_a : Multipliable (fun k : ℕ => 1 - q ^ (k + 1)) :=
      (multipliable_one_sub_mul_pow_succ (c := 1) hq).congr fun k => by ring
    have hm_b : Multipliable (fun k : ℕ => 1 - u * q ^ (k + 1)) :=
      multipliable_one_sub_mul_pow_succ hq
    have hm_c : Multipliable (fun k : ℕ => 1 - u⁻¹ * q ^ (k + 1)) :=
      multipliable_one_sub_mul_pow_succ hq
    have hm_c0 : Multipliable (fun k : ℕ => 1 - u⁻¹ * q ^ k) := by
      have hs : Summable (fun k : ℕ => ‖-(u⁻¹ * q ^ k)‖) := by
        have hgeom : Summable (fun k : ℕ => ‖u⁻¹‖ * ‖q‖ ^ k) :=
          (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖u⁻¹‖
        exact hgeom.congr fun k => by rw [norm_neg, norm_mul, norm_pow]
      exact (multipliable_one_add_of_summable hs).congr fun k => by ring
    have hm_ab : Multipliable (fun k : ℕ => (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) :=
      hm_a.mul hm_b
    have hsplit1 : ∀ k : ℕ,
        (1 - p ^ (2 * (k + 1))) * (1 + w * p ^ (2 * k + 1)) *
          (1 + w⁻¹ * p ^ (2 * k + 1)) =
        ((1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) * (1 - u⁻¹ * q ^ k) := by
      intro k
      have h1 : p ^ (2 * (k + 1)) = q ^ (k + 1) := by rw [pow_mul, hp]
      have h2 : w * p ^ (2 * k + 1) = -(u * q ^ (k + 1)) := by
        dsimp [w]
        have hp_sq : p * p ^ (2 * k + 1) = q ^ (k + 1) := by
          rw [← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, hp]
        calc -(u * p) * p ^ (2 * k + 1) = -(u * (p * p ^ (2 * k + 1))) := by ring
          _ = -(u * q ^ (k + 1)) := by rw [hp_sq]
      have h3 : w⁻¹ * p ^ (2 * k + 1) = -(u⁻¹ * q ^ k) := by
        dsimp [w]
        have hwinv : (-(u * p))⁻¹ = -(u⁻¹ * p⁻¹) := by field_simp [hu0, hp0]
        rw [hwinv, pow_succ, show p ^ (2 * k) = q ^ k by rw [pow_mul, hp]]
        field_simp [hp0]
      rw [h1, h2, h3]; ring
    have hstep1 :
        (∏' k : ℕ, (1 - p ^ (2 * (k + 1))) * (1 + w * p ^ (2 * k + 1)) *
          (1 + w⁻¹ * p ^ (2 * k + 1))) =
        (∏' k : ℕ, (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) *
        (∏' k : ℕ, (1 - u⁻¹ * q ^ k)) := by
      rw [tprod_congr hsplit1, hm_ab.tprod_mul hm_c0]
    have hstep2 : (∏' k : ℕ, (1 - u⁻¹ * q ^ k)) =
        (1 - u⁻¹) * ∏' k : ℕ, (1 - u⁻¹ * q ^ (k + 1)) := by
      have := tprod_eq_zero_mul' (f := fun k : ℕ => 1 - u⁻¹ * q ^ k) hm_c
      simpa only [pow_zero, mul_one] using this
    have hstep3 :
        (∏' k : ℕ, (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) *
        (∏' k : ℕ, (1 - u⁻¹ * q ^ (k + 1))) =
        ∏' k : ℕ, (1 - q ^ (k + 1)) * ((1 - u * q ^ (k + 1)) * (1 - u⁻¹ * q ^ (k + 1))) := by
      rw [← hm_ab.tprod_mul hm_c]
      exact tprod_congr fun k => by ring
    rw [hstep1, hstep2, ← mul_assoc, mul_comm _ (1 - u⁻¹), mul_assoc, hstep3]
  rw [hlhs, hrhs] at hjtp
  unfold oddThetaSeries theta1Prod
  have hodd_eq : (∑' n : ℤ, altSign n * q ^ (tri (n + 1)).toNat *
        Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z)) =
      Complex.exp (Real.pi * Complex.I * z) *
        ∑' m : ℤ, altSign m * q ^ (tri (m + 1)).toNat * u ^ m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have he : Complex.exp (Real.pi * Complex.I * z) * u ^ m =
        Complex.exp (Real.pi * Complex.I * (2 * (m : ℂ) + 1) * z) := by
      dsimp [u]; rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring
    calc altSign m * q ^ (tri (m + 1)).toNat *
          Complex.exp (Real.pi * Complex.I * (2 * (m : ℂ) + 1) * z)
        = altSign m * q ^ (tri (m + 1)).toNat * (Complex.exp (Real.pi * Complex.I * z) * u ^ m) := by
          rw [he]
      _ = Complex.exp (Real.pi * Complex.I * z) *
            (altSign m * q ^ (tri (m + 1)).toNat * u ^ m) := by ring
  rw [hodd_eq, ← hjtp]
  have hneg_u : Complex.exp (-2 * Real.pi * Complex.I * z) = u⁻¹ := by
    dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring
  have hprod_eq : (∏' k : ℕ, (1 - q ^ (k + 1)) *
        ((1 - u * q ^ (k + 1)) * (1 - Complex.exp (-2 * Real.pi * Complex.I * z) * q ^ (k + 1)))) =
      ∏' k : ℕ, (1 - q ^ (k + 1)) * ((1 - u * q ^ (k + 1)) * (1 - u⁻¹ * q ^ (k + 1))) :=
    tprod_congr fun k => by rw [hneg_u]
  rw [hprod_eq]
  set P := ∏' k : ℕ, (1 - q ^ (k + 1)) * ((1 - u * q ^ (k + 1)) * (1 - u⁻¹ * q ^ (k + 1)))
  calc q8 * (Complex.exp (Real.pi * Complex.I * z) * ((1 - u⁻¹) * P))
      = q8 * (Complex.exp (Real.pi * Complex.I * z) * (1 - u⁻¹)) * P := by ring
    _ = q8 * (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * z)) * P := by rw [← hsin_eq]
    _ = Complex.I * (2 * q8 * Complex.sin ((Real.pi : ℂ) * z) * P) := by ring

/-- **Exact factorization `θ(z; q, q₈) = i · θ₁'(0; q, q₈) · σ(z; q)`**. -/
theorem oddThetaSeries_eq_deriv_mul_sigmaNormProd {q q8 z : ℂ} (hq : ‖q‖ < 1) :
    oddThetaSeries q q8 z =
      Complex.I * deriv (theta1Prod q q8) 0 * sigmaNormProd q z := by
  have hball : q ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  rw [oddThetaSeries_eq_I_mul_theta1Prod hq, theta1Prod_eq_deriv_mul_sigmaNormProd hball]
  ring

/-- `σ(z; q)` in terms of `Theta(U; q)` (`main.tex:495`). -/
theorem sigmaNormProd_eq_thetaU {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    sigmaNormProd q z =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.exp (-(Real.pi * Complex.I * z)) *
        thetaU (Complex.exp (2 * Real.pi * Complex.I * z)) q /
        jacobiDerivSeries q := by
  have hball : q ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  have h1 := oddThetaSeries_eq_neg_mul_thetaU hq0 (1 : ℂ) z
  have h2 := oddThetaSeries_eq_deriv_mul_sigmaNormProd (q8 := 1) (z := z) hq
  rw [deriv_theta1Prod_zero hball] at h2
  have heq := h2.symm.trans h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hJ : jacobiDerivSeries q ≠ 0 := by
    rw [jacobiTripleProductDeriv_proved q hball]
    exact pow_ne_zero 3 (eulerPhi_ne_zero hq)
  have hden : Complex.I * (2 * (Real.pi : ℂ) * 1 * jacobiDerivSeries q) ≠ 0 := by
    simp [hI, hpi, hJ]
  have hsol : sigmaNormProd q z =
      (-1 * Complex.exp (-(Real.pi * Complex.I * z)) *
        thetaU (Complex.exp (2 * Real.pi * Complex.I * z)) q) /
      (Complex.I * (2 * (Real.pi : ℂ) * 1 * jacobiDerivSeries q)) :=
    (eq_div_iff hden).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using heq)
  rw [hsol]; field_simp [hI, hpi, hJ]

/-- `deriv (theta1Prod q q8) 0 ≠ 0` whenever `‖q‖ < 1` and `q8 ≠ 0`. -/
theorem deriv_theta1Prod_zero_ne_zero {q q8 : ℂ} (hq : ‖q‖ < 1) (hq8 : q8 ≠ 0) :
    deriv (theta1Prod q q8) 0 ≠ 0 := by
  have hball : q ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  rw [deriv_theta1Prod_zero hball, jacobiTripleProductDeriv_proved q hball]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) hq8)
    (pow_ne_zero 3 (eulerPhi_ne_zero hq))

/-! ## Section 2: Step 1 + Step 2 (Maximal Isotropic Character Sum & Parity Sign `ε(M)`) -/

/-- If `M ∈ M₄(ℤ)` satisfies `M * Mᵀ = ℓ • 1` (`ℓ > 0`), then `Mᵀ * M = ℓ • 1`. -/
theorem transpose_mul_self_eq_smul {ℓ : ℕ} (hℓ : 0 < ℓ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMMT : M * Mᵀ = (ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    Mᵀ * M = (ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  let Mq : Matrix (Fin 4) (Fin 4) ℚ := M.map (Int.castRingHom ℚ)
  have hmap : Mq * Mqᵀ = (ℓ : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j
    have hij := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℤ => (N i j : ℚ)) hMMT
    simpa [Mq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  have h1 : Mq * ((ℓ : ℚ)⁻¹ • Mqᵀ) = 1 := by
    rw [Matrix.mul_smul, hmap, smul_smul, inv_mul_cancel₀ hℓq, one_smul]
  have h2 : ((ℓ : ℚ)⁻¹ • Mqᵀ) * Mq = 1 := by
    have hdet : IsUnit Mq.det := isUnit_iff_exists_inv.mpr
      ⟨((ℓ : ℚ)⁻¹ • Mqᵀ).det, by rw [← Matrix.det_mul, h1, Matrix.det_one]⟩
    have hBeq : (ℓ : ℚ)⁻¹ • Mqᵀ = Mq⁻¹ := by
      calc (ℓ : ℚ)⁻¹ • Mqᵀ = (Mq⁻¹ * Mq) * ((ℓ : ℚ)⁻¹ • Mqᵀ) := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = Mq⁻¹ * (Mq * ((ℓ : ℚ)⁻¹ • Mqᵀ)) := Matrix.mul_assoc _ _ _
        _ = Mq⁻¹ := by rw [h1, Matrix.mul_one]
    rw [hBeq, Matrix.nonsing_inv_mul _ hdet]
  have h3 : Mqᵀ * Mq = (ℓ : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    rw [Matrix.smul_mul] at h2
    have := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℚ => (ℓ : ℚ) • N) h2
    simpa [smul_smul, mul_inv_cancel₀ hℓq] using this
  ext i j
  have hij := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℚ => N i j) h3
  have : ((Mᵀ * M) i j : ℚ) = (((ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) i j : ℚ) := by
    simpa [Mq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  exact_mod_cast this

/-- The lattice `Λ_V = Mᵀ(ℤ⁴)`. -/
def LambdaV (M : Matrix (Fin 4) (Fin 4) ℤ) : Set (Fin 4 → ℤ) :=
  {x | ∃ m : Fin 4 → ℤ, x = Mᵀ.mulVec m}

/-- The isotropic subspace `V = im(Mᵀ mod ℓ) ⊆ (ZMod ℓ)⁴`. -/
def VSubgroup (M : Matrix (Fin 4) (Fin 4) ℤ) (ℓ : ℕ) [NeZero ℓ] : Finset (Fin 4 → ZMod ℓ) :=
  Finset.univ.image (fun u : Fin 4 → ZMod ℓ => (Mᵀ.map (Int.castRingHom (ZMod ℓ))).mulVec u)

/-- Exact duality: `ℓ ∣ M x` iff `x ∈ Mᵀ(ℤ⁴)`. -/
theorem dvd_mulVec_iff_mem_LambdaV {ℓ : ℕ} (hℓ : 0 < ℓ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMMT : M * Mᵀ = (ℓ : ℤ) • 1) (x : Fin 4 → ℤ) :
    (∀ j : Fin 4, (ℓ : ℤ) ∣ M.mulVec x j) ↔ x ∈ LambdaV M := by
  have hMTM := transpose_mul_self_eq_smul hℓ M hMMT
  constructor
  · intro hdvd
    choose m hm using hdvd
    refine ⟨m, ?_⟩
    have hMx : M.mulVec x = (ℓ : ℤ) • m := funext hm
    have h1 : Mᵀ.mulVec (M.mulVec x) = (ℓ : ℤ) • x := by
      rw [Matrix.mulVec_mulVec, hMTM, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMx, Matrix.mulVec_smul] at h1
    ext i
    have hi := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (by exact_mod_cast hℓ.ne' : (ℓ : ℤ) ≠ 0) hi.symm
  · rintro ⟨m, rfl⟩ j
    refine ⟨m j, ?_⟩
    have h1 : M.mulVec (Mᵀ.mulVec m) = (ℓ : ℤ) • m := by
      rw [Matrix.mulVec_mulVec, hMMT, Matrix.smul_mulVec, Matrix.one_mulVec]
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun h1 j

/-- For prime `ℓ` and `M * Mᵀ = ℓ • 1`, `VSubgroup M ℓ` has exact cardinality `ℓ²`. -/
theorem card_VSubgroup_eq_sq {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hMMT : M * Mᵀ = (ℓ : ℤ) • 1) :
    (VSubgroup M ℓ).card = ℓ ^ 2 := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  set Mbar : Matrix (Fin 4) (Fin 4) (ZMod ℓ) := M.map (Int.castRingHom (ZMod ℓ))
  have hMbarT : Mbarᵀ = Mᵀ.map (Int.castRingHom (ZMod ℓ)) := by ext i j; simp [Mbar]
  have hker_eq : LinearMap.ker Mbar.mulVecLin = LinearMap.range Mbarᵀ.mulVecLin := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hw
      let x : Fin 4 → ℤ := fun i => ((w i).val : ℤ)
      have hdvd : ∀ j : Fin 4, (ℓ : ℤ) ∣ M.mulVec x j := by
        intro j
        have hcast : ((M.mulVec x j : ℤ) : ZMod ℓ) = 0 := by
          have := congrFun hw j
          simpa [Mbar, x, Matrix.mulVec, dotProduct] using this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
      obtain ⟨m, hm⟩ := (dvd_mulVec_iff_mem_LambdaV hℓ M hMMT x).mp hdvd
      refine ⟨fun j => (m j : ZMod ℓ), ?_⟩
      ext i
      have hi := congrFun hm i
      have hci : ((x i : ℤ) : ZMod ℓ) = w i := by simp [x]
      rw [← hci, hi]
      simp [Mbar, Matrix.mulVec, dotProduct]
    · rintro ⟨u, rfl⟩
      rw [Matrix.mulVec_mulVec]
      have h0 : Mbar * Mbarᵀ = 0 := by
        ext i j
        have hij := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℤ => ((N i j : ℤ) : ZMod ℓ)) hMMT
        simpa [Mbar, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          ZMod.natCast_self] using hij
      simp [h0]
  have hrk_eq : Module.finrank (ZMod ℓ) (LinearMap.ker Mbar.mulVecLin) =
      Module.finrank (ZMod ℓ) (LinearMap.range Mbar.mulVecLin) := by
    rw [hker_eq]
    change Mbarᵀ.rank = Mbar.rank
    exact Matrix.rank_transpose Mbar
  have hrk_null := LinearMap.finrank_range_add_finrank_ker Mbar.mulVecLin
  have hdim4 : Module.finrank (ZMod ℓ) (Fin 4 → ZMod ℓ) = 4 := by simp
  have hdimV : Module.finrank (ZMod ℓ) (LinearMap.range Mbarᵀ.mulVecLin) = 2 := by
    rw [← hker_eq]; omega
  have hcard_range : Fintype.card (LinearMap.range Mbarᵀ.mulVecLin) = ℓ ^ 2 := by
    have := Module.card_eq_pow_finrank (K := ZMod ℓ) (V := LinearMap.range Mbarᵀ.mulVecLin)
    simpa [ZMod.card, hdimV] using this
  have hset : ∀ w : Fin 4 → ZMod ℓ,
      w ∈ VSubgroup M ℓ ↔ w ∈ LinearMap.range Mbarᵀ.mulVecLin := fun w => by
    simp [VSubgroup, hMbarT, LinearMap.mem_range, Matrix.mulVecLin_apply]
  have hsub : (VSubgroup M ℓ).card = Fintype.card (LinearMap.range Mbarᵀ.mulVecLin) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, (hset x.1).mp x.2⟩
        invFun := fun y => ⟨y.1, (hset y.1).mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hsub, hcard_range]

/-- **Character orthogonality on `VSubgroup M ℓ`**. -/
theorem char_sum_VSubgroup {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hMMT : M * Mᵀ = (ℓ : ℤ) • 1) (x : Fin 4 → ℤ) :
    (∑ w ∈ VSubgroup M ℓ,
        Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin 4, (x i : ℂ) * ((w i).val : ℂ)) / (ℓ : ℂ))) =
      if x ∈ LambdaV M then ((ℓ : ℂ) ^ 2) else 0 := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  let χ : (Fin 4 → ZMod ℓ) → ℂ := fun w =>
    Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin 4, (x i : ℂ) * ((w i).val : ℂ)) / (ℓ : ℂ))
  have hχ_add : ∀ w₁ w₂ : Fin 4 → ZMod ℓ, χ (w₁ + w₂) = χ w₁ * χ w₂ := by
    intro w₁ w₂
    dsimp [χ]; rw [← Complex.exp_add]
    have hdiff : ∀ i : Fin 4, ∃ q : ℤ, ((w₁ i + w₂ i).val : ℤ) =
        ((w₁ i).val : ℤ) + ((w₂ i).val : ℤ) + (ℓ : ℤ) * q := by
      intro i
      have hd : (ℓ : ℤ) ∣ (((w₁ i + w₂ i).val : ℤ) - (((w₁ i).val : ℤ) + ((w₂ i).val : ℤ))) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; simp
      obtain ⟨q, hq⟩ := hd; exact ⟨q, by linarith⟩
    choose q hq using hdiff
    have hsum : (∑ i : Fin 4, (x i : ℂ) * ((w₁ i + w₂ i).val : ℂ)) =
        (∑ i : Fin 4, (x i : ℂ) * ((w₁ i).val : ℂ)) +
        (∑ i : Fin 4, (x i : ℂ) * ((w₂ i).val : ℂ)) +
        (ℓ : ℂ) * (∑ i : Fin 4, (x i : ℂ) * (q i : ℂ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hqi : ((w₁ i + w₂ i).val : ℂ) = ((w₁ i).val : ℂ) + ((w₂ i).val : ℂ) + (ℓ : ℂ) * (q i : ℂ) := by
        exact_mod_cast hq i
      rw [hqi]; ring
    have hexp_eq : 2 * Real.pi * Complex.I *
        (∑ i : Fin 4, (x i : ℂ) * ((w₁ i + w₂ i).val : ℂ)) / (ℓ : ℂ) =
        (2 * Real.pi * Complex.I * (∑ i : Fin 4, (x i : ℂ) * ((w₁ i).val : ℂ)) / (ℓ : ℂ) +
         2 * Real.pi * Complex.I * (∑ i : Fin 4, (x i : ℂ) * ((w₂ i).val : ℂ)) / (ℓ : ℂ)) +
        ((∑ i : Fin 4, x i * q i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hsum]; push_cast; field_simp [hℓc]
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hV_add : ∀ w₀ ∈ VSubgroup M ℓ, ∀ w ∈ VSubgroup M ℓ, w₀ + w ∈ VSubgroup M ℓ := by
    intro w₀ hw₀ w hw
    simp only [VSubgroup, Finset.mem_image, Finset.mem_univ, true_and] at hw₀ hw ⊢
    obtain ⟨u₀, rfl⟩ := hw₀; obtain ⟨u, rfl⟩ := hw
    exact ⟨u₀ + u, by rw [Matrix.mulVec_add]⟩
  by_cases hmem : x ∈ LambdaV M
  · rw [ite_eq_left hmem]
    have hall : ∀ w ∈ VSubgroup M ℓ, χ w = 1 := by
      intro w hw
      simp only [VSubgroup, Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨u, rfl⟩ := hw; obtain ⟨m, rfl⟩ := hmem
      have h0M : M.map (Int.castRingHom (ZMod ℓ)) * Mᵀ.map (Int.castRingHom (ZMod ℓ)) = 0 := by
        ext i j
        have hij := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℤ => ((N i j : ℤ) : ZMod ℓ)) hMMT
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          ZMod.natCast_self] using hij
      have hdvd : (ℓ : ℤ) ∣ ∑ i : Fin 4, (Mᵀ.mulVec m i) *
          (((Mᵀ.map (Int.castRingHom (ZMod ℓ))).mulVec u i).val : ℤ) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        have hdot : (∑ i : Fin 4, ((Mᵀ.mulVec m i : ℤ) : ZMod ℓ) *
            ((Mᵀ.map (Int.castRingHom (ZMod ℓ))).mulVec u i)) =
            dotProduct (vecMul (fun j => (m j : ZMod ℓ)) (M.map (Int.castRingHom (ZMod ℓ))))
                       ((Mᵀ.map (Int.castRingHom (ZMod ℓ))).mulVec u) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp [Matrix.mulVec, vecMul, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h0M, Matrix.vecMul_zero,
          zero_dotProduct]
      obtain ⟨k, hk⟩ := hdvd
      dsimp [χ]
      have hkc : (∑ i : Fin 4, ((Mᵀ.mulVec m i : ℤ) : ℂ) *
          (((Mᵀ.map (Int.castRingHom (ZMod ℓ))).mulVec u i).val : ℂ)) = (ℓ : ℂ) * (k : ℂ) := by
        exact_mod_cast hk
      change Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin 4, ((Mᵀ.mulVec m i : ℤ) : ℂ) *
          (((Mᵀ.map (Int.castRingHom (ZMod ℓ))).mulVec u i).val : ℂ)) / (ℓ : ℂ)) = 1
      rw [hkc, show 2 * Real.pi * Complex.I * ((ℓ : ℂ) * (k : ℂ)) / (ℓ : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hℓc]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    calc ∑ w ∈ VSubgroup M ℓ, χ w = ∑ _w ∈ VSubgroup M ℓ, (1 : ℂ) := Finset.sum_congr rfl hall
      _ = ((VSubgroup M ℓ).card : ℂ) := by simp
      _ = (ℓ : ℂ) ^ 2 := by rw [card_VSubgroup_eq_sq M hMMT]; push_cast; rfl
  · rw [ite_eq_right hmem]
    have hnotall : ¬ ∀ j : Fin 4, (ℓ : ℤ) ∣ M.mulVec x j :=
      fun h => hmem ((dvd_mulVec_iff_mem_LambdaV hℓ M hMMT x).mp h)
    push Not at hnotall
    obtain ⟨j, hj⟩ := hnotall
    let w₀ : Fin 4 → ZMod ℓ := (Mᵀ.map (Int.castRingHom (ZMod ℓ))).mulVec (Pi.single j 1)
    have hw₀ : w₀ ∈ VSubgroup M ℓ := by
      simp only [VSubgroup, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨Pi.single j 1, rfl⟩
    have hχ_ne : χ w₀ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hval : (∑ i : Fin 4, (x i : ℂ) * ((w₀ i).val : ℂ)) = (ℓ : ℂ) * (k : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * (∑ i : Fin 4, (x i : ℂ) * ((w₀ i).val : ℂ)) =
            (2 * Real.pi * Complex.I) * ((ℓ : ℂ) * (k : ℂ)) := by
          have hdiv := (div_eq_iff hℓc).mp hk
          linear_combination hdiv
        exact mul_left_cancel₀ h2piI hmul
      have hint : ∑ i : Fin 4, x i * ((w₀ i).val : ℤ) = (ℓ : ℤ) * k := by exact_mod_cast hval
      have hmod : ((M.mulVec x j : ℤ) : ZMod ℓ) = 0 := by
        have hzero : ((∑ i : Fin 4, x i * ((w₀ i).val : ℤ) : ℤ) : ZMod ℓ) = 0 := by
          rw [hint]; simp
        have hsum_eq : ((∑ i : Fin 4, x i * ((w₀ i).val : ℤ) : ℤ) : ZMod ℓ) =
            ((M.mulVec x j : ℤ) : ZMod ℓ) := by
          simp [w₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        rwa [← hsum_eq]
      exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod)
    have hshift : χ w₀ * ∑ w ∈ VSubgroup M ℓ, χ w = ∑ w ∈ VSubgroup M ℓ, χ w := by
      rw [Finset.mul_sum]
      calc ∑ w ∈ VSubgroup M ℓ, χ w₀ * χ w
          = ∑ w ∈ VSubgroup M ℓ, χ (w₀ + w) := Finset.sum_congr rfl fun w _ => (hχ_add w₀ w).symm
        _ = ∑ w ∈ VSubgroup M ℓ, χ w := by
            refine Finset.sum_bij (fun w _ => w₀ + w)
              (fun w hw => hV_add w₀ hw₀ w hw)
              (fun w₁ _ w₂ _ h => add_left_cancel h)
              (fun w hw => ⟨(-w₀) + w, ?_, by abel⟩)
              (fun _ _ => rfl)
            simp only [VSubgroup, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
            obtain ⟨u, rfl⟩ := hw
            exact ⟨-Pi.single j 1 + u, by dsimp [w₀]; rw [Matrix.mulVec_add, Matrix.mulVec_neg]⟩
    have : (χ w₀ - 1) * ∑ w ∈ VSubgroup M ℓ, χ w = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hχ_ne)

/-- Parity sign `ε(M) = (-1)^{(1ᵀ M 1 - 4)/2} ∈ {±1}` (`main.tex:416`). -/
noncomputable def epsM (M : Matrix (Fin 4) (Fin 4) ℤ) : ℂ :=
  altSign (((∑ j : Fin 4, ∑ i : Fin 4, M j i) - 4) / 2)

lemma row_col_sum_odd {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ_pos : 0 < ℓ)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hMMT : M * Mᵀ = (ℓ : ℤ) • 1) :
    (∀ j : Fin 4, (∑ i : Fin 4, M j i) % 2 = 1) ∧
    (∀ i : Fin 4, (∑ j : Fin 4, M j i) % 2 = 1) := by
  have hMTM := transpose_mul_self_eq_smul hℓ_pos M hMMT
  have hsum_mod : ∀ f : Fin 4 → ℤ, (∑ i : Fin 4, f i ^ 2) % 2 = (∑ i : Fin 4, f i) % 2 := by
    intro f
    have hd : (2 : ℤ) ∣ ∑ i : Fin 4, (f i ^ 2 - f i) :=
      Finset.dvd_sum fun i _ => by have := int_sq_sub_self_emod_two (f i); omega
    rw [Finset.sum_sub_distrib] at hd; omega
  obtain ⟨k, hk⟩ := hℓ_odd
  have hℓ_mod : (ℓ : ℤ) % 2 = 1 := by
    have : (ℓ : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    omega
  constructor
  · intro j
    have hdiag := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℤ => N j j) hMMT
    have hsq : ∑ i : Fin 4, M j i ^ 2 = (ℓ : ℤ) := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hdiag
    have := hsum_mod (fun i => M j i)
    rw [hsq, hℓ_mod] at this; exact this.symm
  · intro i
    have hdiag := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℤ => N i i) hMTM
    have hsq : ∑ j : Fin 4, M j i ^ 2 = (ℓ : ℤ) := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hdiag
    have := hsum_mod (fun j => M j i)
    rw [hsq, hℓ_mod] at this; exact this.symm

/-- **Steps 1 & 2 of `thm:velu` (`main.tex:404–419`)**, unconditional over `ℂ`. -/
theorem step1_step2_theta_factorization {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ_odd : Odd ℓ)
    {q q8 : ℂ} (hq : ‖q‖ < 1) (hq8 : q8 ^ 8 = q)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hMMT : M * Mᵀ = (ℓ : ℤ) • 1)
    (z : Fin 4 → ℂ) :
    ∑ w ∈ VSubgroup M ℓ, ∏ i : Fin 4, oddThetaSeries q q8 (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) =
      epsM M * (ℓ : ℂ) ^ 2 *
        ∏ j : Fin 4, oddThetaSeries (q ^ ℓ) (q8 ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i) := by
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  have ⟨hrow_odd, hcol_odd⟩ := row_col_sum_odd hℓ_odd hℓ_pos M hMMT
  let fTerm : (Fin 4 → ℤ) → ℂ := fun n =>
    altSign (∑ i : Fin 4, n i) * q ^ (∑ i : Fin 4, (tri (n i + 1)).toNat) *
      Complex.exp (Real.pi * Complex.I * ∑ i : Fin 4, (2 * (n i : ℂ) + 1) * z i)
  have hf_rew : ∀ (y : Fin 4 → ℂ) (n : Fin 4 → ℤ),
      (∏ i : Fin 4, altSign (n i) * q ^ (tri (n i + 1)).toNat *
          Complex.exp (Real.pi * Complex.I * (2 * (n i : ℂ) + 1) * y i)) =
      altSign (∑ i : Fin 4, n i) * q ^ (∑ i : Fin 4, (tri (n i + 1)).toNat) *
        Complex.exp (Real.pi * Complex.I * ∑ i : Fin 4, (2 * (n i : ℂ) + 1) * y i) := by
    intro y n
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hs : ∏ i : Fin 4, altSign (n i) = altSign (∑ i : Fin 4, n i) := by
      unfold altSign; exact prod_zpow_eq_zpow_sum Finset.univ n (by norm_num)
    have hqp : ∏ i : Fin 4, q ^ (tri (n i + 1)).toNat = q ^ (∑ i : Fin 4, (tri (n i + 1)).toNat) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    have he : ∏ i : Fin 4, Complex.exp (Real.pi * Complex.I * (2 * (n i : ℂ) + 1) * y i) =
        Complex.exp (Real.pi * Complex.I * ∑ i : Fin 4, (2 * (n i : ℂ) + 1) * y i) := by
      rw [← Complex.exp_sum, Finset.mul_sum]
      refine congrArg Complex.exp (Finset.sum_congr rfl fun i _ => by ring)
    rw [hs, hqp, he]
  have hf_sum : Summable fTerm := by
    have h1 : ∀ i : Fin 4, Summable (fun k : ℤ =>
        ‖altSign k * q ^ (tri (k + 1)).toNat *
          Complex.exp (Real.pi * Complex.I * (2 * (k : ℂ) + 1) * z i)‖) :=
      fun i => (summable_oddThetaSeries hq (z i)).norm
    let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
      { toFun := fun n => ((n 0, n 1), (n 2, n 3))
        invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
        left_inv := fun n => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p with | mk a b => cases a; cases b; rfl }
    have hprod_norm : Summable (fun n : Fin 4 → ℤ => ∏ i : Fin 4,
        ‖altSign (n i) * q ^ (tri (n i + 1)).toNat *
          Complex.exp (Real.pi * Complex.I * (2 * (n i : ℂ) + 1) * z i)‖) := by
      have h01 := (h1 0).mul_of_nonneg (h1 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have h23 := (h1 2).mul_of_nonneg (h1 3) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hall := h01.mul_of_nonneg h23
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact (e.summable_iff.mpr hall).congr fun n => by simp [e, Fin.prod_univ_four, mul_assoc]
    refine hprod_norm.of_norm_bounded fun n => ?_
    dsimp [fTerm]; rw [← hf_rew z n, norm_prod]
  have hprod_tsum : ∀ (y : Fin 4 → ℂ),
      (∏ i : Fin 4, oddThetaSeries q q8 (y i)) =
      q8 ^ 4 * ∑' n : Fin 4 → ℤ,
        altSign (∑ i : Fin 4, n i) * q ^ (∑ i : Fin 4, (tri (n i + 1)).toNat) *
          Complex.exp (Real.pi * Complex.I * ∑ i : Fin 4, (2 * (n i : ℂ) + 1) * y i) := by
    intro y
    unfold oddThetaSeries
    rw [Finset.prod_mul_distrib, show (∏ _i : Fin 4, q8) = q8 ^ 4 by simp]
    congr 1
    rw [prod_tsum_four _ (fun i => (summable_oddThetaSeries hq (y i)).norm)]
    exact tsum_congr (hf_rew y)
  have hlhs_expand :
      (∑ w ∈ VSubgroup M ℓ,
        ∏ i : Fin 4, oddThetaSeries q q8 (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ))) =
      q8 ^ 4 * ∑' n : Fin 4 → ℤ,
        fTerm n * (if (fun i => 2 * n i + 1) ∈ LambdaV M then (ℓ : ℂ) ^ 2 else 0) := by
    simp_rw [hprod_tsum, ← Finset.mul_sum]
    congr 1
    have hsumm_w : ∀ w ∈ VSubgroup M ℓ, Summable (fun n : Fin 4 → ℤ =>
        fTerm n * Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin 4, ((2 * n i + 1 : ℤ) : ℂ) * ((w i).val : ℂ)) / (ℓ : ℂ))) := by
      intro w _
      refine hf_sum.norm.of_norm_bounded fun n => ?_
      rw [norm_mul]
      have hne : ‖Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin 4, ((2 * n i + 1 : ℤ) : ℂ) * ((w i).val : ℂ)) / (ℓ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hreal : ((∑ i : Fin 4, ((2 * n i + 1 : ℤ) : ℂ) * ((w i).val : ℂ)) / (ℓ : ℂ)) =
            (((∑ i : Fin 4, (2 * n i + 1) * ((w i).val : ℤ) : ℤ) : ℝ) / (ℓ : ℝ) : ℝ) := by
          push_cast; rfl
        rw [mul_div_assoc, hreal]; simp [Complex.mul_re]
      rw [hne, mul_one]
    have hterm_eq : ∀ w : Fin 4 → ZMod ℓ, ∀ n : Fin 4 → ℤ,
        altSign (∑ i : Fin 4, n i) * q ^ (∑ i : Fin 4, (tri (n i + 1)).toNat) *
          Complex.exp (Real.pi * Complex.I *
            ∑ i : Fin 4, (2 * (n i : ℂ) + 1) * (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ))) =
        fTerm n * Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin 4, ((2 * n i + 1 : ℤ) : ℂ) * ((w i).val : ℂ)) / (ℓ : ℂ)) := by
      intro w n; dsimp [fTerm]
      rw [mul_assoc (altSign _ * q ^ _), ← Complex.exp_add]
      congr 2
      have hsp : (∑ i : Fin 4, (2 * (n i : ℂ) + 1) * (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ))) =
          (∑ i : Fin 4, (2 * (n i : ℂ) + 1) * z i) +
          2 * (∑ i : Fin 4, ((2 * n i + 1 : ℤ) : ℂ) * ((w i).val : ℂ)) / (ℓ : ℂ) := by
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hsp]; ring
    simp_rw [hterm_eq]
    rw [← Summable.tsum_finsetSum hsumm_w]
    refine tsum_congr fun n => ?_
    rw [← Finset.mul_sum, char_sum_VSubgroup M hMMT (fun i => 2 * n i + 1)]
  -- Step 2: Reindex surviving terms via the bijection `φ : m ↦ n` with `2n + 1 = Mᵀ(2m + 1)`.
  let colSum : Fin 4 → ℤ := fun i => ∑ j : Fin 4, M j i
  let rowSum : Fin 4 → ℤ := fun j => ∑ i : Fin 4, M j i
  let φ : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun m i =>
    (∑ j : Fin 4, M j i * m j) + (colSum i - 1) / 2
  have hcol_div : ∀ i : Fin 4, 2 * ((colSum i - 1) / 2) = colSum i - 1 := fun i => by
    have hc : colSum i % 2 = 1 := hcol_odd i
    omega
  have hφ_vec : ∀ m : Fin 4 → ℤ, (fun i => 2 * φ m i + 1) = Mᵀ.mulVec (fun j => 2 * m j + 1) := by
    intro m; ext i
    dsimp [φ, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hmul : ∑ j : Fin 4, M j i * (2 * m j + 1) =
        2 * (∑ j : Fin 4, M j i * m j) + colSum i := by
      dsimp [colSum]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hd := hcol_div i
    linarith
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ h
    have hv : Mᵀ.mulVec (fun j => 2 * m₁ j + 1) = Mᵀ.mulVec (fun j => 2 * m₂ j + 1) := by
      rw [← hφ_vec m₁, ← hφ_vec m₂, h]
    have hM := congrArg M.mulVec hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMMT, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec] at hM
    ext j
    have hj := congrFun hM j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have := mul_left_cancel₀ (by exact_mod_cast hℓ_pos.ne' : (ℓ : ℤ) ≠ 0) hj
    omega
  have hφ_surj : ∀ n : Fin 4 → ℤ, (fun i => 2 * n i + 1) ∈ LambdaV M → ∃ m, φ m = n := by
    intro n ⟨r, hr⟩
    obtain ⟨k, hk⟩ := hℓ_odd
    have hℓ_int : (ℓ : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    have hr_odd : ∀ j : Fin 4, r j % 2 = 1 := by
      have hMr : M.mulVec (fun i => 2 * n i + 1) = (ℓ : ℤ) • r := by
        rw [hr, Matrix.mulVec_mulVec, hMMT, Matrix.smul_mulVec, Matrix.one_mulVec]
      intro j
      have hj := congrFun hMr j
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hj
      have hpar : (∑ i : Fin 4, M j i * (2 * n i + 1)) % 2 = rowSum j % 2 := by
        have hd : (2 : ℤ) ∣ ∑ i : Fin 4, (M j i * (2 * n i + 1) - M j i) :=
          Finset.dvd_sum fun i _ => ⟨M j i * n i, by ring⟩
        rw [Finset.sum_sub_distrib] at hd; dsimp [rowSum]; omega
      have hro : rowSum j % 2 = 1 := hrow_odd j
      have hℓr : ((ℓ : ℤ) * r j) % 2 = r j % 2 := by
        rw [hℓ_int, show (2 * (k : ℤ) + 1) * r j = 2 * ((k : ℤ) * r j) + r j by ring]; omega
      rw [hj, hℓr] at hpar; rw [hro] at hpar; exact hpar
    let m : Fin 4 → ℤ := fun j => (r j - 1) / 2
    have hrm : (fun j => 2 * m j + 1) = r := by ext j; dsimp [m]; have := hr_odd j; omega
    refine ⟨m, ?_⟩
    have hv : (fun i => 2 * φ m i + 1) = fun i => 2 * n i + 1 := by rw [hφ_vec m, hrm, ← hr]
    ext i; have := congrFun hv i; omega
  have hf_φ : ∀ m : Fin 4 → ℤ,
      fTerm (φ m) = epsM M * q ^ ((ℓ - 1) / 2) *
        (altSign (∑ j : Fin 4, m j) * (q ^ ℓ) ^ (∑ j : Fin 4, (tri (m j + 1)).toNat) *
          Complex.exp (Real.pi * Complex.I *
            ∑ j : Fin 4, (2 * (m j : ℂ) + 1) * (∑ i : Fin 4, (M j i : ℂ) * z i))) := by
    intro m; dsimp [fTerm]
    have hsign : altSign (∑ i : Fin 4, φ m i) = epsM M * altSign (∑ j : Fin 4, m j) := by
      unfold epsM; rw [← altSign_add]; apply altSign_eq_of_emod_eq
      have hsumφ : ∑ i : Fin 4, φ m i =
          (∑ j : Fin 4, rowSum j * m j) + ((∑ i : Fin 4, colSum i) - 4) / 2 := by
        dsimp [φ]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by dsimp [rowSum]; rw [Finset.sum_mul]
        · have h2L : 2 * ∑ i : Fin 4, (colSum i - 1) / 2 = (∑ i : Fin 4, colSum i) - 4 := by
            rw [Finset.mul_sum]
            calc ∑ i : Fin 4, 2 * ((colSum i - 1) / 2) = ∑ i : Fin 4, (colSum i - 1) :=
                  Finset.sum_congr rfl fun i _ => hcol_div i
              _ = (∑ i : Fin 4, colSum i) - 4 := by rw [Finset.sum_sub_distrib]; simp
          omega
      have htot : ∑ i : Fin 4, colSum i = ∑ j : Fin 4, rowSum j := by
        dsimp [colSum, rowSum]; exact Finset.sum_comm
      rw [hsumφ, htot]
      have hd : (2 : ℤ) ∣ ∑ j : Fin 4, (rowSum j * m j - m j) :=
        Finset.dvd_sum fun j _ => by
          have hro : rowSum j % 2 = 1 := hrow_odd j
          obtain ⟨t, ht⟩ : (2 : ℤ) ∣ (rowSum j - 1) := by omega
          exact ⟨t * m j, by linear_combination m j * ht⟩
      rw [Finset.sum_sub_distrib] at hd
      have hmod : (∑ j : Fin 4, rowSum j * m j) % 2 = (∑ j : Fin 4, m j) % 2 := by omega
      have heq_s : (∑ j : Fin 4, rowSum j) = ∑ j : Fin 4, ∑ i : Fin 4, M j i := rfl
      rw [heq_s]
      have hsum_add_mod :
          ((∑ j : Fin 4, rowSum j * m j) + ((∑ j : Fin 4, ∑ i : Fin 4, M j i) - 4) / 2) % 2 =
          (((∑ j : Fin 4, ∑ i : Fin 4, M j i) - 4) / 2 + ∑ j : Fin 4, m j) % 2 := by omega
      exact hsum_add_mod
    have hnorm : (∑ i : Fin 4, (tri (φ m i + 1)).toNat) =
        (ℓ - 1) / 2 + ℓ * (∑ j : Fin 4, (tri (m j + 1)).toNat) := by
      have hsq_eq : ∑ i : Fin 4, (2 * φ m i + 1) ^ 2 = (ℓ : ℤ) * ∑ j : Fin 4, (2 * m j + 1) ^ 2 := by
        have hdot : dotProduct (fun i => 2 * φ m i + 1) (fun i => 2 * φ m i + 1) =
            (ℓ : ℤ) * dotProduct (fun j => 2 * m j + 1) (fun j => 2 * m j + 1) := by
          rw [hφ_vec m, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            Matrix.mulVec_mulVec, hMMT, Matrix.smul_mulVec, Matrix.one_mulVec]
          simp [dotProduct, Finset.mul_sum, mul_assoc]
        simpa [dotProduct, sq] using hdot
      have htri_sq : ∀ x : ℤ, (2 * x + 1) ^ 2 = 8 * ((tri (x + 1)).toNat : ℤ) + 1 := fun x => by
        have h1 := two_mul_tri (x + 1)
        have hnn : ((tri (x + 1)).toNat : ℤ) = tri (x + 1) := Int.toNat_of_nonneg (tri_nonneg _)
        rw [hnn]; linarith [show (2 * x + 1) ^ 2 = 4 * ((x + 1) * (x + 1 - 1)) + 1 by ring]
      have hL : ∑ i : Fin 4, (2 * φ m i + 1) ^ 2 = 8 * (∑ i : Fin 4, ((tri (φ m i + 1)).toNat : ℤ)) + 4 := by
        simp_rw [htri_sq, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      have hR : ∑ j : Fin 4, (2 * m j + 1) ^ 2 = 8 * (∑ j : Fin 4, ((tri (m j + 1)).toNat : ℤ)) + 4 := by
        simp_rw [htri_sq, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      rw [hL, hR] at hsq_eq
      obtain ⟨k, hk⟩ := hℓ_odd
      have hℓ_int : (ℓ : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      have hdiv : ((ℓ - 1) / 2 : ℕ) = k := by omega
      have hsub : 8 * (∑ i : Fin 4, ((tri (φ m i + 1)).toNat : ℤ)) =
          8 * ((k : ℤ) + (ℓ : ℤ) * ∑ j : Fin 4, ((tri (m j + 1)).toNat : ℤ)) := by
        rw [hℓ_int] at hsq_eq ⊢; linarith
      have hz : (∑ i : Fin 4, ((tri (φ m i + 1)).toNat : ℤ)) =
          (k : ℤ) + (ℓ : ℤ) * ∑ j : Fin 4, ((tri (m j + 1)).toNat : ℤ) := by omega
      rw [hdiv]; exact_mod_cast hz
    have hdot : (∑ i : Fin 4, (2 * (φ m i : ℂ) + 1) * z i) =
        ∑ j : Fin 4, (2 * (m j : ℂ) + 1) * (∑ i : Fin 4, (M j i : ℂ) * z i) := by
      have hv : ∀ i : Fin 4, (2 * (φ m i : ℂ) + 1) = ∑ j : Fin 4, (M j i : ℂ) * (2 * (m j : ℂ) + 1) := by
        intro i
        have := congrFun (hφ_vec m) i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at this
        exact_mod_cast this
      simp_rw [hv, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsign, hnorm, pow_add, pow_mul, hdot]; ring
  have htsum_eq :
      (∑' n : Fin 4 → ℤ,
        fTerm n * (if (fun i => 2 * n i + 1) ∈ LambdaV M then (ℓ : ℂ) ^ 2 else 0)) =
      (ℓ : ℂ) ^ 2 * ∑' m : Fin 4 → ℤ, fTerm (φ m) := by
    let S : Set (Fin 4 → ℤ) := {n | (fun i => 2 * n i + 1) ∈ LambdaV M}
    have h1 : (∑' n : Fin 4 → ℤ, fTerm n * (if (fun i => 2 * n i + 1) ∈ LambdaV M then (ℓ : ℂ) ^ 2 else 0)) =
        (ℓ : ℂ) ^ 2 * ∑' n : S, fTerm n.1 := by
      rw [← tsum_mul_left]
      have hind : (∑' n : Fin 4 → ℤ, fTerm n * (if (fun i => 2 * n i + 1) ∈ LambdaV M then (ℓ : ℂ) ^ 2 else 0)) =
          ∑' n : Fin 4 → ℤ, Set.indicator S (fun n => (ℓ : ℂ) ^ 2 * fTerm n) n :=
        tsum_congr fun n => by
          by_cases hn : n ∈ S
          · have h' : (fun i => 2 * n i + 1) ∈ LambdaV M := hn
            rw [Set.indicator_of_mem hn, ite_eq_left h']; ring
          · have h' : (fun i => 2 * n i + 1) ∉ LambdaV M := hn
            rw [Set.indicator_of_notMem hn, ite_eq_right h', mul_zero]
      rw [hind, tsum_subtype S (fun n => (ℓ : ℂ) ^ 2 * fTerm n)]
    rw [h1]; congr 1
    let e : (Fin 4 → ℤ) ≃ S :=
      Equiv.ofBijective (fun m => ⟨φ m, ⟨fun j => 2 * m j + 1, hφ_vec m⟩⟩)
        ⟨fun m₁ m₂ h => hφ_inj (congrArg Subtype.val h),
         fun ⟨n, hn⟩ => let ⟨m, hm⟩ := hφ_surj n hn; ⟨m, Subtype.ext hm⟩⟩
    exact (e.tsum_eq (fun x : S => fTerm x.1)).symm
  have hq8_match : q8 ^ 4 * q ^ ((ℓ - 1) / 2) = (q8 ^ ℓ) ^ 4 := by
    obtain ⟨k, hk⟩ := hℓ_odd
    have hdiv : (ℓ - 1) / 2 = k := by omega
    rw [hdiv, ← hq8, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
  have hqℓ : ‖q ^ ℓ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hℓ_pos.ne'
  have hprod_rhs :
      (∏ j : Fin 4, oddThetaSeries (q ^ ℓ) (q8 ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i)) =
      (q8 ^ ℓ) ^ 4 * ∑' m : Fin 4 → ℤ,
        altSign (∑ j : Fin 4, m j) * (q ^ ℓ) ^ (∑ j : Fin 4, (tri (m j + 1)).toNat) *
          Complex.exp (Real.pi * Complex.I *
            ∑ j : Fin 4, (2 * (m j : ℂ) + 1) * (∑ i : Fin 4, (M j i : ℂ) * z i)) := by
    unfold oddThetaSeries
    rw [Finset.prod_mul_distrib, show (∏ _j : Fin 4, q8 ^ ℓ) = (q8 ^ ℓ) ^ 4 by simp]
    congr 1
    rw [prod_tsum_four _ (fun j => (summable_oddThetaSeries hqℓ _).norm)]
    refine tsum_congr fun m => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hs : ∏ j : Fin 4, altSign (m j) = altSign (∑ j : Fin 4, m j) := by
      unfold altSign; exact prod_zpow_eq_zpow_sum Finset.univ m (by norm_num)
    have hqp : ∏ j : Fin 4, (q ^ ℓ) ^ (tri (m j + 1)).toNat =
        (q ^ ℓ) ^ (∑ j : Fin 4, (tri (m j + 1)).toNat) := Finset.prod_pow_eq_pow_sum _ _ _
    have he : ∏ j : Fin 4, Complex.exp (Real.pi * Complex.I * (2 * (m j : ℂ) + 1) *
        ∑ i : Fin 4, (M j i : ℂ) * z i) =
        Complex.exp (Real.pi * Complex.I *
          ∑ j : Fin 4, (2 * (m j : ℂ) + 1) * ∑ i : Fin 4, (M j i : ℂ) * z i) := by
      rw [← Complex.exp_sum, Finset.mul_sum]
      exact congrArg Complex.exp (Finset.sum_congr rfl fun j _ => by ring)
    rw [hs, hqp, he]
  rw [hlhs_expand, htsum_eq]
  simp_rw [hf_φ, tsum_mul_left]
  rw [hprod_rhs, ← hq8_match]; ring

/-- **Sigma-product form of Steps 1 & 2 (`main.tex:419` divided by `θ₁'(0; q, q₈)⁴`)**. -/
theorem step1_step2_sigma_factorization {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ_odd : Odd ℓ)
    {q q8 : ℂ} (hq : ‖q‖ < 1) (hq8 : q8 ^ 8 = q) (hq8_ne : q8 ≠ 0)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hMMT : M * Mᵀ = (ℓ : ℤ) • 1)
    (z : Fin 4 → ℂ) :
    ∑ w ∈ VSubgroup M ℓ, ∏ i : Fin 4, sigmaNormProd q (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) =
      epsM M * (ℓ : ℂ) ^ 2 *
        (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0) ^ 4 *
        ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i) := by
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hqℓ : ‖q ^ ℓ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hℓ_pos.ne'
  set A : ℂ := Complex.I * deriv (theta1Prod q q8) 0
  set B : ℂ := Complex.I * deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0
  have hθ : A ^ 4 * ∑ w ∈ VSubgroup M ℓ,
      ∏ i : Fin 4, sigmaNormProd q (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) =
      epsM M * (ℓ : ℂ) ^ 2 *
        (B ^ 4 * ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i)) := by
    have h0 := step1_step2_theta_factorization hℓ_odd hq hq8 M hMMT z
    have hL : ∀ w ∈ VSubgroup M ℓ,
        (∏ i : Fin 4, oddThetaSeries q q8 (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ))) =
        A ^ 4 * ∏ i : Fin 4, sigmaNormProd q (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) := by
      intro w _
      calc ∏ i : Fin 4, oddThetaSeries q q8 (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ))
          = ∏ i : Fin 4, A * sigmaNormProd q (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) :=
              Finset.prod_congr rfl fun i _ => oddThetaSeries_eq_deriv_mul_sigmaNormProd hq (q8 := q8)
        _ = (∏ _i : Fin 4, A) * ∏ i : Fin 4, sigmaNormProd q (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) :=
              Finset.prod_mul_distrib
        _ = A ^ 4 * ∏ i : Fin 4, sigmaNormProd q (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) := by simp
    have hR : (∏ j : Fin 4, oddThetaSeries (q ^ ℓ) (q8 ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i)) =
        B ^ 4 * ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i) := by
      calc ∏ j : Fin 4, oddThetaSeries (q ^ ℓ) (q8 ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i)
          = ∏ j : Fin 4, B * sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i) :=
              Finset.prod_congr rfl fun j _ => oddThetaSeries_eq_deriv_mul_sigmaNormProd hqℓ (q8 := q8 ^ ℓ)
        _ = (∏ _j : Fin 4, B) * ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i) :=
              Finset.prod_mul_distrib
        _ = B ^ 4 * ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i) := by simp
    rw [Finset.sum_congr rfl hL, ← Finset.mul_sum, hR] at h0
    exact h0
  have hd_ne : deriv (theta1Prod q q8) 0 ≠ 0 := deriv_theta1Prod_zero_ne_zero hq hq8_ne
  have hA4_ne : A ^ 4 ≠ 0 := pow_ne_zero 4 (mul_ne_zero Complex.I_ne_zero hd_ne)
  have hLHS : ∑ w ∈ VSubgroup M ℓ, ∏ i : Fin 4, sigmaNormProd q (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) =
      (epsM M * (ℓ : ℂ) ^ 2 * (B ^ 4 * ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i))) / A ^ 4 :=
    (eq_div_iff hA4_ne).mpr (by rw [mul_comm]; exact hθ)
  rw [hLHS]
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by norm_num
  have hBA : B ^ 4 / A ^ 4 = (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0) ^ 4 := by
    dsimp [A, B]; rw [mul_pow, mul_pow, hI4, one_mul, one_mul, div_pow]
  calc (epsM M * (ℓ : ℂ) ^ 2 * (B ^ 4 * ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i))) / A ^ 4
      = epsM M * (ℓ : ℂ) ^ 2 * (B ^ 4 / A ^ 4) *
          ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i) := by ring
    _ = _ := by rw [hBA]

/-! ## Section 3: Step 3a (Stange Rank-3 Sigma Net, `γ_P`, `β_P`, `Ξ^{j²+k²}`, and `S_prod`) -/

/-- Exact rank-3 Stange elliptic-net sigma formula matching `main.tex:423–432`. -/
noncomputable def stangeSigmaNet3 (σ : ℂ → ℂ) (zP zQ zR : ℂ) (v : ℤ × ℤ × ℤ) : ℂ :=
  let (u, w, k) := v
  let e1 := u ^ 2 - u * w - u * k
  let e2 := w ^ 2 - u * w - w * k
  let e3 := k ^ 2 - u * k - w * k
  let d := e1 + e2 + e3 + u * w + u * k + w * k - 1
  altSign d * σ ((u : ℂ) * zP + (w : ℂ) * zQ + (k : ℂ) * zR) /
    (σ zP ^ e1 * σ zQ ^ e2 * σ zR ^ e3 *
      σ (zP + zQ) ^ (u * w) * σ (zP + zR) ^ (u * k) * σ (zQ + zR) ^ (w * k))

/-- **Exact quadratic-exponential (`η₁`) invariance** (`main.tex:436–439`). -/
theorem stangeSigmaNet3_exp_quad_invariant (σ : ℂ → ℂ) (c zP zQ zR : ℂ) (v : ℤ × ℤ × ℤ) :
    stangeSigmaNet3 (fun w => Complex.exp (c * w ^ 2) * σ w) zP zQ zR v =
      stangeSigmaNet3 σ zP zQ zR v := by
  rcases v with ⟨u, w, k⟩
  unfold stangeSigmaNet3
  dsimp only
  set e1 : ℤ := u ^ 2 - u * w - u * k
  set e2 : ℤ := w ^ 2 - u * w - w * k
  set e3 : ℤ := k ^ 2 - u * k - w * k
  set d : ℤ := e1 + e2 + e3 + u * w + u * k + w * k - 1
  set E1 := Complex.exp ((e1 : ℂ) * (c * zP ^ 2))
  set E2 := Complex.exp ((e2 : ℂ) * (c * zQ ^ 2))
  set E3 := Complex.exp ((e3 : ℂ) * (c * zR ^ 2))
  set E12 := Complex.exp (((u * w : ℤ) : ℂ) * (c * (zP + zQ) ^ 2))
  set E13 := Complex.exp (((u * k : ℤ) : ℂ) * (c * (zP + zR) ^ 2))
  set E23 := Complex.exp (((w * k : ℤ) : ℂ) * (c * (zQ + zR) ^ 2))
  set D := E1 * E2 * E3 * E12 * E13 * E23
  have hED : Complex.exp (c * ((u : ℂ) * zP + (w : ℂ) * zQ + (k : ℂ) * zR) ^ 2) = D := by
    dsimp [D, E1, E2, E3, E12, E13, E23]
    simp_rw [← Complex.exp_add]
    congr 1; dsimp [e1, e2, e3]; push_cast; ring
  have hD_ne : D ≠ 0 := by
    dsimp [D, E1, E2, E3, E12, E13, E23]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hp : ∀ (x : ℂ) (m : ℤ), (Complex.exp (c * x ^ 2) * σ x) ^ m =
      Complex.exp ((m : ℂ) * (c * x ^ 2)) * σ x ^ m := fun x m => by
    rw [mul_zpow, ← Complex.exp_int_mul]
  rw [hp zP e1, hp zQ e2, hp zR e3, hp (zP + zQ) (u * w), hp (zP + zR) (u * k),
    hp (zQ + zR) (w * k), hED]
  have hnum : altSign d * (D * σ ((u : ℂ) * zP + (w : ℂ) * zQ + (k : ℂ) * zR)) =
      D * (altSign d * σ ((u : ℂ) * zP + (w : ℂ) * zQ + (k : ℂ) * zR)) := by ring
  have hden : (E1 * σ zP ^ e1) * (E2 * σ zQ ^ e2) * (E3 * σ zR ^ e3) *
      (E12 * σ (zP + zQ) ^ (u * w)) * (E13 * σ (zP + zR) ^ (u * k)) *
      (E23 * σ (zQ + zR) ^ (w * k)) =
      D * (σ zP ^ e1 * σ zQ ^ e2 * σ zR ^ e3 *
        σ (zP + zQ) ^ (u * w) * σ (zP + zR) ^ (u * k) * σ (zQ + zR) ^ (w * k)) := by
    dsimp [D]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hD_ne]

/-- **Unconditional rank-3 elliptic net property** of `stangeSigmaNet3 (sigmaNormProd q)`. -/
theorem isEllipticNet_stangeSigmaNet3 {q : ℂ} (hq : ‖q‖ < 1) (zP zQ zR : ℂ)
    (h1 : sigmaNormProd q zP ≠ 0) (h2 : sigmaNormProd q zQ ≠ 0) (h3 : sigmaNormProd q zR ≠ 0)
    (h12 : sigmaNormProd q (zP + zQ) ≠ 0) (h13 : sigmaNormProd q (zP + zR) ≠ 0)
    (h23 : sigmaNormProd q (zQ + zR) ≠ 0) :
    DbSp2sClean.EllipticNets.IsEllipticNet (stangeSigmaNet3 (sigmaNormProd q) zP zQ zR) := by
  let L : (ℤ × ℤ × ℤ) →+ ℂ :=
    { toFun := fun v => (v.1 : ℂ) * zP + (v.2.1 : ℂ) * zQ + (v.2.2 : ℂ) * zR
      map_zero' := by simp
      map_add' := fun a b => by simp; ring }
  have hbase : DbSp2sClean.EllipticNets.IsEllipticNet (fun v => sigmaNormProd q (L v)) :=
    isEllipticNet_sigmaNormProd hq (ℤ × ℤ × ℤ) L
  let q1 : (ℤ × ℤ × ℤ) → ℤ := fun v => -(v.1 ^ 2 - v.1 * v.2.1 - v.1 * v.2.2)
  let q2 : (ℤ × ℤ × ℤ) → ℤ := fun v => -(v.2.1 ^ 2 - v.1 * v.2.1 - v.2.1 * v.2.2)
  let q3 : (ℤ × ℤ × ℤ) → ℤ := fun v => -(v.2.2 ^ 2 - v.1 * v.2.2 - v.2.1 * v.2.2)
  let q12 : (ℤ × ℤ × ℤ) → ℤ := fun v => -(v.1 * v.2.1)
  let q13 : (ℤ × ℤ × ℤ) → ℤ := fun v => -(v.1 * v.2.2)
  let q23 : (ℤ × ℤ × ℤ) → ℤ := fun v => -(v.2.1 * v.2.2)
  let qs : (ℤ × ℤ × ℤ) → ℤ := fun v =>
    v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 - v.1 * v.2.1 - v.1 * v.2.2 - v.2.1 * v.2.2
  let f : (ℤ × ℤ × ℤ) → ℂ := fun v =>
    altSign (qs v) * sigmaNormProd q zP ^ q1 v * sigmaNormProd q zQ ^ q2 v *
      sigmaNormProd q zR ^ q3 v * sigmaNormProd q (zP + zQ) ^ q12 v *
      sigmaNormProd q (zP + zR) ^ q13 v * sigmaNormProd q (zQ + zR) ^ q23 v
  have hQ_eq : ∀ (x : ℂ) (hx : x ≠ 0) (g : (ℤ × ℤ × ℤ) → ℤ)
      (c1 c2 c3 c12 c13 c23 : ℤ)
      (hg : ∀ v, g v = c1 * v.1 ^ 2 + c2 * v.2.1 ^ 2 + c3 * v.2.2 ^ 2 +
        c12 * v.1 * v.2.1 + c13 * v.1 * v.2.2 + c23 * v.2.1 * v.2.2)
      (p qv r s : ℤ × ℤ × ℤ),
      x ^ g (p + qv + s) * x ^ g (p - qv) * x ^ g (r + s) * x ^ g r =
      x ^ g (qv + r + s) * x ^ g (qv - r) * x ^ g (p + s) * x ^ g p := by
    intro x hx g c1 c2 c3 c12 c13 c23 hg p qv r s
    rw [← zpow_add₀ hx, ← zpow_add₀ hx, ← zpow_add₀ hx,
        ← zpow_add₀ hx, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    simp only [hg, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hf : IsQuadraticScaler f := by
    constructor
    · intro v
      rcases v with ⟨a, b, c⟩
      change f (-a, -b, -c) = f (a, b, c)
      dsimp [f, qs, q1, q2, q3, q12, q13, q23]
      ring_nf
    · intro p qv r s
      have h0 := hQ_eq (-1) (by norm_num) qs 1 1 1 (-1) (-1) (-1) (fun v => by dsimp [qs]; ring) p qv r s
      have ha := hQ_eq _ h1 q1 (-1) 0 0 1 1 0 (fun v => by dsimp [q1]; ring) p qv r s
      have hb := hQ_eq _ h2 q2 0 (-1) 0 1 0 1 (fun v => by dsimp [q2]; ring) p qv r s
      have hc := hQ_eq _ h3 q3 0 0 (-1) 0 1 1 (fun v => by dsimp [q3]; ring) p qv r s
      have hab := hQ_eq _ h12 q12 0 0 0 (-1) 0 0 (fun v => by dsimp [q12]; ring) p qv r s
      have hac := hQ_eq _ h13 q13 0 0 0 0 (-1) 0 (fun v => by dsimp [q13]; ring) p qv r s
      have hbc := hQ_eq _ h23 q23 0 0 0 0 0 (-1) (fun v => by dsimp [q23]; ring) p qv r s
      have hmul := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 ha)
        (congrArg₂ (· * ·) hb hc)) (congrArg₂ (· * ·) (congrArg₂ (· * ·) hab hac) hbc)
      dsimp [f, altSign]
      linear_combination hmul
  have hscaled := (hbase.scale hf).const_mul (-1 : ℂ)
  have heq : (fun v => (-1 : ℂ) * (f v * sigmaNormProd q (L v))) =
      stangeSigmaNet3 (sigmaNormProd q) zP zQ zR := by
    ext ⟨u, w, k⟩
    unfold stangeSigmaNet3
    dsimp [f, L, qs, q1, q2, q3, q12, q13, q23]
    have hd : (u ^ 2 - u * w - u * k) + (w ^ 2 - u * w - w * k) + (k ^ 2 - u * k - w * k) +
        u * w + u * k + w * k = u ^ 2 + w ^ 2 + k ^ 2 - u * w - u * k - w * k := by ring
    have hs : (-1 : ℂ) * altSign (u ^ 2 + w ^ 2 + k ^ 2 - u * w - u * k - w * k) =
        altSign ((u ^ 2 - u * w - u * k) + (w ^ 2 - u * w - w * k) + (k ^ 2 - u * k - w * k) +
          u * w + u * k + w * k - 1) := by
      have hm1 : (-1 : ℂ) = altSign (-1) := by simp [altSign]
      rw [hm1, ← altSign_add, hd]
      congr 1; ring
    simp only [div_eq_mul_inv, mul_inv, ← _root_.zpow_neg]
    calc (-1 : ℂ) * (altSign (u ^ 2 + w ^ 2 + k ^ 2 - u * w - u * k - w * k) *
            sigmaNormProd q zP ^ (-(u ^ 2 - u * w - u * k)) *
            sigmaNormProd q zQ ^ (-(w ^ 2 - u * w - w * k)) *
            sigmaNormProd q zR ^ (-(k ^ 2 - u * k - w * k)) *
            sigmaNormProd q (zP + zQ) ^ (-(u * w)) *
            sigmaNormProd q (zP + zR) ^ (-(u * k)) *
            sigmaNormProd q (zQ + zR) ^ (-(w * k)) *
            sigmaNormProd q ((u : ℂ) * zP + (w : ℂ) * zQ + (k : ℂ) * zR))
        = ((-1 : ℂ) * altSign (u ^ 2 + w ^ 2 + k ^ 2 - u * w - u * k - w * k)) *
            sigmaNormProd q ((u : ℂ) * zP + (w : ℂ) * zQ + (k : ℂ) * zR) *
            (sigmaNormProd q zP ^ (-(u ^ 2 - u * w - u * k)) *
              sigmaNormProd q zQ ^ (-(w ^ 2 - u * w - w * k)) *
              sigmaNormProd q zR ^ (-(k ^ 2 - u * k - w * k)) *
              sigmaNormProd q (zP + zQ) ^ (-(u * w)) *
              sigmaNormProd q (zP + zR) ^ (-(u * k)) *
              sigmaNormProd q (zQ + zR) ^ (-(w * k))) := by ring
      _ = _ := by rw [hs]
  rwa [← heq]

/-- Exact base values of `stangeSigmaNet3`. -/
theorem stangeSigmaNet3_base_values (σ : ℂ → ℂ) (zP zQ zR : ℂ)
    (h1 : σ zP ≠ 0) (h2 : σ zQ ≠ 0) (h3 : σ zR ≠ 0)
    (h12 : σ (zP + zQ) ≠ 0) (h13 : σ (zP + zR) ≠ 0) (h23 : σ (zQ + zR) ≠ 0) :
    stangeSigmaNet3 σ zP zQ zR (1, 0, 0) = 1 ∧
    stangeSigmaNet3 σ zP zQ zR (0, 1, 0) = 1 ∧
    stangeSigmaNet3 σ zP zQ zR (0, 0, 1) = 1 ∧
    stangeSigmaNet3 σ zP zQ zR (1, 1, 0) = 1 ∧
    stangeSigmaNet3 σ zP zQ zR (1, 0, 1) = 1 ∧
    stangeSigmaNet3 σ zP zQ zR (0, 1, 1) = 1 ∧
    stangeSigmaNet3 σ zP zQ zR (2, 0, 0) = -σ (2 * zP) / σ zP ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stangeSigmaNet3; simp [altSign]; exact h1
  · unfold stangeSigmaNet3; simp [altSign]; exact h2
  · unfold stangeSigmaNet3; simp [altSign]; exact h3
  · unfold stangeSigmaNet3; simp [altSign]; exact h12
  · unfold stangeSigmaNet3; simp [altSign]; exact h13
  · unfold stangeSigmaNet3; simp [altSign]; exact h23
  · unfold stangeSigmaNet3; simp [altSign]; norm_num

/-- Exact `2`-periodicity of `sigmaNormProd`: `σ(z + 2; q) = σ(z; q)`. -/
theorem sigmaNormProd_add_two (q z : ℂ) : sigmaNormProd q (z + 2) = sigmaNormProd q z := by
  rw [show z + 2 = (z + 1) + 1 by ring, sigmaNormProd_add_one, sigmaNormProd_add_one, neg_neg]

private theorem sigmaNormProd_add_int_mul_two (q u : ℂ) (m : ℤ) :
    sigmaNormProd q (u + (m : ℂ) * 2) = sigmaNormProd q u := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : u + (((n : ℤ) + 1 : ℤ) : ℂ) * 2 = (u + ((n : ℤ) : ℂ) * 2) + 2 := by
      push_cast; ring
    rw [harg, sigmaNormProd_add_two, ih]
  | pred n ih =>
    have hstep := sigmaNormProd_add_two q (u + ((-(n : ℤ) - 1 : ℤ) : ℂ) * 2)
    have harg : u + ((-(n : ℤ) - 1 : ℤ) : ℂ) * 2 + 2 = u + ((-(n : ℤ) : ℤ) : ℂ) * 2 := by
      push_cast; ring
    rw [harg] at hstep
    exact hstep.symm.trans ih

/-- **Exact `γ_P = -σ(z_P)^ℓ` (`s_P = -1` for odd `ℓ`, `main.tex:355, 444`)**. -/
theorem gamma_eq_neg_sigma_pow_ell {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ_pos : 0 < ℓ)
    (q zQ zR : ℂ)
    (h1 : sigmaNormProd q (2 / (ℓ : ℂ)) ≠ 0)
    (h2 : sigmaNormProd q (2 * (2 / (ℓ : ℂ))) ≠ 0) :
    let σ := sigmaNormProd q
    let zP : ℂ := 2 / (ℓ : ℂ)
    let W := stangeSigmaNet3 σ zP zQ zR
    let γP := (W (1, 0, 0) / W (ℓ + 1, 0, 0)) ^ ((ℓ + 3) / 2) *
              (W (2, 0, 0) / W (ℓ + 2, 0, 0)) ^ (-(((ℓ + 1) / 2 : ℕ) : ℤ))
    γP = -σ zP ^ ℓ := by
  intro σ zP W γP
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  obtain ⟨k, hk⟩ := hℓ_odd
  have hℓ_int : (ℓ : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  have haddℓ : ∀ w : ℂ, σ (w + (ℓ : ℂ) * zP) = σ w := fun w => by
    have : (ℓ : ℂ) * zP = 2 := by dsimp [zP]; field_simp [hℓc]
    rw [this]; exact sigmaNormProd_add_two q w
  have hW1 : W (1, 0, 0) = 1 := by
    unfold W stangeSigmaNet3; simp [altSign]; exact h1
  have hW2 : W (2, 0, 0) = -σ (2 * zP) / σ zP ^ 4 := by
    unfold W stangeSigmaNet3; simp [altSign]; norm_num
  have hWlp1 : W (ℓ + 1, 0, 0) = -σ zP ^ (-(((ℓ : ℤ) + 1) ^ 2 - 1)) := by
    unfold W stangeSigmaNet3; dsimp only
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_zero,
      mul_zero, zero_mul, sub_zero, add_zero, zpow_zero, mul_one, zero_pow (by norm_num : 2 ≠ 0)]
    have hs' : altSign (((ℓ : ℤ) + 1) ^ 2 - 1) = -1 := by
      have hm : (((ℓ : ℤ) + 1) ^ 2 - 1) % 2 = 1 % 2 := by
        rw [show (ℓ : ℤ) + 1 = 2 * (k : ℤ) + 2 by omega]
        exact int_even_sq_sub_one_emod_two k
      exact (altSign_eq_of_emod_eq hm).trans altSign_one
    have hσeq : σ (((ℓ : ℂ) + 1) * zP) = σ zP := by
      rw [show ((ℓ : ℂ) + 1) * zP = zP + (ℓ : ℂ) * zP by ring]; exact haddℓ zP
    rw [hs', hσeq]
    calc -1 * σ zP / σ zP ^ (((ℓ : ℤ) + 1) ^ 2)
        = -(σ zP ^ (1 : ℤ) / σ zP ^ (((ℓ : ℤ) + 1) ^ 2)) := by rw [zpow_one]; ring
      _ = -σ zP ^ (-(((ℓ : ℤ) + 1) ^ 2 - 1)) := by
          rw [← zpow_sub₀ h1]; congr 2; ring
  have hWlp2 : W (ℓ + 2, 0, 0) = σ (2 * zP) / σ zP ^ (((ℓ : ℤ) + 2) ^ 2) := by
    unfold W stangeSigmaNet3; dsimp only
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero,
      mul_zero, zero_mul, sub_zero, add_zero, zpow_zero, mul_one, zero_pow (by norm_num : 2 ≠ 0)]
    have hs' : altSign (((ℓ : ℤ) + 2) ^ 2 - 1) = 1 := by
      have hm : (((ℓ : ℤ) + 2) ^ 2 - 1) % 2 = 0 % 2 := by
        rw [show (ℓ : ℤ) + 2 = 2 * (k : ℤ) + 3 by omega]
        exact int_odd_sq_sub_one_emod_two k
      exact (altSign_eq_of_emod_eq hm).trans (by simp [altSign])
    have hσeq : σ (((ℓ : ℂ) + 2) * zP) = σ (2 * zP) := by
      rw [show ((ℓ : ℂ) + 2) * zP = 2 * zP + (ℓ : ℂ) * zP by ring]; exact haddℓ (2 * zP)
    rw [hs', one_mul, hσeq]
  have hr1 : W (1, 0, 0) / W (ℓ + 1, 0, 0) = -σ zP ^ (((ℓ : ℤ) + 1) ^ 2 - 1) := by
    rw [hW1, hWlp1, div_neg, one_div, ← _root_.zpow_neg, neg_neg]
  have hr2 : W (2, 0, 0) / W (ℓ + 2, 0, 0) = -σ zP ^ (((ℓ : ℤ) + 2) ^ 2 - 4) := by
    rw [hW2, hWlp2]
    have h1' : σ zP ≠ 0 := h1
    have h2' : σ (2 * zP) ≠ 0 := h2
    have hpow : σ zP ^ (((ℓ : ℤ) + 2) ^ 2 - 4) = σ zP ^ (((ℓ : ℤ) + 2) ^ 2) / σ zP ^ (4 : ℕ) := by
      rw [← zpow_natCast (σ zP) 4, ← zpow_sub₀ h1']; rfl
    rw [hpow]; field_simp [h1', h2']
  dsimp [γP]
  rw [hr1, hr2]
  have he1 : (ℓ + 3) / 2 = k + 2 := by omega
  have he2 : (ℓ + 1) / 2 = k + 1 := by omega
  have he2z : (((ℓ + 1) / 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by exact_mod_cast he2
  rw [he1, ← zpow_natCast (-σ zP ^ (((ℓ : ℤ) + 1) ^ 2 - 1)) (k + 2)]
  change (-σ zP ^ (((ℓ : ℤ) + 1) ^ 2 - 1)) ^ ((k + 2 : ℕ) : ℤ) *
      (-σ zP ^ (((ℓ : ℤ) + 2) ^ 2 - 4)) ^ (-(((ℓ + 1) / 2 : ℕ) : ℤ)) = -σ zP ^ ℓ
  rw [he2z]
  rw [show -σ zP ^ (((ℓ : ℤ) + 1) ^ 2 - 1) = (-1 : ℂ) * σ zP ^ (((ℓ : ℤ) + 1) ^ 2 - 1) by ring,
      show -σ zP ^ (((ℓ : ℤ) + 2) ^ 2 - 4) = (-1 : ℂ) * σ zP ^ (((ℓ : ℤ) + 2) ^ 2 - 4) by ring,
      mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul]
  have hsig : (-1 : ℂ) ^ ((k + 2 : ℕ) : ℤ) * (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show ((k + 2 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) = 1 by omega, zpow_one]
  have hexp : (((ℓ : ℤ) + 1) ^ 2 - 1) * ((k + 2 : ℕ) : ℤ) +
      (((ℓ : ℤ) + 2) ^ 2 - 4) * (-((k + 1 : ℕ) : ℤ)) = (ℓ : ℤ) := by
    rw [hℓ_int]; push_cast; ring
  calc (-1 : ℂ) ^ ((k + 2 : ℕ) : ℤ) * σ zP ^ ((((ℓ : ℤ) + 1) ^ 2 - 1) * ((k + 2 : ℕ) : ℤ)) *
        ((-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * σ zP ^ ((((ℓ : ℤ) + 2) ^ 2 - 4) * (-((k + 1 : ℕ) : ℤ))))
      = ((-1 : ℂ) ^ ((k + 2 : ℕ) : ℤ) * (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) *
          (σ zP ^ ((((ℓ : ℤ) + 1) ^ 2 - 1) * ((k + 2 : ℕ) : ℤ)) *
           σ zP ^ ((((ℓ : ℤ) + 2) ^ 2 - 4) * (-((k + 1 : ℕ) : ℤ)))) := by ring
    _ = -1 * σ zP ^ (ℓ : ℤ) := by rw [hsig, ← zpow_add₀ h1, hexp]
    _ = -σ zP ^ ℓ := by rw [zpow_natCast]; ring

/-- **Exact `u_P` and `f̃_{(u,v)}` gauge-stripping (`main.tex:440–443`)**. -/
theorem uP_and_fTilde_sigma_eq {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ_pos : 0 < ℓ)
    (q zQ z : ℂ)
    (hP : sigmaNormProd q (2 / (ℓ : ℂ)) ≠ 0) (hQ : sigmaNormProd q zQ ≠ 0)
    (hz : sigmaNormProd q z ≠ 0)
    (hPQ : sigmaNormProd q (2 / (ℓ : ℂ) + zQ) ≠ 0)
    (hPz : sigmaNormProd q (2 / (ℓ : ℂ) + z) ≠ 0)
    (hQz : sigmaNormProd q (zQ + z) ≠ 0) :
    let σ := sigmaNormProd q
    let zP : ℂ := 2 / (ℓ : ℂ)
    let W := stangeSigmaNet3 σ zP zQ z
    let γP : ℂ := -σ zP ^ ℓ
    let βP : ℂ := -σ (zP + z) / (σ zP * σ z)
    let βQ : ℂ := -σ (zQ + z) / (σ zQ * σ z)
    (σ z ^ (-((ℓ : ℤ))) * γP ^ ℓ * W (ℓ, 0, 1))⁻¹ = -(σ (zP + z) / σ zP) ^ ℓ ∧
    (∀ u v : ℤ,
      σ z * W (u, v, 1) * βP ^ u * βQ ^ v =
        altSign (u * v + u + v) * σ ((u : ℂ) * zP + (v : ℂ) * zQ + z) /
          (σ zP ^ (u ^ 2 - u * v) * σ zQ ^ (v ^ 2 - u * v) * σ (zP + zQ) ^ (u * v))) := by
  intro σ zP W γP βP βQ
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  obtain ⟨k, hk⟩ := hℓ_odd
  have hℓ_int : (ℓ : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  constructor
  · have hσ_per : σ ((ℓ : ℂ) * zP + z) = σ z := by
      rw [show (ℓ : ℂ) * zP + z = z + 2 by dsimp [zP]; field_simp [hℓc]; ring]
      exact sigmaNormProd_add_two q z
    have hW_ell : W (ℓ, 0, 1) =
        σ z / (σ zP ^ ((ℓ : ℤ) ^ 2 - ℓ) * σ z ^ (1 - (ℓ : ℤ)) * σ (zP + z) ^ (ℓ : ℤ)) := by
      unfold W stangeSigmaNet3; dsimp only
      simp only [Int.cast_natCast, Int.cast_zero, Int.cast_one,
        mul_zero, zero_mul, one_mul, sub_zero, add_zero, zpow_zero, mul_one,
        zero_pow (by norm_num : 2 ≠ 0), one_pow]
      have hrew : (ℓ : ℤ) ^ 2 - (ℓ : ℤ) + (1 - (ℓ : ℤ)) + (ℓ : ℤ) - 1 = (ℓ : ℤ) ^ 2 - (ℓ : ℤ) := by ring
      rw [hrew]
      have hs2 : altSign ((ℓ : ℤ) ^ 2 - (ℓ : ℤ)) = 1 :=
        (altSign_eq_of_emod_eq (b := 0) (int_sq_sub_self_emod_two (ℓ : ℤ))).trans (by simp [altSign])
      rw [hs2, one_mul, hσ_per]
    have hγ_pow : γP ^ ℓ = -σ zP ^ ((ℓ : ℤ) ^ 2) := by
      dsimp [γP]
      rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow ⟨k, hk⟩, ← pow_mul, ← sq,
        ← zpow_natCast (σ zP) (ℓ ^ 2)]
      push_cast; ring
    rw [hW_ell, hγ_pow]
    have hz_c : σ z ^ (-((ℓ : ℤ))) * (σ z / σ z ^ (1 - (ℓ : ℤ))) = 1 := by
      rw [div_eq_mul_inv, ← _root_.zpow_neg]
      have h1 : σ z * σ z ^ (-(1 - (ℓ : ℤ))) = σ z ^ (ℓ : ℤ) := by
        calc σ z * σ z ^ (-(1 - (ℓ : ℤ))) = σ z ^ (1 : ℤ) * σ z ^ (-(1 - (ℓ : ℤ))) := by rw [zpow_one]
          _ = σ z ^ (1 + -(1 - (ℓ : ℤ))) := (zpow_add₀ hz _ _).symm
          _ = σ z ^ (ℓ : ℤ) := by congr 1; ring
      rw [h1, ← zpow_add₀ hz, neg_add_cancel, zpow_zero]
    have hP_c : σ zP ^ ((ℓ : ℤ) ^ 2) / σ zP ^ ((ℓ : ℤ) ^ 2 - (ℓ : ℤ)) = σ zP ^ ℓ := by
      rw [← zpow_sub₀ hP, show (ℓ : ℤ) ^ 2 - ((ℓ : ℤ) ^ 2 - (ℓ : ℤ)) = (ℓ : ℤ) by ring, zpow_natCast]
    have hinner : σ z ^ (-((ℓ : ℤ))) * (-σ zP ^ ((ℓ : ℤ) ^ 2)) *
        (σ z / (σ zP ^ ((ℓ : ℤ) ^ 2 - (ℓ : ℤ)) * σ z ^ (1 - (ℓ : ℤ)) * σ (zP + z) ^ (ℓ : ℤ))) =
        -(σ zP ^ ℓ / σ (zP + z) ^ ℓ) := by
      calc σ z ^ (-((ℓ : ℤ))) * (-σ zP ^ ((ℓ : ℤ) ^ 2)) *
            (σ z / (σ zP ^ ((ℓ : ℤ) ^ 2 - (ℓ : ℤ)) * σ z ^ (1 - (ℓ : ℤ)) * σ (zP + z) ^ (ℓ : ℤ)))
          = -(σ z ^ (-((ℓ : ℤ))) * (σ z / σ z ^ (1 - (ℓ : ℤ)))) *
              (σ zP ^ ((ℓ : ℤ) ^ 2) / σ zP ^ ((ℓ : ℤ) ^ 2 - (ℓ : ℤ))) / σ (zP + z) ^ (ℓ : ℤ) := by ring
        _ = -(σ zP ^ ℓ / σ (zP + z) ^ ℓ) := by rw [hz_c, hP_c, zpow_natCast]; ring
    rw [hinner, inv_neg, inv_div, div_pow]
  · intro u v
    unfold W stangeSigmaNet3; dsimp [βP, βQ]
    simp only [Int.cast_one, one_mul, mul_one, one_pow]
    have hsign_d : altSign ((u ^ 2 - u * v - u) + (v ^ 2 - u * v - v) +
        (1 - u - v) + u * v + u + v - 1) * altSign u * altSign v = altSign (u * v + u + v) := by
      rw [← altSign_add, ← altSign_add]
      apply altSign_eq_of_emod_eq
      have hu := int_sq_sub_self_emod_two u
      have hv := int_sq_sub_self_emod_two v
      have hrew : (u ^ 2 - u * v - u) + (v ^ 2 - u * v - v) + (1 - u - v) +
          u * v + u + v - 1 + u + v = (u ^ 2 - u) + (v ^ 2 - v) + (u * v + u + v) - 2 * u * v := by ring
      rw [hrew]; omega
    have hβP : (-σ (zP + z) / (σ zP * σ z)) ^ u =
        altSign u * σ (zP + z) ^ u / (σ zP ^ u * σ z ^ u) := by
      rw [neg_eq_neg_one_mul, div_eq_mul_inv, mul_assoc, mul_zpow, mul_zpow, _root_.inv_zpow,
        mul_zpow, div_eq_mul_inv, mul_inv]; unfold altSign; ring
    have hβQ : (-σ (zQ + z) / (σ zQ * σ z)) ^ v =
        altSign v * σ (zQ + z) ^ v / (σ zQ ^ v * σ z ^ v) := by
      rw [neg_eq_neg_one_mul, div_eq_mul_inv, mul_assoc, mul_zpow, mul_zpow, _root_.inv_zpow,
        mul_zpow, div_eq_mul_inv, mul_inv]; unfold altSign; ring
    rw [hβP, hβQ]
    have hcP : σ zP ^ (u ^ 2 - u * v - u) * σ zP ^ u = σ zP ^ (u ^ 2 - u * v) := by
      rw [← zpow_add₀ hP]; congr 1; ring
    have hcQ : σ zQ ^ (v ^ 2 - u * v - v) * σ zQ ^ v = σ zQ ^ (v ^ 2 - u * v) := by
      rw [← zpow_add₀ hQ]; congr 1; ring
    have hcZ : σ z ^ (1 - u - v) * σ z ^ u * σ z ^ v = σ z := by
      rw [← zpow_add₀ hz, ← zpow_add₀ hz, show 1 - u - v + u + v = 1 by ring, zpow_one]
    have hPz_ne : σ (zP + z) ^ u ≠ 0 := zpow_ne_zero _ hPz
    have hQz_ne : σ (zQ + z) ^ v ≠ 0 := zpow_ne_zero _ hQz
    set dW : ℤ := (u ^ 2 - u * v - u) + (v ^ 2 - u * v - v) +
        (1 - u - v) + u * v + u + v - 1
    set denW : ℂ := σ zP ^ (u ^ 2 - u * v - u) * σ zQ ^ (v ^ 2 - u * v - v) *
        σ z ^ (1 - u - v) * σ (zP + zQ) ^ (u * v) * σ (zP + z) ^ u * σ (zQ + z) ^ v
    set sigArg : ℂ := σ ((u : ℂ) * zP + (v : ℂ) * zQ + z)
    have hnum_rew : σ z * (altSign dW * sigArg) *
        (altSign u * σ (zP + z) ^ u) * (altSign v * σ (zQ + z) ^ v) =
        (σ z * σ (zP + z) ^ u * σ (zQ + z) ^ v) *
        (altSign (u * v + u + v) * sigArg) := by
      rw [← hsign_d]; ring
    have hden_rew : denW * (σ zP ^ u * σ z ^ u) * (σ zQ ^ v * σ z ^ v) =
        (σ z * σ (zP + z) ^ u * σ (zQ + z) ^ v) *
        (σ zP ^ (u ^ 2 - u * v) * σ zQ ^ (v ^ 2 - u * v) * σ (zP + zQ) ^ (u * v)) := by
      dsimp [denW]
      rw [← hcP, ← hcQ]
      calc (σ zP ^ (u ^ 2 - u * v - u) * σ zQ ^ (v ^ 2 - u * v - v) *
              σ z ^ (1 - u - v) * σ (zP + zQ) ^ (u * v) * σ (zP + z) ^ u * σ (zQ + z) ^ v) *
            (σ zP ^ u * σ z ^ u) * (σ zQ ^ v * σ z ^ v)
          = (σ z ^ (1 - u - v) * σ z ^ u * σ z ^ v) * σ (zP + z) ^ u * σ (zQ + z) ^ v *
              (σ zP ^ (u ^ 2 - u * v - u) * σ zP ^ u * (σ zQ ^ (v ^ 2 - u * v - v) * σ zQ ^ v) *
                σ (zP + zQ) ^ (u * v)) := by ring
        _ = (σ z * σ (zP + z) ^ u * σ (zQ + z) ^ v) *
              (σ zP ^ (u ^ 2 - u * v - u) * σ zP ^ u * (σ zQ ^ (v ^ 2 - u * v - v) * σ zQ ^ v) *
                σ (zP + zQ) ^ (u * v)) := by rw [hcZ]
    have hfac_ne : σ z * σ (zP + z) ^ u * σ (zQ + z) ^ v ≠ 0 :=
      mul_ne_zero (mul_ne_zero hz hPz_ne) hQz_ne
    calc σ z * (altSign dW * sigArg / denW) *
          (altSign u * σ (zP + z) ^ u / (σ zP ^ u * σ z ^ u)) *
          (altSign v * σ (zQ + z) ^ v / (σ zQ ^ v * σ z ^ v))
        = (σ z * (altSign dW * sigArg) * (altSign u * σ (zP + z) ^ u) * (altSign v * σ (zQ + z) ^ v)) /
          (denW * (σ zP ^ u * σ z ^ u) * (σ zQ ^ v * σ z ^ v)) := by ring
      _ = (altSign (u * v + u + v) * sigArg) /
          (σ zP ^ (u ^ 2 - u * v) * σ zQ ^ (v ^ 2 - u * v) * σ (zP + zQ) ^ (u * v)) := by
          rw [hnum_rew, hden_rew, mul_div_mul_left _ _ hfac_ne]

/-- 4-factor index pairs `(a_i(j,k), b_i(j,k))` (`main.tex:339–344`). -/
def indexPairA (a0 b0 j k : ℤ) : Fin 4 → ℤ
  | 0 => j
  | 1 => k
  | 2 => j * a0 - k * b0
  | 3 => k * a0 + j * b0

def indexPairB (a0 b0 inv2 j k : ℤ) : Fin 4 → ℤ
  | 0 => -k * inv2
  | 1 => j * inv2
  | 2 => (j * b0 + k * a0) * inv2
  | 3 => (k * b0 - j * a0) * inv2

/-- Exact cancellation of `∑ a_i b_i = 0`, `∑ a_i² = (j²+k²) κ₀ ℓ`, `∑ b_i² = (j²+k²) inv₂² κ₀ ℓ`. -/
theorem indexPair_quad_identities (ℓ a0 b0 κ0 inv2 j k : ℤ)
    (hκ : 1 + a0 ^ 2 + b0 ^ 2 = κ0 * ℓ) :
    (∑ i : Fin 4, indexPairA a0 b0 j k i * indexPairB a0 b0 inv2 j k i) = 0 ∧
    (∑ i : Fin 4, indexPairA a0 b0 j k i ^ 2) = (j ^ 2 + k ^ 2) * κ0 * ℓ ∧
    (∑ i : Fin 4, indexPairB a0 b0 inv2 j k i ^ 2) = (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, indexPairA, indexPairB]; ring
  · simp [Fin.sum_univ_four, indexPairA]; linear_combination (j ^ 2 + k ^ 2) * hκ
  · simp [Fin.sum_univ_four, indexPairB]; linear_combination (j ^ 2 + k ^ 2) * inv2 ^ 2 * hκ

/-- **Exact `sProd_sigma` equality combining Steps 1, 2, and 3a (`main.tex:446`)**. -/
theorem sProd_sigma_eq_factorized {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ_odd : Odd ℓ)
    {q q8 : ℂ} (hq : ‖q‖ < 1) (hq8 : q8 ^ 8 = q) (hq8_ne : q8 ≠ 0)
    (a0 b0 κ0 xsec : ℤ) (hκ : 1 + a0 ^ 2 + b0 ^ 2 = κ0 * (ℓ : ℤ))
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hMMT : M * Mᵀ = (ℓ : ℤ) • 1)
    (hV_eq : ∀ w : Fin 4 → ZMod ℓ,
      w ∈ VSubgroup M ℓ ↔
        ∃ j k : ZMod ℓ, ∀ i : Fin 4,
          w i = (indexPairA a0 b0 j.val k.val i + xsec * indexPairB a0 b0 (((ℓ + 1) / 2 : ℕ) : ℤ) j.val k.val i : ℤ))
    (hP : sigmaNormProd q (2 / (ℓ : ℂ)) ≠ 0)
    (hQ : sigmaNormProd q ((xsec : ℂ) * (2 / (ℓ : ℂ))) ≠ 0)
    (hPQ : sigmaNormProd q (2 / (ℓ : ℂ) + (xsec : ℂ) * (2 / (ℓ : ℂ))) ≠ 0)
    (z tval : Fin 4 → ℂ) :
    let σ := sigmaNormProd q
    let zP : ℂ := 2 / (ℓ : ℂ)
    let zQ : ℂ := (xsec : ℂ) * zP
    let inv2 : ℤ := ((ℓ + 1) / 2 : ℕ)
    let γP : ℂ := -σ zP ^ ℓ
    let γQ : ℂ := -σ zQ ^ ℓ
    let Ξ : ℂ := γP ^ κ0 * γQ ^ (inv2 ^ 2 * κ0)
    let fTilde : ℤ → ℤ → Fin 4 → ℂ := fun u v i =>
      altSign (u * v + u + v) * (tval i / σ (z i)) *
        σ ((u : ℂ) * zP + (v : ℂ) * zQ + z i) /
          (σ zP ^ (u ^ 2 - u * v) * σ zQ ^ (v ^ 2 - u * v) * σ (zP + zQ) ^ (u * v))
    (∑ j : Fin ℓ, ∑ k : Fin ℓ,
        Ξ ^ (j.val ^ 2 + k.val ^ 2) *
          ∏ i : Fin 4, fTilde (indexPairA a0 b0 j.val k.val i)
                              (indexPairB a0 b0 inv2 j.val k.val i) i) =
      (∏ i : Fin 4, tval i / σ (z i)) *
      (epsM M * (ℓ : ℂ) ^ 2 *
        (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0) ^ 4 *
        ∏ j : Fin 4, sigmaNormProd (q ^ ℓ) (∑ i : Fin 4, (M j i : ℂ) * z i)) := by
  intro σ zP zQ inv2 γP γQ Ξ fTilde
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  obtain ⟨tℓ, htℓ⟩ := hℓ_odd
  have hℓ_int : (ℓ : ℤ) = 2 * (tℓ : ℤ) + 1 := by exact_mod_cast htℓ
  have hterm_cancel : ∀ j k : ℤ,
      Ξ ^ (j ^ 2 + k ^ 2) *
        ∏ i : Fin 4, fTilde (indexPairA a0 b0 j k i) (indexPairB a0 b0 inv2 j k i) i =
      (∏ i : Fin 4, tval i / σ (z i)) *
        ∏ i : Fin 4, σ (z i + (((indexPairA a0 b0 j k i + xsec * indexPairB a0 b0 inv2 j k i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))) := by
    intro j k
    set a := indexPairA a0 b0 j k
    set b := indexPairB a0 b0 inv2 j k
    have ⟨hab, ha2, hb2⟩ := indexPair_quad_identities ℓ a0 b0 κ0 inv2 j k hκ
    have hΞ_eq : Ξ ^ (j ^ 2 + k ^ 2) =
        altSign ((j ^ 2 + k ^ 2) * κ0 + (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0) *
          σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) *
          σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ) := by
      dsimp [Ξ, γP, γQ]
      have hgp : (-σ zP ^ ℓ) ^ κ0 = altSign κ0 * σ zP ^ (κ0 * ℓ) := by
        rw [neg_eq_neg_one_mul, mul_zpow, ← zpow_natCast (σ zP) ℓ, ← _root_.zpow_mul]
        unfold altSign; congr 2; ring
      have hgq : (-σ zQ ^ ℓ) ^ (inv2 ^ 2 * κ0) =
          altSign (inv2 ^ 2 * κ0) * σ zQ ^ (inv2 ^ 2 * κ0 * ℓ) := by
        rw [neg_eq_neg_one_mul, mul_zpow, ← zpow_natCast (σ zQ) ℓ, ← _root_.zpow_mul]
        unfold altSign; congr 2; ring
      rw [hgp, hgq, mul_zpow, mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul]
      have hs1 : altSign κ0 ^ (j ^ 2 + k ^ 2) = altSign ((j ^ 2 + k ^ 2) * κ0) := by
        unfold altSign; rw [← _root_.zpow_mul]; congr 1; ring
      have hs2 : altSign (inv2 ^ 2 * κ0) ^ (j ^ 2 + k ^ 2) =
          altSign ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0) := by
        unfold altSign; rw [← _root_.zpow_mul]; congr 1; ring
      rw [hs1, hs2, altSign_add]
      have he1 : κ0 * (ℓ : ℤ) * (j ^ 2 + k ^ 2) = (j ^ 2 + k ^ 2) * κ0 * (ℓ : ℤ) := by ring
      have he2 : inv2 ^ 2 * κ0 * (ℓ : ℤ) * (j ^ 2 + k ^ 2) =
          (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * (ℓ : ℤ) := by ring
      rw [he1, he2]; ring
    have hsign_cancel :
        altSign ((j ^ 2 + k ^ 2) * κ0 + (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0) *
          (∏ i : Fin 4, altSign (a i * b i + a i + b i)) = 1 := by
      rw [show (∏ i : Fin 4, altSign (a i * b i + a i + b i)) =
        altSign (∑ i : Fin 4, (a i * b i + a i + b i)) by
          unfold altSign; exact prod_zpow_eq_zpow_sum Finset.univ _ (by norm_num)]
      rw [← altSign_add]
      apply (altSign_eq_of_emod_eq (b := 0) ?_).trans (by simp [altSign])
      have hsum_a : (∑ i : Fin 4, a i) % 2 = ((j ^ 2 + k ^ 2) * κ0) % 2 := by
        have h1 : (∑ i : Fin 4, a i) % 2 = (∑ i : Fin 4, a i ^ 2) % 2 := by
          have hd : (2 : ℤ) ∣ ∑ i : Fin 4, (a i ^ 2 - a i) :=
            Finset.dvd_sum fun i _ => by have := int_sq_sub_self_emod_two (a i); omega
          rw [Finset.sum_sub_distrib] at hd; omega
        rw [h1, ha2, hℓ_int, show (j ^ 2 + k ^ 2) * κ0 * (2 * (tℓ : ℤ) + 1) =
          2 * ((j ^ 2 + k ^ 2) * κ0 * (tℓ : ℤ)) + (j ^ 2 + k ^ 2) * κ0 by ring]; omega
      have hsum_b : (∑ i : Fin 4, b i) % 2 = ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0) % 2 := by
        have h1 : (∑ i : Fin 4, b i) % 2 = (∑ i : Fin 4, b i ^ 2) % 2 := by
          have hd : (2 : ℤ) ∣ ∑ i : Fin 4, (b i ^ 2 - b i) :=
            Finset.dvd_sum fun i _ => by have := int_sq_sub_self_emod_two (b i); omega
          rw [Finset.sum_sub_distrib] at hd; omega
        rw [h1, hb2, hℓ_int, show (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * (2 * (tℓ : ℤ) + 1) =
          2 * ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * (tℓ : ℤ)) + (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 by ring]; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hab]; omega
    have hden_eq :
        ∏ i : Fin 4, (σ zP ^ (a i ^ 2 - a i * b i) * σ zQ ^ (b i ^ 2 - a i * b i) *
          σ (zP + zQ) ^ (a i * b i)) =
        σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        prod_zpow_eq_zpow_sum _ _ hP, prod_zpow_eq_zpow_sum _ _ hQ, prod_zpow_eq_zpow_sum _ _ hPQ,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, hab, ha2, hb2]
      simp; rfl
    have harg : ∀ i : Fin 4,
        (a i : ℂ) * zP + (b i : ℂ) * zQ + z i =
        z i + (((a i + xsec * b i : ℤ) : ℂ) * (2 / (ℓ : ℂ))) := fun i => by
      dsimp [zP, zQ]; push_cast; ring
    have hd_ne : σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) *
        σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hP) (zpow_ne_zero _ hQ)
    rw [hΞ_eq]
    have hprod_sig :
        (∏ i : Fin 4, σ ((a i : ℂ) * zP + (b i : ℂ) * zQ + z i)) =
        ∏ i : Fin 4, σ (z i + (((a i + xsec * b i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))) :=
      Finset.prod_congr rfl fun i _ => congrArg σ (harg i)
    have hprod_f :
        (∏ i : Fin 4, fTilde (a i) (b i) i) =
        ((∏ i : Fin 4, altSign (a i * b i + a i + b i)) *
          (∏ i : Fin 4, tval i / σ (z i)) *
          (∏ i : Fin 4, σ (z i + (((a i + xsec * b i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))))) /
          (σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ)) := by
      calc ∏ i : Fin 4, fTilde (a i) (b i) i
          = (∏ i : Fin 4, (altSign (a i * b i + a i + b i) * (tval i / σ (z i)) *
              σ ((a i : ℂ) * zP + (b i : ℂ) * zQ + z i))) /
            (∏ i : Fin 4, (σ zP ^ (a i ^ 2 - a i * b i) * σ zQ ^ (b i ^ 2 - a i * b i) *
              σ (zP + zQ) ^ (a i * b i))) := by
              dsimp [fTilde]; exact Finset.prod_div_distrib _ _
        _ = ((∏ i : Fin 4, altSign (a i * b i + a i + b i)) *
              (∏ i : Fin 4, tval i / σ (z i)) *
              (∏ i : Fin 4, σ ((a i : ℂ) * zP + (b i : ℂ) * zQ + z i))) /
            (σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hden_eq]
        _ = ((∏ i : Fin 4, altSign (a i * b i + a i + b i)) *
              (∏ i : Fin 4, tval i / σ (z i)) *
              (∏ i : Fin 4, σ (z i + (((a i + xsec * b i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))))) /
            (σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ)) := by
            rw [hprod_sig]
    rw [hprod_f]
    calc altSign ((j ^ 2 + k ^ 2) * κ0 + (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0) *
          σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ) *
          (((∏ i : Fin 4, altSign (a i * b i + a i + b i)) *
            (∏ i : Fin 4, tval i / σ (z i)) *
            (∏ i : Fin 4, σ (z i + (((a i + xsec * b i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))))) /
            (σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ)))
        = (altSign ((j ^ 2 + k ^ 2) * κ0 + (j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0) *
            ∏ i : Fin 4, altSign (a i * b i + a i + b i)) *
          ((σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ)) /
            (σ zP ^ ((j ^ 2 + k ^ 2) * κ0 * ℓ) * σ zQ ^ ((j ^ 2 + k ^ 2) * inv2 ^ 2 * κ0 * ℓ))) *
          ((∏ i : Fin 4, tval i / σ (z i)) *
            ∏ i : Fin 4, σ (z i + (((a i + xsec * b i : ℤ) : ℂ) * (2 / (ℓ : ℂ))))) := by ring
      _ = (∏ i : Fin 4, tval i / σ (z i)) *
            ∏ i : Fin 4, σ (z i + (((a i + xsec * b i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))) := by
          rw [hsign_cancel, div_self hd_ne, one_mul, one_mul]
  have hterm_nat : ∀ p : Fin ℓ × Fin ℓ,
      Ξ ^ (p.1.val ^ 2 + p.2.val ^ 2) *
        ∏ i : Fin 4, fTilde (indexPairA a0 b0 p.1.val p.2.val i)
                            (indexPairB a0 b0 inv2 p.1.val p.2.val i) i =
      (∏ i : Fin 4, tval i / σ (z i)) *
        ∏ i : Fin 4, σ (z i + (((indexPairA a0 b0 p.1.val p.2.val i +
          xsec * indexPairB a0 b0 inv2 p.1.val p.2.val i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))) := fun p => by
    have h1 := hterm_cancel (p.1.val : ℤ) (p.2.val : ℤ)
    have hp_exp : Ξ ^ (p.1.val ^ 2 + p.2.val ^ 2) = Ξ ^ ((p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2) := by
      rw [← zpow_natCast Ξ (p.1.val ^ 2 + p.2.val ^ 2)]; push_cast; rfl
    rw [hp_exp]; exact h1
  rw [← Finset.sum_product']
  calc ∑ p ∈ (Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin ℓ)),
        Ξ ^ (p.1.val ^ 2 + p.2.val ^ 2) *
          ∏ i : Fin 4, fTilde (indexPairA a0 b0 p.1.val p.2.val i)
                              (indexPairB a0 b0 inv2 p.1.val p.2.val i) i
      = (∏ i : Fin 4, tval i / σ (z i)) *
          ∑ p : Fin ℓ × Fin ℓ,
            ∏ i : Fin 4, σ (z i + (((indexPairA a0 b0 p.1.val p.2.val i +
              xsec * indexPairB a0 b0 inv2 p.1.val p.2.val i : ℤ) : ℂ) * (2 / (ℓ : ℂ)))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hterm_nat p
    _ = _ := by
        congr 1
        have hσ_mod : ∀ (u : ℂ) (x : ℤ),
            σ (u + (x : ℂ) * (2 / (ℓ : ℂ))) = σ (u + 2 * (((x : ZMod ℓ).val : ℂ) / (ℓ : ℂ))) := by
          intro u x
          have hd : (ℓ : ℤ) ∣ (x - ((x : ZMod ℓ).val : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; simp
          obtain ⟨m, hm⟩ := hd
          have hx : x = ((x : ZMod ℓ).val : ℤ) + (ℓ : ℤ) * m := by linarith
          have hshift : u + (x : ℂ) * (2 / (ℓ : ℂ)) =
              (u + 2 * (((x : ZMod ℓ).val : ℂ) / (ℓ : ℂ))) + (m : ℂ) * 2 := by
            have : (x : ℂ) = ((x : ZMod ℓ).val : ℂ) + (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hx
            rw [this]; field_simp [hℓc]; ring
          rw [hshift]
          exact sigmaNormProd_add_int_mul_two q (u + 2 * (((x : ZMod ℓ).val : ℂ) / (ℓ : ℂ))) m
        let idxToV : Fin ℓ × Fin ℓ → Fin 4 → ZMod ℓ := fun p i =>
          (indexPairA a0 b0 p.1.val p.2.val i + xsec * indexPairB a0 b0 inv2 p.1.val p.2.val i : ℤ)
        have hsurj_V : ∀ w ∈ VSubgroup M ℓ, ∃ p ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)), idxToV p = w := by
          intro w hw
          obtain ⟨j, k, hjk⟩ := (hV_eq w).mp hw
          refine ⟨(⟨j.val, ZMod.val_lt j⟩, ⟨k.val, ZMod.val_lt k⟩), Finset.mem_univ _, ?_⟩
          ext i; exact (hjk i).symm
        have hmap_V : ∀ p : Fin ℓ × Fin ℓ, idxToV p ∈ VSubgroup M ℓ := fun p =>
          (hV_eq _).mpr ⟨(p.1.val : ZMod ℓ), (p.2.val : ZMod ℓ), fun i => by
            dsimp [idxToV]
            have h1 : ((p.1.val : ZMod ℓ).val : ℤ) = (p.1.val : ℤ) := by
              exact_mod_cast ZMod.val_natCast_of_lt p.1.isLt
            have h2 : ((p.2.val : ZMod ℓ).val : ℤ) = (p.2.val : ℤ) := by
              exact_mod_cast ZMod.val_natCast_of_lt p.2.isLt
            have hinv2 : inv2 = ((ℓ : ℤ) + 1) / 2 := by dsimp [inv2]
            rw [h1, h2, hinv2]⟩
        have hcard_eq : (Finset.univ : Finset (Fin ℓ × Fin ℓ)).card = (VSubgroup M ℓ).card := by
          rw [card_VSubgroup_eq_sq M hMMT]; simp [sq]
        have hbij_V : Set.BijOn idxToV (Finset.univ : Finset (Fin ℓ × Fin ℓ)) (VSubgroup M ℓ) :=
          ⟨fun p _ => hmap_V p,
           Finset.injOn_of_surjOn_of_card_le idxToV (fun p _ => hmap_V p) (fun w hw => hsurj_V w hw) hcard_eq.le,
           fun w hw => hsurj_V w hw⟩
        have hsum_V :
            (∑ p : Fin ℓ × Fin ℓ,
              ∏ i : Fin 4, σ (z i + (((indexPairA a0 b0 p.1.val p.2.val i +
                xsec * indexPairB a0 b0 inv2 p.1.val p.2.val i : ℤ) : ℂ) * (2 / (ℓ : ℂ))))) =
            ∑ w ∈ VSubgroup M ℓ, ∏ i : Fin 4, σ (z i + 2 * ((w i).val : ℂ) / (ℓ : ℂ)) := by
          refine Finset.sum_bij (fun p _ => idxToV p)
            (fun p _ => hmap_V p)
            (fun p₁ _ p₂ _ h => hbij_V.injOn (Finset.mem_univ _) (Finset.mem_univ _) h)
            (fun w hw => let ⟨p, hp, hpe⟩ := hsurj_V w hw; ⟨p, hp, hpe⟩)
            (fun p _ => Finset.prod_congr rfl fun i _ => ?_)
          have := hσ_mod (z i) (indexPairA a0 b0 p.1.val p.2.val i + xsec * indexPairB a0 b0 inv2 p.1.val p.2.val i)
          simpa [idxToV, mul_div_assoc] using this
        rw [hsum_V, step1_step2_sigma_factorization ⟨tℓ, htℓ⟩ hq hq8 hq8_ne M hMMT z]

/-! ## Section 4: Step 3b (Analytic `c₄` ↔ `Δ(q^ℓ)/Δ(q)` ↔ `FourFactorVeluLink ℂ`) -/

/-- Exact analytic quartic-jet coefficient `c₄` from `thm:velu` (`main.tex:448`). -/
noncomputable def c4Analytic (M : Matrix (Fin 4) (Fin 4) ℤ) (ℓ : ℕ) (q q8 : ℂ) : ℂ :=
  epsM M * (ℓ : ℂ) ^ 2 *
    (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0) ^ 4

/-- **Step 3b (`main.tex:450–452`)**: `c4Analytic(M, ℓ, q, q₈)² = ℓ⁴ · Δ(q^ℓ) / Δ(q)`. -/
theorem c4Analytic_sq_eq_ell4_cusp_ratio {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    {q q8 : ℂ} (hq : ‖q‖ < 1) (hq8 : q8 ^ 8 = q)
    (M : Matrix (Fin 4) (Fin 4) ℤ) :
    (c4Analytic M ℓ q q8) ^ 2 =
      (ℓ : ℂ) ^ 4 *
        (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ) /
         UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q) := by
  have hball : q ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  have hqℓ_norm : ‖q ^ ℓ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hℓ_pos.ne'
  have hballℓ : q ^ ℓ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hqℓ_norm
  have hq8ℓ : (q8 ^ ℓ) ^ 8 = q ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul, hq8]
  have heps2 : epsM M ^ 2 = 1 := by unfold epsM; rw [sq]; exact altSign_sq _
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1 := theta1Prod_deriv_zero_pow_eight_eq_256_discriminant hball hq8
  have h2 := theta1Prod_deriv_zero_pow_eight_eq_256_discriminant hballℓ hq8ℓ
  have hratio :
      (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0) ^ 8 =
      UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ) /
        UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
    have hrewrite : deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0 =
        (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / (Real.pi : ℂ)) /
        (deriv (theta1Prod q q8) 0 / (Real.pi : ℂ)) := by field_simp [hpi]
    rw [hrewrite, div_pow, h2, h1, mul_div_mul_left _ _ (by norm_num : (256 : ℂ) ≠ 0)]
  unfold c4Analytic
  calc (epsM M * (ℓ : ℂ) ^ 2 *
          (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0) ^ 4) ^ 2
      = epsM M ^ 2 * (ℓ : ℂ) ^ 4 *
          (deriv (theta1Prod (q ^ ℓ) (q8 ^ ℓ)) 0 / deriv (theta1Prod q q8) 0) ^ 8 := by ring
    _ = (ℓ : ℂ) ^ 4 *
          (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ) /
           UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q) := by
        rw [heps2, one_mul, hratio]

/-- **Constructs a genuine `FourFactorVeluLink ℂ` whose `.c4` IS literally `c4Analytic`**. -/
noncomputable def fourFactorVeluLink_of_complex_tate {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    {q q8 : ℂ} (hq : ‖q‖ < 1) (hq8 : q8 ^ 8 = q)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (a b a' b' : ℂ)
    (hsmooth : shortDelta a b ≠ 0) (hsmooth' : shortDelta a' b' ≠ 0)
    (hE : shortDelta a b = 256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q)
    (hE' : shortDelta a' b' =
      (ℓ : ℂ) ^ 12 * (256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ))) :
    FourFactorVeluLink ℂ where
  a := a
  b := b
  a' := a'
  b' := b'
  ell := (ℓ : ℂ)
  c4 := c4Analytic M ℓ q q8
  smooth_E := hsmooth
  smooth_E' := hsmooth'
  ell_ne_zero := by exact_mod_cast hℓ_pos.ne'
  c4_sq_eq := by
    have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
    rw [c4Analytic_sq_eq_ell4_cusp_ratio hℓ_pos hq hq8 M, hE, hE']
    have h256 : (256 : ℂ) ≠ 0 := by norm_num
    field_simp [hℓc, h256]

/-- **Complex `MvPowerSeries (Fin 4) ℂ` quartic-jet theorem**. -/
theorem complex_sprod_quartic_leading_form {ℓ : ℕ}
    (q q8 : ℂ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (F : MvPowerSeries (Fin 4) ℂ) (hF0 : MvPowerSeries.constantCoeff F = 1)
    (H : Fin 4 → MvPowerSeries (Fin 4) ℂ)
    (hH : ∀ i d, FormalGroupJet.totDeg d < 2 → MvPowerSeries.coeff d (H i) = 0)
    (S : Fin 4 → MvPowerSeries (Fin 4) ℂ)
    (hS0 : ∀ i d, FormalGroupJet.totDeg d < 1 → MvPowerSeries.coeff d (S i) = 0)
    (hSL : ∀ i d, FormalGroupJet.totDeg d = 1 →
      MvPowerSeries.coeff d (S i) =
        MvPowerSeries.coeff d (∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * (MvPowerSeries.X j + H j))) :
    let P := F * MvPowerSeries.C (c4Analytic M ℓ q q8) * ∏ i : Fin 4, S i
    let P₀ := MvPowerSeries.C (c4Analytic M ℓ q q8) *
      ∏ i : Fin 4, ∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * MvPowerSeries.X j
    (∀ d, FormalGroupJet.totDeg d < 4 → MvPowerSeries.coeff d P = 0) ∧
    (∀ d, FormalGroupJet.totDeg d = 4 → MvPowerSeries.coeff d P = MvPowerSeries.coeff d P₀) := by
  let Mℂ : Matrix (Fin 4) (Fin 4) ℂ := M.map (Int.castRingHom ℂ)
  let L : Fin 4 → MvPowerSeries (Fin 4) ℂ :=
    fun i => ∑ j : Fin 4, MvPowerSeries.C (Mℂ i j) * MvPowerSeries.X j
  have hsub : ∀ i, (∀ d, FormalGroupJet.totDeg d < 1 → MvPowerSeries.coeff d (L i) = 0) ∧
      (∀ d, FormalGroupJet.totDeg d = 1 → MvPowerSeries.coeff d (S i) = MvPowerSeries.coeff d (L i)) := by
    intro i
    have ⟨hL0, _, hLz⟩ := FormalGroupJet.linear_form_subst_uniformizer Mℂ H hH i
    exact ⟨hL0, fun d hd => (hSL i d hd).trans (hLz d hd)⟩
  exact FormalGroupJet.four_factor_sigma_leading_form F (c4Analytic M ℓ q q8) S L
    hF0 hS0 (fun i => (hsub i).1) (fun i => (hsub i).2)

end VeluHalf2.ComplexTateStep123
