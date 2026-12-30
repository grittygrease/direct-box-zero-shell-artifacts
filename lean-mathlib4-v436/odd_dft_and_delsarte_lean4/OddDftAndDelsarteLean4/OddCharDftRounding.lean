import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace OddDftAndDelsarteLean4

open scoped BigOperators
open Complex

noncomputable section

/-! ### Part 1: Exact Odd-Character DFT Rounding over `(ZMod q)ˣ` -/

/-- Phase factor `exp(2π i k s / (2 m))` for the DFT of order `2 m = q - 1`. -/
def dftPhase (m : ℕ) (k s : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ) / (2 * (m : ℂ)))

/-- Odd-character DFT sum `S_k = ∑_{s=0}^{2m-1} N(g^s) exp(2π i k s / (2m))`. -/
def oddDft {q : ℕ} (m : ℕ) (g : (ZMod q)ˣ) (N : ZMod q → ℤ) (k : ℕ) : ℂ :=
  ∑ s : Fin (2 * m),
    (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) * dftPhase m (k : ℤ) (s : ℤ)

/-- Reconstructed signed pair count from odd-character DFT values `S̃ j` at `k = 2j + 1`. -/
def oddDftRecon (m : ℕ) (S : Fin m → ℂ) (t : Fin (2 * m)) : ℂ :=
  (1 / (m : ℂ)) * ∑ j : Fin m, dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) * S j

/-- Exact signed pair multiplicity `M_t = N(g^t) - N(-g^t)`. -/
def signedPairCount {q : ℕ} (g : (ZMod q)ˣ) (N : ZMod q → ℤ) (t : ℕ) : ℤ :=
  N ((g ^ t : (ZMod q)ˣ) : ZMod q) - N (-((g ^ t : (ZMod q)ˣ) : ZMod q))

lemma norm_dftPhase (m : ℕ) (k s : ℤ) : ‖dftPhase m k s‖ = 1 := by
  unfold dftPhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ) / (2 * (m : ℂ)) =
      ((2 * Real.pi * (k : ℝ) * (s : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma dftPhase_mul (m : ℕ) (k₁ s₁ k₂ s₂ : ℤ) :
    dftPhase m k₁ s₁ * dftPhase m k₂ s₂ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((k₁ * s₁ + k₂ * s₂ : ℤ) : ℂ) / (2 * (m : ℂ))) := by
  unfold dftPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma dftPhase_neg_conj (m : ℕ) (k s : ℤ) :
    starRingEnd ℂ (dftPhase m k s) = dftPhase m (-k) s := by
  unfold dftPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast, map_natCast]
  push_cast
  ring

lemma dftPhase_add_period {m : ℕ} (hm : 0 < m) (k s : ℤ) :
    dftPhase m (k + 2 * (m : ℤ)) s = dftPhase m k s := by
  unfold dftPhase
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2m : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hmC
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((k + 2 * (m : ℤ) : ℤ) : ℂ) * (s : ℂ) /
        (2 * (m : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ) / (2 * (m : ℂ)) +
        (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [h2m]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma dftPhase_sub_period {m : ℕ} (hm : 0 < m) (k s : ℤ) :
    dftPhase m (2 * (m : ℤ) - k) s = dftPhase m (-k) s := by
  have h := dftPhase_add_period hm (-k) s
  have hrew : -k + 2 * (m : ℤ) = 2 * (m : ℤ) - k := by ring
  rwa [hrew] at h

/-- Conjugate symmetry of exact odd-character DFT values:
`S_{q-1-k} = conj(S_k)` with `q - 1 = 2m` and `k = 2j + 1`. -/
theorem oddDft_conj_symm {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (N : ZMod q → ℤ)
    (j : Fin m) :
    oddDft m g N (2 * (m - 1 - (j : ℕ)) + 1) = starRingEnd ℂ (oddDft m g N (2 * (j : ℕ) + 1)) := by
  have hidx : ((2 * (m - 1 - (j : ℕ)) + 1 : ℕ) : ℤ) =
      2 * (m : ℤ) - ((2 * (j : ℕ) + 1 : ℕ) : ℤ) := by
    omega
  unfold oddDft
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [map_mul, map_intCast, dftPhase_neg_conj, hidx, dftPhase_sub_period hm]

/-- Odd-character orthogonality sum over `k = 2j + 1` for `j ∈ Fin m`. -/
lemma sum_odd_phase_eq {m : ℕ} (hm : 0 < m) (u t : Fin (2 * m)) :
    (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) ((u : ℤ) - (t : ℤ))) =
      if (u : ℕ) = (t : ℕ) then (m : ℂ)
      else if (u : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (u : ℕ) + m then -(m : ℂ)
      else 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2mC : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hmC
  let d : ℤ := (u : ℤ) - (t : ℤ)
  let base : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (2 * (m : ℂ)))
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (m : ℂ))
  have hterm : ∀ j : Fin m,
      dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d = base * ω ^ (j : ℕ) := by
    intro j
    unfold dftPhase
    dsimp [base, ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hmC, h2mC]
    ring
  have hsum_eq : (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d) =
      base * ∑ j ∈ Finset.range m, ω ^ j := by
    calc (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d)
        = ∑ j : Fin m, base * ω ^ (j : ℕ) := Finset.sum_congr rfl (fun j _ => hterm j)
      _ = base * ∑ j : Fin m, ω ^ (j : ℕ) := by rw [← Finset.mul_sum]
      _ = base * ∑ j ∈ Finset.range m, ω ^ j := by rw [Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) d) = _
  rw [hsum_eq]
  have hω_pow : ω ^ m = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hexp : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (m : ℂ)) =
        (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hmC]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  by_cases h1 : (u : ℕ) = (t : ℕ)
  · simp only [h1, ↓reduceIte]
    have hd0 : d = 0 := by dsimp [d]; omega
    have hbase1 : base = 1 := by simp [base, hd0]
    have hω1 : ω = 1 := by simp [ω, hd0]
    simp [hbase1, hω1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (u : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (u : ℕ) + m
    · simp only [h2, ↓reduceIte]
      rcases h2 with hpos | hneg
      · have hd : d = (m : ℤ) := by dsimp [d]; omega
        have hω1 : ω = 1 := by
          dsimp [ω]
          rw [hd]
          have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) / (m : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I := by
            push_cast
            field_simp [hmC]
          rw [this, Complex.exp_two_pi_mul_I]
        have hbase_neg : base = -1 := by
          dsimp [base]
          rw [hd]
          have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) / (2 * (m : ℂ)) =
              (Real.pi : ℂ) * Complex.I := by
            push_cast
            field_simp [hmC, h2mC]
          rw [this, Complex.exp_pi_mul_I]
        simp [hbase_neg, hω1]
      · have hd : d = -(m : ℤ) := by dsimp [d]; omega
        have hω1 : ω = 1 := by
          dsimp [ω]
          rw [hd]
          push_cast
          have : 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) / (m : ℂ) =
              ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            field_simp [hmC]
            push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        have hbase_neg : base = -1 := by
          dsimp [base]
          rw [hd]
          push_cast
          have : 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) / (2 * (m : ℂ)) =
              -((Real.pi : ℂ) * Complex.I) := by
            field_simp [hmC, h2mC]
          rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        simp [hbase_neg, hω1]
    · simp only [h2, ↓reduceIte]
      have hω_ne : ω ≠ 1 := by
        intro hω1
        dsimp [ω] at hω1
        rw [Complex.exp_eq_one_iff] at hω1
        obtain ⟨n, hn⟩ := hω1
        have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hd_eq : (d : ℂ) / (m : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ hpiI
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (m : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (m : ℂ) := by ring
            _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
        have hd_mul : (d : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp hd_eq
        have hd_int : d = n * (m : ℤ) := by exact_mod_cast hd_mul
        have hu_lt : (u : ℕ) < 2 * m := u.isLt
        have ht_lt : (t : ℕ) < 2 * m := t.isLt
        have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by
          have : -(2 * (m : ℤ)) < n * (m : ℤ) ∧ n * (m : ℤ) < 2 * (m : ℤ) := by
            constructor <;> omega
          have h1' : -2 < n := by nlinarith
          have h2' : n < 2 := by nlinarith
          omega
        rcases hn_cases with rfl | rfl | rfl
        · exact h2 (Or.inr (by dsimp [d] at hd_int; omega))
        · exact h1 (by dsimp [d] at hd_int; omega)
        · exact h2 (Or.inl (by dsimp [d] at hd_int; omega))
      rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div, mul_zero]

/-- **Theorem 1 (Exact Odd-DFT Inversion Identity):**
For any odd `q = 2m + 1` (`m > 0`), any unit `g : (ZMod q)ˣ` with `g^m = -1`,
any integer weighting `N : ZMod q → ℤ`, and any `t : Fin (2m)`:
`(2 / (q - 1)) * ∑_{k odd} exp(-2π i k t / (q - 1)) S_k = N(g^t) - N(-g^t)`. -/
theorem odd_dft_inversion {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (hgm : g ^ m = -1)
    (N : ZMod q → ℤ) (t : Fin (2 * m)) :
    oddDftRecon m (fun j => oddDft m g N (2 * (j : ℕ) + 1)) t =
      (signedPairCount g N (t : ℕ) : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold oddDftRecon oddDft
  have hswap :
      (∑ j : Fin m, dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
          ∑ s : Fin (2 * m), (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
            dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ)) =
      ∑ s : Fin (2 * m), (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
          ∑ j : Fin m, dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) ((s : ℤ) - (t : ℤ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro s _
    refine Finset.sum_congr rfl ?_
    intro j _
    have hph : dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
        dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ) =
        dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) ((s : ℤ) - (t : ℤ)) := by
      rw [dftPhase_mul]
      unfold dftPhase
      congr 1
      push_cast
      ring
    calc dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
            ((N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
              dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ))
        = (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
            (dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
              dftPhase m ((2 * (j : ℕ) + 1 : ℕ) : ℤ) (s : ℤ)) := by ring
      _ = _ := by rw [hph]
  rw [hswap]
  simp_rw [sum_odd_phase_eq hm]
  let tOpp : Fin (2 * m) :=
    if hlt : (t : ℕ) < m then ⟨(t : ℕ) + m, by omega⟩ else ⟨(t : ℕ) - m, by omega⟩
  have htOpp_ne : tOpp ≠ t := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [tOpp] at this
    split_ifs at this <;> simp at this <;> omega
  have hg2m : g ^ (2 * m) = 1 := by
    rw [show 2 * m = m + m by omega, pow_add, hgm]
    simp
  have hg_tOpp : g ^ (tOpp : ℕ) = -(g ^ (t : ℕ)) := by
    dsimp [tOpp]
    split_ifs with hlt
    · change g ^ ((t : ℕ) + m) = -(g ^ (t : ℕ))
      rw [pow_add, hgm, mul_neg, mul_one]
    · change g ^ ((t : ℕ) - m) = -(g ^ (t : ℕ))
      have ht_eq : (t : ℕ) = ((t : ℕ) - m) + m := by omega
      calc g ^ ((t : ℕ) - m) = -(-(g ^ ((t : ℕ) - m))) := by simp
        _ = -(g ^ ((t : ℕ) - m) * (-1)) := by rw [mul_neg, mul_one]
        _ = -(g ^ ((t : ℕ) - m) * g ^ m) := by rw [hgm]
        _ = -(g ^ (((t : ℕ) - m) + m)) := by rw [pow_add]
        _ = -(g ^ (t : ℕ)) := by rw [← ht_eq]
  have hcond : ∀ s : Fin (2 * m),
      ((s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m) ↔ s = tOpp := by
    intro s
    constructor
    · intro h
      apply Fin.ext
      dsimp [tOpp]
      have hs_lt : (s : ℕ) < 2 * m := s.isLt
      have ht_lt : (t : ℕ) < 2 * m := t.isLt
      split_ifs with hlt <;> simp <;> omega
    · intro hs
      subst hs
      dsimp [tOpp]
      split_ifs with hlt
      · simp
      · simp; omega
  have hsum_pair :
      (∑ s : Fin (2 * m),
          (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
            if (s : ℕ) = (t : ℕ) then (m : ℂ)
            else if (s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m then -(m : ℂ)
            else 0) =
        (m : ℂ) * (signedPairCount g N (t : ℕ) : ℂ) := by
    have hsubset :
        (∑ s : Fin (2 * m),
            (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
              if (s : ℕ) = (t : ℕ) then (m : ℂ)
              else if (s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m then -(m : ℂ)
              else 0) =
          ∑ s ∈ ({t, tOpp} : Finset (Fin (2 * m))),
            (N ((g ^ (s : ℕ) : (ZMod q)ˣ) : ZMod q) : ℂ) *
              if (s : ℕ) = (t : ℕ) then (m : ℂ)
              else if (s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m then -(m : ℂ)
              else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro s _ hs
      have hne_t : (s : ℕ) ≠ (t : ℕ) := fun h =>
        hs (by simp [Fin.ext h])
      have hne_o : ¬ ((s : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (s : ℕ) + m) := fun h =>
        hs (by simp [(hcond s).mp h])
      simp [hne_t, hne_o]
    rw [hsubset, Finset.sum_pair htOpp_ne.symm]
    have h1 : (t : ℕ) = (t : ℕ) := rfl
    have h2 : (tOpp : ℕ) ≠ (t : ℕ) := fun h => htOpp_ne (Fin.ext h)
    have h3 : (tOpp : ℕ) = (t : ℕ) + m ∨ (t : ℕ) = (tOpp : ℕ) + m := (hcond tOpp).mpr rfl
    simp only [h2, h3, ↓reduceIte]
    have hval : ((g ^ (tOpp : ℕ) : (ZMod q)ˣ) : ZMod q) = -((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q) := by
      rw [hg_tOpp, Units.val_neg]
    rw [hval]
    unfold signedPairCount
    push_cast
    ring
  rw [hsum_pair]
  field_simp [hmC]

/-- **Theorem 2a (q-independent complex error bound):**
If `‖S̃ j - S j‖ ≤ ε` for all odd indices `j : Fin m`, then the reconstructed value
`M̃_t` satisfies `‖M̃_t - M_t‖ ≤ ε`, completely independent of `q` (even without conjugate symmetry). -/
theorem odd_dft_approx_norm_bound {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (hgm : g ^ m = -1)
    (N : ZMod q → ℤ) (S_tilde : Fin m → ℂ) {ε : ℝ}
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε)
    (t : Fin (2 * m)) :
    ‖oddDftRecon m S_tilde t - (signedPairCount g N (t : ℕ) : ℂ)‖ ≤ ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv := odd_dft_inversion hm g hgm N t
  rw [← hinv]
  unfold oddDftRecon
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hnorm_pref : ‖(1 : ℂ) / (m : ℂ)‖ = (m : ℝ)⁻¹ := by
    simp
  rw [hnorm_pref]
  have hsum_le :
      ‖∑ j : Fin m,
          (dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) * S_tilde j -
            dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
              oddDft m g N (2 * (j : ℕ) + 1))‖ ≤ (m : ℝ) * ε := by
    calc ‖∑ j : Fin m,
            (dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) * S_tilde j -
              dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
                oddDft m g N (2 * (j : ℕ) + 1))‖
        ≤ ∑ j : Fin m,
            ‖dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) *
              (S_tilde j - oddDft m g N (2 * (j : ℕ) + 1))‖ := by
          refine le_trans (norm_sum_le _ _) ?_
          refine Finset.sum_le_sum ?_
          intro j _
          rw [mul_sub]
      _ = ∑ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [norm_mul, norm_dftPhase, one_mul]
      _ ≤ ∑ _j : Fin m, ε := Finset.sum_le_sum (fun j _ => herr j)
      _ = (m : ℝ) * ε := by simp
  calc (m : ℝ)⁻¹ * _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
    _ = ε := by field_simp [hm_pos.ne']

/-- **Theorem 2b (Conjugate symmetry implies strictly real reconstruction):**
If `S̃(m - 1 - j) = conj(S̃(j))` (equivalently `δ_{q-1-k} = conj(δ_k)`),
then `oddDftRecon m S̃ t` has zero imaginary part. -/
theorem odd_dft_recon_im_eq_zero_of_conj_symm {m : ℕ} (hm : 0 < m) (S_tilde : Fin m → ℂ)
    (hsym : ∀ j : Fin m, S_tilde ⟨m - 1 - (j : ℕ), by omega⟩ = starRingEnd ℂ (S_tilde j))
    (t : Fin (2 * m)) :
    (oddDftRecon m S_tilde t).im = 0 := by
  have hfix : starRingEnd ℂ (oddDftRecon m S_tilde t) = oddDftRecon m S_tilde t := by
    unfold oddDftRecon
    simp only [map_mul, map_div₀, map_one, map_natCast, map_sum]
    congr 1
    let σ : Fin m ≃ Fin m :=
      { toFun := fun j => ⟨m - 1 - (j : ℕ), by omega⟩
        invFun := fun j => ⟨m - 1 - (j : ℕ), by omega⟩
        left_inv := fun j => Fin.ext (by dsimp; omega)
        right_inv := fun j => Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hjσ : (σ j : ℕ) = m - 1 - (j : ℕ) := rfl
    have hphase_eq :
        starRingEnd ℂ (dftPhase m (-((2 * (σ j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ)) =
          dftPhase m (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ) := by
      rw [dftPhase_neg_conj]
      have hneg : - -((2 * (σ j : ℕ) + 1 : ℕ) : ℤ) =
          -((2 * (j : ℕ) + 1 : ℕ) : ℤ) + 2 * (m : ℤ) := by
        have : (σ j : ℕ) = m - 1 - (j : ℕ) := rfl
        omega
      rw [hneg]
      exact dftPhase_add_period hm (-((2 * (j : ℕ) + 1 : ℕ) : ℤ)) (t : ℤ)
    rw [hphase_eq, show S_tilde (σ j) = starRingEnd ℂ (S_tilde j) from hsym j,
      Complex.conj_conj]
  have him := congrArg Complex.im hfix
  simp only [Complex.conj_im] at him
  linarith

/-- **Theorem 2c (Exact Integer Rounding):**
If `‖S̃ j - S j‖ ≤ ε` for all odd `j : Fin m` with `ε < 1/2`, then rounding the real part
of `oddDftRecon m S̃ t` recovers the exact integer `M_t = N(g^t) - N(-g^t)`. -/
theorem odd_dft_exact_rounding {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ) (hgm : g ^ m = -1)
    (N : ZMod q → ℤ) (S_tilde : Fin m → ℂ) {ε : ℝ} (hε : ε < 1 / 2)
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε)
    (t : Fin (2 * m)) :
    round (oddDftRecon m S_tilde t).re = signedPairCount g N (t : ℕ) := by
  have hnorm : ‖oddDftRecon m S_tilde t - (signedPairCount g N (t : ℕ) : ℂ)‖ ≤ ε :=
    odd_dft_approx_norm_bound hm g hgm N S_tilde herr t
  have hre : |(oddDftRecon m S_tilde t).re - (signedPairCount g N (t : ℕ) : ℝ)| ≤ ε := by
    have hsub : (oddDftRecon m S_tilde t - (signedPairCount g N (t : ℕ) : ℂ)).re =
        (oddDftRecon m S_tilde t).re - (signedPairCount g N (t : ℕ) : ℝ) := by
      simp
    rw [← hsub]
    exact le_trans (Complex.abs_re_le_norm _) hnorm
  have hlt : |(oddDftRecon m S_tilde t).re - (signedPairCount g N (t : ℕ) : ℝ)| < 1 / 2 :=
    lt_of_le_of_lt hre hε
  rw [round_eq_iff]
  have habs := abs_lt.mp hlt
  constructor <;> linarith

/-- Corollary combining conjugate symmetry (real-valued `M̃_t`) and exact rounding. -/
theorem odd_dft_exact_rounding_of_conj_symm {q : ℕ} {m : ℕ} (hm : 0 < m) (g : (ZMod q)ˣ)
    (hgm : g ^ m = -1) (N : ZMod q → ℤ) (S_tilde : Fin m → ℂ) {ε : ℝ} (hε : ε < 1 / 2)
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε)
    (hsym : ∀ j : Fin m, S_tilde ⟨m - 1 - (j : ℕ), by omega⟩ = starRingEnd ℂ (S_tilde j))
    (t : Fin (2 * m)) :
    (oddDftRecon m S_tilde t).im = 0 ∧
      round (oddDftRecon m S_tilde t).re = signedPairCount g N (t : ℕ) :=
  ⟨odd_dft_recon_im_eq_zero_of_conj_symm hm S_tilde hsym t,
    odd_dft_exact_rounding hm g hgm N S_tilde hε herr t⟩

/-- For an odd prime `q = 2m + 1`, any primitive root `g` satisfies `g ^ m = -1`. -/
lemma primitive_root_half_eq_neg_one {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) :
    g ^ m = -1 := by
  have hm_pos : 0 < m := by
    have hge := (Fact.out : q.Prime).two_le
    omega
  have hsq : (g ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hord]
    exact pow_orderOf_eq_one g
  have hne : g ^ m ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  have hval_sq : ((g ^ m : (ZMod q)ˣ) : ZMod q) ^ 2 = 1 := by
    have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hsq
    simpa [Units.val_pow_eq_pow_val] using this
  have hval_cases : ((g ^ m : (ZMod q)ˣ) : ZMod q) = 1 ∨
      ((g ^ m : (ZMod q)ˣ) : ZMod q) = -1 :=
    sq_eq_one_iff.mp hval_sq
  rcases hval_cases with h1 | hneg1
  · exfalso
    exact hne (Units.ext (by simpa using h1))
  · exact Units.ext (by simpa using hneg1)

/-- Bijection between `Fin (2 * m)` and `(ZMod q)ˣ` induced by a primitive root `g`. -/
def powEquivUnits {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) :
    Fin (2 * m) ≃ (ZMod q)ˣ := by
  refine Equiv.ofBijective (fun t : Fin (2 * m) => g ^ (t : ℕ)) ?_
  have hinj : Function.Injective (fun t : Fin (2 * m) => g ^ (t : ℕ)) := by
    intro a b hab
    apply Fin.ext
    have hpow := pow_eq_pow_iff_modEq.mp hab
    rw [hord] at hpow
    have ha : (a : ℕ) % (2 * m) = (a : ℕ) := Nat.mod_eq_of_lt a.isLt
    have hb : (b : ℕ) % (2 * m) = (b : ℕ) := Nat.mod_eq_of_lt b.isLt
    rw [Nat.ModEq, ha, hb] at hpow
    exact hpow
  have hcard : Fintype.card (Fin (2 * m)) = Fintype.card (ZMod q)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- **Theorem 3a (Exact reconstruction in `ZMod q`):**
For any odd prime `q = 2m + 1` and primitive root `g : (ZMod q)ˣ`,
`∑_{t=0}^{m-1} g^t M_t = ∑_{c=1}^{q-1} c N(c)` in `ZMod q`. -/
theorem odd_dft_mod_q_reconstruction {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) (N : ZMod q → ℤ) :
    (∑ t : Fin m, ((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q) * (signedPairCount g N (t : ℕ) : ZMod q)) =
      ∑ c ∈ Finset.Ico 1 q, (c : ZMod q) * (N (c : ZMod q) : ZMod q) := by
  have hgm := primitive_root_half_eq_neg_one hq g hord
  let f : (ZMod q)ˣ → ZMod q := fun u => (u : ZMod q) * (N (u : ZMod q) : ZMod q)
  have hstep1 :
      (∑ t : Fin m, ((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q) *
          (signedPairCount g N (t : ℕ) : ZMod q)) =
        ∑ t : Fin m, (f (g ^ (t : ℕ)) + f (-(g ^ (t : ℕ)))) := by
    refine Finset.sum_congr rfl ?_
    intro t _
    dsimp [f, signedPairCount]
    push_cast
    ring
  have hstep2 :
      (∑ t : Fin m, (f (g ^ (t : ℕ)) + f (-(g ^ (t : ℕ))))) =
        ∑ s : Fin (2 * m), f (g ^ (s : ℕ)) := by
    rw [Finset.sum_add_distrib]
    have heq : (∑ s : Fin (2 * m), f (g ^ (s : ℕ))) =
        (∑ s : Fin m, f (g ^ (s : ℕ))) + (∑ s : Fin m, f (g ^ ((s : ℕ) + m))) := by
      rw [← Equiv.sum_comp (finCongr (show m + m = 2 * m by omega)), Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro s _
        simp [add_comm]
    rw [heq]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro s _
    have hneg : g ^ ((s : ℕ) + m) = -(g ^ (s : ℕ)) := by
      rw [pow_add, hgm, mul_neg, mul_one]
    rw [hneg]
  have hstep3 :
      (∑ s : Fin (2 * m), f (g ^ (s : ℕ))) = ∑ u : (ZMod q)ˣ, f u :=
    Equiv.sum_comp (powEquivUnits hq g hord) f
  have hstep4 :
      (∑ u : (ZMod q)ˣ, f u) =
        ∑ c ∈ Finset.Ico 1 q, (c : ZMod q) * (N (c : ZMod q) : ZMod q) := by
    have hne : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    have hbi : ∑ u : (ZMod q)ˣ, f u = ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        x * (N x : ZMod q) := by
      refine Finset.sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h
        exact Units.ext h
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
      · intro u _
        rfl
    rw [hbi]
    symm
    refine Finset.sum_bij (fun c _ => (c : ZMod q)) ?_ ?_ ?_ ?_
    · intro c hc
      have hc1 : 1 ≤ c := (Finset.mem_Ico.mp hc).1
      have hcq : c < q := (Finset.mem_Ico.mp hc).2
      have hne0 : (c : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ c := (ZMod.natCast_eq_zero_iff c q).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : c₁ < q := (Finset.mem_Ico.mp hc₁).2
      have h2 : c₂ < q := (Finset.mem_Ico.mp hc₂).2
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine ⟨x.val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
      by_contra hlt
      have hv0 : x.val = 0 := by omega
      exact hx0 (by rw [← ZMod.natCast_zmod_val x, hv0]; simp)
    · intro c _
      rfl
  rw [hstep1, hstep2, hstep3, hstep4]

/-- **Theorem 3b (Exact integer congruence mod `q`):**
`∑_{t=0}^{m-1} (g^t mod q) * M_t ≡ ∑_{c=1}^{q-1} c * N(c) [ZMOD q]`. -/
theorem odd_dft_int_mod_q_congr {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) (N : ZMod q → ℤ) :
    Int.ModEq q
      (∑ t : Fin m, ((((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q).val : ℤ)) *
        signedPairCount g N (t : ℕ))
      (∑ c ∈ Finset.Ico 1 q, (c : ℤ) * N (c : ZMod q)) := by
  have hcast :
      (((∑ t : Fin m, ((((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q).val : ℤ)) *
          signedPairCount g N (t : ℕ) : ℤ) : ZMod q)) =
      (((∑ c ∈ Finset.Ico 1 q, (c : ℤ) * N (c : ZMod q) : ℤ) : ZMod q)) := by
    have h := odd_dft_mod_q_reconstruction hq g hord N
    push_cast
    simpa [ZMod.natCast_zmod_val] using h
  exact (ZMod.intCast_eq_intCast_iff _ _ q).mp hcast

/-- **End-to-end Priority C Part 1 Theorem:**
For any odd prime `q = 2m + 1`, primitive root `g`, integer counts `N`, and
approximate odd-character DFT values `S̃` with uniform error `≤ ε < 1/2`,
rounding each `oddDftRecon m S̃ t` recovers `M_t = N(g^t) - N(-g^t)` exactly,
and summing `g^t * round(M̃_t.re)` matches `∑_{c=1}^{q-1} c * N(c) (mod q)`. -/
theorem odd_dft_end_to_end_mod_q {q m : ℕ} [Fact q.Prime] (hq : q = 2 * m + 1)
    (g : (ZMod q)ˣ) (hord : orderOf g = 2 * m) (N : ZMod q → ℤ)
    (S_tilde : Fin m → ℂ) {ε : ℝ} (hε : ε < 1 / 2)
    (herr : ∀ j : Fin m, ‖S_tilde j - oddDft m g N (2 * (j : ℕ) + 1)‖ ≤ ε) :
    Int.ModEq q
      (∑ t : Fin m, ((((g ^ (t : ℕ) : (ZMod q)ˣ) : ZMod q).val : ℤ)) *
        round (oddDftRecon m S_tilde ⟨(t : ℕ), by omega⟩).re)
      (∑ c ∈ Finset.Ico 1 q, (c : ℤ) * N (c : ZMod q)) := by
  have hm : 0 < m := by
    have hge := (Fact.out : q.Prime).two_le
    omega
  have hgm := primitive_root_half_eq_neg_one hq g hord
  have hround : ∀ t : Fin m,
      round (oddDftRecon m S_tilde ⟨(t : ℕ), by omega⟩).re = signedPairCount g N (t : ℕ) :=
    fun t => odd_dft_exact_rounding hm g hgm N S_tilde hε herr ⟨(t : ℕ), by omega⟩
  simp_rw [hround]
  exact odd_dft_int_mod_q_congr hq g hord N

end

end OddDftAndDelsarteLean4
