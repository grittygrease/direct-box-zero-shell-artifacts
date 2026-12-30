import VeluHalf2.FormalGroupExistence
import VeluHalf2.ComplexTateStep123
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Concrete Multivariate `S_prod` Instantiation in `MvPowerSeries (Fin 4) ℂ`

Closes Gap 5 (`complex_sprod_quartic_leading_form` instantiation) by constructing the **actual**
multivariate power series objects `(F, H, S)` from:
- `VeluHalf2.FormalGroupExistence.formalGroupLog` (`z(t) = t + (2/5) a t⁵ + (3/7) b t⁷ + ...`),
- `VeluHalf2.FormalGroupExistence.tOverSigmaWeier` (`r(t) = t / σ_W(z(t)) = 1 - (5/12) a t⁴ + ...`),
- the analytic Taylor series `sigmaSeries q : ℂ⟦X⟧` of `DbSp2sClean.ThetaEllipticNet.sigmaNormProd q`,

and proving **unconditionally** (zero abstract `F, H, S` hypotheses) that the resulting
`sProdMv M ℓ q q8 a b : MvPowerSeries (Fin 4) ℂ` vanishes in all total degrees `< 4` and has
exact homogeneous degree-`4` leading form `c4Analytic M ℓ q q8 · ∏ i, ∑ j, M_{ij} X_j`.
-/

namespace VeluHalf2.SProdInstantiation

open PowerSeries
open DbSp2sClean.ThetaEllipticNet
open VeluHalf2.FormalGroupJet
open VeluHalf2.FormalGroupExistence
open VeluHalf2.ComplexTateStep123

/-! ## Section 1: Analytic Taylor Series of `sigmaNormProd q` -/

/-- Formal Taylor series at `0` of the normalized analytic Weierstrass sigma function
`sigmaNormProd q : ℂ → ℂ`. -/
noncomputable def sigmaSeries (q : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n (sigmaNormProd q) 0 / (Nat.factorial n : ℂ)

theorem sigmaSeries_low_coeffs {q : ℂ} (hq : ‖q‖ < 1) :
    coeff 0 (sigmaSeries q) = 0 ∧
    coeff 1 (sigmaSeries q) = 1 ∧
    coeff 2 (sigmaSeries q) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sigmaSeries, sigmaNormProd_zero]
  · simp [sigmaSeries, (hasDerivAt_sigmaNormProd_zero hq).deriv]
  · have hodd : Function.Odd (sigmaNormProd q) := fun z => sigmaNormProd_neg q z
    have hcomp : (fun z => sigmaNormProd q (-z)) = -sigmaNormProd q :=
      funext hodd
    have hiter := iteratedDeriv_comp_neg 2 (sigmaNormProd q) 0
    rw [hcomp, iteratedDeriv_neg] at hiter
    simp only [neg_zero, Even.neg_pow (by decide : Even 2), one_smul] at hiter
    have h0 : iteratedDeriv 2 (sigmaNormProd q) 0 = 0 := by
      have h2 : (2 : ℂ) * iteratedDeriv 2 (sigmaNormProd q) 0 = 0 := by linear_combination -hiter
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [sigmaSeries, h0]

/-- `sigmaSeries q / X` with constant term `1`, used for `t / σ_norm(z(t); q)`. -/
noncomputable def sigmaSeriesDivX (q : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (sigmaSeries q)

theorem coeff_zero_sigmaSeriesDivX {q : ℂ} (hq : ‖q‖ < 1) :
    coeff 0 (sigmaSeriesDivX q) = 1 := by
  simp [sigmaSeriesDivX, (sigmaSeries_low_coeffs hq).2.1]

/-- Univariate formal ratio `t / σ_norm(z(t); q) ∈ ℂ⟦X⟧` with constant term `1`. -/
noncomputable def tOverSigmaNormSeries (a b q : ℂ) : ℂ⟦X⟧ :=
  invOfUnit (formalGroupLogDivT a b * (sigmaSeriesDivX q).subst (formalGroupLog a b)) 1

/-! ## Section 2: `PowerSeries.subst` into `MvPowerSeries (Fin 4) ℂ` Degree Lemmas -/

private lemma totDeg_eq_zero_iff' (d : Fin 4 →₀ ℕ) : totDeg d = 0 ↔ d = 0 := by
  unfold totDeg
  constructor
  · intro h; ext i
    have hi : d i ≤ d.sum (fun _ k => k) := by
      by_cases hmem : i ∈ d.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      · simp [Finsupp.notMem_support_iff.mp hmem]
    simpa using le_antisymm (hi.trans_eq h) (Nat.zero_le _)
  · intro h; subst h; simp

private lemma totDeg_add' (d₁ d₂ : Fin 4 →₀ ℕ) : totDeg (d₁ + d₂) = totDeg d₁ + totDeg d₂ := by
  unfold totDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma hasSubst_of_constantCoeff_zero {a : MvPowerSeries (Fin 4) ℂ}
    (ha : MvPowerSeries.constantCoeff a = 0) : PowerSeries.HasSubst a := by
  rw [PowerSeries.hasSubst_iff]
  refine MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ => ?_
  change IsNilpotent (MvPowerSeries.constantCoeff a)
  rw [ha]; exact IsNilpotent.zero

private lemma constantCoeff_subst_zero_eq {a : MvPowerSeries (Fin 4) ℂ}
    (ha : MvPowerSeries.constantCoeff a = 0) (f : ℂ⟦X⟧) :
    MvPowerSeries.constantCoeff (PowerSeries.subst a f) = coeff 0 f := by
  have hs := hasSubst_of_constantCoeff_zero ha
  rw [PowerSeries.constantCoeff_subst hs f]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [map_pow, ha, zero_pow hd, smul_zero]

private lemma coeff_pow_vanish_lt {m : ℕ} {a : MvPowerSeries (Fin 4) ℂ}
    (ha : ∀ d, totDeg d < m → MvPowerSeries.coeff d a = 0) :
    ∀ k d, totDeg d < k * m → MvPowerSeries.coeff d (a ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : totDeg x.1 + totDeg x.2 = totDeg d := by
      rw [← totDeg_add', Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    by_cases h1 : totDeg x.1 < k * m
    · rw [ih x.1 h1, zero_mul]
    · rw [ha x.2 (by
        have : (k + 1) * m = k * m + m := Nat.succ_mul k m
        omega), mul_zero]

private lemma coeff_subst_vanish_lt {m : ℕ} {a : MvPowerSeries (Fin 4) ℂ} {f : ℂ⟦X⟧}
    (ha : ∀ d, totDeg d < m → MvPowerSeries.coeff d a = 0)
    (hm : 0 < m)
    (hf : ∀ k, k < 1 → coeff k f = 0) :
    ∀ d, totDeg d < m → MvPowerSeries.coeff d (PowerSeries.subst a f) = 0 := by
  intro d hd
  have ha0 : MvPowerSeries.constantCoeff a = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ha 0 (by simp [totDeg, hm])
  rw [PowerSeries.coeff_subst (hasSubst_of_constantCoeff_zero ha0) f d]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  by_cases hk0 : k = 0
  · subst hk0; rw [hf 0 (by norm_num), zero_smul]
  · have hge : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hlt : totDeg d < k * m := lt_of_lt_of_le hd (by nlinarith)
    rw [coeff_pow_vanish_lt ha k d hlt, smul_zero]

private lemma coeff_subst_deg1 {a : MvPowerSeries (Fin 4) ℂ} {f : ℂ⟦X⟧}
    (ha : ∀ d, totDeg d < 1 → MvPowerSeries.coeff d a = 0)
    (hf0 : coeff 0 f = 0) (hf1 : coeff 1 f = 1) :
    ∀ d, totDeg d = 1 → MvPowerSeries.coeff d (PowerSeries.subst a f) = MvPowerSeries.coeff d a := by
  intro d hd
  have ha0 : MvPowerSeries.constantCoeff a = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ha 0 (by simp [totDeg])
  rw [PowerSeries.coeff_subst (hasSubst_of_constantCoeff_zero ha0) f d]
  rw [finsum_eq_single _ 1]
  · rw [hf1, pow_one, one_smul]
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [hf0, zero_smul]
    · have hge : 2 ≤ k := by omega
      rw [coeff_pow_vanish_lt ha k d (by omega), smul_zero]

private lemma coeff_X_vanish_lt1 (j : Fin 4) (d : Fin 4 →₀ ℕ) (hd : totDeg d < 1) :
    MvPowerSeries.coeff d (MvPowerSeries.X j : MvPowerSeries (Fin 4) ℂ) = 0 := by
  have h0 : d = 0 := (totDeg_eq_zero_iff' d).mp (by omega)
  subst h0
  simp only [MvPowerSeries.coeff_X, Finsupp.ext_iff]
  rw [if_neg]
  intro h
  have := h j; simp at this

/-! ## Section 3: Concrete Instantiation of `complex_sprod_quartic_leading_form` -/

/-- Actual formal-group higher-order uniformizer correction
`H_i(t) = z(t_i) - t_i = (2/5) a t_i⁵ + (3/7) b t_i⁷ + O(t_i⁹)` in `MvPowerSeries (Fin 4) ℂ`. -/
noncomputable def HActual (a b : ℂ) (i : Fin 4) : MvPowerSeries (Fin 4) ℂ :=
  PowerSeries.subst (MvPowerSeries.X i) (formalGroupLog a b - PowerSeries.X)

/-- Actual formal Weierstrass prefactor `∏_i (t_i / σ_W(z(t_i)))` in `MvPowerSeries (Fin 4) ℂ`. -/
noncomputable def FWeierActual (a b : ℂ) : MvPowerSeries (Fin 4) ℂ :=
  ∏ i : Fin 4, PowerSeries.subst (MvPowerSeries.X i) (tOverSigmaWeier a b)

/-- Actual normalized-sigma prefactor `∏_i (t_i / σ_norm(z(t_i); q))` in `MvPowerSeries (Fin 4) ℂ`. -/
noncomputable def FSigmaActual (a b q : ℂ) : MvPowerSeries (Fin 4) ℂ :=
  ∏ i : Fin 4, PowerSeries.subst (MvPowerSeries.X i) (tOverSigmaNormSeries a b q)

/-- Actual `i`-th sigma factor `σ_norm(∑_j M_{ij} z(t_j); q^ℓ)` in `MvPowerSeries (Fin 4) ℂ`. -/
noncomputable def SActual (M : Matrix (Fin 4) (Fin 4) ℤ) (ℓ : ℕ) (q a b : ℂ)
    (i : Fin 4) : MvPowerSeries (Fin 4) ℂ :=
  PowerSeries.subst
    (∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * (MvPowerSeries.X j + HActual a b j))
    (sigmaSeries (q ^ ℓ))

/-- Actual concrete multivariate `S_prod` series in `MvPowerSeries (Fin 4) ℂ`. -/
noncomputable def sProdMv (M : Matrix (Fin 4) (Fin 4) ℤ) (ℓ : ℕ) (q q8 a b : ℂ) :
    MvPowerSeries (Fin 4) ℂ :=
  FSigmaActual a b q * MvPowerSeries.C (c4Analytic M ℓ q q8) * ∏ i : Fin 4, SActual M ℓ q a b i

/-- Concrete multivariate `S_prod` series using the algebraic Weierstrass prefactor `FWeierActual`. -/
noncomputable def sProdMvWeier (M : Matrix (Fin 4) (Fin 4) ℤ) (ℓ : ℕ) (q q8 a b : ℂ) :
    MvPowerSeries (Fin 4) ℂ :=
  FWeierActual a b * MvPowerSeries.C (c4Analytic M ℓ q q8) * ∏ i : Fin 4, SActual M ℓ q a b i

theorem HActual_vanish_lt5 (a b : ℂ) (i : Fin 4) (d : Fin 4 →₀ ℕ) (hd : totDeg d < 5) :
    MvPowerSeries.coeff d (HActual a b i) = 0 := by
  have hlog := formalGroupLog_spec a b
  have hX0 : MvPowerSeries.constantCoeff (MvPowerSeries.X i : MvPowerSeries (Fin 4) ℂ) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_X_vanish_lt1 i 0 (by simp [totDeg])
  unfold HActual
  rw [PowerSeries.coeff_subst (hasSubst_of_constantCoeff_zero hX0) _ d]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  by_cases hk5 : k < 5
  · have hc0 : coeff k (formalGroupLog a b - PowerSeries.X) = 0 := by
      rw [map_sub, PowerSeries.coeff_X]
      interval_cases k
      · simp [hlog.2.1]
      · simp [hlog.2.2.1]
      · simp [hlog.2.2.2.1]
      · simp [hlog.2.2.2.2.1]
      · simp [hlog.2.2.2.2.2.1]
    rw [hc0, zero_smul]
  · have hlt : totDeg d < k * 1 := by omega
    rw [coeff_pow_vanish_lt (coeff_X_vanish_lt1 i) k d hlt, smul_zero]

theorem constantCoeff_FWeierActual (a b : ℂ) :
    MvPowerSeries.constantCoeff (FWeierActual a b) = 1 := by
  unfold FWeierActual
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have hX0 : MvPowerSeries.constantCoeff (MvPowerSeries.X i : MvPowerSeries (Fin 4) ℂ) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_X_vanish_lt1 i 0 (by simp [totDeg])
  rw [constantCoeff_subst_zero_eq hX0, (tOverSigmaWeier_spec a b).2.1]

theorem constantCoeff_FSigmaActual {q : ℂ} (hq : ‖q‖ < 1) (a b : ℂ) :
    MvPowerSeries.constantCoeff (FSigmaActual a b q) = 1 := by
  have hlog := formalGroupLog_spec a b
  have hs0 : coeff 0 (sigmaSeriesDivX q) = 1 := coeff_zero_sigmaSeriesDivX hq
  have hz0 : constantCoeff (formalGroupLog a b) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hlog.2.1]
  have hsz0 : coeff 0 ((sigmaSeriesDivX q).subst (formalGroupLog a b)) = 1 := by
    have hsubst : PowerSeries.HasSubst (formalGroupLog a b) := by
      rw [PowerSeries.hasSubst_iff]
      exact MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ => by
        change IsNilpotent (constantCoeff (formalGroupLog a b))
        rw [hz0]; exact IsNilpotent.zero
    rw [← coeff_zero_eq_constantCoeff_apply] at hz0
    rw [PowerSeries.coeff_subst' hsubst _ 0, finsum_eq_single _ 0]
    · simp [hs0]
    · intro k hk
      have : coeff 0 (formalGroupLog a b ^ k) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hz0,
          zero_pow hk]
      simp [this]
  have hr0 : coeff 0 (tOverSigmaNormSeries a b q) = 1 := by
    have hp0 : constantCoeff (formalGroupLogDivT a b * (sigmaSeriesDivX q).subst (formalGroupLog a b)) = 1 := by
      rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
        hlog.2.2.2.2.2.2.2.2.2.2.1, hsz0, mul_one]
    have hinv := mul_invOfUnit (formalGroupLogDivT a b * (sigmaSeriesDivX q).subst (formalGroupLog a b)) 1
      (by simpa using hp0)
    have h0 := congrArg constantCoeff hinv
    rw [map_mul, hp0, one_mul, map_one] at h0
    rw [coeff_zero_eq_constantCoeff_apply]; exact h0
  unfold FSigmaActual
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have hX0 : MvPowerSeries.constantCoeff (MvPowerSeries.X i : MvPowerSeries (Fin 4) ℂ) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_X_vanish_lt1 i 0 (by simp [totDeg])
  rw [constantCoeff_subst_zero_eq hX0, hr0]

/-- **Unconditional concrete instantiation of `complex_sprod_quartic_leading_form`** for
`sProdMv M ℓ q q8 a b` (using the actual formal logarithm `z(t)`, actual `t / σ_norm(z(t); q)`,
and actual analytic sigma Taylor series `sigmaSeries (q^ℓ)`), with **zero** abstract `F, H, S`
hypotheses! -/
theorem complex_sprod_mv_instantiated {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    {q : ℂ} (hq : ‖q‖ < 1) (q8 : ℂ) (M : Matrix (Fin 4) (Fin 4) ℤ) (a b : ℂ) :
    let P := sProdMv M ℓ q q8 a b
    let P₀ := MvPowerSeries.C (c4Analytic M ℓ q q8) *
      ∏ i : Fin 4, ∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * MvPowerSeries.X j
    (∀ d, totDeg d < 4 → MvPowerSeries.coeff d P = 0) ∧
    (∀ d, totDeg d = 4 → MvPowerSeries.coeff d P = MvPowerSeries.coeff d P₀) := by
  have hqℓ : ‖q ^ ℓ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hℓ_pos.ne'
  have hσ := sigmaSeries_low_coeffs hqℓ
  have hH : ∀ i d, totDeg d < 2 → MvPowerSeries.coeff d (HActual a b i) = 0 :=
    fun i d hd => HActual_vanish_lt5 a b i d (by omega)
  have hL0 : ∀ i d, totDeg d < 1 →
      MvPowerSeries.coeff d
        (∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * (MvPowerSeries.X j + HActual a b j)) = 0 := by
    intro i d hd
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPowerSeries.coeff_C_mul, map_add, coeff_X_vanish_lt1 j d hd,
      HActual_vanish_lt5 a b j d (by omega), add_zero, mul_zero]
  have hS0 : ∀ i d, totDeg d < 1 → MvPowerSeries.coeff d (SActual M ℓ q a b i) = 0 := fun i d hd =>
    coeff_subst_vanish_lt (hL0 i) (by norm_num) (fun k hk => by
      have : k = 0 := by omega
      subst this; exact hσ.1) d hd
  have hSL : ∀ i d, totDeg d = 1 →
      MvPowerSeries.coeff d (SActual M ℓ q a b i) =
        MvPowerSeries.coeff d
          (∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * (MvPowerSeries.X j + HActual a b j)) :=
    fun i d hd => coeff_subst_deg1 (hL0 i) hσ.1 hσ.2.1 d hd
  exact complex_sprod_quartic_leading_form q q8 M
    (FSigmaActual a b q) (constantCoeff_FSigmaActual hq a b)
    (HActual a b) hH (SActual M ℓ q a b) hS0 hSL

/-- Variant using the algebraic Weierstrass formal prefactor `FWeierActual a b`
(`t / σ_W(z(t)) ≡ 1 - (5/12) a t⁴ mod t⁵`). -/
theorem complex_sprod_mv_instantiated_weier {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    {q : ℂ} (hq : ‖q‖ < 1) (q8 : ℂ) (M : Matrix (Fin 4) (Fin 4) ℤ) (a b : ℂ) :
    let P := sProdMvWeier M ℓ q q8 a b
    let P₀ := MvPowerSeries.C (c4Analytic M ℓ q q8) *
      ∏ i : Fin 4, ∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * MvPowerSeries.X j
    (∀ d, totDeg d < 4 → MvPowerSeries.coeff d P = 0) ∧
    (∀ d, totDeg d = 4 → MvPowerSeries.coeff d P = MvPowerSeries.coeff d P₀) := by
  have hqℓ : ‖q ^ ℓ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hℓ_pos.ne'
  have hσ := sigmaSeries_low_coeffs hqℓ
  have hH : ∀ i d, totDeg d < 2 → MvPowerSeries.coeff d (HActual a b i) = 0 :=
    fun i d hd => HActual_vanish_lt5 a b i d (by omega)
  have hL0 : ∀ i d, totDeg d < 1 →
      MvPowerSeries.coeff d
        (∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * (MvPowerSeries.X j + HActual a b j)) = 0 := by
    intro i d hd
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPowerSeries.coeff_C_mul, map_add, coeff_X_vanish_lt1 j d hd,
      HActual_vanish_lt5 a b j d (by omega), add_zero, mul_zero]
  have hS0 : ∀ i d, totDeg d < 1 → MvPowerSeries.coeff d (SActual M ℓ q a b i) = 0 := fun i d hd =>
    coeff_subst_vanish_lt (hL0 i) (by norm_num) (fun k hk => by
      have : k = 0 := by omega
      subst this; exact hσ.1) d hd
  have hSL : ∀ i d, totDeg d = 1 →
      MvPowerSeries.coeff d (SActual M ℓ q a b i) =
        MvPowerSeries.coeff d
          (∑ j : Fin 4, MvPowerSeries.C (M i j : ℂ) * (MvPowerSeries.X j + HActual a b j)) :=
    fun i d hd => coeff_subst_deg1 (hL0 i) hσ.1 hσ.2.1 d hd
  exact complex_sprod_quartic_leading_form q q8 M
    (FWeierActual a b) (constantCoeff_FWeierActual a b)
    (HActual a b) hH (SActual M ℓ q a b) hS0 hSL

end VeluHalf2.SProdInstantiation
