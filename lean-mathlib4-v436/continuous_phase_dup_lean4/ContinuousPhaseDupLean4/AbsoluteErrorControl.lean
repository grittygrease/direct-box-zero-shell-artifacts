import ContinuousPhaseDupLean4.DuplicationIdentity
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

namespace ContinuousPhaseDupLean4

open Matrix
open scoped BigOperators

lemma sqrtC_pos : 0 < sqrtC := by
  unfold sqrtC
  exact Real.sqrt_pos.mpr (by unfold cConst; norm_num)

lemma sqrtC_gt_86 : (86 : ℝ) / 100 < sqrtC := by
  have h : ((86 : ℝ) / 100) ^ 2 < cConst := by
    unfold cConst
    norm_num
  simpa [sqrtC] using Real.lt_sqrt_of_sq_lt h

lemma pi_mul_sqrtC_gt : (27 : ℝ) / 10 < Real.pi * sqrtC := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h1 : (27 : ℝ) / 10 < (3.14 : ℝ) * ((86 : ℝ) / 100) := by
    norm_num
  have h2 : (3.14 : ℝ) * ((86 : ℝ) / 100) < Real.pi * ((86 : ℝ) / 100) :=
    mul_lt_mul_of_pos_right hpi (by norm_num)
  have h3 : Real.pi * ((86 : ℝ) / 100) < Real.pi * sqrtC :=
    mul_lt_mul_of_pos_left sqrtC_gt_86 Real.pi_pos
  linarith

lemma exp_neg_pi_sqrtC_lt : Real.exp (-Real.pi * sqrtC) < (68 : ℝ) / 1000 := by
  have hsum : (250 : ℝ) / 17 <
      ∑ i ∈ Finset.range 9, ((27 : ℝ) / 10) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : ∑ i ∈ Finset.range 9, ((27 : ℝ) / 10) ^ i / (Nat.factorial i : ℝ) ≤
      Real.exp ((27 : ℝ) / 10) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 9
  have hexp : (250 : ℝ) / 17 < Real.exp ((27 : ℝ) / 10) :=
    lt_of_lt_of_le hsum hle
  have hpos : 0 < Real.exp ((27 : ℝ) / 10) := Real.exp_pos _
  have hinv : (Real.exp ((27 : ℝ) / 10))⁻¹ < ((250 : ℝ) / 17)⁻¹ :=
    (inv_lt_inv₀ hpos (by norm_num : (0 : ℝ) < (250 : ℝ) / 17)).mpr hexp
  have hratio : ((250 : ℝ) / 17)⁻¹ = (68 : ℝ) / 1000 := by norm_num
  rw [hratio] at hinv
  rw [← Real.exp_neg ((27 : ℝ) / 10)] at hinv
  have hle2 : Real.exp (-Real.pi * sqrtC) ≤ Real.exp (-((27 : ℝ) / 10)) := by
    apply Real.exp_le_exp.mpr
    have h := pi_mul_sqrtC_gt
    linarith
  exact lt_of_le_of_lt hle2 hinv

lemma summable_exp_neg_pi_sqrtC :
    Summable (fun m : ℤ => Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2)) := by
  simpa using (summable_gaussian_int (μ := sqrtC) (a := 0) sqrtC_pos)

lemma tsum_exp_neg_pi_sqrtC_le :
    ∑' m : ℤ, Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2) ≤ (114 : ℝ) / 100 := by
  set f : ℤ → ℝ := fun m => Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2) with hfdef
  have hf : Summable f := summable_exp_neg_pi_sqrtC
  have heven : Function.Even f := by
    intro m
    simp [f]
  have hint := tsum_int_eq_zero_add_two_mul_tsum_pnat heven hf
  set q : ℝ := Real.exp (-Real.pi * sqrtC) with hqdef
  have hqpos : 0 < q := Real.exp_pos _
  have hq0 : 0 ≤ q := hqpos.le
  have hqlt : q < 68 / 1000 := exp_neg_pi_sqrtC_lt
  have hq1 : q < 1 := by linarith
  have hnat : Summable (fun n : ℕ => f ((n : ℕ) : ℤ)) := by
    have hinj : Function.Injective (fun n : ℕ => ((n : ℕ) : ℤ)) := by
      intro a b h
      exact Int.ofNat.inj h
    exact hf.comp_injective hinj
  have hshift1 : Summable (fun n : ℕ => f (((n + 1 : ℕ) : ℕ) : ℤ)) := by
    simpa using (summable_nat_add_iff 1).mpr hnat
  have hpnat : ∑' n : ℕ+, f ((n : ℕ) : ℤ) = ∑' n : ℕ, f (((n + 1 : ℕ) : ℕ) : ℤ) := by
    simpa using (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f ((n : ℕ) : ℤ)))
  rw [hpnat] at hint
  have hsplit := hshift1.tsum_eq_zero_add
  have hsplit' : ∑' n : ℕ, f (((n + 1 : ℕ) : ℕ) : ℤ) =
      f 1 + ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ) := by
    have h := hsplit
    simpa [Nat.cast_ofNat, add_assoc] using h
  rw [hsplit'] at hint
  have hf1 : f 1 < 68 / 1000 := by
    simpa [f] using exp_neg_pi_sqrtC_lt
  have hRsum : Summable (fun n : ℕ => f (((n + 2 : ℕ) : ℕ) : ℤ)) := by
    simpa using (summable_nat_add_iff 2).mpr hnat
  have hterm : ∀ n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ) ≤ q ^ (n + 4) := by
    intro n
    have h1 : f (((n + 2 : ℕ) : ℕ) : ℤ) = q ^ ((n + 2) ^ 2) := by
      simp only [f, q]
      rw [show ((((n + 2 : ℕ) : ℕ) : ℤ) : ℝ) = ((n + 2 : ℕ) : ℝ) by simp]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    exact pow_le_pow_of_le_one hq0 hq1.le (by nlinarith [Nat.zero_le n])
  have hgeo : Summable (fun n : ℕ => q ^ (n + 4)) := by
    have hbase : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
    have hshift : Summable (fun n : ℕ => q ^ (n + 4)) := by
      have := (summable_nat_add_iff 4).mpr hbase
      simpa [add_comm] using this
    exact hshift
  have hRle : ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ) ≤ ∑' n : ℕ, q ^ (n + 4) :=
    Summable.tsum_le_tsum hterm hRsum hgeo
  have hgeosum : ∑' n : ℕ, q ^ (n + 4) = q ^ 4 * (1 - q)⁻¹ := by
    have hcongr : (fun n : ℕ => q ^ (n + 4)) = fun n : ℕ => q ^ 4 * q ^ n := by
      funext n
      rw [pow_add]
      ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hq4le : q ^ 4 ≤ ((68 : ℝ) / 1000) ^ 4 := pow_le_pow_left₀ hq0 hqlt.le 4
  have hconst : ((68 : ℝ) / 1000) ^ 4 ≤ (1 / 1000 : ℝ) * (1 - (68 : ℝ) / 1000) := by
    norm_num
  have hden : (1 - (68 : ℝ) / 1000 : ℝ) ≤ 1 - q := by linarith
  have hmulden : (1 / 1000 : ℝ) * (1 - (68 : ℝ) / 1000) ≤ (1 / 1000 : ℝ) * (1 - q) :=
    mul_le_mul_of_nonneg_left hden (by norm_num)
  have hprod : q ^ 4 * (1 - q)⁻¹ ≤ 1 / 1000 := by
    rw [div_eq_mul_inv]
    refine (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - q)).mpr ?_
    exact le_trans hq4le (le_trans hconst hmulden)
  have hR : ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ) ≤ 1 / 1000 := by
    calc
      ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ) ≤ ∑' n : ℕ, q ^ (n + 4) := hRle
      _ = q ^ 4 * (1 - q)⁻¹ := hgeosum
      _ ≤ 1 / 1000 := hprod
  have hT : ∑' n : ℕ+, f ((n : ℕ) : ℤ) < 7 / 100 := by
    rw [hpnat, hsplit']
    linarith
  have hf0 : f 0 = 1 := by simp [f]
  have htotal_lt : ∑' m : ℤ, f m < (114 : ℝ) / 100 := by
    rw [hint, hf0]
    have hsmul : (2 : ℕ) • (f 1 + ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ)) =
        (f 1 + ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ)) +
          (f 1 + ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ)) := two_nsmul _
    rw [hsmul]
    have hT' : f 1 + ∑' n : ℕ, f (((n + 2 : ℕ) : ℕ) : ℤ) < 7 / 100 := by
      rw [← hsplit', ← hpnat]
      exact hT
    linarith
  exact le_of_lt htotal_lt

lemma tsum_nonzero_exp_neg_pi_sqrtC_le :
    ∑' m : {m : ℤ // m ≠ 0}, Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2) ≤
      (14 : ℝ) / 100 := by
  set f : ℤ → ℝ := fun m => Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2) with hfdef
  have hf : Summable f := summable_exp_neg_pi_sqrtC
  have hdecomp := hf.tsum_eq_add_tsum_ite (0 : ℤ)
  have hf0 : f 0 = 1 := by simp [f]
  have htail_eq : (∑' m : ℤ, if m = 0 then (0 : ℝ) else f m) =
      ∑' m : {m : ℤ // m ≠ 0}, f m := by
    calc
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else f m)
          = ∑' m : ℤ, ({m : ℤ | m ≠ 0}.indicator f) m := by
              apply tsum_congr
              intro m
              by_cases h : m = 0 <;> simp [Set.indicator, h]
      _ = ∑' m : {m : ℤ // m ≠ 0}, f m := (tsum_subtype (s := {m : ℤ | m ≠ 0}) f).symm
  have htotal := tsum_exp_neg_pi_sqrtC_le
  rw [hdecomp, hf0, htail_eq] at htotal
  linarith

lemma fin_pi_prod_summable_and_tsum {R : Type*} [NormedCommRing R] [NormOneClass R]
    [CompleteSpace R] :
    ∀ (s : ℕ) (f : Fin s → ℤ → R),
      (∀ i, Summable (fun m : ℤ => ‖f i m‖)) →
      Summable (fun n : Fin s → ℤ => ∏ i, f i (n i)) ∧
        Summable (fun n : Fin s → ℤ => ‖∏ i, f i (n i)‖) ∧
        (∑' n : Fin s → ℤ, ∏ i, f i (n i)) = ∏ i, ∑' m : ℤ, f i m
  | 0, f, hf => by
      constructor
      · exact Summable.of_finite
      constructor
      · exact Summable.of_finite
      · classical
        rw [tsum_fintype]
        simp
  | s + 1, f, hf => by
      let e : ℤ × (Fin s → ℤ) ≃ (Fin (s + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (s + 1) => ℤ)
      let Ps : (Fin s → ℤ) → R := fun n => ∏ i : Fin s, f i.succ (n i)
      have IH := fin_pi_prod_summable_and_tsum s (fun i : Fin s => f i.succ)
        (fun i => hf i.succ)
      have hPs : Summable Ps := IH.1
      have hPsN : Summable (fun n : Fin s → ℤ => ‖Ps n‖) := IH.2.1
      have htsumPs : (∑' n : Fin s → ℤ, Ps n) = ∏ i : Fin s, ∑' m : ℤ, f i.succ m := IH.2.2
      let g : ℤ × (Fin s → ℤ) → R := fun p => f 0 p.1 * Ps p.2
      have hF0 : Summable (fun m : ℤ => ‖f 0 m‖) := hf 0
      have hG : Summable g := summable_mul_of_summable_norm hF0 hPsN
      have hGN : Summable (fun p : ℤ × (Fin s → ℤ) => ‖g p‖) :=
        Summable.mul_norm hF0 hPsN
      let P : (Fin (s + 1) → ℤ) → R := fun n => ∏ i, f i (n i)
      have hcomp : P ∘ e = g := by
        funext p
        have hp : e p = Fin.cons p.1 p.2 := Fin.consEquiv_apply (fun _ : Fin (s + 1) => ℤ) p
        simp only [Function.comp_apply, P, g, hp, Fin.prod_univ_succ]
        rfl
      have hPL : Summable P := by
        refine (Equiv.summable_iff e).mp ?_
        rw [hcomp]
        exact hG
      have hPN : Summable (fun n : Fin (s + 1) → ℤ => ‖P n‖) := by
        have hcompN : (fun n : Fin (s + 1) → ℤ => ‖P n‖) ∘ e = fun p => ‖g p‖ := by
          funext p
          simpa [Function.comp_apply] using congrArg norm (congrFun hcomp p)
        refine (Equiv.summable_iff e).mp ?_
        rw [hcompN]
        exact hGN
      have htsumP : (∑' n : Fin (s + 1) → ℤ, P n) = (∑' m : ℤ, f 0 m) * (∑' n : Fin s → ℤ, Ps n) := by
        have h1 : (∑' n : Fin (s + 1) → ℤ, P n) = ∑' p : ℤ × (Fin s → ℤ), g p := by
          rw [← Equiv.tsum_eq e P]
          exact tsum_congr (fun p => congrFun hcomp p)
        rw [h1]
        exact (tsum_mul_tsum_of_summable_norm hF0 hPsN).symm
      refine ⟨hPL, hPN, ?_⟩
      rw [htsumP, htsumPs]
      exact (Fin.prod_univ_succ (fun i : Fin (s + 1) => ∑' m : ℤ, f i m)).symm

lemma hasMinEigGe_smul {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} {μ a : ℝ}
    (hY : HasMinEigGe Y μ) (ha : 0 ≤ a) :
    HasMinEigGe (a • Y) (a * μ) := by
  constructor
  · exact hY.1.smul a
  · intro v
    rw [quadFormR_smul_matrix]
    calc
      a * μ * ∑ i, (v i) ^ 2 = a * (μ * ∑ i, (v i) ^ 2) := by ring
      _ ≤ a * quadFormR Y v := mul_le_mul_of_nonneg_left (hY.2 v) ha

lemma smul_siegelOmega {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) (a : ℝ) :
    ((a : ℂ)) • siegelOmega X Y = siegelOmega (a • X) (a • Y) := by
  ext i j
  simp [siegelOmega, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
  ring

lemma ofReal_two_pow_two_mul (k : ℕ) :
    (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) = (2 : ℂ) ^ (2 * k) := by
  push_cast
  ring

lemma quadFormR_div_smul {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (q : ℝ) (hq : q ≠ 0)
    (v : Fin s → ℝ) :
    q ^ 2 * quadFormR Y (fun i => v i / q) = quadFormR Y v := by
  have hv : (fun i => v i / q) = q⁻¹ • v := by
    funext i
    simp [div_eq_mul_inv, mul_comm]
  rw [hv, quadFormR_smul_vector]
  field_simp [hq]

def piRadixEquiv (q : ℕ) [NeZero q] (s : ℕ) :
    (Fin s → ℤ) × (Fin s → Fin q) ≃ (Fin s → ℤ) where
  toFun p i := (Int.divModEquiv q).symm (p.1 i, p.2 i)
  invFun n := (fun i => (Int.divModEquiv q (n i)).1,
               fun i => (Int.divModEquiv q (n i)).2)
  left_inv p := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst ((Int.divModEquiv q).apply_symm_apply (p.1 i, p.2 i))
    · exact congrArg Prod.snd ((Int.divModEquiv q).apply_symm_apply (p.1 i, p.2 i))
  right_inv n := by
    funext i
    exact (Int.divModEquiv q).symm_apply_apply (n i)

@[simp] lemma piRadixEquiv_apply (q : ℕ) [NeZero q] (s : ℕ)
    (n : Fin s → ℤ) (r : Fin s → Fin q) (i : Fin s) :
    piRadixEquiv q s (n, r) i = n i * (q : ℤ) + ((r i : ℕ) : ℤ) := by
  simp [piRadixEquiv, Int.divModEquiv_symm_apply]

lemma tsum_radix_reindex {s : ℕ} (q : ℕ) [NeZero q]
    (H : (Fin s → ℤ) → ℝ) (hH : Summable H) :
    ∑ r : Fin s → Fin q, ∑' n : Fin s → ℤ,
        H (fun i => n i * (q : ℤ) + ((r i : ℕ) : ℤ)) = ∑' n' : Fin s → ℤ, H n' := by
  let R := Fin s → Fin q
  let N := Fin s → ℤ
  let E : R × N ≃ N := (Equiv.prodComm R N).trans (piRadixEquiv q s)
  let P : R × N → ℝ := fun p => H (E p)
  have hP : Summable P := (Equiv.summable_iff E).mpr hH
  have hslice : ∀ r : R, Summable (fun n : N => P (r, n)) := by
    intro r
    have hinj : Function.Injective (fun n : N => E (r, n)) := by
      intro n1 n2 h
      have h' : (r, n1) = (r, n2) := by
        have := congrArg E.symm h
        simpa using this
      exact congrArg Prod.snd h'
    have hcomp : (fun n : N => P (r, n)) = H ∘ (fun n : N => E (r, n)) := rfl
    rw [hcomp]
    exact hH.comp_injective hinj
  have hinner : ∀ r : R, ∀ n : N,
      H (fun i => n i * (q : ℤ) + ((r i : ℕ) : ℤ)) = P (r, n) := by
    intro r n
    have hE : E (r, n) = piRadixEquiv q s (n, r) := rfl
    simp only [P, hE]
    congr 1
  calc
    ∑ r : R, ∑' n : N, H (fun i => n i * (q : ℤ) + ((r i : ℕ) : ℤ))
        = ∑ r : R, ∑' n : N, P (r, n) := by
          apply Finset.sum_congr rfl
          intro r _
          exact tsum_congr (fun n => hinner r n)
    _ = ∑' r : R, ∑' n : N, P (r, n) := by
          rw [tsum_fintype]
    _ = ∑' p : R × N, P p := (hP.tsum_prod' hslice).symm
    _ = ∑' n' : N, H n' := Equiv.tsum_eq E H

lemma summable_norm_of_exp_neg_pi_sqrtC :
    Summable (fun m : ℤ => ‖Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2)‖) := by
  refine summable_exp_neg_pi_sqrtC.congr (fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]

lemma exp_neg_pi_sqrtC_sum_fin {s : ℕ} (n : Fin s → ℤ) :
    ∏ i : Fin s, Real.exp (-Real.pi * sqrtC * (n i : ℝ) ^ 2) =
      Real.exp (-Real.pi * sqrtC * ∑ i, (n i : ℝ) ^ 2) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]

lemma tsum_exp_neg_pi_sqrtC_fin_pow (s : ℕ) :
    (∑' n : Fin s → ℤ,
        Real.exp (-Real.pi * sqrtC * ∑ i, (n i : ℝ) ^ 2)) =
      (∑' m : ℤ, Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2)) ^ s := by
  have hprod := fin_pi_prod_summable_and_tsum (R := ℝ) s
    (fun _ : Fin s => fun m : ℤ => Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2))
    (fun _ => summable_norm_of_exp_neg_pi_sqrtC)
  have hcongr : (fun n : Fin s → ℤ =>
      Real.exp (-Real.pi * sqrtC * ∑ i, (n i : ℝ) ^ 2)) =
      (fun n : Fin s → ℤ =>
        ∏ i : Fin s, Real.exp (-Real.pi * sqrtC * (n i : ℝ) ^ 2)) := by
    funext n
    exact (exp_neg_pi_sqrtC_sum_fin n).symm
  rw [hcongr, hprod.2.2]
  simp [Finset.prod_const, Fintype.card_fin]

lemma summable_quadForm_exp {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : HasMinEigGe Y sqrtC) :
    Summable (fun n : Fin s → ℤ =>
      Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ)))) := by
  let H : (Fin s → ℤ) → ℝ := fun n =>
    Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ)))
  let K : (Fin s → ℤ) → ℝ := fun n =>
    Real.exp (-Real.pi * sqrtC * ∑ i, (n i : ℝ) ^ 2)
  have hK : Summable K := by
    have hprod := fin_pi_prod_summable_and_tsum (R := ℝ) s
      (fun _ : Fin s => fun m : ℤ => Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2))
      (fun _ => summable_norm_of_exp_neg_pi_sqrtC)
    refine hprod.1.congr (fun n => ?_)
    exact exp_neg_pi_sqrtC_sum_fin n
  have hle : ∀ n : Fin s → ℤ, H n ≤ K n := by
    intro n
    have hq := hY.2 (fun i => (n i : ℝ))
    have hmul : Real.pi * (sqrtC * ∑ i, (n i : ℝ) ^ 2) ≤
        Real.pi * quadFormR Y (fun i => (n i : ℝ)) :=
      mul_le_mul_of_nonneg_left hq Real.pi_pos.le
    have hneg := neg_le_neg hmul
    apply Real.exp_le_exp.mpr
    calc
      -Real.pi * quadFormR Y (fun i => (n i : ℝ))
          = -(Real.pi * quadFormR Y (fun i => (n i : ℝ))) := by ring
      _ ≤ -(Real.pi * (sqrtC * ∑ i, (n i : ℝ) ^ 2)) := hneg
      _ = -Real.pi * sqrtC * ∑ i, (n i : ℝ) ^ 2 := by ring
  exact Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle hK

lemma tsum_quadForm_exp_le {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : HasMinEigGe Y sqrtC) :
    (∑' n : Fin s → ℤ,
        Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ)))) ≤
      (∑' m : ℤ, Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2)) ^ s := by
  let H : (Fin s → ℤ) → ℝ := fun n =>
    Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ)))
  let K : (Fin s → ℤ) → ℝ := fun n =>
    Real.exp (-Real.pi * sqrtC * ∑ i, (n i : ℝ) ^ 2)
  have hH : Summable H := summable_quadForm_exp hY
  have hK : Summable K := by
    have hprod := fin_pi_prod_summable_and_tsum (R := ℝ) s
      (fun _ : Fin s => fun m : ℤ => Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2))
      (fun _ => summable_norm_of_exp_neg_pi_sqrtC)
    refine hprod.1.congr (fun n => ?_)
    exact exp_neg_pi_sqrtC_sum_fin n
  have hle : ∀ n : Fin s → ℤ, H n ≤ K n := by
    intro n
    have hq := hY.2 (fun i => (n i : ℝ))
    have hmul : Real.pi * (sqrtC * ∑ i, (n i : ℝ) ^ 2) ≤
        Real.pi * quadFormR Y (fun i => (n i : ℝ)) :=
      mul_le_mul_of_nonneg_left hq Real.pi_pos.le
    have hneg := neg_le_neg hmul
    apply Real.exp_le_exp.mpr
    calc
      -Real.pi * quadFormR Y (fun i => (n i : ℝ))
          = -(Real.pi * quadFormR Y (fun i => (n i : ℝ))) := by ring
      _ ≤ -(Real.pi * (sqrtC * ∑ i, (n i : ℝ) ^ 2)) := hneg
      _ = -Real.pi * sqrtC * ∑ i, (n i : ℝ) ^ 2 := by ring
  have htsumle := Summable.tsum_le_tsum hle hH hK
  rw [tsum_exp_neg_pi_sqrtC_fin_pow s] at htsumle
  exact htsumle

lemma norm_thetaTermC_radix {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ}
    {k : ℕ} (r : Fin s → Fin (2 ^ k)) (n : Fin s → ℤ) :
    ‖thetaTermC (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
        (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ))
        ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) n‖ =
      Real.exp (-Real.pi * quadFormR Y
        (fun i => ((n i * ((2 ^ k : ℕ) : ℤ) + ((r i : ℕ) : ℤ) : ℤ) : ℝ))) := by
  let qN : ℕ := 2 ^ k
  let qR : ℝ := (2 : ℝ) ^ k
  let q2 : ℝ := (2 : ℝ) ^ (2 * k)
  have hqRpos : 0 < qR := by positivity
  have hqRne : qR ≠ 0 := ne_of_gt hqRpos
  have hq2eq : q2 = qR ^ 2 := by
    simp only [q2, qR]
    rw [show 2 * k = k + k by omega, pow_add]
    ring
  have hΩeq : ((2 : ℂ) ^ (2 * k)) • siegelOmega X Y =
      siegelOmega (q2 • X) (q2 • Y) := by
    rw [← ofReal_two_pow_two_mul k]
    exact smul_siegelOmega X Y q2
  rw [hΩeq, norm_thetaTermC_real]
  apply congrArg Real.exp
  have hqNcast : (qN : ℝ) = qR := by simp [qN, qR]
  have hv_eq : (fun i : Fin s => ((n i * (qN : ℤ) + ((r i : ℕ) : ℤ) : ℤ) : ℝ)) =
      (fun i => (n i : ℝ) * qR + ((r i : ℕ) : ℝ)) := by
    funext i
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hqNcast]
  have hv_div : (fun i : Fin s => (n i : ℝ) + ((r i : ℕ) : ℝ) / qR) =
      (fun i => ((n i : ℝ) * qR + ((r i : ℕ) : ℝ)) / qR) := by
    funext i
    field_simp [hqRne]
  rw [quadFormR_smul_matrix, hv_div, hq2eq]
  rw [quadFormR_div_smul Y qR hqRne (fun i => (n i : ℝ) * qR + ((r i : ℕ) : ℝ))]
  rw [hv_eq]

theorem sum_norm_radix_terms_le_full
    {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} {k : ℕ}
    (_hX : X.IsSymm) (hY : HasMinEigGe Y sqrtC) :
    (∑ r : Fin s → Fin (2 ^ k),
        ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖) ≤
      (∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ)))) ∧
    (∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ)))) ≤
      (∑' m : ℤ, Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2)) ^ s ∧
    (∑' m : ℤ, Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2)) ^ s ≤
      ((114 : ℝ) / 100) ^ s := by
  have hHsum := summable_quadForm_exp (s := s) (Y := Y) hY
  refine ⟨?_, ?_, ?_⟩
  · let qN : ℕ := 2 ^ k
    have hqNpos : 0 < qN := by positivity
    have hqNne : qN ≠ 0 := Nat.pos_iff_ne_zero.mp hqNpos
    let qR : ℝ := (2 : ℝ) ^ k
    let q2 : ℝ := (2 : ℝ) ^ (2 * k)
    have hq2pos : 0 < q2 := by positivity
    have hq2eq : q2 = qR ^ 2 := by
      simp only [q2, qR]
      rw [show 2 * k = k + k by omega, pow_add]
      ring
    have hYq : HasMinEigGe (q2 • Y) (q2 * sqrtC) := hasMinEigGe_smul hY hq2pos.le
    have hμq : 0 < q2 * sqrtC := mul_pos hq2pos sqrtC_pos
    have hΩeq : ((2 : ℂ) ^ (2 * k)) • siegelOmega X Y =
        siegelOmega (q2 • X) (q2 • Y) := by
      rw [← ofReal_two_pow_two_mul k]
      exact smul_siegelOmega X Y q2
    let H : (Fin s → ℤ) → ℝ := fun n =>
      Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ)))
    have hterm_sum : ∀ r : Fin s → Fin qN,
        Summable (fun n : Fin s → ℤ =>
          ‖thetaTermC (fun i => ((r i : ℕ) : ℝ) / qR)
            (fun i => (((qR * b i : ℝ) : ℂ)))
            ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) n‖) := by
      intro r
      have h := summable_siegelTheta_term (s := s) (X := q2 • X) (Y := q2 • Y)
        (μ := q2 * sqrtC) hYq hμq
        (fun i => ((r i : ℕ) : ℝ) / qR) (fun i => qR * b i)
      rw [← hΩeq] at h
      exact h
    have hbound_r : ∀ r : Fin s → Fin qN,
        ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / qR)
          (fun i => qR * b i) ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ ≤
        ∑' n : Fin s → ℤ, H (fun i => n i * (qN : ℤ) + ((r i : ℕ) : ℤ)) := by
      intro r
      have hsum := hterm_sum r
      calc
        ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / qR)
            (fun i => qR * b i) ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖
            = ‖∑' n : Fin s → ℤ,
                thetaTermC (fun i => ((r i : ℕ) : ℝ) / qR)
                  (fun i => (((qR * b i : ℝ) : ℂ)))
                  ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) n‖ := rfl
        _ ≤ ∑' n : Fin s → ℤ,
              ‖thetaTermC (fun i => ((r i : ℕ) : ℝ) / qR)
                (fun i => (((qR * b i : ℝ) : ℂ)))
                ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) n‖ :=
              norm_tsum_le_tsum_norm hsum
        _ = ∑' n : Fin s → ℤ, H (fun i => n i * (qN : ℤ) + ((r i : ℕ) : ℤ)) := by
              apply tsum_congr
              intro n
              have hn := norm_thetaTermC_radix (X := X) (Y := Y) (b := b) (k := k) r n
              simpa [H, qN, qR] using hn
    calc
      ∑ r : Fin s → Fin (2 ^ k),
          ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
            (fun i => (2 : ℝ) ^ k * b i)
            ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖
          = ∑ r : Fin s → Fin qN,
              ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / qR)
                (fun i => qR * b i) ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ := by
              simp only [qN, qR]
      _ ≤ ∑ r : Fin s → Fin qN,
            ∑' n : Fin s → ℤ, H (fun i => n i * (qN : ℤ) + ((r i : ℕ) : ℤ)) :=
            Finset.sum_le_sum (fun r _ => hbound_r r)
      _ = ∑' n' : Fin s → ℤ, H n' :=
            @tsum_radix_reindex s qN ⟨hqNne⟩ H hHsum
      _ = ∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadFormR Y (fun i => (n i : ℝ))) := rfl
  · exact tsum_quadForm_exp_le hY
  · have h0 : 0 ≤ ∑' m : ℤ, Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2) :=
      tsum_nonneg (fun m => (Real.exp_pos _).le)
    exact pow_le_pow_left₀ h0 tsum_exp_neg_pi_sqrtC_le s

theorem sum_norm_radix_terms_le
    {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} {k : ℕ}
    (hX : X.IsSymm) (hY : HasMinEigGe Y sqrtC) :
    (∑ r : Fin s → Fin (2 ^ k),
        ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖) ≤
      ((114 : ℝ) / 100) ^ s := by
  have h := sum_norm_radix_terms_le_full (X := X) (Y := Y) (b := b) (k := k) hX hY
  exact le_trans h.1 (le_trans h.2.1 h.2.2)

lemma thetaTermC_zero_left {s : ℕ} (b : Fin s → ℂ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) :
    thetaTermC (0 : Fin s → ℝ) b Ω (0 : Fin s → ℤ) = 1 := by
  simp [thetaTermC, quadFormC, bilinearC, dotC]

lemma pow_114_le_two_rpow (s : ℕ) :
    ((114 : ℝ) / 100) ^ s ≤ (2 : ℝ) ^ (((s : ℝ) + 4) / 5) := by
  have ha0 : (0 : ℝ) ≤ (114 : ℝ) / 100 := by norm_num
  have h5 : ((114 : ℝ) / 100) ^ 5 ≤ (2 : ℝ) := by norm_num
  have h1 : (((114 : ℝ) / 100) ^ 5) ^ ((s : ℝ) / 5) ≤
      (2 : ℝ) ^ ((s : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) h5 (by positivity)
  have hL : (((114 : ℝ) / 100) ^ 5) ^ ((s : ℝ) / 5) =
      ((114 : ℝ) / 100) ^ s := by
    rw [← Real.rpow_natCast ((114 : ℝ) / 100) 5]
    rw [← Real.rpow_mul ha0]
    have h5s : ((5 : ℕ) : ℝ) * ((s : ℝ) / 5) = (s : ℝ) := by
      have h5 : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
      rw [h5]
      field_simp
    rw [h5s, Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ ((s : ℝ) / 5) ≤ (2 : ℝ) ^ (((s : ℝ) + 4) / 5) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  calc
    ((114 : ℝ) / 100) ^ s = (((114 : ℝ) / 100) ^ 5) ^ ((s : ℝ) / 5) := hL.symm
    _ ≤ (2 : ℝ) ^ ((s : ℝ) / 5) := h1
    _ ≤ (2 : ℝ) ^ (((s : ℝ) + 4) / 5) := h2

theorem direct_radix_absolute_precision_bound_of_split
    {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} {k : ℕ}
    {P P_B : ℝ} {hatT : (Fin s → Fin (2 ^ k)) → ℂ}
    (hX : X.IsSymm) (hY : HasMinEigGe Y sqrtC)
    (hsplit : siegelTheta 0 b (siegelOmega X Y) =
      ∑ r : Fin s → Fin (2 ^ k),
        siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y))
    (hrel : ∀ r : Fin s → Fin (2 ^ k),
      ‖hatT r - siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ ≤
        (2 : ℝ) ^ (-P_B) *
          ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
            (fun i => (2 : ℝ) ^ k * b i)
            ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖)
    (hP : P + ((s : ℝ) + 4) / 5 ≤ P_B) :
    ‖(∑ r : Fin s → Fin (2 ^ k), hatT r) - siegelTheta 0 b (siegelOmega X Y)‖ ≤
      (2 : ℝ) ^ (-P) := by
  let T : (Fin s → Fin (2 ^ k)) → ℂ := fun r =>
    siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
      (fun i => (2 : ℝ) ^ k * b i)
      ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)
  have hsplitT : siegelTheta 0 b (siegelOmega X Y) = ∑ r, T r := hsplit
  have hsum_norm : (∑ r : Fin s → Fin (2 ^ k), ‖T r‖) ≤ ((114 : ℝ) / 100) ^ s := by
    have h := sum_norm_radix_terms_le_full (X := X) (Y := Y) (b := b) (k := k) hX hY
    exact le_trans h.1 (le_trans h.2.1 h.2.2)
  have hdiff : (∑ r : Fin s → Fin (2 ^ k), hatT r) - siegelTheta 0 b (siegelOmega X Y) =
      ∑ r : Fin s → Fin (2 ^ k), (hatT r - T r) := by
    rw [hsplitT, Finset.sum_sub_distrib]
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (-P_B) :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-P_B)).le
  calc
    ‖(∑ r : Fin s → Fin (2 ^ k), hatT r) - siegelTheta 0 b (siegelOmega X Y)‖
        = ‖∑ r : Fin s → Fin (2 ^ k), (hatT r - T r)‖ := by rw [hdiff]
    _ ≤ ∑ r : Fin s → Fin (2 ^ k), ‖hatT r - T r‖ :=
          norm_sum_le Finset.univ (fun r => hatT r - T r)
    _ ≤ ∑ r : Fin s → Fin (2 ^ k), (2 : ℝ) ^ (-P_B) * ‖T r‖ := by
          apply Finset.sum_le_sum
          intro r _
          simpa [T] using hrel r
    _ = (2 : ℝ) ^ (-P_B) * ∑ r : Fin s → Fin (2 ^ k), ‖T r‖ := by
          rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (-P_B) * ((114 : ℝ) / 100) ^ s :=
          mul_le_mul_of_nonneg_left hsum_norm hpow_nonneg
    _ ≤ (2 : ℝ) ^ (-P_B) * (2 : ℝ) ^ (((s : ℝ) + 4) / 5) :=
          mul_le_mul_of_nonneg_left (pow_114_le_two_rpow s) hpow_nonneg
    _ = (2 : ℝ) ^ (-P_B + ((s : ℝ) + 4) / 5) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (-P) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          linarith

theorem direct_radix_absolute_precision_bound
    {s : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} {k : ℕ}
    {P P_B : ℤ} {hatT : (Fin s → Fin (2 ^ k)) → ℂ}
    (hX : X.IsSymm) (hY : HasMinEigGe Y sqrtC)
    (hrel : ∀ r : Fin s → Fin (2 ^ k),
      ‖hatT r - siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ ≤
        (2 : ℝ) ^ (-P_B) *
          ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
            (fun i => (2 : ℝ) ^ k * b i)
            ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖)
    (hP : (P : ℝ) + ((s : ℝ) + 4) / 5 ≤ (P_B : ℝ)) :
    ‖(∑ r : Fin s → Fin (2 ^ k), hatT r) - siegelTheta 0 b (siegelOmega X Y)‖ ≤
      (2 : ℝ) ^ (-P) := by
  have hcastB : (2 : ℝ) ^ (-P_B) = (2 : ℝ) ^ (-(P_B : ℝ)) := by
    rw [← Real.rpow_intCast]
    simp
  have hrel' : ∀ r : Fin s → Fin (2 ^ k),
      ‖hatT r - siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ ≤
        (2 : ℝ) ^ (-(P_B : ℝ)) *
          ‖siegelTheta (fun i => ((r i : ℕ) : ℝ) / (2 : ℝ) ^ k)
            (fun i => (2 : ℝ) ^ k * b i)
            ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ := by
    intro r
    rw [← hcastB]
    exact hrel r
  have hcastP : (2 : ℝ) ^ (-P) = (2 : ℝ) ^ (-(P : ℝ)) := by
    rw [← Real.rpow_intCast]
    simp
  rw [hcastP]
  exact direct_radix_absolute_precision_bound_of_split hX hY
    (theta_radix_split_standard (s := s) (k := k) hX hY sqrtC_pos b) hrel' hP

theorem theta_high_scale_nonvanishing
    {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ} {k : ℕ}
    (hY : HasMinEigGe Y μ) (hμ : 0 < μ)
    (htail : thetaTailY Y ((2 : ℝ) ^ (2 * k)) < (1 : ℝ) / 3) :
    ∀ (X : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ),
      (2 : ℝ) / 3 ≤ ‖siegelTheta 0 (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ ∧
        ‖siegelTheta 0 (fun i => (2 : ℝ) ^ k * b i)
          ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)‖ ≤ (4 : ℝ) / 3 := by
  intro X b
  let q2 : ℝ := (2 : ℝ) ^ (2 * k)
  have hq2pos : 0 < q2 := by positivity
  have hYq : HasMinEigGe (q2 • Y) (q2 * μ) := hasMinEigGe_smul hY hq2pos.le
  have hμq : 0 < q2 * μ := mul_pos hq2pos hμ
  have hΩeq : ((2 : ℂ) ^ (2 * k)) • siegelOmega X Y =
      siegelOmega (q2 • X) (q2 • Y) := by
    rw [← ofReal_two_pow_two_mul k]
    exact smul_siegelOmega X Y q2
  let b' : Fin s → ℝ := fun i => (2 : ℝ) ^ k * b i
  let z : (Fin s → ℤ) → ℂ := fun n =>
    thetaTermC (0 : Fin s → ℝ) (fun i => (b' i : ℂ))
      ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) n
  have hzN : Summable (fun n : Fin s → ℤ => ‖z n‖) := by
    have h := summable_siegelTheta_term (s := s) (X := q2 • X) (Y := q2 • Y)
      (μ := q2 * μ) hYq hμq (0 : Fin s → ℝ) b'
    rw [← hΩeq] at h
    exact h
  have hz : Summable z := hzN.of_norm
  let rest : (Fin s → ℤ) → ℂ := fun n => if n = 0 then 0 else z n
  have hrestN : Summable (fun n : Fin s → ℤ => ‖rest n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hzN
    by_cases h : n = 0 <;> simp [rest, h]
  have hrest : Summable rest := hrestN.of_norm
  have htail_eq : (∑' n : Fin s → ℤ, ‖rest n‖) = thetaTailY Y q2 := by
    have hsub : (∑' n : Fin s → ℤ, ‖rest n‖) =
        ∑' n : {n : Fin s → ℤ // n ≠ 0}, ‖z n‖ := by
      calc
        (∑' n : Fin s → ℤ, ‖rest n‖)
            = ∑' n : Fin s → ℤ, ({n : Fin s → ℤ | n ≠ 0}.indicator (fun n => ‖z n‖)) n := by
                apply tsum_congr
                intro n
                by_cases h : n = 0 <;> simp [rest, Set.indicator, h]
        _ = ∑' n : {n : Fin s → ℤ // n ≠ 0}, ‖z n‖ :=
              (tsum_subtype (s := {n : Fin s → ℤ | n ≠ 0}) (fun n => ‖z n‖)).symm
    rw [hsub]
    apply tsum_congr
    intro n
    have hnorm : ‖z n.1‖ =
        Real.exp (-Real.pi * quadFormR (q2 • Y) (fun i => (n.1 i : ℝ) + (0 : Fin s → ℝ) i)) := by
      have h := norm_thetaTermC_real (0 : Fin s → ℝ) b' (q2 • X) (q2 • Y) n.1
      rw [← hΩeq] at h
      simpa [z] using h
    rw [hnorm]
    congr 1
    rw [quadFormR_smul_matrix]
    simp
    ring
  have hrest_bound : ‖∑' n : Fin s → ℤ, rest n‖ ≤ thetaTailY Y q2 := by
    calc
      ‖∑' n : Fin s → ℤ, rest n‖ ≤ ∑' n : Fin s → ℤ, ‖rest n‖ :=
        norm_tsum_le_tsum_norm hrestN
      _ = thetaTailY Y q2 := htail_eq
  have hdecomp := hz.tsum_eq_add_tsum_ite (0 : Fin s → ℤ)
  have hz0 : z 0 = 1 := by
    simpa [z] using thetaTermC_zero_left (fun i => (b' i : ℂ))
      ((2 : ℂ) ^ (2 * k) • siegelOmega X Y)
  have htheta_eq : siegelTheta 0 b' ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) =
      (1 : ℂ) + ∑' n : Fin s → ℤ, rest n := by
    have h : siegelTheta 0 b' ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) = ∑' n, z n := rfl
    rw [h, hdecomp, hz0]
  have hbound_rest : ‖∑' n : Fin s → ℤ, rest n‖ ≤ thetaTailY Y q2 := hrest_bound
  have hlt3 : ‖∑' n : Fin s → ℤ, rest n‖ < (1 : ℝ) / 3 :=
    lt_of_le_of_lt hbound_rest htail
  constructor
  · rw [htheta_eq]
    have hlow : (1 : ℝ) - ‖∑' n : Fin s → ℤ, rest n‖ ≤
        ‖(1 : ℂ) + ∑' n : Fin s → ℤ, rest n‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (-(∑' n : Fin s → ℤ, rest n))
    linarith
  · rw [htheta_eq]
    have hup : ‖(1 : ℂ) + ∑' n : Fin s → ℤ, rest n‖ ≤
        1 + ‖∑' n : Fin s → ℤ, rest n‖ := by
      simpa using norm_add_le (1 : ℂ) (∑' n : Fin s → ℤ, rest n)
    linarith

def oneDThetaTerm (c : ℝ) (m : ℤ) : ℂ :=
  Complex.exp (((-Real.pi * sqrtC * (m : ℝ) ^ 2 : ℝ) : ℂ)) *
    Complex.exp (((2 * Real.pi * (m : ℝ) * c : ℝ) : ℂ) * Complex.I)

lemma norm_oneDThetaTerm (c : ℝ) (m : ℤ) :
    ‖oneDThetaTerm c m‖ = Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2) := by
  rw [oneDThetaTerm, Complex.norm_mul, Complex.norm_exp_ofReal,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma quadFormC_siegelOmega_zero_diag {s : ℕ} (v : Fin s → ℂ) :
    quadFormC (siegelOmega 0 (sqrtC • (1 : Matrix (Fin s) (Fin s) ℝ))) v =
      Complex.I * (sqrtC : ℂ) * ∑ i, (v i) ^ 2 := by
  unfold quadFormC bilinearC
  have hΩ : ∀ i j : Fin s,
      siegelOmega 0 (sqrtC • (1 : Matrix (Fin s) (Fin s) ℝ)) i j =
        if i = j then Complex.I * (sqrtC : ℂ) else 0 := by
    intro i j
    by_cases h : i = j <;>
      simp [siegelOmega, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, h]
  simp only [hΩ]
  have hinner : ∀ i : Fin s,
      ∑ j : Fin s, v i * (if i = j then Complex.I * (sqrtC : ℂ) else 0) * v j =
        Complex.I * (sqrtC : ℂ) * (v i) ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [sq]
      ring
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      simp at hi
  simp_rw [hinner]
  rw [← Finset.mul_sum]

lemma thetaTermC_diag_product {s : ℕ} (b : Fin s → ℝ) (n : Fin s → ℤ) :
    thetaTermC (0 : Fin s → ℝ) (fun i => (b i : ℂ))
      (siegelOmega 0 (sqrtC • (1 : Matrix (Fin s) (Fin s) ℝ))) n =
      ∏ i : Fin s, oneDThetaTerm (b i) (n i) := by
  unfold thetaTermC
  simp only [Pi.zero_apply, add_zero]
  rw [quadFormC_siegelOmega_zero_diag]
  have hdot : dotC (fun i => ((n i : ℝ) : ℂ)) (fun i => (b i : ℂ))
      = ∑ i, (n i : ℂ) * (b i : ℂ) := by
    simp [dotC]
  rw [hdot]
  have hS2 : (∑ i : Fin s, (((n i : ℝ) : ℂ)) ^ 2) =
      ((∑ i : Fin s, (n i : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow]
  have hSdot : (∑ i : Fin s, (n i : ℂ) * (b i : ℂ)) =
      ((∑ i : Fin s, (n i : ℝ) * b i : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [hS2, hSdot]
  simp_rw [oneDThetaTerm, ← Complex.exp_add]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib]
  have hA : (∑ i : Fin s, (((-Real.pi * sqrtC * (n i : ℝ) ^ 2 : ℝ) : ℂ))) =
      (((-Real.pi * sqrtC * ∑ i : Fin s, (n i : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← Finset.mul_sum]
  have hB : (∑ i : Fin s, (((2 * Real.pi * (n i : ℝ) * b i : ℝ) : ℂ) * Complex.I)) =
      (((2 * Real.pi * ∑ i : Fin s, (n i : ℝ) * b i : ℝ) : ℂ) * Complex.I) := by
    rw [← Finset.sum_mul]
    congr 2
    rw [← Complex.ofReal_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hA, hB]
  push_cast
  ring_nf
  rw [show Complex.I ^ 2 = (-1 : ℂ) by rw [sq, Complex.I_mul_I]]
  ring

lemma siegelTheta_zero_diag_eq_prod {s : ℕ} (b : Fin s → ℝ) :
    siegelTheta 0 b (siegelOmega 0 (sqrtC • (1 : Matrix (Fin s) (Fin s) ℝ))) =
      ∏ i : Fin s, ∑' m : ℤ, oneDThetaTerm (b i) m := by
  have hsumm : ∀ i : Fin s, Summable (fun m : ℤ => ‖oneDThetaTerm (b i) m‖) := by
    intro i
    refine summable_exp_neg_pi_sqrtC.congr (fun m => ?_)
    rw [norm_oneDThetaTerm]
  have hprod := fin_pi_prod_summable_and_tsum (R := ℂ) s
    (fun i : Fin s => oneDThetaTerm (b i)) hsumm
  calc
    siegelTheta 0 b (siegelOmega 0 (sqrtC • (1 : Matrix (Fin s) (Fin s) ℝ)))
        = ∑' n : Fin s → ℤ, ∏ i : Fin s, oneDThetaTerm (b i) (n i) := by
            apply tsum_congr
            intro n
            simpa [siegelTheta, siegelThetaComplexB] using thetaTermC_diag_product b n
    _ = ∏ i : Fin s, ∑' m : ℤ, oneDThetaTerm (b i) m := hprod.2.2

lemma norm_oneD_sum_ge (c : ℝ) :
    (86 : ℝ) / 100 ≤ ‖∑' m : ℤ, oneDThetaTerm c m‖ := by
  let f : ℤ → ℂ := fun m => oneDThetaTerm c m
  let fn : ℤ → ℝ := fun m => Real.exp (-Real.pi * sqrtC * (m : ℝ) ^ 2)
  have hfN : Summable (fun m : ℤ => ‖f m‖) := by
    refine summable_exp_neg_pi_sqrtC.congr (fun m => ?_)
    rw [norm_oneDThetaTerm]
  have hf : Summable f := hfN.of_norm
  have hdecomp := hf.tsum_eq_add_tsum_ite (0 : ℤ)
  have hf0 : f 0 = 1 := by simp [f, oneDThetaTerm]
  have htail_eq : (∑' m : ℤ, if m = 0 then (0 : ℝ) else fn m) =
      ∑' m : {m : ℤ // m ≠ 0}, fn m := by
    calc
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else fn m)
          = ∑' m : ℤ, ({m : ℤ | m ≠ 0}.indicator fn) m := by
              apply tsum_congr
              intro m
              by_cases h : m = 0 <;> simp [Set.indicator, h]
      _ = ∑' m : {m : ℤ // m ≠ 0}, fn m :=
            (tsum_subtype (s := {m : ℤ | m ≠ 0}) fn).symm
  have htail_le : (∑' m : ℤ, if m = 0 then (0 : ℝ) else fn m) ≤ (14 : ℝ) / 100 := by
    rw [htail_eq]
    exact tsum_nonzero_exp_neg_pi_sqrtC_le
  have hrestN : Summable (fun m : ℤ => ‖if m = 0 then (0 : ℂ) else f m‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) summable_exp_neg_pi_sqrtC
    by_cases h : m = 0
    · simp [h]
    · simp [h, f, norm_oneDThetaTerm]
  have hnorm_rest : ‖∑' m : ℤ, (if m = 0 then (0 : ℂ) else f m)‖ ≤ (14 : ℝ) / 100 := by
    calc
      ‖∑' m : ℤ, (if m = 0 then (0 : ℂ) else f m)‖
          ≤ ∑' m : ℤ, ‖if m = 0 then (0 : ℂ) else f m‖ :=
              norm_tsum_le_tsum_norm hrestN
      _ = ∑' m : ℤ, if m = 0 then (0 : ℝ) else fn m := by
              apply tsum_congr
              intro m
              by_cases h : m = 0 <;> simp [f, fn, h, norm_oneDThetaTerm]
      _ ≤ (14 : ℝ) / 100 := htail_le
  have hrepr : (∑' m : ℤ, f m) = (1 : ℂ) + ∑' m : ℤ, (if m = 0 then (0 : ℂ) else f m) := by
    rw [hdecomp, hf0]
  rw [show (∑' m : ℤ, oneDThetaTerm c m) = ∑' m : ℤ, f m from rfl, hrepr]
  have hlow : (1 : ℝ) - ‖∑' m : ℤ, (if m = 0 then (0 : ℂ) else f m)‖ ≤
      ‖(1 : ℂ) + ∑' m : ℤ, (if m = 0 then (0 : ℂ) else f m)‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (-(∑' m : ℤ, (if m = 0 then (0 : ℂ) else f m)))
  linarith

theorem theta_X_zero_diag_nonvanishing {s : ℕ} (b : Fin s → ℝ) :
    ((86 : ℝ) / 100) ^ s ≤
      ‖siegelTheta 0 b (siegelOmega 0 (sqrtC • (1 : Matrix (Fin s) (Fin s) ℝ)))‖ := by
  rw [siegelTheta_zero_diag_eq_prod b]
  have hnorm_prod : ‖∏ i : Fin s, (∑' m : ℤ, oneDThetaTerm (b i) m)‖ =
      ∏ i : Fin s, ‖∑' m : ℤ, oneDThetaTerm (b i) m‖ :=
    norm_prod (Finset.univ : Finset (Fin s))
      (fun i : Fin s => ∑' m : ℤ, oneDThetaTerm (b i) m)
  rw [hnorm_prod]
  have hprod_le : ∀ t : Finset (Fin s),
      ∏ _i ∈ t, ((86 : ℝ) / 100) ≤ ∏ i ∈ t, ‖∑' m : ℤ, oneDThetaTerm (b i) m‖ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hc : 0 ≤ ∏ _i ∈ t, ((86 : ℝ) / 100) :=
          Finset.prod_nonneg (fun _ _ => by norm_num)
        have hn : 0 ≤ ‖∑' m : ℤ, oneDThetaTerm (b a) m‖ := norm_nonneg _
        exact mul_le_mul (norm_oneD_sum_ge (b a)) ih hc hn
  calc
    ((86 : ℝ) / 100) ^ s = ∏ _i : Fin s, ((86 : ℝ) / 100) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin s, ‖∑' m : ℤ, oneDThetaTerm (b i) m‖ :=
      hprod_le Finset.univ


end ContinuousPhaseDupLean4
