import ThetaHomotopyAnalyticLean4.GaussianPoisson
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Part 1 — Holomorphic Complex Gaussian-Sum Homotopy (`GaussianSumHomotopy`)

For SPD `Y : Matrix (Fin s) (Fin s) ℝ`, arbitrary real symmetric
`X : Matrix (Fin s) (Fin s) ℝ`, real shifts `a, b : Fin s → ℝ`, and complex
parameter `u ∈ {u : ℂ | 0 < u.re}`, we define:

`thetaHomotopy Y X a b u := ∑' n : Fin s → ℤ, exp(-π u (n+a)ᵀ Y (n+a) + π i (n+a)ᵀ X (n+a) + 2π i (n+a)ᵀ b)`
`fStep Y X a b j u := thetaHomotopy ((2 : ℝ)^j • Y) ((2 : ℝ)^j • X) a b u`

We prove:
1. Unconditional absolute convergence and holomorphicity (`DifferentiableOn ℂ`)
   on `{u : ℂ | 0 < u.re}`.
2. Uniform half-plane bound on `{u : ℂ | 1/8 ≤ u.re}` (independent of `u.im`,
   `X`, and `b`):
   - Sharp: `‖fStep Y X a b j u‖ ≤ 2^(s/2) * (1 + thetaTail Y (1/8))`,
   - Spec form: `‖fStep Y X a b j u‖ ≤ 2^s * (1 + thetaTail Y (1/8))`.
3. Exact complex-`u` bilinear duplication re-indexing for all `u` with `0 < u.re`,
   its squared specialization `f_j(u; a, b)^2`, and the `f_j(2)`/`f_{j+1}(1)`
   relation.
4. Real-step `b₀` directional and mixed partial derivative jets for orders 1..4
   (absolute convergence, termwise differentiation, explicit norm bounds, and
   the Siegel heat equation).
-/

noncomputable section

namespace ThetaHomotopyAnalyticLean4

open Matrix Complex
open scoped BigOperators

/-! ## Definitions -/

/-- Target minimum-norm constant `a := 767 / 1024`. -/
def cConst : ℝ := (767 : ℝ) / 1024

/-- Single summand of the complex Gaussian-sum homotopy. -/
def thetaHomotopyTerm {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin s → ℝ) (u : ℂ) (n : Fin s → ℤ) : ℂ :=
  let v : Fin s → ℝ := fun i => (n i : ℝ) + a i
  Complex.exp
    (-(Real.pi : ℂ) * u * ((quadFormR Y v : ℝ) : ℂ) +
      (Real.pi : ℂ) * Complex.I * ((quadFormR X v : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((dotR v b : ℝ) : ℂ))

/-- Complex Gaussian-sum homotopy `f(u)` on the right half-plane `{Re u > 0}`. -/
def thetaHomotopy {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin s → ℝ) (u : ℂ) : ℂ :=
  ∑' n : Fin s → ℤ, thetaHomotopyTerm Y X a b u n

/-- Dyadic-scale homotopy step `f_j(u)` with matrices `2^j Y` and `2^j X`. -/
def fStep {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin s → ℝ) (j : ℕ) (u : ℂ) : ℂ :=
  thetaHomotopy ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u

/-! ## Term norm and unconditional absolute convergence -/

lemma norm_thetaHomotopyTerm {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin s → ℝ) (u : ℂ) (n : Fin s → ℤ) :
    ‖thetaHomotopyTerm Y X a b u n‖ =
      Real.exp (-Real.pi * u.re * quadFormR Y (fun i => (n i : ℝ) + a i)) := by
  unfold thetaHomotopyTerm
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

lemma summable_norm_thetaHomotopyTerm {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) :
    Summable (fun n : Fin s → ℤ => ‖thetaHomotopyTerm Y X a b u n‖) := by
  refine (summable_thetaReal (hY.smul hu) a).congr fun n => ?_
  rw [norm_thetaHomotopyTerm, quadFormR_smul_matrix]
  congr 1; ring

lemma summable_thetaHomotopyTerm {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) :
    Summable (fun n : Fin s → ℤ => thetaHomotopyTerm Y X a b u n) :=
  Summable.of_norm (summable_norm_thetaHomotopyTerm hY X a b hu)

lemma summable_norm_fStep {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    (j : ℕ) {u : ℂ} (hu : 0 < u.re) :
    Summable (fun n : Fin s → ℤ =>
      ‖thetaHomotopyTerm ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u n‖) :=
  summable_norm_thetaHomotopyTerm (hY.smul (by positivity)) _ a b hu

/-! ## Holomorphicity on `{u : ℂ | 0 < u.re}` -/

lemma hasDerivAt_thetaHomotopyTerm {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin s → ℝ) (n : Fin s → ℤ) (u : ℂ) :
    HasDerivAt (fun z : ℂ => thetaHomotopyTerm Y X a b z n)
      ((-(Real.pi : ℂ) * ((quadFormR Y (fun i => (n i : ℝ) + a i) : ℝ) : ℂ)) *
        thetaHomotopyTerm Y X a b u n) u := by
  unfold thetaHomotopyTerm
  set v : Fin s → ℝ := fun i => (n i : ℝ) + a i
  set c : ℂ := -(Real.pi : ℂ) * ((quadFormR Y v : ℝ) : ℂ)
  set d : ℂ := (Real.pi : ℂ) * Complex.I * ((quadFormR X v : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((dotR v b : ℝ) : ℂ)
  have hlin : HasDerivAt (fun z : ℂ => c * z + d) c u := by
    simpa [mul_comm] using (hasDerivAt_id u |>.const_mul c).add_const d
  have h := hlin.cexp
  have hfun : (fun z : ℂ => Complex.exp (c * z + d)) =
      (fun z : ℂ => Complex.exp (-(Real.pi : ℂ) * z * ((quadFormR Y v : ℝ) : ℂ) +
        (Real.pi : ℂ) * Complex.I * ((quadFormR X v : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((dotR v b : ℝ) : ℂ))) := by
    funext z; congr 1; simp only [c, d]; ring
  rw [hfun] at h
  have hder : Complex.exp (c * u + d) * c =
      c * Complex.exp (-(Real.pi : ℂ) * u * ((quadFormR Y v : ℝ) : ℂ) +
        (Real.pi : ℂ) * Complex.I * ((quadFormR X v : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((dotR v b : ℝ) : ℂ)) := by
    rw [mul_comm]; congr 2; simp only [c, d]; ring
  rwa [hder] at h

theorem differentiableOn_thetaHomotopy_halfPlane {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (thetaHomotopy Y X a b) {u : ℂ | δ < u.re} := by
  have hopen : IsOpen {u : ℂ | δ < u.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine Complex.differentiableOn_tsum_of_summable_norm
    (summable_thetaReal (hY.smul hδ) a)
    (fun n => fun u _ => (hasDerivAt_thetaHomotopyTerm Y X a b n u).differentiableAt.differentiableWithinAt)
    hopen ?_
  intro n u hu
  rw [norm_thetaHomotopyTerm, quadFormR_smul_matrix]
  refine Real.exp_le_exp.mpr ?_
  have hq : 0 ≤ quadFormR Y (fun i => (n i : ℝ) + a i) := by
    obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
    exact quadFormR_nonneg hMe hμ.le _
  have hu' : δ < u.re := hu
  have h1 : δ * quadFormR Y (fun i => (n i : ℝ) + a i) ≤ u.re * quadFormR Y (fun i => (n i : ℝ) + a i) :=
    mul_le_mul_of_nonneg_right hu'.le hq
  linarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

theorem differentiableOn_thetaHomotopy {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ) :
    DifferentiableOn ℂ (thetaHomotopy Y X a b) {u : ℂ | 0 < u.re} := by
  intro u hu
  have hδ : 0 < u.re / 2 := by linarith [show 0 < u.re from hu]
  have hmem : u ∈ {z : ℂ | u.re / 2 < z.re} := by
    show u.re / 2 < u.re; linarith
  have hopen : IsOpen {z : ℂ | u.re / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd := (differentiableOn_thetaHomotopy_halfPlane hY X a b hδ).differentiableAt
    (hopen.mem_nhds hmem)
  exact hd.differentiableWithinAt

theorem differentiableOn_fStep {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ) (j : ℕ) :
    DifferentiableOn ℂ (fStep Y X a b j) {u : ℂ | 0 < u.re} :=
  differentiableOn_thetaHomotopy (hY.smul (by positivity)) _ a b

/-! ## Uniform bound on `{u : ℂ | 1/8 ≤ u.re}` -/

lemma thetaReal_eq_one_add_thetaTail {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    thetaReal ((2 * t) • Y) 0 = 1 + thetaTail Y t := by
  have hM : ((2 * t) • Y).PosDef := hY.smul (by linarith)
  have hsum := summable_thetaReal hM 0
  unfold thetaReal
  rw [hsum.tsum_eq_add_tsum_ite (0 : Fin s → ℤ)]
  have h0 : Real.exp (-Real.pi * quadFormR ((2 * t) • Y)
      (fun i => ((0 : Fin s → ℤ) i : ℝ) + (0 : Fin s → ℝ) i)) = 1 := by
    simp [quadFormR, bilinearR]
  rw [h0]
  congr 1
  have hsub : (∑' n : Fin s → ℤ,
      if n = 0 then 0
      else Real.exp (-Real.pi * quadFormR ((2 * t) • Y) (fun i => (n i : ℝ) + (0 : Fin s → ℝ) i))) =
      ∑' n : {n : Fin s → ℤ // n ≠ 0},
        Real.exp (-Real.pi * quadFormR ((2 * t) • Y) (fun i => (n.1 i : ℝ) + (0 : Fin s → ℝ) i)) := by
    have h := tsum_subtype_eq_of_support_subset (s := {n : Fin s → ℤ | n ≠ 0})
      (f := fun n : Fin s → ℤ =>
        if n = 0 then 0
        else Real.exp (-Real.pi * quadFormR ((2 * t) • Y) (fun i => (n i : ℝ) + (0 : Fin s → ℝ) i)))
      (by intro n hn; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hn ⊢; intro heq; simp [heq] at hn)
    exact h.symm.trans (tsum_congr fun n => by simp [show n.1 ≠ 0 from n.2])
  rw [hsub]
  unfold thetaTail
  refine tsum_congr fun n => ?_
  congr 1
  simp only [Pi.zero_apply, add_zero, quadFormR_smul_matrix]
  ring

private lemma thetaHomotopyTerm_norm_le {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    (j : ℕ) {u : ℂ} (hu : (1 : ℝ) / 8 ≤ u.re) (n : Fin s → ℤ) :
    ‖thetaHomotopyTerm ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u n‖ ≤
      Real.exp (-Real.pi * quadFormR ((1 / 8 : ℝ) • Y) (fun i => (n i : ℝ) + a i)) := by
  rw [norm_thetaHomotopyTerm, quadFormR_smul_matrix, quadFormR_smul_matrix]
  refine Real.exp_le_exp.mpr ?_
  set q : ℝ := quadFormR Y (fun i => (n i : ℝ) + a i)
  have hq : 0 ≤ q := by
    obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
    exact quadFormR_nonneg hMe hμ.le _
  have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hprod : (1 / 8 : ℝ) ≤ u.re * (2 : ℝ) ^ j := by
    have hu' : (1 / 8 : ℝ) ≤ u.re := hu
    have hupos : 0 ≤ u.re := by linarith
    calc
      (1 / 8 : ℝ) ≤ u.re := hu'
      _ = u.re * 1 := (mul_one u.re).symm
      _ ≤ u.re * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left h2j hupos
  have hstep : (1 / 8 : ℝ) * q ≤ u.re * ((2 : ℝ) ^ j * q) := by
    have := mul_le_mul_of_nonneg_right hprod hq
    linarith
  have hpi : Real.pi * ((1 / 8 : ℝ) * q) ≤ Real.pi * (u.re * ((2 : ℝ) ^ j * q)) :=
    mul_le_mul_of_nonneg_left hstep Real.pi_pos.le
  have hL : -Real.pi * u.re * ((2 : ℝ) ^ j * q) =
      -(Real.pi * (u.re * ((2 : ℝ) ^ j * q))) := by ring
  have hR : -Real.pi * ((1 / 8 : ℝ) * q) = -(Real.pi * ((1 / 8 : ℝ) * q)) := by ring
  rw [hL, hR]
  exact neg_le_neg hpi

/-- Sharp uniform half-plane bound: on `{u : ℂ | 1/8 ≤ u.re}`,
    `‖f_j(u)‖ ≤ 2^(s/2) * (1 + τ(Y, 1/8))`, independent of `u.im`, `X`, `a`, `b`, and `j`. -/
theorem norm_fStep_le_sharp {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    (j : ℕ) {u : ℂ} (hu : (1 : ℝ) / 8 ≤ u.re) :
    ‖fStep Y X a b j u‖ ≤ (2 : ℝ) ^ ((s : ℝ) / 2) * (1 + thetaTail Y (1 / 8)) := by
  have hu_pos : 0 < u.re := lt_of_lt_of_le (by norm_num) hu
  have hsum := summable_norm_fStep hY X a b j hu_pos
  have h1 : ‖fStep Y X a b j u‖ ≤ thetaReal ((1 / 8 : ℝ) • Y) a := by
    have hnorm : ‖∑' n : Fin s → ℤ,
        thetaHomotopyTerm ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u n‖ ≤
        ∑' n : Fin s → ℤ,
          ‖thetaHomotopyTerm ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u n‖ :=
      norm_tsum_le_tsum_norm hsum
    have hle : (∑' n : Fin s → ℤ,
          ‖thetaHomotopyTerm ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u n‖) ≤
        thetaReal ((1 / 8 : ℝ) • Y) a :=
      hsum.tsum_le_tsum (fun n => thetaHomotopyTerm_norm_le hY X a b j hu n)
        (summable_thetaReal (hY.smul (by norm_num)) a)
    exact hnorm.trans hle
  have h2 : thetaReal ((1 / 8 : ℝ) • Y) a ≤ thetaReal ((1 / 8 : ℝ) • Y) 0 :=
    thetaReal_shift_le_zero (hY.smul (by norm_num)) a
  have h3 : thetaReal ((1 / 8 : ℝ) • Y) 0 ≤
      (2 : ℝ) ^ ((s : ℝ) / 2) * thetaReal ((1 / 4 : ℝ) • Y) 0 := by
    have hM := hY.smul (by norm_num : (0 : ℝ) < 1 / 4)
    have hs := thetaReal_scale_le hM (t0 := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hsm : (1 / 2 : ℝ) • ((1 / 4 : ℝ) • Y) = (1 / 8 : ℝ) • Y := by
      rw [smul_smul]; norm_num
    have hpow : ((1 / 2 : ℝ)) ^ (-(s : ℝ) / 2) = (2 : ℝ) ^ ((s : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hsm, hpow] at hs
    exact hs
  have h4 : thetaReal ((1 / 4 : ℝ) • Y) 0 = 1 + thetaTail Y (1 / 8) := by
    have h := thetaReal_eq_one_add_thetaTail hY (t := (1 / 8 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  rw [h4] at h3
  linarith

/-- Uniform half-plane bound in specification form: on `{u : ℂ | 1/8 ≤ u.re}`,
    `‖f_j(u)‖ ≤ 2^s * (1 + τ(Y, 1/8))`. -/
theorem norm_fStep_le_spec {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    (j : ℕ) {u : ℂ} (hu : (1 : ℝ) / 8 ≤ u.re) :
    ‖fStep Y X a b j u‖ ≤ (2 : ℝ) ^ s * (1 + thetaTail Y (1 / 8)) := by
  have h1 := norm_fStep_le_sharp hY X a b j hu
  have hpow : (2 : ℝ) ^ ((s : ℝ) / 2) ≤ (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast (2 : ℝ) s]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hpos : 0 ≤ 1 + thetaTail Y (1 / 8) := by
    have := thetaReal_pos (hY.smul (by norm_num : (0 : ℝ) < 1 / 4)) 0
    have heq := thetaReal_eq_one_add_thetaTail hY (t := (1 / 8 : ℝ)) (by norm_num)
    norm_num at heq
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right hpow hpos)

/-! ## Exact complex-`u` bilinear duplication re-indexing -/

/-- Bijection between pairs `(n₁, n₂) ∈ ℤ^s × ℤ^s` and parity-split triples
    `((m, k), r) ∈ (ℤ^s × ℤ^s) × {0, 1}^s` with `n₁ = m + k + r`, `n₂ = m - k`. -/
def parityPairEquiv (s : ℕ) :
    ((Fin s → ℤ) × (Fin s → ℤ)) × (Fin s → Fin 2) ≃ (Fin s → ℤ) × (Fin s → ℤ) where
  toFun p :=
    (fun i => p.1.1 i + p.1.2 i + (p.2 i : ℤ),
     fun i => p.1.1 i - p.1.2 i)
  invFun q :=
    ((fun i => (q.1 i + q.2 i) / 2,
      fun i => (q.1 i - q.2 i) / 2),
     fun i => ⟨((q.1 i + q.2 i) % 2).toNat, by
        have hnn : 0 ≤ (q.1 i + q.2 i) % 2 := Int.emod_nonneg _ (by norm_num)
        have hlt : (q.1 i + q.2 i) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
        omega⟩)
  left_inv := by
    rintro ⟨⟨m, k⟩, r⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i
        dsimp only
        have hr : (r i : ℤ) = 0 ∨ (r i : ℤ) = 1 := by
          have := (r i).isLt; omega
        rcases hr with h0 | h1 <;> omega
      · funext i
        dsimp only
        have hr : (r i : ℤ) = 0 ∨ (r i : ℤ) = 1 := by
          have := (r i).isLt; omega
        rcases hr with h0 | h1 <;> omega
    · funext i
      apply Fin.ext
      dsimp only
      have hr : (r i).val = 0 ∨ (r i).val = 1 := by
        have := (r i).isLt; omega
      rcases hr with h0 | h1
      · simp only [h0]
        omega
      · simp only [h1]
        omega
  right_inv := by
    rintro ⟨n1, n2⟩
    apply Prod.ext
    · funext i
      change (n1 i + n2 i) / 2 + (n1 i - n2 i) / 2 +
          (((n1 i + n2 i) % 2).toNat : ℤ) = n1 i
      have hnn : 0 ≤ (n1 i + n2 i) % 2 := Int.emod_nonneg _ (by norm_num)
      rw [Int.toNat_of_nonneg hnn]
      omega
    · funext i
      change (n1 i + n2 i) / 2 - (n1 i - n2 i) / 2 = n2 i
      omega

private lemma parallelogram_quadFormR {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ}
    (hM : M.IsSymm) (x y : Fin s → ℝ) :
    quadFormR M (x + y) + quadFormR M (x - y) =
      2 * quadFormR M x + 2 * quadFormR M y := by
  rw [quadFormR_add hM, quadFormR_sub hM]
  ring

private lemma thetaHomotopyTerm_mul_parity {s : ℕ}
    {Y X : Matrix (Fin s) (Fin s) ℝ} (hY : Y.IsSymm) (hX : X.IsSymm)
    (a a' b b' : Fin s → ℝ) (u : ℂ)
    (m k : Fin s → ℤ) (r : Fin s → Fin 2) :
    let p := parityPairEquiv s ((m, k), r)
    thetaHomotopyTerm Y X a b u p.1 * thetaHomotopyTerm Y X a' b' u p.2 =
      thetaHomotopyTerm ((2 : ℝ) • Y) ((2 : ℝ) • X)
        (fun i => (a i + a' i + (r i : ℝ)) / 2) (fun i => b i + b' i) u m *
      thetaHomotopyTerm ((2 : ℝ) • Y) ((2 : ℝ) • X)
        (fun i => (a i - a' i + (r i : ℝ)) / 2) (fun i => b i - b' i) u k := by
  intro p
  let x : Fin s → ℝ := fun i => (m i : ℝ) + (a i + a' i + (r i : ℝ)) / 2
  let y : Fin s → ℝ := fun i => (k i : ℝ) + (a i - a' i + (r i : ℝ)) / 2
  have hv1 : (fun i => (p.1 i : ℝ) + a i) = x + y := by
    funext i; simp only [p, parityPairEquiv, Equiv.coe_fn_mk, Pi.add_apply, x, y]; push_cast; ring
  have hv2 : (fun i => (p.2 i : ℝ) + a' i) = x - y := by
    funext i; simp only [p, parityPairEquiv, Equiv.coe_fn_mk, Pi.sub_apply, x, y]; push_cast; ring
  have hpY := parallelogram_quadFormR hY x y
  have hpX := parallelogram_quadFormR hX x y
  have hdot : dotR (x + y) b + dotR (x - y) b' =
      dotR x (b + b') + dotR y (b - b') := by
    have hsub : dotR (x - y) b' = dotR x b' - dotR y b' := by
      rw [dotR_comm (x - y) b', dotR_sub_right b' x y, dotR_comm b' x, dotR_comm b' y]
    rw [dotR_add_left, dotR_add_right, dotR_sub_right, hsub]
    ring
  unfold thetaHomotopyTerm
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hv1, hv2, quadFormR_smul_matrix, quadFormR_smul_matrix,
    quadFormR_smul_matrix, quadFormR_smul_matrix]
  push_cast
  have hpcY : ((quadFormR Y (x + y) : ℝ) : ℂ) + ((quadFormR Y (x - y) : ℝ) : ℂ) =
      2 * ((quadFormR Y x : ℝ) : ℂ) + 2 * ((quadFormR Y y : ℝ) : ℂ) := by
    exact_mod_cast hpY
  have hpcX : ((quadFormR X (x + y) : ℝ) : ℂ) + ((quadFormR X (x - y) : ℝ) : ℂ) =
      2 * ((quadFormR X x : ℝ) : ℂ) + 2 * ((quadFormR X y : ℝ) : ℂ) := by
    exact_mod_cast hpX
  have hpcD : ((dotR (x + y) b : ℝ) : ℂ) + ((dotR (x - y) b' : ℝ) : ℂ) =
      ((dotR x (b + b') : ℝ) : ℂ) + ((dotR y (b - b') : ℝ) : ℂ) := by
    exact_mod_cast hdot
  linear_combination (-(Real.pi : ℂ) * u) * hpcY +
    ((Real.pi : ℂ) * Complex.I) * hpcX +
    (2 * (Real.pi : ℂ) * Complex.I) * hpcD

/-- **Exact complex-`u` bilinear duplication identity** (holds for all `u` with `0 < u.re`). -/
theorem thetaHomotopy_mul_duplication {s : ℕ}
    {Y X : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (hX : X.IsSymm)
    (a a' b b' : Fin s → ℝ) {u : ℂ} (hu : 0 < u.re) :
    thetaHomotopy Y X a b u * thetaHomotopy Y X a' b' u =
      ∑ r : Fin s → Fin 2,
        thetaHomotopy ((2 : ℝ) • Y) ((2 : ℝ) • X)
          (fun i => (a i + a' i + (r i : ℝ)) / 2) (fun i => b i + b' i) u *
        thetaHomotopy ((2 : ℝ) • Y) ((2 : ℝ) • X)
          (fun i => (a i - a' i + (r i : ℝ)) / 2) (fun i => b i - b' i) u := by
  have hs1 := summable_norm_thetaHomotopyTerm hY X a b hu
  have hs2 := summable_norm_thetaHomotopyTerm hY X a' b' hu
  have hprod_norm : Summable (fun q : (Fin s → ℤ) × (Fin s → ℤ) =>
      ‖thetaHomotopyTerm Y X a b u q.1 * thetaHomotopyTerm Y X a' b' u q.2‖) := by
    have hmul := Summable.mul_of_nonneg hs1 hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact hmul.congr fun q => (norm_mul _ _).symm
  have hprod : Summable (fun q : (Fin s → ℤ) × (Fin s → ℤ) =>
      thetaHomotopyTerm Y X a b u q.1 * thetaHomotopyTerm Y X a' b' u q.2) :=
    Summable.of_norm hprod_norm
  have hreidx : Summable (fun p : ((Fin s → ℤ) × (Fin s → ℤ)) × (Fin s → Fin 2) =>
      thetaHomotopyTerm Y X a b u (parityPairEquiv s p).1 *
        thetaHomotopyTerm Y X a' b' u (parityPairEquiv s p).2) :=
    hprod.comp_injective (parityPairEquiv s).injective
  have hreidx_swap : Summable (fun p : (Fin s → Fin 2) × ((Fin s → ℤ) × (Fin s → ℤ)) =>
      thetaHomotopyTerm Y X a b u (parityPairEquiv s (p.2, p.1)).1 *
        thetaHomotopyTerm Y X a' b' u (parityPairEquiv s (p.2, p.1)).2) :=
    hreidx.comp_injective (i := fun p : (Fin s → Fin 2) × ((Fin s → ℤ) × (Fin s → ℤ)) =>
        (p.2, p.1))
      (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hslice : ∀ r : Fin s → Fin 2, Summable (fun mk : (Fin s → ℤ) × (Fin s → ℤ) =>
      thetaHomotopyTerm Y X a b u (parityPairEquiv s (mk, r)).1 *
        thetaHomotopyTerm Y X a' b' u (parityPairEquiv s (mk, r)).2) := by
    intro r
    exact hreidx.comp_injective (i := fun mk : (Fin s → ℤ) × (Fin s → ℤ) => (mk, r))
      (fun a b h => congrArg Prod.fst h)
  have hmul_eq : thetaHomotopy Y X a b u * thetaHomotopy Y X a' b' u =
      ∑' q : (Fin s → ℤ) × (Fin s → ℤ),
        thetaHomotopyTerm Y X a b u q.1 * thetaHomotopyTerm Y X a' b' u q.2 := by
    unfold thetaHomotopy
    exact tsum_mul_tsum_of_summable_norm hs1 hs2
  rw [hmul_eq, ← Equiv.tsum_eq (parityPairEquiv s)]
  have hswap := (Equiv.tsum_eq (Equiv.prodComm (Fin s → Fin 2) ((Fin s → ℤ) × (Fin s → ℤ)))
      (fun y : ((Fin s → ℤ) × (Fin s → ℤ)) × (Fin s → Fin 2) =>
        thetaHomotopyTerm Y X a b u (parityPairEquiv s y).1 *
          thetaHomotopyTerm Y X a' b' u (parityPairEquiv s y).2)).symm
  have hswap' : (∑' y : ((Fin s → ℤ) × (Fin s → ℤ)) × (Fin s → Fin 2),
        thetaHomotopyTerm Y X a b u (parityPairEquiv s y).1 *
          thetaHomotopyTerm Y X a' b' u (parityPairEquiv s y).2) =
      ∑' p : (Fin s → Fin 2) × ((Fin s → ℤ) × (Fin s → ℤ)),
        thetaHomotopyTerm Y X a b u (parityPairEquiv s (p.2, p.1)).1 *
          thetaHomotopyTerm Y X a' b' u (parityPairEquiv s (p.2, p.1)).2 := by
    rw [hswap]
    exact tsum_congr fun p => rfl
  rw [hswap', Summable.tsum_prod' hreidx_swap hslice]
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hterm : ∀ mk : (Fin s → ℤ) × (Fin s → ℤ),
      thetaHomotopyTerm Y X a b u (parityPairEquiv s (mk, r)).1 *
        thetaHomotopyTerm Y X a' b' u (parityPairEquiv s (mk, r)).2 =
      thetaHomotopyTerm ((2 : ℝ) • Y) ((2 : ℝ) • X)
        (fun i => (a i + a' i + (r i : ℝ)) / 2) (fun i => b i + b' i) u mk.1 *
      thetaHomotopyTerm ((2 : ℝ) • Y) ((2 : ℝ) • X)
        (fun i => (a i - a' i + (r i : ℝ)) / 2) (fun i => b i - b' i) u mk.2 :=
    fun mk => thetaHomotopyTerm_mul_parity hY.isHermitian hX a a' b b' u mk.1 mk.2 r
  rw [show (∑' mk : (Fin s → ℤ) × (Fin s → ℤ),
      thetaHomotopyTerm Y X a b u (parityPairEquiv s (mk, r)).1 *
        thetaHomotopyTerm Y X a' b' u (parityPairEquiv s (mk, r)).2) =
      ∑' mk : (Fin s → ℤ) × (Fin s → ℤ),
        thetaHomotopyTerm ((2 : ℝ) • Y) ((2 : ℝ) • X)
          (fun i => (a i + a' i + (r i : ℝ)) / 2) (fun i => b i + b' i) u mk.1 *
        thetaHomotopyTerm ((2 : ℝ) • Y) ((2 : ℝ) • X)
          (fun i => (a i - a' i + (r i : ℝ)) / 2) (fun i => b i - b' i) u mk.2
    from tsum_congr hterm]
  exact (tsum_mul_tsum_of_summable_norm
    (summable_norm_thetaHomotopyTerm (hY.smul (by norm_num : (0 : ℝ) < 2)) ((2 : ℝ) • X)
      (fun i => (a i + a' i + (r i : ℝ)) / 2) (fun i => b i + b' i) hu)
    (summable_norm_thetaHomotopyTerm (hY.smul (by norm_num : (0 : ℝ) < 2)) ((2 : ℝ) • X)
      (fun i => (a i - a' i + (r i : ℝ)) / 2) (fun i => b i - b' i) hu)).symm

/-- **Squared duplication specialization** for `Φ_j(u) = f_j(u)^2` at arbitrary complex `u`. -/
theorem fStep_sq_duplication {s : ℕ}
    {Y X : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (hX : X.IsSymm)
    (a b : Fin s → ℝ) (j : ℕ) {u : ℂ} (hu : 0 < u.re) :
    (fStep Y X a b j u) ^ 2 =
      ∑ r : Fin s → Fin 2,
        fStep Y X (fun i => a i + (r i : ℝ) / 2) (fun i => 2 * b i) (j + 1) u *
        fStep Y X (fun i => (r i : ℝ) / 2) 0 (j + 1) u := by
  have h := thetaHomotopy_mul_duplication
    (hY.smul (by positivity : (0 : ℝ) < (2 : ℝ) ^ j))
    (hX.smul ((2 : ℝ) ^ j)) a a b b hu
  have h2Y : (2 : ℝ) • ((2 : ℝ) ^ j • Y) = (2 : ℝ) ^ (j + 1) • Y := by
    rw [smul_smul, pow_succ']
  have h2X : (2 : ℝ) • ((2 : ℝ) ^ j • X) = (2 : ℝ) ^ (j + 1) • X := by
    rw [smul_smul, pow_succ']
  rw [pow_two]
  unfold fStep
  rw [h, h2Y, h2X]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1a : (fun i => (a i + a i + (r i : ℝ)) / 2) =
      (fun i => a i + (r i : ℝ) / 2) := by funext i; ring
  have h1b : (fun i => b i + b i) = (fun i => 2 * b i) := by funext i; ring
  have h2a : (fun i => (a i - a i + (r i : ℝ)) / 2) =
      (fun i => (r i : ℝ) / 2) := by funext i; ring
  have h2b : (fun i => b i - b i) = (0 : Fin s → ℝ) := by funext i; simp
  rw [h1a, h1b, h2a, h2b]

/-- Exact relation between `f_j(2)` and `f_{j+1}(1)` when `X = 0`. -/
theorem fStep_two_eq_next_one_of_X_zero {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ) (j : ℕ) :
    fStep Y 0 a b j 2 = fStep Y 0 a b (j + 1) 1 := by
  unfold fStep thetaHomotopy thetaHomotopyTerm
  refine tsum_congr fun n => ?_
  refine congrArg Complex.exp ?_
  simp only [quadFormR_smul_matrix, smul_zero]
  have hpow : ((2 : ℝ) ^ (j + 1)) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
  rw [hpow]
  push_cast
  ring

/-- General relation between `f_j(2)` and the next-scale homotopy at `u = 1`. -/
theorem fStep_two_eq_scaled_one {s : ℕ}
    (Y X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ) (j : ℕ) :
    fStep Y X a b j 2 =
      thetaHomotopy ((2 : ℝ) ^ (j + 1) • Y) ((2 : ℝ) ^ j • X) a b 1 := by
  unfold fStep thetaHomotopy thetaHomotopyTerm
  refine tsum_congr fun n => ?_
  refine congrArg Complex.exp ?_
  simp only [quadFormR_smul_matrix, pow_succ']
  push_cast
  ring

/-! ## Real-step `b₀` directional and partial derivative jets (orders 1..4) -/

/-- Order-`m` directional `b`-derivative jet summand along `v : Fin s → ℝ`. -/
def thetaJetDirTerm {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b v : Fin s → ℝ) (u : ℂ) (m : ℕ) (n : Fin s → ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * ((dotR (fun i => (n i : ℝ) + a i) v : ℝ) : ℂ)) ^ m *
    thetaHomotopyTerm Y X a b u n

/-- Order-`m` directional `b`-derivative jet series along `v : Fin s → ℝ`. -/
def thetaJetDir {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b v : Fin s → ℝ) (u : ℂ) (m : ℕ) : ℂ :=
  ∑' n : Fin s → ℤ, thetaJetDirTerm Y X a b v u m n

/-- Mixed partial `b`-derivative jet along a list of directions `vs`. -/
def thetaJetPartialTerm {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin s → ℝ) (u : ℂ) (vs : List (Fin s → ℝ)) (n : Fin s → ℤ) : ℂ :=
  (vs.map fun v => 2 * (Real.pi : ℂ) * Complex.I *
      ((dotR (fun i => (n i : ℝ) + a i) v : ℝ) : ℂ)).prod *
    thetaHomotopyTerm Y X a b u n

/-- Mixed partial `b`-derivative jet series along `vs`. -/
def thetaJetPartial {s : ℕ} (Y X : Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin s → ℝ) (u : ℂ) (vs : List (Fin s → ℝ)) : ℂ :=
  ∑' n : Fin s → ℤ, thetaJetPartialTerm Y X a b u vs n

private lemma abs_dotR_le_sqrt_mul {s : ℕ} (x v : Fin s → ℝ) :
    |dotR x v| ≤ Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (v i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s)) x v
  have h1 : (dotR x v) ^ 2 ≤ (∑ i, (x i) ^ 2) * (∑ i, (v i) ^ 2) := hcs
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  exact h2

/-- Elementary polynomial-vs-Gaussian domination: for `c > 0`, `r ≥ 0`, `m : ℕ`,
    `r^m * exp(-2 c r^2) ≤ (m! / c^(m/2)) * ...` — here the clean uniform bound
    `(√c * r)^m * exp(-c * r^2) ≤ (Nat.factorial m : ℝ)`. -/
private lemma sqrt_mul_pow_le_factorial_mul_exp {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (m : ℕ) :
    (Real.sqrt c * r) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (c * r ^ 2 + 1) := by
  set x : ℝ := Real.sqrt c * r
  have hx : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) hr
  have hx2 : x ^ 2 = c * r ^ 2 := by
    simp only [x, mul_pow, Real.sq_sqrt hc]
  have h1 : x ^ m ≤ (Nat.factorial m : ℝ) * Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx m
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rwa [div_le_iff₀ hfac_pos, mul_comm] at this
  have h2 : x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
  calc x ^ m ≤ (Nat.factorial m : ℝ) * Real.exp x := h1
    _ ≤ (Nat.factorial m : ℝ) * Real.exp (x ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (Nat.cast_nonneg _)
    _ = (Nat.factorial m : ℝ) * Real.exp (c * r ^ 2 + 1) := by rw [hx2]

/-- Even tighter even-order domination: `(c * r^2)^k ≤ k! * exp(c * r^2)`. -/
lemma pow_sq_mul_exp_neg_le {c r2 : ℝ} (hc : 0 < c) (hr2 : 0 ≤ r2) (k : ℕ) :
    r2 ^ k * Real.exp (-2 * c * r2) ≤
      (Nat.factorial k : ℝ) / c ^ k * Real.exp (-c * r2) := by
  have h := Real.pow_div_factorial_le_exp (c * r2) (mul_nonneg hc.le hr2) k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (c * r2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (c * r2) := by
    have h' := (div_le_iff₀ hfac_pos).mp h
    rwa [mul_comm (Real.exp (c * r2))] at h'
  have h2 : r2 ^ k ≤ (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * r2) := by
    have hcp : 0 < c ^ k := pow_pos hc k
    rw [mul_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hcp, mul_comm (r2 ^ k) (c ^ k)]
    exact h1
  calc r2 ^ k * Real.exp (-2 * c * r2)
      ≤ ((Nat.factorial k : ℝ) / c ^ k * Real.exp (c * r2)) * Real.exp (-2 * c * r2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) / c ^ k * (Real.exp (c * r2) * Real.exp (-2 * c * r2)) := by ring
    _ = (Nat.factorial k : ℝ) / c ^ k * Real.exp (-c * r2) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma norm_factor_le {s : ℕ} (x v : Fin s → ℝ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)‖ ≤
      2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2) * Real.sqrt (∑ i, (x i) ^ 2) := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hcs := abs_dotR_le_sqrt_mul x v
  nlinarith [Real.pi_pos]

private lemma norm_thetaJetDirTerm_le_dom {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    {μ : ℝ} (hY : HasMinEigGe Y μ) (hμ : 0 < μ)
    (X : Matrix (Fin s) (Fin s) ℝ) (a b v : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) (m : ℕ) (n : Fin s → ℤ) :
    let c := Real.pi * (u.re / 2) * μ
    let vnorm := Real.sqrt (∑ i, (v i) ^ 2)
    ‖thetaJetDirTerm Y X a b v u m n‖ ≤
      (2 * Real.pi * vnorm / Real.sqrt c) ^ m * (Nat.factorial m : ℝ) * Real.exp 1 *
        Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2) := by
  intro c vnorm
  have hc_pos : 0 < c := by positivity
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  set x : Fin s → ℝ := fun i => (n i : ℝ) + a i
  set r : ℝ := Real.sqrt (∑ i, (x i) ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hterm_le : Real.exp (-Real.pi * u.re * quadFormR Y x) ≤ Real.exp (-2 * c * r ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hq := hY.2 x
    have hmul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ Real.pi * u.re)
    simp only [c]
    linarith
  have hdom := sqrt_mul_pow_le_factorial_mul_exp hc_pos.le hr_nn m
  have hr2 : r ^ 2 = ∑ i, (x i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold thetaJetDirTerm
  rw [norm_mul, norm_pow, norm_thetaHomotopyTerm]
  have hf := norm_factor_le x v
  calc
    ‖2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)‖ ^ m *
        Real.exp (-Real.pi * u.re * quadFormR Y x)
        ≤ (2 * Real.pi * vnorm * r) ^ m * Real.exp (-2 * c * r ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf m) hterm_le
            (Real.exp_pos _).le (by positivity)
    _ = (2 * Real.pi * vnorm / Real.sqrt c) ^ m * (Real.sqrt c * r) ^ m *
          Real.exp (-2 * c * r ^ 2) := by
        rw [← mul_pow]; congr 2; field_simp [hsqrt_pos.ne']
    _ ≤ (2 * Real.pi * vnorm / Real.sqrt c) ^ m *
          ((Nat.factorial m : ℝ) * Real.exp (c * r ^ 2 + 1)) *
          Real.exp (-2 * c * r ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdom (by positivity)) (Real.exp_pos _).le
    _ = (2 * Real.pi * vnorm / Real.sqrt c) ^ m * (Nat.factorial m : ℝ) * Real.exp 1 *
          (Real.exp (c * r ^ 2) * Real.exp (-2 * c * r ^ 2)) := by
        rw [Real.exp_add]; ring
    _ = (2 * Real.pi * vnorm / Real.sqrt c) ^ m * (Nat.factorial m : ℝ) * Real.exp 1 *
          Real.exp (-c * ∑ i, (x i) ^ 2) := by
        rw [← Real.exp_add, ← hr2]; congr 2; ring

/-- Unconditional absolute convergence of all order-`m` directional `b`-derivative jets. -/
theorem summable_norm_thetaJetDir {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b v : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) (m : ℕ) :
    Summable (fun n : Fin s → ℤ => ‖thetaJetDirTerm Y X a b v u m n‖) := by
  obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
  set c := Real.pi * (u.re / 2) * μ
  have hc_pos : 0 < c := by positivity
  have hgauss := summable_gaussian_fin (s := s) (μ := (u.re / 2) * μ) (by positivity) a
  have hdom : Summable (fun n : Fin s → ℤ =>
      (2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2) / Real.sqrt c) ^ m *
        (Nat.factorial m : ℝ) * Real.exp 1 *
        Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2)) :=
    (hgauss.congr fun n => by apply congrArg Real.exp; simp only [c]; ring).mul_left _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_thetaJetDirTerm_le_dom hMe hμ X a b v hu m n) hdom

/-- Explicit norm bound on the order-`m` directional `b`-derivative jet (covers orders 1..4). -/
theorem norm_thetaJetDir_le {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hY : HasMinEigGe Y μ) (hμ : 0 < μ)
    (X : Matrix (Fin s) (Fin s) ℝ) (a b v : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) (m : ℕ) :
    let c := Real.pi * (u.re / 2) * μ
    let vnorm := Real.sqrt (∑ i, (v i) ^ 2)
    ‖thetaJetDir Y X a b v u m‖ ≤
      (2 * Real.pi * vnorm / Real.sqrt c) ^ m * (Nat.factorial m : ℝ) * Real.exp 1 *
        ∑' n : Fin s → ℤ, Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2) := by
  intro c vnorm
  have hPd : Y.PosDef := posDef_of_hasMinEigGe hY hμ
  have hsum := summable_norm_thetaJetDir hPd X a b v hu m
  have hgauss := summable_gaussian_fin (s := s) (μ := (u.re / 2) * μ) (by positivity) a
  have hdom : Summable (fun n : Fin s → ℤ =>
      (2 * Real.pi * vnorm / Real.sqrt c) ^ m * (Nat.factorial m : ℝ) * Real.exp 1 *
        Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2)) :=
    (hgauss.congr fun n => by apply congrArg Real.exp; simp only [c]; ring).mul_left _
  calc ‖thetaJetDir Y X a b v u m‖
      ≤ ∑' n : Fin s → ℤ, ‖thetaJetDirTerm Y X a b v u m n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : Fin s → ℤ,
          (2 * Real.pi * vnorm / Real.sqrt c) ^ m * (Nat.factorial m : ℝ) * Real.exp 1 *
            Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2) :=
        hsum.tsum_le_tsum (fun n => norm_thetaJetDirTerm_le_dom hY hμ X a b v hu m n) hdom
    _ = _ := tsum_mul_left

/-- Termwise directional differentiation along `t ↦ b + t • v` for any jet order `m : ℕ`. -/
theorem hasDerivAt_thetaJetDir_b {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b v : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) (m : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => thetaJetDir Y X a (b + t • v) v u m)
      (thetaJetDir Y X a (b + t₀ • v) v u (m + 1)) t₀ := by
  obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
  set c := Real.pi * (u.re / 2) * μ
  have hgauss := summable_gaussian_fin (s := s) (μ := (u.re / 2) * μ) (by positivity) a
  have hdom : Summable (fun n : Fin s → ℤ =>
      (2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2) / Real.sqrt c) ^ (m + 1) *
        (Nat.factorial (m + 1) : ℝ) * Real.exp 1 *
        Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2)) :=
    (hgauss.congr fun n => by apply congrArg Real.exp; simp only [c]; ring).mul_left _
  have hterm_deriv : ∀ n : Fin s → ℤ, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => thetaJetDirTerm Y X a (b + τ • v) v u m n)
        (thetaJetDirTerm Y X a (b + t • v) v u (m + 1) n) t := by
    intro n t
    unfold thetaJetDirTerm thetaHomotopyTerm
    dsimp only
    set x : Fin s → ℝ := fun i => (n i : ℝ) + a i
    set α : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)
    set β : ℂ := -(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
        (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((dotR x b : ℝ) : ℂ)
    have hdot : ∀ τ : ℝ, dotR x (b + τ • v) = dotR x b + τ * dotR x v := by
      intro τ; rw [dotR_add_right, dotR_smul_right]
    have harg : ∀ τ : ℝ, -(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
          (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((dotR x (b + τ • v) : ℝ) : ℂ) =
        α * (τ : ℂ) + β := by
      intro τ
      rw [hdot τ]
      simp only [α, β]
      push_cast
      ring
    have hfun : (fun τ : ℝ => α ^ m * Complex.exp (-(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
          (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((dotR x (b + τ • v) : ℝ) : ℂ))) =
        fun τ : ℝ => α ^ m * Complex.exp (α * (τ : ℂ) + β) := by
      funext τ
      exact congrArg (fun z => α ^ m * Complex.exp z) (harg τ)
    have hderiv : α ^ (m + 1) * Complex.exp (-(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
          (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((dotR x (b + t • v) : ℝ) : ℂ)) =
        α ^ m * (Complex.exp (α * (t : ℂ) + β) * α) := by
      rw [harg t, pow_succ']
      ring
    have hlin : HasDerivAt (fun τ : ℝ => α * (τ : ℂ) + β) α t := by
      have hid : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.const_mul α).add_const β
    have hexp := hlin.cexp.const_mul (α ^ m)
    rw [hfun, hderiv]
    exact hexp
  have h0_sum : Summable (fun n : Fin s → ℤ => thetaJetDirTerm Y X a (b + t₀ • v) v u m n) :=
    Summable.of_norm (summable_norm_thetaJetDir hY X a (b + t₀ • v) v hu m)
  have hmain := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : Fin s → ℤ) (t : ℝ) => thetaJetDirTerm Y X a (b + t • v) v u m n)
    (g' := fun (n : Fin s → ℤ) (t : ℝ) => thetaJetDirTerm Y X a (b + t • v) v u (m + 1) n)
    hdom isOpen_univ isPreconnected_univ
    (fun n t _ => hterm_deriv n t)
    (fun n t _ => norm_thetaJetDirTerm_le_dom hMe hμ X a (b + t • v) v hu (m + 1) n)
    (Set.mem_univ t₀) h0_sum (Set.mem_univ t₀)
  simpa only [thetaJetDir] using hmain

/-- Exact order-1 through order-4 directional jet theorems for `fStep`. -/
theorem fStep_b_jets_1_to_4 {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b v : Fin s → ℝ)
    (j : ℕ) {u : ℂ} (hu : 0 < u.re) (t₀ : ℝ) :
    let Yj := (2 : ℝ) ^ j • Y
    let Xj := (2 : ℝ) ^ j • X
    HasDerivAt (fun t => fStep Y X a (b + t • v) j u) (thetaJetDir Yj Xj a (b + t₀ • v) v u 1) t₀ ∧
    HasDerivAt (fun t => thetaJetDir Yj Xj a (b + t • v) v u 1) (thetaJetDir Yj Xj a (b + t₀ • v) v u 2) t₀ ∧
    HasDerivAt (fun t => thetaJetDir Yj Xj a (b + t • v) v u 2) (thetaJetDir Yj Xj a (b + t₀ • v) v u 3) t₀ ∧
    HasDerivAt (fun t => thetaJetDir Yj Xj a (b + t • v) v u 3) (thetaJetDir Yj Xj a (b + t₀ • v) v u 4) t₀ := by
  have hYj : ((2 : ℝ) ^ j • Y).PosDef := hY.smul (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hasDerivAt_thetaJetDir_b hYj ((2 : ℝ) ^ j • X) a b v hu 0 t₀
    simpa [thetaJetDir, thetaJetDirTerm, fStep, thetaHomotopy] using h
  · exact hasDerivAt_thetaJetDir_b hYj ((2 : ℝ) ^ j • X) a b v hu 1 t₀
  · exact hasDerivAt_thetaJetDir_b hYj ((2 : ℝ) ^ j • X) a b v hu 2 t₀
  · exact hasDerivAt_thetaJetDir_b hYj ((2 : ℝ) ^ j • X) a b v hu 3 t₀

/-- Unconditional absolute convergence of mixed partial `b`-derivative jets of any order. -/
theorem summable_norm_thetaJetPartial {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) (vs : List (Fin s → ℝ)) :
    Summable (fun n : Fin s → ℤ => ‖thetaJetPartialTerm Y X a b u vs n‖) := by
  obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
  set c := Real.pi * (u.re / 2) * μ
  have hc_pos : 0 < c := by positivity
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  set m := vs.length
  set Pnorm := (vs.map fun v => 2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2)).prod
  have hPnorm_nn : 0 ≤ Pnorm :=
    List.prod_nonneg fun z hz => by
      rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; positivity
  have hgauss := summable_gaussian_fin (s := s) (μ := (u.re / 2) * μ) (by positivity) a
  have hdom : Summable (fun n : Fin s → ℤ =>
      (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
        Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2)) :=
    (hgauss.congr fun n => by apply congrArg Real.exp; simp only [c]; ring).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
  set x : Fin s → ℝ := fun i => (n i : ℝ) + a i
  set r : ℝ := Real.sqrt (∑ i, (x i) ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hprod_le : ∀ ws : List (Fin s → ℝ),
      ‖(ws.map fun v => 2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)).prod‖ ≤
        (ws.map fun v => 2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2)).prod * r ^ ws.length := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have hw := norm_factor_le x w
        have hpow : r ^ (ws.length + 1) = r * r ^ ws.length := pow_succ' r ws.length
        rw [norm_mul, hpow]
        calc ‖2 * (Real.pi : ℂ) * Complex.I * ((dotR x w : ℝ) : ℂ)‖ *
              ‖(ws.map fun v => 2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)).prod‖
            ≤ (2 * Real.pi * Real.sqrt (∑ i, (w i) ^ 2) * r) *
              ((ws.map fun v => 2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2)).prod * r ^ ws.length) :=
              mul_le_mul hw ih (norm_nonneg _) (by positivity)
          _ = (2 * Real.pi * Real.sqrt (∑ i, (w i) ^ 2) *
              (ws.map fun v => 2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2)).prod) * (r * r ^ ws.length) := by
              ring
  have hterm_le : Real.exp (-Real.pi * u.re * quadFormR Y x) ≤ Real.exp (-2 * c * r ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left (hMe.2 x) (by positivity : 0 ≤ Real.pi * u.re)
    simp only [c]; linarith
  have hpow := sqrt_mul_pow_le_factorial_mul_exp (r := r) hc_pos.le (by positivity) m
  have hr2 : r ^ 2 = ∑ i, (x i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold thetaJetPartialTerm
  rw [norm_mul, norm_thetaHomotopyTerm]
  have hp := hprod_le vs
  calc _ ≤ (Pnorm * r ^ m) * Real.exp (-2 * c * r ^ 2) :=
        mul_le_mul hp hterm_le (Real.exp_pos _).le (mul_nonneg hPnorm_nn (pow_nonneg hr_nn m))
    _ = (Pnorm / (Real.sqrt c) ^ m) * (Real.sqrt c * r) ^ m * Real.exp (-2 * c * r ^ 2) := by
        rw [mul_pow]; field_simp [pow_ne_zero m hsqrt_pos.ne']
    _ ≤ (Pnorm / (Real.sqrt c) ^ m) * ((Nat.factorial m : ℝ) * Real.exp (c * r ^ 2 + 1)) *
          Real.exp (-2 * c * r ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (div_nonneg (List.prod_nonneg fun z hz => by
            rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; positivity) (by positivity)))
          (Real.exp_pos _).le
    _ = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
          Real.exp (-c * ∑ i, (x i) ^ 2) := by
        rw [Real.exp_add]
        have hexp : Real.exp (c * r ^ 2) * Real.exp (-2 * c * r ^ 2) = Real.exp (-c * r ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (Pnorm / (Real.sqrt c) ^ m) * ((Nat.factorial m : ℝ) * (Real.exp (c * r ^ 2) * Real.exp 1)) *
              Real.exp (-2 * c * r ^ 2)
            = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
              (Real.exp (c * r ^ 2) * Real.exp (-2 * c * r ^ 2)) := by ring
          _ = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
              Real.exp (-c * r ^ 2) := by rw [hexp]
          _ = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
              Real.exp (-c * ∑ i, (x i) ^ 2) := by rw [hr2]

/-- Termwise mixed partial differentiation of `thetaJetPartial` along any new direction `w`. -/
theorem hasDerivAt_thetaJetPartial_b {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b w : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) (vs : List (Fin s → ℝ)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => thetaJetPartial Y X a (b + t • w) u vs)
      (thetaJetPartial Y X a (b + t₀ • w) u (w :: vs)) t₀ := by
  obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
  set c := Real.pi * (u.re / 2) * μ
  have hc_pos : 0 < c := by positivity
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  set m := (w :: vs).length
  set Pnorm := ((w :: vs).map fun v => 2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2)).prod
  have hPnorm_nn : 0 ≤ Pnorm :=
    List.prod_nonneg fun z hz => by
      rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; positivity
  have hgauss := summable_gaussian_fin (s := s) (μ := (u.re / 2) * μ) (by positivity) a
  have hdom : Summable (fun n : Fin s → ℤ =>
      (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
        Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2)) :=
    (hgauss.congr fun n => by apply congrArg Real.exp; simp only [c]; ring).mul_left _
  have hbound : ∀ n : Fin s → ℤ, ∀ t : ℝ,
      ‖thetaJetPartialTerm Y X a (b + t • w) u (w :: vs) n‖ ≤
        (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
          Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2) := by
    intro n t
    set x : Fin s → ℝ := fun i => (n i : ℝ) + a i
    set r : ℝ := Real.sqrt (∑ i, (x i) ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hprod_le : ∀ ws : List (Fin s → ℝ),
        ‖(ws.map fun v => 2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)).prod‖ ≤
          (ws.map fun v => 2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2)).prod * r ^ ws.length := by
      intro ws
      induction ws with
      | nil => simp
      | cons v ws ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          have hpow : r ^ (ws.length + 1) = r * r ^ ws.length := pow_succ' r ws.length
          rw [norm_mul, hpow]
          calc ‖2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)‖ *
                ‖(ws.map fun z => 2 * (Real.pi : ℂ) * Complex.I * ((dotR x z : ℝ) : ℂ)).prod‖
              ≤ (2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2) * r) *
                ((ws.map fun z => 2 * Real.pi * Real.sqrt (∑ i, (z i) ^ 2)).prod * r ^ ws.length) :=
                mul_le_mul (norm_factor_le x v) ih (norm_nonneg _) (by positivity)
            _ = (2 * Real.pi * Real.sqrt (∑ i, (v i) ^ 2) *
                (ws.map fun z => 2 * Real.pi * Real.sqrt (∑ i, (z i) ^ 2)).prod) * (r * r ^ ws.length) := by
                ring
    have hterm_le : Real.exp (-Real.pi * u.re * quadFormR Y x) ≤ Real.exp (-2 * c * r ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hmul := mul_le_mul_of_nonneg_left (hMe.2 x) (by positivity : 0 ≤ Real.pi * u.re)
      simp only [c]; linarith
    have hpow := sqrt_mul_pow_le_factorial_mul_exp (r := r) hc_pos.le (by positivity) m
    have hr2 : r ^ 2 = ∑ i, (x i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold thetaJetPartialTerm
    rw [norm_mul, norm_thetaHomotopyTerm]
    calc _ ≤ (Pnorm * r ^ m) * Real.exp (-2 * c * r ^ 2) :=
          mul_le_mul (hprod_le (w :: vs)) hterm_le (Real.exp_pos _).le
            (mul_nonneg hPnorm_nn (pow_nonneg hr_nn m))
      _ = (Pnorm / (Real.sqrt c) ^ m) * (Real.sqrt c * r) ^ m * Real.exp (-2 * c * r ^ 2) := by
          rw [mul_pow]; field_simp [pow_ne_zero m hsqrt_pos.ne']
      _ ≤ (Pnorm / (Real.sqrt c) ^ m) * ((Nat.factorial m : ℝ) * Real.exp (c * r ^ 2 + 1)) *
            Real.exp (-2 * c * r ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (div_nonneg (List.prod_nonneg fun z hz => by
              rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; positivity) (by positivity)))
            (Real.exp_pos _).le
      _ = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
            Real.exp (-c * ∑ i, (x i) ^ 2) := by
          rw [Real.exp_add]
          have hexp : Real.exp (c * r ^ 2) * Real.exp (-2 * c * r ^ 2) = Real.exp (-c * r ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (Pnorm / (Real.sqrt c) ^ m) * ((Nat.factorial m : ℝ) * (Real.exp (c * r ^ 2) * Real.exp 1)) *
                Real.exp (-2 * c * r ^ 2)
              = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
                (Real.exp (c * r ^ 2) * Real.exp (-2 * c * r ^ 2)) := by ring
            _ = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
                Real.exp (-c * r ^ 2) := by rw [hexp]
            _ = (Pnorm / (Real.sqrt c) ^ m) * (Nat.factorial m : ℝ) * Real.exp 1 *
                Real.exp (-c * ∑ i, (x i) ^ 2) := by rw [hr2]
  have hterm_deriv : ∀ n : Fin s → ℤ, ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => thetaJetPartialTerm Y X a (b + τ • w) u vs n)
        (thetaJetPartialTerm Y X a (b + t • w) u (w :: vs) n) t := by
    intro n t
    unfold thetaJetPartialTerm thetaHomotopyTerm
    dsimp only
    set x : Fin s → ℝ := fun i => (n i : ℝ) + a i
    set P : ℂ := (vs.map fun v => 2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)).prod
    set α : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((dotR x w : ℝ) : ℂ)
    set β : ℂ := -(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
        (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((dotR x b : ℝ) : ℂ)
    have hdot : ∀ τ : ℝ, dotR x (b + τ • w) = dotR x b + τ * dotR x w := fun τ => by
      rw [dotR_add_right, dotR_smul_right]
    have harg : ∀ τ : ℝ, -(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
          (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((dotR x (b + τ • w) : ℝ) : ℂ) =
        α * (τ : ℂ) + β := by
      intro τ
      rw [hdot τ]
      simp only [α, β]
      push_cast
      ring
    have hfun : (fun τ : ℝ => P * Complex.exp (-(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
          (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((dotR x (b + τ • w) : ℝ) : ℂ))) =
        fun τ : ℝ => P * Complex.exp (α * (τ : ℂ) + β) := by
      funext τ
      exact congrArg (fun z => P * Complex.exp z) (harg τ)
    have hcons : ((w :: vs).map fun v => 2 * (Real.pi : ℂ) * Complex.I * ((dotR x v : ℝ) : ℂ)).prod =
        α * P := by
      simp only [List.map_cons, List.prod_cons]
      rfl
    have hderiv : α * P * Complex.exp (-(Real.pi : ℂ) * u * ((quadFormR Y x : ℝ) : ℂ) +
          (Real.pi : ℂ) * Complex.I * ((quadFormR X x : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((dotR x (b + t • w) : ℝ) : ℂ)) =
        P * (Complex.exp (α * (t : ℂ) + β) * α) := by
      rw [harg t]
      ring
    have hlin : HasDerivAt (fun τ : ℝ => α * (τ : ℂ) + β) α t := by
      have hid : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.const_mul α).add_const β
    have hexp := hlin.cexp.const_mul P
    rw [hfun, hcons, hderiv]
    exact hexp
  have h0_sum : Summable (fun n : Fin s → ℤ => thetaJetPartialTerm Y X a (b + t₀ • w) u vs n) :=
    Summable.of_norm (summable_norm_thetaJetPartial hY X a (b + t₀ • w) hu vs)
  have hmain := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : Fin s → ℤ) (t : ℝ) => thetaJetPartialTerm Y X a (b + t • w) u vs n)
    (g' := fun (n : Fin s → ℤ) (t : ℝ) => thetaJetPartialTerm Y X a (b + t • w) u (w :: vs) n)
    hdom isOpen_univ isPreconnected_univ
    (fun n t _ => hterm_deriv n t)
    (fun n t _ => hbound n t)
    (Set.mem_univ t₀) h0_sum (Set.mem_univ t₀)
  simpa only [thetaJetPartial] using hmain

/-- **Exact Siegel heat equation** for the Gaussian-sum homotopy on `{u : ℂ | 0 < u.re}`:
    `∂_u f(u) = (1 / (4π)) ∑_{k, l} Y_{k, l} ∂_{b_k} ∂_{b_l} f(u)`. -/
theorem thetaHomotopy_heat_equation {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ)
    {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (thetaHomotopy Y X a b)
      ((1 / (4 * (Real.pi : ℂ))) *
        ∑ k : Fin s, ∑ l : Fin s,
          (Y k l : ℂ) * thetaJetPartial Y X a b u [Pi.single k 1, Pi.single l 1]) u := by
  obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
  set δ := u.re / 2
  have hδ : 0 < δ := by positivity
  set c := Real.pi * (δ / 2) * μ
  have hc_pos : 0 < c := by positivity
  have hopen : IsOpen {z : ℂ | δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | δ < z.re} :=
    (convex_halfSpace_re_gt δ).isPreconnected
  have hmem : u ∈ {z : ℂ | δ < z.re} := by show u.re / 2 < u.re; linarith
  have hgauss := summable_gaussian_fin (s := s) (μ := (δ / 2) * μ) (by positivity) a
  have hdom : Summable (fun n : Fin s → ℤ =>
      (Real.pi * (1 / (Real.pi * (δ / 2)))) * Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2)) :=
    (hgauss.congr fun n => by apply congrArg Real.exp; simp only [c]; ring).mul_left _
  have hderiv_bound : ∀ n : Fin s → ℤ, ∀ z : ℂ, z ∈ {w : ℂ | δ < w.re} →
      ‖(-(Real.pi : ℂ) * ((quadFormR Y (fun i => (n i : ℝ) + a i) : ℝ) : ℂ)) *
          thetaHomotopyTerm Y X a b z n‖ ≤
        (Real.pi * (1 / (Real.pi * (δ / 2)))) *
          Real.exp (-c * ∑ i, ((n i : ℝ) + a i) ^ 2) := by
    intro n z hz
    set x : Fin s → ℝ := fun i => (n i : ℝ) + a i
    set q := quadFormR Y x
    have hq_nn : 0 ≤ q := quadFormR_nonneg hMe hμ.le x
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hq_nn, norm_thetaHomotopyTerm]
    set d := Real.pi * (δ / 2)
    have hd_pos : 0 < d := by positivity
    have hz' : δ < z.re := hz
    have hq_exp : q * Real.exp (-2 * d * q) ≤ (1 / d) * Real.exp (-d * q) := by
      have h := pow_sq_mul_exp_neg_le hd_pos hq_nn 1
      simpa using h
    have hexp_z : Real.exp (-Real.pi * z.re * q) ≤ Real.exp (-2 * d * q) := by
      refine Real.exp_le_exp.mpr ?_
      have h : Real.pi * δ * q ≤ Real.pi * z.re * q := by
        calc Real.pi * δ * q = Real.pi * q * δ := by ring
          _ ≤ Real.pi * q * z.re := mul_le_mul_of_nonneg_left (le_of_lt hz')
              (mul_nonneg Real.pi_pos.le hq_nn)
          _ = Real.pi * z.re * q := by ring
      simp only [d]
      nlinarith [h]
    have hexp_q : Real.exp (-d * q) ≤ Real.exp (-c * ∑ i, (x i) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left (hMe.2 x) hd_pos.le
      simp only [c, d] at *; linarith
    calc Real.pi * q * Real.exp (-Real.pi * z.re * q)
        ≤ Real.pi * (q * Real.exp (-2 * d * q)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_z hq_nn) Real.pi_pos.le
      _ ≤ Real.pi * ((1 / d) * Real.exp (-d * q)) :=
          mul_le_mul_of_nonneg_left hq_exp Real.pi_pos.le
      _ ≤ Real.pi * (1 / d) * Real.exp (-c * ∑ i, (x i) ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_q (by positivity))
            Real.pi_pos.le
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hdom hopen hconn
    (fun n z _ => hasDerivAt_thetaHomotopyTerm Y X a b n z)
    hderiv_bound hmem (summable_thetaHomotopyTerm hY X a b hu) hmem
  unfold thetaHomotopy
  convert hd_tsum using 1
  have hsum_pair : ∀ k l : Fin s,
      Summable (fun n : Fin s → ℤ =>
        (Y k l : ℂ) * thetaJetPartialTerm Y X a b u [Pi.single k 1, Pi.single l 1] n) :=
    fun k l => (Summable.of_norm (summable_norm_thetaJetPartial hY X a b hu _)).mul_left _
  have hsum_row : ∀ k : Fin s,
      Summable (fun n : Fin s → ℤ =>
        ∑ l : Fin s, (Y k l : ℂ) * thetaJetPartialTerm Y X a b u [Pi.single k 1, Pi.single l 1] n) :=
    fun k => summable_sum fun l _ => hsum_pair k l
  have hpull :
      ∑ k : Fin s, ∑ l : Fin s,
          (Y k l : ℂ) * thetaJetPartial Y X a b u [Pi.single k 1, Pi.single l 1] =
      ∑' n : Fin s → ℤ, ∑ k : Fin s, ∑ l : Fin s,
          (Y k l : ℂ) * thetaJetPartialTerm Y X a b u [Pi.single k 1, Pi.single l 1] n := by
    unfold thetaJetPartial
    simp_rw [← tsum_mul_left]
    trans ∑ k : Fin s, ∑' n : Fin s → ℤ, ∑ l : Fin s,
        (Y k l : ℂ) * thetaJetPartialTerm Y X a b u [Pi.single k 1, Pi.single l 1] n
    · exact Finset.sum_congr rfl fun k _ => (Summable.tsum_finsetSum fun l _ => hsum_pair k l).symm
    · exact (Summable.tsum_finsetSum fun k _ => hsum_row k).symm
  rw [hpull, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hdot_single : ∀ (x : Fin s → ℝ) (k : Fin s), dotR x (Pi.single k 1) = x k := by
    intro x k; simp [dotR, Pi.single_apply]
  have hterm_eq : ∀ k l : Fin s,
      (Y k l : ℂ) * thetaJetPartialTerm Y X a b u [Pi.single k 1, Pi.single l 1] n =
      -4 * (Real.pi : ℂ) ^ 2 *
        ((((n k : ℝ) + a k) * Y k l * ((n l : ℝ) + a l) : ℝ) : ℂ) *
        thetaHomotopyTerm Y X a b u n := by
    intro k l
    unfold thetaJetPartialTerm
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hdot_single]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hterm_eq, ← Finset.sum_mul, ← Finset.mul_sum]
  have hq_cast : ∑ k : Fin s, ∑ l : Fin s,
      ((((n k : ℝ) + a k) * Y k l * ((n l : ℝ) + a l) : ℝ) : ℂ) =
      ((quadFormR Y (fun i => (n i : ℝ) + a i) : ℝ) : ℂ) := by
    simp only [quadFormR, bilinearR, Complex.ofReal_sum]
  rw [hq_cast]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']

end ThetaHomotopyAnalyticLean4
