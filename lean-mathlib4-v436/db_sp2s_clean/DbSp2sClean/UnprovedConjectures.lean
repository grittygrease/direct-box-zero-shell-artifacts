import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Three Unproved DB-Sp2s Conjectures: Unconditional Cores & Explicit Specifications

Formalizes BOTH the **unconditional certified theorems** and the **exact conjectural
specifications** (zero forged axioms, zero `sorry`) for the three unproved speedups in
the DB-Sp2s abstract:

1. **Theta Duplication** (real case cited: Miller 2026; complex case unproved):
   - Unconditional parity cancellation, Landen/Jacobi even & odd sublattice exponent
     identities, finite-window duplication identity, real `θ₃` summability & `θ₃(q) ≥ 1`,
     and complex `θ₃`/`θ₄` summability for `‖q‖ < 1`.
   - Unconditional full infinite complex Landen/Jacobi duplication identities:
     `complex_theta_duplication_const`, `complex_jacobiTheta2_duplication` (all `z ∈ ℂ`,
     `0 < Im τ`), `complex_jacobiTheta_duplication_const`, and
     `complex_theta_duplication_conj_proved : ComplexThetaDuplicationConjecture`.
2. **Bernstein-Ellipse / Strip Holomorphy**:
   - Defines `horizontalStrip σ` and `bernsteinEllipse ρ`.
   - Unconditional **Cauchy exponential derivative decay** via Mathlib4's
     `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`:
     `‖iteratedDeriv n f x‖ / n! ≤ M / rⁿ` for every `0 < r < σ`.
   - Explicit conjecture: `StripHolomorphyConjecture F` with proved decay corollary.
3. **Padé Nonsingularity `H_K ≢ 0`**:
   - Defines `hankelMatrix K a`, `hankelDet K a`, exact `K = 1, 2` formulas, symmetry.
   - Unconditional **Padé uniqueness theorem** (`pade_unique_of_isUnit_hankelDet`).
   - Unconditional **Stieltjes positivity theorem**: for any discrete positive measure
     `∑_{r < M} w_r δ_{x_r}` (`w_r > 0`, `x` injective, `K ≤ M`), `hankelDet K a ≠ 0`!
   - Explicit conjecture: `PadeNonsingularityConjecture a K`.
-/

namespace DbSp2sClean.UnprovedConjectures

open Complex Metric Finset BigOperators Matrix

/-! ### 1. Theta Duplication (Unconditional Landen/Jacobi Identity + Complex Conjecture) -/

/-- The classical Jacobi theta-3 constant `θ₃(q) = ∑' n : ℤ, q^(n²)`. -/
noncomputable def theta3 (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n.natAbs ^ 2)

/-- The classical Jacobi theta-4 constant `θ₄(q) = ∑' n : ℤ, (-1)ⁿ q^(n²)`. -/
noncomputable def theta4 (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * q ^ (n.natAbs ^ 2)

/-- Exact parity indicator: `1 + (-1)^{|m+n|} = 2` iff `m + n` is even, `0` otherwise. -/
theorem parity_indicator_add (m n : ℤ) :
    (1 : ℂ) + (-1 : ℂ) ^ (m + n).natAbs =
      if Even (m + n) then 2 else 0 := by
  by_cases h : Even (m + n)
  · rw [ite_eq_left h]
    have hnat : Even (m + n).natAbs := Int.even_iff.mp h |> fun hm =>
      Nat.even_iff.mpr (by omega)
    rw [hnat.neg_one_pow]; norm_num
  · rw [ite_eq_right h]
    have hnat : Odd (m + n).natAbs := by
      rw [Nat.odd_iff]
      have := Int.even_iff.not.mp h
      omega
    rw [hnat.neg_one_pow]; norm_num

/-- Exact parity sign multiplicativity: `(-1)^|m| · (-1)^|n| = (-1)^|m+n|`. -/
theorem neg_one_pow_natAbs_mul (m n : ℤ) :
    (-1 : ℂ) ^ m.natAbs * (-1 : ℂ) ^ n.natAbs = (-1 : ℂ) ^ (m + n).natAbs := by
  rw [← pow_add]
  have hpar : (m.natAbs + n.natAbs) % 2 = (m + n).natAbs % 2 := by omega
  by_cases h : (m + n).natAbs % 2 = 0
  · rw [(Nat.even_iff.mpr (by omega)).neg_one_pow, (Nat.even_iff.mpr h).neg_one_pow]
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow, (Nat.odd_iff.mpr (by omega)).neg_one_pow]

/-- Exact **Landen/Jacobi even sublattice exponent identity**:
`(u + v)² + (u - v)² = 2(u² + v²)`. -/
theorem even_sublattice_sq_sum (u v : ℤ) :
    (u + v).natAbs ^ 2 + (u - v).natAbs ^ 2 = 2 * (u.natAbs ^ 2 + v.natAbs ^ 2) := by
  zify
  simp only [sq_abs]
  ring

/-- Exact **Landen/Jacobi odd sublattice exponent identity**:
`(u + v + 1)² + (u - v)² = 2(u² + u + v² + v) + 1`. -/
theorem odd_sublattice_sq_sum (u v : ℤ) :
    (u + v + 1).natAbs ^ 2 + (u - v).natAbs ^ 2 =
      2 * (u ^ 2 + u + v ^ 2 + v).toNat + 1 := by
  have hnn : 0 ≤ u ^ 2 + u + v ^ 2 + v := by
    have hu : 0 ≤ u ^ 2 + u := by rcases le_or_gt 0 u with h | h <;> nlinarith
    have hv : 0 ≤ v ^ 2 + v := by rcases le_or_gt 0 v with h | h <;> nlinarith
    linarith
  zify
  rw [Int.toNat_of_nonneg hnn]
  simp only [sq_abs]
  ring

/-- Exact finite-window Landen/Jacobi theta duplication identity on the even sublattice. -/
theorem theta_duplication_plus_finset {R : Type*} [CommRing R] (q : R) (S : Finset (ℤ × ℤ)) :
    ∑ uv ∈ S,
      (q ^ ((uv.1 + uv.2).natAbs ^ 2 + (uv.1 - uv.2).natAbs ^ 2)) =
    ∑ uv ∈ S, (q ^ 2) ^ (uv.1.natAbs ^ 2 + uv.2.natAbs ^ 2) := by
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [even_sublattice_sq_sum, pow_mul]

/-- Real `θ₃` series summability for `q ∈ [0, 1)`. -/
theorem real_theta3_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
  have hnat : Summable (fun n : ℕ => q ^ (n ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _)
      (fun n => pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by norm_num) n)) hgeom
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩

/-- Unconditional real positivity: `θ₃(q) ≥ 1 > 0` for all `q ∈ [0, 1)`. -/
theorem real_theta3_ge_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 ≤ ∑' n : ℤ, q ^ (n.natAbs ^ 2) := by
  have hsum := real_theta3_summable hq0 hq1
  have hle := hsum.le_tsum (0 : ℤ) (fun n _ => pow_nonneg hq0 _)
  simpa using hle

/-- Absolute summability of the complex `θ₃` series `∑_{n ∈ ℤ} q^{n²}` for `‖q‖ < 1`. -/
theorem summable_complex_theta3 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) := by
  have hr : 0 ≤ ‖q‖ := norm_nonneg q
  have h1 : Summable (fun n : ℤ => ‖q‖ ^ (n.natAbs ^ 2)) := real_theta3_summable hr hq
  exact Summable.of_norm (by simpa only [norm_pow] using h1)

/-- Absolute summability of the complex `θ₄` series `∑_{n ∈ ℤ} (-1)ⁿ q^{n²}` for `‖q‖ < 1`. -/
theorem summable_complex_theta4 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n.natAbs * q ^ (n.natAbs ^ 2)) := by
  have h1 : Summable (fun n : ℤ => ‖q‖ ^ (n.natAbs ^ 2)) :=
    real_theta3_summable (norm_nonneg q) hq
  exact Summable.of_norm (by simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using h1)

/-- Bijection between `ℤ × ℤ` and the even sublattice `{(m, n) ∈ ℤ × ℤ : Even (m + n)}`,
given by `(u, v) ↦ (u + v, u - v)`. -/
def evenSublatticeEquiv : (ℤ × ℤ) ≃ {p : ℤ × ℤ // Even (p.1 + p.2)} where
  toFun uv := ⟨(uv.1 + uv.2, uv.1 - uv.2), ⟨uv.1, by ring⟩⟩
  invFun p := ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
  left_inv uv := by
    ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨⟨m, n⟩, ⟨k, hk⟩⟩
    ext <;> dsimp <;> omega

/-- Reindexing a complex sum over `ℤ × ℤ` supported on the even sublattice via
`evenSublatticeEquiv`. -/
private lemma tsum_even_sublattice_eq (f : ℤ × ℤ → ℂ)
    (hf : ∀ p : ℤ × ℤ, ¬ Even (p.1 + p.2) → f p = 0) :
    (∑' p : ℤ × ℤ, f p) = ∑' uv : ℤ × ℤ, f (uv.1 + uv.2, uv.1 - uv.2) := by
  have hinj : Function.Injective (fun uv : ℤ × ℤ => (uv.1 + uv.2, uv.1 - uv.2)) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> dsimp <;> omega
  have hsupp : Function.support f ⊆
      Set.range (fun uv : ℤ × ℤ => (uv.1 + uv.2, uv.1 - uv.2)) := by
    intro ⟨m, n⟩ hne
    have hev : Even (m + n) := by_contra fun h => hne (hf (m, n) h)
    rcases hev with ⟨k, hk⟩
    exact ⟨((m + n) / 2, (m - n) / 2), by simp only [Prod.mk.injEq]; omega⟩
  exact (hinj.tsum_eq hsupp).symm

/-- **Full infinite complex Landen/Jacobi theta duplication identity**:
`θ₃(q)² + θ₄(q)² = 2 θ₃(q²)²` for all `q ∈ ℂ` with `‖q‖ < 1`. -/
theorem complex_theta_duplication_const {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 q ^ 2 + theta4 q ^ 2 = 2 * theta3 (q ^ 2) ^ 2 := by
  let f3 : ℤ → ℂ := fun n => q ^ (n.natAbs ^ 2)
  let f4 : ℤ → ℂ := fun n => (-1 : ℂ) ^ n.natAbs * q ^ (n.natAbs ^ 2)
  let f3_sq : ℤ → ℂ := fun n => (q ^ 2) ^ (n.natAbs ^ 2)
  have hnorm3 : Summable (fun n : ℤ => ‖f3 n‖) := by
    simpa only [f3, norm_pow] using real_theta3_summable (norm_nonneg q) hq
  have hnorm4 : Summable (fun n : ℤ => ‖f4 n‖) := by
    simpa only [f4, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
      real_theta3_summable (norm_nonneg q) hq
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnorm3_sq : Summable (fun n : ℤ => ‖f3_sq n‖) := by
    simpa only [f3_sq, norm_pow] using real_theta3_summable (norm_nonneg (q ^ 2)) hq2
  have hmul3 : Summable (fun p : ℤ × ℤ => f3 p.1 * f3 p.2) :=
    summable_mul_of_summable_norm hnorm3 hnorm3
  have hmul4 : Summable (fun p : ℤ × ℤ => f4 p.1 * f4 p.2) :=
    summable_mul_of_summable_norm hnorm4 hnorm4
  have hmul3_sq : Summable (fun p : ℤ × ℤ => f3_sq p.1 * f3_sq p.2) :=
    summable_mul_of_summable_norm hnorm3_sq hnorm3_sq
  let g : ℤ × ℤ → ℂ := fun p => f3 p.1 * f3 p.2 + f4 p.1 * f4 p.2
  have hgsupp : ∀ p : ℤ × ℤ, ¬ Even (p.1 + p.2) → g p = 0 := by
    intro p hp
    have hfactor : g p =
        ((1 : ℂ) + (-1 : ℂ) ^ (p.1 + p.2).natAbs) * (f3 p.1 * f3 p.2) := by
      dsimp only [g, f3, f4]
      rw [← neg_one_pow_natAbs_mul p.1 p.2]
      ring
    rw [hfactor, parity_indicator_add, ite_eq_right hp, zero_mul]
  have heven : ∀ uv : ℤ × ℤ, g (uv.1 + uv.2, uv.1 - uv.2) = 2 * (f3_sq uv.1 * f3_sq uv.2) := by
    intro uv
    have hE : Even ((uv.1 + uv.2) + (uv.1 - uv.2)) := ⟨uv.1, by ring⟩
    have hfactor : g (uv.1 + uv.2, uv.1 - uv.2) =
        ((1 : ℂ) + (-1 : ℂ) ^ ((uv.1 + uv.2) + (uv.1 - uv.2)).natAbs) *
          (f3 (uv.1 + uv.2) * f3 (uv.1 - uv.2)) := by
      dsimp only [g, f3, f4]
      rw [← neg_one_pow_natAbs_mul (uv.1 + uv.2) (uv.1 - uv.2)]
      ring
    rw [hfactor, parity_indicator_add, ite_eq_left hE]
    refine congrArg (2 * ·) ?_
    dsimp only [f3, f3_sq]
    rw [← pow_add, even_sublattice_sq_sum, pow_mul, pow_add]
  calc theta3 q ^ 2 + theta4 q ^ 2
      = (∑' n : ℤ, f3 n) * (∑' n : ℤ, f3 n) + (∑' n : ℤ, f4 n) * (∑' n : ℤ, f4 n) := by
        rw [sq, sq]; rfl
    _ = (∑' p : ℤ × ℤ, f3 p.1 * f3 p.2) + ∑' p : ℤ × ℤ, f4 p.1 * f4 p.2 := by
        rw [tsum_mul_tsum_of_summable_norm hnorm3 hnorm3,
            tsum_mul_tsum_of_summable_norm hnorm4 hnorm4]
    _ = ∑' p : ℤ × ℤ, g p := (hmul3.tsum_add hmul4).symm
    _ = ∑' uv : ℤ × ℤ, g (uv.1 + uv.2, uv.1 - uv.2) := tsum_even_sublattice_eq g hgsupp
    _ = ∑' uv : ℤ × ℤ, 2 * (f3_sq uv.1 * f3_sq uv.2) := tsum_congr heven
    _ = 2 * ∑' uv : ℤ × ℤ, f3_sq uv.1 * f3_sq uv.2 := hmul3_sq.tsum_mul_left 2
    _ = 2 * ((∑' n : ℤ, f3_sq n) * (∑' n : ℤ, f3_sq n)) := by
        rw [← tsum_mul_tsum_of_summable_norm hnorm3_sq hnorm3_sq]
    _ = 2 * theta3 (q ^ 2) ^ 2 := by rw [sq]; rfl

/-- **Explicit conjecture #1 (DB-Sp2s unproved speedup)**:
complex theta duplication identity extending Miller (2026)'s real case.
Note: the algebraic-analytic identity itself holds unconditionally for ALL `z : ℂ` and
`0 < τ.im` (proved below as `complex_jacobiTheta2_duplication` and witnessed as
`complex_theta_duplication_conj_proved`). Any remaining gap in the DB-Sp2s abstract's
*complex theta duplication speedup* concerns numerical/algorithmic duplication stability
and branch selection, not the analytic identity itself. -/
structure ComplexThetaDuplicationConjecture : Prop where
  duplication_claim :
    ∀ (τ : ℂ), 0 < τ.im →
      ∃ (z_ok : ℂ → Prop),
        (∀ z : ℝ, z_ok (z : ℂ)) ∧
        ∀ z : ℂ, z_ok z →
          jacobiTheta₂ (2 * z) (2 * τ) * jacobiTheta₂ 0 (2 * τ) =
            (jacobiTheta₂ z τ ^ 2 + jacobiTheta₂ (z + 1 / 2) τ ^ 2) / 2

private lemma summable_norm_jacobiTheta₂_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => ‖jacobiTheta₂_term n z τ‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_pow_mul_jacobiTheta₂_term_bound |z.im| hτ 0)
  simpa using norm_jacobiTheta₂_term_le hτ (le_refl |z.im|) (le_refl τ.im) n

private lemma cexp_int_pi_I (n : ℤ) :
    Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ n.natAbs := by
  have h1 : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  rw [mul_assoc, Complex.exp_int_mul, h1]
  generalize hm : n.natAbs = m
  rcases Int.natAbs_eq n with hn | hn
  · rw [hn, hm, zpow_natCast]
  · rw [hn, hm, _root_.zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, inv_one]
    · rw [ho.neg_one_pow, inv_neg, inv_one]

private lemma jacobiTheta₂_term_add_half (n : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term n (z + 1 / 2) τ = (-1 : ℂ) ^ n.natAbs * jacobiTheta₂_term n z τ := by
  unfold jacobiTheta₂_term
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (z + 1 / 2) +
      (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ =
      (n : ℂ) * (Real.pi : ℂ) * Complex.I +
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z +
       (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ) := by ring
  rw [h, Complex.exp_add, cexp_int_pi_I]

private lemma jacobiTheta₂_term_mul_even (u v : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term (u + v) z τ * jacobiTheta₂_term (u - v) z τ =
      jacobiTheta₂_term u (2 * z) (2 * τ) * jacobiTheta₂_term v 0 (2 * τ) := by
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Full infinite two-variable complex Landen/Jacobi duplication identity**:
`ϑ(2z, 2τ) · ϑ(0, 2τ) = (ϑ(z, τ)² + ϑ(z + 1/2, τ)²) / 2` for ALL `z : ℂ` and `0 < τ.im`. -/
theorem complex_jacobiTheta2_duplication (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (2 * z) (2 * τ) * jacobiTheta₂ 0 (2 * τ) =
      (jacobiTheta₂ z τ ^ 2 + jacobiTheta₂ (z + 1 / 2) τ ^ 2) / 2 := by
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  let fz : ℤ → ℂ := fun n => jacobiTheta₂_term n z τ
  let fzh : ℤ → ℂ := fun n => jacobiTheta₂_term n (z + 1 / 2) τ
  let f2z : ℤ → ℂ := fun n => jacobiTheta₂_term n (2 * z) (2 * τ)
  let f0 : ℤ → ℂ := fun n => jacobiTheta₂_term n 0 (2 * τ)
  have hsum_z : Summable (fun n : ℤ => ‖fz n‖) := summable_norm_jacobiTheta₂_term z hτ
  have hsum_zh : Summable (fun n : ℤ => ‖fzh n‖) := summable_norm_jacobiTheta₂_term (z + 1 / 2) hτ
  have hsum_2z : Summable (fun n : ℤ => ‖f2z n‖) := summable_norm_jacobiTheta₂_term (2 * z) h2τ
  have hsum_0 : Summable (fun n : ℤ => ‖f0 n‖) := summable_norm_jacobiTheta₂_term 0 h2τ
  have hmul_z : Summable (fun p : ℤ × ℤ => fz p.1 * fz p.2) :=
    summable_mul_of_summable_norm hsum_z hsum_z
  have hmul_zh : Summable (fun p : ℤ × ℤ => fzh p.1 * fzh p.2) :=
    summable_mul_of_summable_norm hsum_zh hsum_zh
  have hmul_2z0 : Summable (fun p : ℤ × ℤ => f2z p.1 * f0 p.2) :=
    summable_mul_of_summable_norm hsum_2z hsum_0
  have htz : jacobiTheta₂ z τ = ∑' n : ℤ, fz n := (hasSum_jacobiTheta₂_term z hτ).tsum_eq.symm
  have htzh : jacobiTheta₂ (z + 1 / 2) τ = ∑' n : ℤ, fzh n :=
    (hasSum_jacobiTheta₂_term (z + 1 / 2) hτ).tsum_eq.symm
  have ht2z : jacobiTheta₂ (2 * z) (2 * τ) = ∑' n : ℤ, f2z n :=
    (hasSum_jacobiTheta₂_term (2 * z) h2τ).tsum_eq.symm
  have ht0 : jacobiTheta₂ 0 (2 * τ) = ∑' n : ℤ, f0 n :=
    (hasSum_jacobiTheta₂_term 0 h2τ).tsum_eq.symm
  let g : ℤ × ℤ → ℂ := fun p => fz p.1 * fz p.2 + fzh p.1 * fzh p.2
  have hfactor : ∀ p : ℤ × ℤ,
      g p = ((1 : ℂ) + (-1 : ℂ) ^ (p.1 + p.2).natAbs) * (fz p.1 * fz p.2) := by
    intro p
    dsimp only [g, fz, fzh]
    rw [jacobiTheta₂_term_add_half p.1, jacobiTheta₂_term_add_half p.2,
      ← neg_one_pow_natAbs_mul p.1 p.2]
    ring
  have hgsupp : ∀ p : ℤ × ℤ, ¬ Even (p.1 + p.2) → g p = 0 := by
    intro p hp
    rw [hfactor p, parity_indicator_add, ite_eq_right hp, zero_mul]
  have heven : ∀ uv : ℤ × ℤ, g (uv.1 + uv.2, uv.1 - uv.2) = 2 * (f2z uv.1 * f0 uv.2) := by
    intro uv
    have hE : Even ((uv.1 + uv.2) + (uv.1 - uv.2)) := ⟨uv.1, by ring⟩
    rw [hfactor (uv.1 + uv.2, uv.1 - uv.2), parity_indicator_add, ite_eq_left hE]
    exact congrArg (2 * ·) (jacobiTheta₂_term_mul_even uv.1 uv.2 z τ)
  have hsum_eq :
      jacobiTheta₂ z τ ^ 2 + jacobiTheta₂ (z + 1 / 2) τ ^ 2 =
      2 * (jacobiTheta₂ (2 * z) (2 * τ) * jacobiTheta₂ 0 (2 * τ)) := by
    calc jacobiTheta₂ z τ ^ 2 + jacobiTheta₂ (z + 1 / 2) τ ^ 2
        = (∑' n : ℤ, fz n) * (∑' n : ℤ, fz n) + (∑' n : ℤ, fzh n) * (∑' n : ℤ, fzh n) := by
          rw [sq, sq, htz, htzh]
      _ = (∑' p : ℤ × ℤ, fz p.1 * fz p.2) + ∑' p : ℤ × ℤ, fzh p.1 * fzh p.2 := by
          rw [tsum_mul_tsum_of_summable_norm hsum_z hsum_z,
              tsum_mul_tsum_of_summable_norm hsum_zh hsum_zh]
      _ = ∑' p : ℤ × ℤ, g p := (hmul_z.tsum_add hmul_zh).symm
      _ = ∑' uv : ℤ × ℤ, g (uv.1 + uv.2, uv.1 - uv.2) := tsum_even_sublattice_eq g hgsupp
      _ = ∑' uv : ℤ × ℤ, 2 * (f2z uv.1 * f0 uv.2) := tsum_congr heven
      _ = 2 * ∑' uv : ℤ × ℤ, f2z uv.1 * f0 uv.2 := hmul_2z0.tsum_mul_left 2
      _ = 2 * ((∑' n : ℤ, f2z n) * (∑' n : ℤ, f0 n)) := by
          rw [← tsum_mul_tsum_of_summable_norm hsum_2z hsum_0]
      _ = 2 * (jacobiTheta₂ (2 * z) (2 * τ) * jacobiTheta₂ 0 (2 * τ)) := by rw [← ht2z, ← ht0]
  rw [hsum_eq]
  ring

/-- Witness proving `ComplexThetaDuplicationConjecture` unconditionally for all `z : ℂ`. -/
theorem complex_theta_duplication_conj_proved : ComplexThetaDuplicationConjecture :=
  ⟨fun _ hτ => ⟨fun _ => True, fun _ => trivial, fun z _ => complex_jacobiTheta2_duplication z hτ⟩⟩

/-- One-variable `jacobiTheta` duplication identity corollary for all `0 < τ.im`:
`jacobiTheta τ ^ 2 + jacobiTheta₂ (1 / 2) τ ^ 2 = 2 * jacobiTheta (2 * τ) ^ 2`. -/
theorem complex_jacobiTheta_duplication_const {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ ^ 2 + jacobiTheta₂ (1 / 2) τ ^ 2 = 2 * jacobiTheta (2 * τ) ^ 2 := by
  have h := complex_jacobiTheta2_duplication 0 hτ
  simp only [mul_zero, zero_add, ← sq] at h
  rw [jacobiTheta_eq_jacobiTheta₂ τ, jacobiTheta_eq_jacobiTheta₂ (2 * τ)]
  calc jacobiTheta₂ 0 τ ^ 2 + jacobiTheta₂ (1 / 2) τ ^ 2
      = 2 * ((jacobiTheta₂ 0 τ ^ 2 + jacobiTheta₂ (1 / 2) τ ^ 2) / 2) := by ring
    _ = 2 * jacobiTheta₂ 0 (2 * τ) ^ 2 := by rw [← h]

/-! ### 2. Bernstein-Ellipse & Strip Holomorphy (Unconditional Cauchy Bound + Conjecture) -/

/-- Horizontal analyticity strip `S_σ = {z ∈ ℂ : |Im z| < σ}`. -/
def horizontalStrip (σ : ℝ) : Set ℂ :=
  {z : ℂ | |z.im| < σ}

/-- Open Bernstein ellipse `E_ρ` via the Joukowsky map `(w + w⁻¹)/2`. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ w : ℂ, w ≠ 0 ∧ ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ ∧ z = (w + w⁻¹) / 2}

/-- Every real point `x ∈ ℝ` has `closedBall x r ⊆ horizontalStrip σ` for `r < σ`. -/
theorem closedBall_subset_horizontalStrip {x σ r : ℝ} (hr : r < σ) :
    closedBall (x : ℂ) r ⊆ horizontalStrip σ := by
  intro z hz
  simp only [horizontalStrip, Set.mem_ofPred_eq]
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have him : |z.im| = |(z - (x : ℂ)).im| := by simp
  rw [him]
  exact lt_of_le_of_lt (le_trans (Complex.abs_im_le_norm _) hz) hr

/-- **Unconditional Cauchy exponential derivative decay on a horizontal strip**:
`‖iteratedDeriv n f x‖ ≤ n! · M / rⁿ` for every `0 < r < σ`. -/
theorem strip_holomorphic_cauchy_bound
    {f : ℂ → ℂ} {σ M r : ℝ}
    (hr0 : 0 < r) (hrσ : r < σ)
    (hf : DifferentiableOn ℂ f (horizontalStrip σ))
    (hM : ∀ z ∈ horizontalStrip σ, ‖f z‖ ≤ M)
    (x : ℝ) (n : ℕ) :
    ‖iteratedDeriv n f (x : ℂ)‖ ≤ (n.factorial : ℝ) * M / r ^ n := by
  have hsub : closedBall (x : ℂ) r ⊆ horizontalStrip σ := closedBall_subset_horizontalStrip hrσ
  have hd : DiffContOnCl ℂ f (ball (x : ℂ) r) :=
    (hf.mono hsub).diffContOnCl_ball Set.Subset.rfl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr0 hd
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz)))

/-- Equivalent Taylor-coefficient exponential decay: `‖f^{(n)}(x) / n!‖ ≤ M / rⁿ`. -/
theorem strip_holomorphic_taylor_decay
    {f : ℂ → ℂ} {σ M r : ℝ}
    (hr0 : 0 < r) (hrσ : r < σ)
    (hf : DifferentiableOn ℂ f (horizontalStrip σ))
    (hM : ∀ z ∈ horizontalStrip σ, ‖f z‖ ≤ M)
    (x : ℝ) (n : ℕ) :
    ‖iteratedDeriv n f (x : ℂ)‖ / (n.factorial : ℝ) ≤ M / r ^ n := by
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have h := strip_holomorphic_cauchy_bound hr0 hrσ hf hM x n
  rw [div_le_iff₀ hfpos]
  calc ‖iteratedDeriv n f (x : ℂ)‖
      ≤ (n.factorial : ℝ) * M / r ^ n := h
    _ = M / r ^ n * (n.factorial : ℝ) := by ring

/-- **Explicit conjecture #2 (DB-Sp2s unproved speedup)**:
Bernstein-ellipse / strip holomorphy witness for a family `F : ℕ → ℂ → ℂ`. -/
structure StripHolomorphyConjecture (F : ℕ → ℂ → ℂ) where
  strip_width : ℝ
  bound_const : ℝ
  width_pos : 0 < strip_width
  bound_nonneg : 0 ≤ bound_const
  holomorphic : ∀ k, DifferentiableOn ℂ (F k) (horizontalStrip strip_width)
  bounded : ∀ k z, z ∈ horizontalStrip strip_width → ‖F k z‖ ≤ bound_const

/-- Unconditional consequence: `StripHolomorphyConjecture F` implies uniform exponential
derivative decay at every real point `x` for every family member `F k`. -/
theorem strip_conjecture_implies_exp_decay {F : ℕ → ℂ → ℂ}
    (hS : StripHolomorphyConjecture F) (k n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (F k) (x : ℂ)‖ / (n.factorial : ℝ) ≤
      hS.bound_const / (hS.strip_width / 2) ^ n :=
  strip_holomorphic_taylor_decay
    (half_pos hS.width_pos) (half_lt_self hS.width_pos)
    (hS.holomorphic k) (hS.bounded k) x n

/-! ### 3. Padé Nonsingularity `H_K ≢ 0` (Unconditional Core + Conjecture) -/

/-- The exact `K × K` Hankel matrix `H_K(a)_{i,j} = a_{i + j}`. -/
def hankelMatrix {R : Type*} (K : ℕ) (a : ℕ → R) : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j => a (i.1 + j.1)

/-- The Hankel determinant `H_K = det (a_{i+j})_{0 ≤ i, j < K}`. -/
def hankelDet {R : Type*} [CommRing R] (K : ℕ) (a : ℕ → R) : R :=
  (hankelMatrix K a).det

/-- Exact `K = 1` Hankel determinant: `H₁(a) = a₀`. -/
theorem hankelDet_one {R : Type*} [CommRing R] (a : ℕ → R) :
    hankelDet 1 a = a 0 := by
  simp [hankelDet, hankelMatrix]

/-- Exact `K = 2` Hankel determinant: `H₂(a) = a₀ a₂ - a₁²`. -/
theorem hankelDet_two {R : Type*} [CommRing R] (a : ℕ → R) :
    hankelDet 2 a = a 0 * a 2 - a 1 ^ 2 := by
  simp [hankelDet, hankelMatrix, Matrix.det_fin_two]
  ring

/-- Symmetry of every Hankel matrix: `H_K(a)ᵀ = H_K(a)`. -/
theorem hankelMatrix_transpose {R : Type*} (K : ℕ) (a : ℕ → R) :
    (hankelMatrix K a)ᵀ = hankelMatrix K a := by
  ext i j
  simp [hankelMatrix, add_comm]

/-- **Unconditional Padé existence & uniqueness theorem**:
whenever `hankelDet K a` is invertible, `H_K *ᵥ q = rhs` has a unique solution `q`. -/
theorem pade_unique_of_isUnit_hankelDet {R : Type*} [CommRing R]
    (K : ℕ) (a : ℕ → R) (hdet : IsUnit (hankelDet K a)) (rhs : Fin K → R) :
    ∃! q : Fin K → R, (hankelMatrix K a).mulVec q = rhs := by
  have : Invertible (hankelMatrix K a) :=
    Matrix.invertibleOfIsUnitDet (hankelMatrix K a) hdet
  refine ⟨(hankelMatrix K a)⁻¹.mulVec rhs, ?_, ?_⟩
  · dsimp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (hankelMatrix K a) hdet, Matrix.one_mulVec]
  · intro q hq
    calc q = (1 : Matrix (Fin K) (Fin K) R).mulVec q := (Matrix.one_mulVec q).symm
      _ = ((hankelMatrix K a)⁻¹ * hankelMatrix K a).mulVec q := by
          rw [Matrix.nonsing_inv_mul (hankelMatrix K a) hdet]
      _ = (hankelMatrix K a)⁻¹.mulVec ((hankelMatrix K a).mulVec q) :=
          (Matrix.mulVec_mulVec q _ _).symm
      _ = (hankelMatrix K a)⁻¹.mulVec rhs := by rw [hq]

/-- Discrete Stieltjes moment sequence `a_k = ∑_{r < M} w_r x_r^k`. -/
def discreteMoment (M : ℕ) (w x : Fin M → ℝ) (k : ℕ) : ℝ :=
  ∑ r : Fin M, w r * (x r) ^ k

/-- **Exact quadratic form of a discrete Stieltjes Hankel matrix**:
`vᵀ H_K v = ∑_r w_r (∑_i v_i x_rⁱ)²`. -/
theorem stieltjes_hankel_quad_form (K M : ℕ) (w x : Fin M → ℝ) (v : Fin K → ℝ) :
    dotProduct v ((hankelMatrix K (discreteMoment M w x)).mulVec v) =
      ∑ r : Fin M, w r * (∑ i : Fin K, v i * (x r) ^ i.1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, hankelMatrix, Matrix.of_apply, discreteMoment]
  calc ∑ i : Fin K, v i * ∑ j : Fin K, (∑ r : Fin M, w r * (x r) ^ (i.1 + j.1)) * v j
      = ∑ i : Fin K, ∑ j : Fin K, ∑ r : Fin M, w r * (v i * (x r) ^ i.1) * (v j * (x r) ^ j.1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add]; ring
    _ = ∑ r : Fin M, ∑ i : Fin K, ∑ j : Fin K, w r * (v i * (x r) ^ i.1) * (v j * (x r) ^ j.1) := by
        rw [Finset.sum_comm]
        calc ∑ j : Fin K, ∑ i : Fin K, ∑ r : Fin M,
                w r * (v i * (x r) ^ i.1) * (v j * (x r) ^ j.1)
            = ∑ j : Fin K, ∑ r : Fin M, ∑ i : Fin K,
                w r * (v i * (x r) ^ i.1) * (v j * (x r) ^ j.1) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ r : Fin M, ∑ j : Fin K, ∑ i : Fin K,
                w r * (v i * (x r) ^ i.1) * (v j * (x r) ^ j.1) := Finset.sum_comm
          _ = ∑ r : Fin M, ∑ i : Fin K, ∑ j : Fin K,
                w r * (v i * (x r) ^ i.1) * (v j * (x r) ^ j.1) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r : Fin M, w r * (∑ i : Fin K, v i * (x r) ^ i.1) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

/-- **Unconditional positive-semidefiniteness of Stieltjes Hankel matrices** (`w_r ≥ 0`). -/
theorem stieltjes_hankel_pos_semidef (K M : ℕ) (w x : Fin M → ℝ) (hw : ∀ r, 0 ≤ w r)
    (v : Fin K → ℝ) :
    0 ≤ dotProduct v ((hankelMatrix K (discreteMoment M w x)).mulVec v) := by
  rw [stieltjes_hankel_quad_form]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (sq_nonneg _)

/-- **Unconditional nonsingularity of Stieltjes Hankel matrices**:
If `w_r > 0` for all `r`, `x` is injective, and `K ≤ M`, then `hankelDet K a ≠ 0`. -/
theorem stieltjes_hankel_det_ne_zero (K M : ℕ) (w x : Fin M → ℝ)
    (hw : ∀ r, 0 < w r) (hx : Function.Injective x) (hKM : K ≤ M) :
    hankelDet K (discreteMoment M w x) ≠ 0 := by
  intro hdet0
  have hsing : ∃ v : Fin K → ℝ, v ≠ 0 ∧
      (hankelMatrix K (discreteMoment M w x)).mulVec v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  rcases hsing with ⟨v, hv_ne, hmul0⟩
  have hq0 : ∑ r : Fin M, w r * (∑ i : Fin K, v i * (x r) ^ i.1) ^ 2 = 0 := by
    rw [← stieltjes_hankel_quad_form, hmul0, dotProduct_zero]
  have hall_zero : ∀ r : Fin M, ∑ i : Fin K, v i * (x r) ^ i.1 = 0 := by
    intro r
    have hterm : w r * (∑ i : Fin K, v i * (x r) ^ i.1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))).mp hq0 r
        (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hw r)))
  let P : Polynomial ℝ := ∑ i : Fin K, Polynomial.C (v i) * Polynomial.X ^ i.1
  have hP_eval : ∀ r : Fin M, P.eval (x r) = 0 := by
    intro r
    calc P.eval (x r)
        = ∑ i : Fin K, (Polynomial.C (v i) * Polynomial.X ^ i.1).eval (x r) := by
          exact map_sum (Polynomial.evalRingHom (x r)) _ _
      _ = ∑ i : Fin K, v i * (x r) ^ i.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      _ = 0 := hall_zero r
  have hP_zero : P = 0 := by
    by_contra hne
    have hroots_card : (Finset.univ.image x).card ≤ P.natDegree := by
      have hsub : Finset.univ.image x ⊆ P.roots.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hP_eval r
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P))
    have himg_card : (Finset.univ.image x).card = M := by
      rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
    have hdeg_lt : P.natDegree < K := by
      have hKpos : 0 < K := by
        by_contra hk
        have : K = 0 := by omega
        subst this
        exact hv_ne (funext fun i => i.elim0)
      have hdeg_le : P.natDegree ≤ K - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        calc (Polynomial.C (v i) * Polynomial.X ^ i.1).natDegree
            ≤ (Polynomial.C (v i)).natDegree + (Polynomial.X ^ i.1).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + i.1 := by simp [Polynomial.natDegree_C]
          _ ≤ K - 1 := by omega
      omega
    omega
  apply hv_ne
  funext i
  have hc : P.coeff i.1 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hcoeff : P.coeff i.1 = v i := by
    calc P.coeff i.1
        = ∑ j : Fin K, (Polynomial.C (v j) * Polynomial.X ^ j.1).coeff i.1 := by
          exact map_sum (Polynomial.lcoeff ℝ i.1) _ _
      _ = ∑ j : Fin K, if i.1 = j.1 then v j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      _ = v i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [show i.1 ≠ j.1 from fun h => hji (Fin.ext h.symm)]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact hcoeff.symm.trans hc

/-- **Explicit conjecture #3 (DB-Sp2s unproved speedup)**:
Padé Hankel nonsingularity `H_K ≢ 0` for the DB-Sp2s moment sequence `a`. -/
structure PadeNonsingularityConjecture {R : Type*} [CommRing R]
    (a : ℕ → R) (K : ℕ) : Prop where
  hankel_unit : IsUnit (hankelDet K a)

/-- Unconditional consequence: `PadeNonsingularityConjecture` guarantees unique `[L/K]`
Padé denominator recovery. -/
theorem pade_conjecture_implies_unique {R : Type*} [CommRing R]
    {a : ℕ → R} {K : ℕ} (hP : PadeNonsingularityConjecture a K) (rhs : Fin K → R) :
    ∃! q : Fin K → R, (hankelMatrix K a).mulVec q = rhs :=
  pade_unique_of_isUnit_hankelDet K a hP.hankel_unit rhs

/-! ### 4. Unconditional Non-Vanishing & Numerical Stability on the Siegel Domain -/

open scoped Real

/-- Sum of the symmetric geometric bound `∑_{n ∈ ℤ, n ≠ 0} ρ^|n| = 2ρ/(1-ρ)` for `0 ≤ ρ < 1`. -/
private lemma hasSum_abs_pow (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℤ => if n = 0 then (0 : ℝ) else ρ ^ n.natAbs)
      (2 * ρ / (1 - ρ)) := by
  have hgeom : HasSum (fun k : ℕ => ρ ^ k) (1 - ρ)⁻¹ :=
    hasSum_geometric_of_lt_one hρ0 hρ1
  have hsucc : HasSum (fun k : ℕ => ρ ^ (k + 1)) (ρ / (1 - ρ)) := by
    have h := hgeom.mul_left ρ
    have h' : ρ * (1 - ρ)⁻¹ = ρ / (1 - ρ) := by ring
    rw [h'] at h; exact h.congr_fun fun k => by rw [pow_succ']
  have hpos : HasSum
      (fun n : ℕ => if (n : ℤ) = 0 then (0 : ℝ) else ρ ^ (n : ℤ).natAbs)
      (ρ / (1 - ρ)) := by
    have hsub := hgeom.sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
    have hne : (1 : ℝ) - ρ ≠ 0 := by linarith
    have hval : (1 - ρ)⁻¹ - 1 = ρ / (1 - ρ) := by
      field_simp [hne]; ring
    rw [hval] at hsub; exact hsub.congr_fun fun n => by by_cases hn : n = 0 <;> simp [hn]
  have hneg : HasSum
      (fun n : ℕ => if (-(n + 1) : ℤ) = 0 then (0 : ℝ) else ρ ^ (-(n + 1) : ℤ).natAbs)
      (ρ / (1 - ρ)) := by
    refine hsucc.congr_fun fun n => by
      rw [ite_eq_right (by omega : (-(↑n + 1 : ℤ)) ≠ 0), show (-(↑n + 1 : ℤ)).natAbs = n + 1 by omega]
  have hsum : ρ / (1 - ρ) + ρ / (1 - ρ) = 2 * ρ / (1 - ρ) := by ring
  rw [← hsum]; exact HasSum.of_nat_of_neg_add_one hpos hneg

/-- Pointwise exponential bound `‖ϑ_term n z τ‖ ≤ exp(|n| · (2π|Im z| - π Im τ))`. -/
private lemma norm_jacobiTheta₂_term_le_rho_pow (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    ‖jacobiTheta₂_term n z τ‖ ≤
      Real.exp ((n.natAbs : ℝ) * (2 * π * |z.im| - π * τ.im)) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by simp
  have hsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
    rw [← habs, sq_abs]
  have hcross : -2 * π * (n : ℝ) * z.im ≤ 2 * π * (n.natAbs : ℝ) * |z.im| := by
    have h1 : -((n : ℝ) * z.im) ≤ |(n : ℝ) * z.im| := neg_le_abs _
    have h2 : |(n : ℝ) * z.im| = (n.natAbs : ℝ) * |z.im| := by
      rw [abs_mul, ← habs]
    have h3 : 2 * π * (-((n : ℝ) * z.im)) ≤ 2 * π * |(n : ℝ) * z.im| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h2] at h3
    linarith
  have hm_le : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
    have hm : n.natAbs ≤ n.natAbs ^ 2 := by
      rcases Nat.eq_zero_or_pos n.natAbs with h | h
      · simp [h]
      · have h2 : n.natAbs * 1 ≤ n.natAbs * n.natAbs :=
          Nat.mul_le_mul_left _ (by omega)
        simpa [pow_two] using h2
    exact_mod_cast hm
  have hquad : -π * (n : ℝ) ^ 2 * τ.im ≤ -π * (n.natAbs : ℝ) * τ.im := by
    have hmul : (n.natAbs : ℝ) * τ.im ≤ (n.natAbs : ℝ) ^ 2 * τ.im :=
      mul_le_mul_of_nonneg_right hm_le hτ.le
    have hpi := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
    rw [hsq]
    linarith
  linarith

/-- **Unconditional theta-2 non-vanishing stability (step 1):**
for `Im τ > 0` and `ρ = exp(2π|Im z| - π Im τ) < 1`, `‖ϑ(z,τ) - 1‖ ≤ 2ρ/(1-ρ)`. -/
theorem norm_jacobiTheta₂_sub_one_le (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (hρ : Real.exp (2 * π * |z.im| - π * τ.im) < 1) :
    ‖jacobiTheta₂ z τ - 1‖ ≤
      2 * Real.exp (2 * π * |z.im| - π * τ.im) /
        (1 - Real.exp (2 * π * |z.im| - π * τ.im)) := by
  set ρ : ℝ := Real.exp (2 * π * |z.im| - π * τ.im) with hρeq
  have hρpos : 0 < ρ := by rw [hρeq]; exact Real.exp_pos _
  have hρ1 : ρ < 1 := by rw [hρeq]; exact hρ
  have hsum : HasSum (fun n : ℤ => if n = 0 then (0 : ℝ) else ρ ^ n.natAbs)
      (2 * ρ / (1 - ρ)) := hasSum_abs_pow ρ hρpos.le hρ1
  have hf : HasSum (fun n : ℤ =>
      jacobiTheta₂_term n z τ - (if n = 0 then (1 : ℂ) else 0))
      (jacobiTheta₂ z τ - 1) :=
    (hasSum_jacobiTheta₂_term z hτ).sub (hasSum_ite_eq (0 : ℤ) (1 : ℂ))
  have hbound : ∀ n : ℤ,
      ‖jacobiTheta₂_term n z τ - (if n = 0 then (1 : ℂ) else 0)‖ ≤
        (if n = 0 then (0 : ℝ) else ρ ^ n.natAbs) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [jacobiTheta₂_term]
    · have hnc : (if n = 0 then (1 : ℂ) else 0) = 0 := by simp [hn]
      rw [hnc, sub_zero, ite_eq_right hn]
      have h := norm_jacobiTheta₂_term_le_rho_pow z hτ n
      calc ‖jacobiTheta₂_term n z τ‖
          ≤ Real.exp ((n.natAbs : ℝ) * (2 * π * |z.im| - π * τ.im)) := h
        _ = ρ ^ n.natAbs := by
            rw [hρeq]
            exact Real.exp_nat_mul (2 * π * |z.im| - π * τ.im) n.natAbs
  calc ‖jacobiTheta₂ z τ - 1‖
      = ‖∑' n : ℤ, (jacobiTheta₂_term n z τ - (if n = 0 then (1 : ℂ) else 0))‖ := by
          rw [hf.tsum_eq]
    _ ≤ 2 * ρ / (1 - ρ) := tsum_of_norm_bounded hsum hbound

/-- **Unconditional theta-2 upper bound:** `‖ϑ(z,τ)‖ ≤ 1 + 2ρ/(1-ρ)` for `ρ < 1`. -/
theorem norm_jacobiTheta₂_le_of_rho_lt_one (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (hρ : Real.exp (2 * π * |z.im| - π * τ.im) < 1) :
    ‖jacobiTheta₂ z τ‖ ≤
      1 + 2 * Real.exp (2 * π * |z.im| - π * τ.im) /
        (1 - Real.exp (2 * π * |z.im| - π * τ.im)) := by
  calc ‖jacobiTheta₂ z τ‖
      = ‖(1 : ℂ) + (jacobiTheta₂ z τ - 1)‖ := by
          congr 1
          ring
    _ ≤ ‖(1 : ℂ)‖ + ‖jacobiTheta₂ z τ - 1‖ := norm_add_le _ _
    _ ≤ 1 + 2 * Real.exp (2 * π * |z.im| - π * τ.im) /
        (1 - Real.exp (2 * π * |z.im| - π * τ.im)) := by
          have h := norm_jacobiTheta₂_sub_one_le z hτ hρ
          rw [norm_one]
          linarith

private lemma one_sub_norm_sub_one_le_norm (w : ℂ) :
    (1 : ℝ) - ‖w - 1‖ ≤ ‖w‖ := by
  have h : |‖w‖ - ‖(1 : ℂ)‖| ≤ ‖w - 1‖ := abs_norm_sub_norm_le w 1
  rw [norm_one] at h
  have := (abs_le.mp h).1
  linarith

/-- **Unconditional theta-2 lower bound:** if `ρ < 1/3`, then `0 < 1 - 2ρ/(1-ρ) ≤ ‖ϑ(z,τ)‖`. -/
theorem norm_jacobiTheta₂_ge_of_rho_lt_one_third (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (hρ : Real.exp (2 * π * |z.im| - π * τ.im) < 1 / 3) :
    0 < 1 - 2 * Real.exp (2 * π * |z.im| - π * τ.im) /
        (1 - Real.exp (2 * π * |z.im| - π * τ.im)) ∧
      1 - 2 * Real.exp (2 * π * |z.im| - π * τ.im) /
        (1 - Real.exp (2 * π * |z.im| - π * τ.im)) ≤ ‖jacobiTheta₂ z τ‖ := by
  set ρ : ℝ := Real.exp (2 * π * |z.im| - π * τ.im) with hρeq
  have hρpos : 0 < ρ := by rw [hρeq]; exact Real.exp_pos _
  have hρ3 : ρ < 1 / 3 := by rw [hρeq]; exact hρ
  have hρ1 : ρ < 1 := by linarith
  have hsub : ‖jacobiTheta₂ z τ - 1‖ ≤ 2 * ρ / (1 - ρ) := by
    have h := norm_jacobiTheta₂_sub_one_le z hτ (by rw [← hρeq]; exact hρ1)
    rwa [← hρeq] at h
  have hfrac : 2 * ρ / (1 - ρ) < 1 := by
    have hden : 0 < 1 - ρ := by linarith
    rw [div_lt_iff₀ hden]
    linarith
  have hdist := one_sub_norm_sub_one_le_norm (jacobiTheta₂ z τ)
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional theta-2 non-vanishing:** if `ρ < 1/3`, then `ϑ(z,τ) ≠ 0`. -/
theorem jacobiTheta₂_ne_zero_of_rho_lt_one_third (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (hρ : Real.exp (2 * π * |z.im| - π * τ.im) < 1 / 3) :
    jacobiTheta₂ z τ ≠ 0 := by
  have h := lt_of_lt_of_le (norm_jacobiTheta₂_ge_of_rho_lt_one_third z hτ hρ).1
    (norm_jacobiTheta₂_ge_of_rho_lt_one_third z hτ hρ).2
  intro hθ
  rw [hθ, norm_zero] at h
  linarith

private lemma exp_neg_le_one_eleventh {x : ℝ} (hx : (2.6 : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 11 := by
  have hexp : (11 : ℝ) ≤ Real.exp x := by
    have hsum : (∑ i ∈ Finset.range 8, (2.6 : ℝ) ^ i / i.factorial) ≤ Real.exp 2.6 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 8
    have hnum : (11 : ℝ) ≤ ∑ i ∈ Finset.range 8, (2.6 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (le_trans hnum hsum) (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg]
  have h := (inv_le_inv₀ (Real.exp_pos x) (by norm_num : (0 : ℝ) < 11)).mpr hexp
  simpa [one_div] using h

private lemma exp_neg_le_one_two_hundred_first {x : ℝ} (hx : (5.4 : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 201 := by
  have hexp : (201 : ℝ) ≤ Real.exp x := by
    have hsum : (∑ i ∈ Finset.range 8, (2.7 : ℝ) ^ i / i.factorial) ≤ Real.exp 2.7 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 8
    have hnum : (14.5 : ℝ) ≤ ∑ i ∈ Finset.range 8, (2.7 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h27 : (14.5 : ℝ) ≤ Real.exp 2.7 := le_trans hnum hsum
    have h54 : (201 : ℝ) ≤ Real.exp 5.4 := by
      rw [show (5.4 : ℝ) = 2.7 + 2.7 by norm_num, Real.exp_add]
      nlinarith
    exact le_trans h54 (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg]
  have h := (inv_le_inv₀ (Real.exp_pos x) (by norm_num : (0 : ℝ) < 201)).mpr hexp
  simpa [one_div] using h

private lemma exp_neg_le_seven_twenty_sevenths {x : ℝ} (hx : (1.36 : ℝ) ≤ x) :
    Real.exp (-x) ≤ 7 / 27 := by
  have hexp : (27 / 7 : ℝ) ≤ Real.exp x := by
    have hsum : (∑ i ∈ Finset.range 6, (1.36 : ℝ) ^ i / i.factorial) ≤ Real.exp 1.36 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 6
    have hnum : (27 / 7 : ℝ) ≤ ∑ i ∈ Finset.range 6, (1.36 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (le_trans hnum hsum) (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg]
  have h := (inv_le_inv₀ (Real.exp_pos x) (by norm_num : (0 : ℝ) < 27 / 7)).mpr hexp
  simpa [show (27 / 7 : ℝ)⁻¹ = 7 / 27 by norm_num] using h

private lemma norm_jacobiTheta₂_ge_of_rho_le_one_eleventh (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (hρ : Real.exp (2 * π * |z.im| - π * τ.im) ≤ 1 / 11) :
    (4 : ℝ) / 5 ≤ ‖jacobiTheta₂ z τ‖ := by
  set ρ : ℝ := Real.exp (2 * π * |z.im| - π * τ.im) with hρeq
  have hρle : ρ ≤ 1 / 11 := by rw [hρeq]; exact hρ
  have hρpos : 0 < ρ := by rw [hρeq]; exact Real.exp_pos _
  have hρ1 : ρ < 1 := by linarith
  have hsub : ‖jacobiTheta₂ z τ - 1‖ ≤ 2 * ρ / (1 - ρ) := by
    have h := norm_jacobiTheta₂_sub_one_le z hτ (by rw [← hρeq]; exact hρ1)
    rwa [← hρeq] at h
  have hfrac : 2 * ρ / (1 - ρ) ≤ 1 / 5 := by
    have hden : 0 < 1 - ρ := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [hρle, hρpos]
  have hdist := one_sub_norm_sub_one_le_norm (jacobiTheta₂ z τ)
  linarith

private lemma norm_jacobiTheta₂_bounds_of_rho_le_seven_twenty_sevenths
    (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (hρ : Real.exp (2 * π * |z.im| - π * τ.im) ≤ 7 / 27) :
    (3 : ℝ) / 10 ≤ ‖jacobiTheta₂ z τ‖ ∧
      ‖jacobiTheta₂ z τ‖ ≤ 17 / 10 := by
  set ρ : ℝ := Real.exp (2 * π * |z.im| - π * τ.im) with hρeq
  have hρle : ρ ≤ 7 / 27 := by rw [hρeq]; exact hρ
  have hρpos : 0 < ρ := by rw [hρeq]; exact Real.exp_pos _
  have hρ1 : ρ < 1 := by linarith
  have hsub : ‖jacobiTheta₂ z τ - 1‖ ≤ 2 * ρ / (1 - ρ) := by
    have h := norm_jacobiTheta₂_sub_one_le z hτ (by rw [← hρeq]; exact hρ1)
    rwa [← hρeq] at h
  have hfrac : 2 * ρ / (1 - ρ) ≤ 7 / 10 := by
    have hden : 0 < 1 - ρ := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [hρle, hρpos]
  have hup : ‖jacobiTheta₂ z τ‖ ≤ 1 + 2 * ρ / (1 - ρ) := by
    have h := norm_jacobiTheta₂_le_of_rho_lt_one z hτ (by rw [← hρeq]; exact hρ1)
    rwa [← hρeq] at h
  have hdist := one_sub_norm_sub_one_le_norm (jacobiTheta₂ z τ)
  exact ⟨by linarith, by linarith⟩

private lemma norm_jacobiTheta₂_zero_bounds_of_rho_le_inv_201 (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (hρ : Real.exp (2 * π * |z.im| - π * τ.im) ≤ 1 / 201) :
    (99 : ℝ) / 100 ≤ ‖jacobiTheta₂ z τ‖ ∧
      ‖jacobiTheta₂ z τ - 1‖ ≤ 1 / 100 := by
  set ρ : ℝ := Real.exp (2 * π * |z.im| - π * τ.im) with hρeq
  have hρle : ρ ≤ 1 / 201 := by rw [hρeq]; exact hρ
  have hρpos : 0 < ρ := by rw [hρeq]; exact Real.exp_pos _
  have hρ1 : ρ < 1 := by linarith
  have hsub : ‖jacobiTheta₂ z τ - 1‖ ≤ 2 * ρ / (1 - ρ) := by
    have h := norm_jacobiTheta₂_sub_one_le z hτ (by rw [← hρeq]; exact hρ1)
    rwa [← hρeq] at h
  have hfrac : 2 * ρ / (1 - ρ) ≤ 1 / 100 := by
    have hden : 0 < 1 - ρ := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [hρle, hρpos]
  have hdist := one_sub_norm_sub_one_le_norm (jacobiTheta₂ z τ)
  exact ⟨by linarith, by linarith⟩

/-- **Siegel-domain theta-2 lower bound at `z = 0`:** `4/5 ≤ ‖ϑ(0,τ)‖` for `Im τ ≥ √3/2`. -/
theorem norm_jacobiTheta₂_zero_siegel_ge {τ : ℂ} (hτ : Real.sqrt 3 / 2 ≤ τ.im) :
    (4 : ℝ) / 5 ≤ ‖jacobiTheta₂ 0 τ‖ := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hτpos : 0 < τ.im := by linarith
  have hsqrt : (1.73 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hτ2 : (1.73 : ℝ) / 2 ≤ τ.im := by linarith
  have hmul : (3.14 : ℝ) * ((1.73 : ℝ) / 2) ≤ π * τ.im :=
    mul_le_mul hpi.le hτ2 (by norm_num) Real.pi_pos.le
  have hx : (2.6 : ℝ) ≤ π * τ.im := by linarith
  have hρ : Real.exp (2 * π * |(0 : ℂ).im| - π * τ.im) ≤ 1 / 11 := by
    have harg : 2 * π * |(0 : ℂ).im| - π * τ.im = -(π * τ.im) := by
      rw [show (0 : ℂ).im = 0 by simp, abs_zero]
      ring
    rw [harg]
    exact exp_neg_le_one_eleventh hx
  exact norm_jacobiTheta₂_ge_of_rho_le_one_eleventh (0 : ℂ) hτpos hρ

/-- **Siegel-domain non-vanishing at `z = 0`:** `ϑ(0,τ) ≠ 0` for `Im τ ≥ √3/2`. -/
theorem jacobiTheta₂_zero_siegel_ne_zero {τ : ℂ} (hτ : Real.sqrt 3 / 2 ≤ τ.im) :
    jacobiTheta₂ 0 τ ≠ 0 := by
  have h := norm_jacobiTheta₂_zero_siegel_ge hτ
  intro h0
  rw [h0, norm_zero] at h
  linarith

/-- **Siegel-domain doubled-argument bounds:** `99/100 ≤ ‖ϑ(0,2τ)‖` and
`‖ϑ(0,2τ) - 1‖ ≤ 1/100` for `Im τ ≥ √3/2`. -/
theorem norm_jacobiTheta₂_zero_double_siegel_bounds {τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) :
    (99 : ℝ) / 100 ≤ ‖jacobiTheta₂ 0 (2 * τ)‖ ∧
      ‖jacobiTheta₂ 0 (2 * τ) - 1‖ ≤ 1 / 100 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hτpos : 0 < τ.im := by linarith
  have him : (2 * τ).im = 2 * τ.im := by simp
  have h2τpos : 0 < (2 * τ).im := by rw [him]; linarith
  have hsqrt : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hsq : (3.14 : ℝ) * 1.732 ≤ π * Real.sqrt 3 :=
    mul_le_mul hpi.le hsqrt (by norm_num) Real.pi_pos.le
  have h2im : Real.sqrt 3 ≤ 2 * τ.im := by linarith
  have hπτ : π * Real.sqrt 3 ≤ π * (2 * τ.im) :=
    mul_le_mul_of_nonneg_left h2im Real.pi_pos.le
  have hx : (5.4 : ℝ) ≤ π * (2 * τ.im) := by linarith
  have hρ : Real.exp (2 * π * |(0 : ℂ).im| - π * (2 * τ).im) ≤ 1 / 201 := by
    have harg : 2 * π * |(0 : ℂ).im| - π * (2 * τ).im = -(π * (2 * τ.im)) := by
      rw [show (0 : ℂ).im = 0 by simp, abs_zero, him]
      ring
    rw [harg]
    exact exp_neg_le_one_two_hundred_first hx
  exact norm_jacobiTheta₂_zero_bounds_of_rho_le_inv_201 (0 : ℂ) h2τpos hρ

/-- **Siegel-domain doubled-argument lower bound:** `99/100 ≤ ‖ϑ(0,2τ)‖`. -/
theorem norm_jacobiTheta₂_zero_double_siegel_ge {τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) :
    (99 : ℝ) / 100 ≤ ‖jacobiTheta₂ 0 (2 * τ)‖ :=
  (norm_jacobiTheta₂_zero_double_siegel_bounds hτ).1

/-- **Siegel-domain doubled-argument proximity to `1`:** `‖ϑ(0,2τ) - 1‖ ≤ 1/100`. -/
theorem norm_jacobiTheta₂_zero_double_siegel_sub_one_le {τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) :
    ‖jacobiTheta₂ 0 (2 * τ) - 1‖ ≤ 1 / 100 :=
  (norm_jacobiTheta₂_zero_double_siegel_bounds hτ).2

/-- **Siegel-domain doubled-argument non-vanishing:** `ϑ(0,2τ) ≠ 0`. -/
theorem jacobiTheta₂_zero_double_siegel_ne_zero {τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) :
    jacobiTheta₂ 0 (2 * τ) ≠ 0 := by
  have h := norm_jacobiTheta₂_zero_double_siegel_ge hτ
  intro h0
  rw [h0, norm_zero] at h
  linarith

/-- **All dyadic doubles `2^(k+1) τ` stay bounded away from zero:** for every `k : ℕ`,
`99/100 ≤ ‖ϑ(0, 2^(k+1) τ)‖` on the Siegel domain. -/
theorem norm_jacobiTheta₂_zero_pow_two_siegel_ge {τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) (k : ℕ) :
    (99 : ℝ) / 100 ≤ ‖jacobiTheta₂ 0 ((2 : ℂ) ^ (k + 1) * τ)‖ := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hτnonneg : 0 ≤ τ.im := by linarith
  have hpowcast : ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by
    simp
  have him : (((2 : ℂ) ^ k) * τ).im = (2 : ℝ) ^ k * τ.im := by
    rw [hpowcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hbase : Real.sqrt 3 / 2 ≤ (((2 : ℂ) ^ k) * τ).im := by
    rw [him]
    have h1 : τ.im ≤ (2 : ℝ) ^ k * τ.im := by nlinarith [h12, hτnonneg]
    linarith
  have heq : (2 : ℂ) ^ (k + 1) * τ = 2 * (((2 : ℂ) ^ k) * τ) := by
    rw [pow_succ']
    ring
  rw [heq]
  exact norm_jacobiTheta₂_zero_double_siegel_ge hbase

/-- **All dyadic doubles `2^(k+1) τ` are nonzero:** `ϑ(0, 2^(k+1) τ) ≠ 0` for all `k`. -/
theorem jacobiTheta₂_zero_pow_two_siegel_ne_zero {τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) (k : ℕ) :
    jacobiTheta₂ 0 ((2 : ℂ) ^ (k + 1) * τ) ≠ 0 := by
  have h := norm_jacobiTheta₂_zero_pow_two_siegel_ge hτ k
  intro h0
  rw [h0, norm_zero] at h
  linarith

/-- **Siegel-domain strip bounds:** if `Im τ ≥ √3/2` and `|Im z| ≤ Im τ / 4`, then
`3/10 ≤ ‖ϑ(z,τ)‖ ≤ 17/10`. -/
theorem norm_jacobiTheta₂_strip_siegel_ge {z τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) (hz : |z.im| ≤ τ.im / 4) :
    (3 : ℝ) / 10 ≤ ‖jacobiTheta₂ z τ‖ ∧
      ‖jacobiTheta₂ z τ‖ ≤ 17 / 10 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hτpos : 0 < τ.im := by linarith
  have harg1 : 2 * π * |z.im| - π * τ.im ≤ -π * τ.im / 2 := by
    have hmul : 2 * π * |z.im| ≤ 2 * π * (τ.im / 4) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have hsqrt : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hm : (3.1415 : ℝ) * 1.732 ≤ π * Real.sqrt 3 :=
    mul_le_mul hpi.le hsqrt (by norm_num) Real.pi_pos.le
  have hπτ : π * (Real.sqrt 3 / 2) ≤ π * τ.im :=
    mul_le_mul_of_nonneg_left hτ Real.pi_pos.le
  have harg2 : -π * τ.im / 2 ≤ -1.36 := by linarith
  have hρ : Real.exp (2 * π * |z.im| - π * τ.im) ≤ 7 / 27 := by
    have hle : Real.exp (2 * π * |z.im| - π * τ.im) ≤ Real.exp (-1.36) :=
      Real.exp_le_exp.mpr (by linarith)
    exact le_trans hle (exp_neg_le_seven_twenty_sevenths (by norm_num))
  exact norm_jacobiTheta₂_bounds_of_rho_le_seven_twenty_sevenths z hτpos hρ

/-- **Siegel-domain strip bound for real `z`:** if `Im z = 0` and `Im τ ≥ √3/2`, then
`4/5 ≤ ‖ϑ(z,τ)‖`. -/
theorem norm_jacobiTheta₂_strip_siegel_real_ge {z τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) (hz : z.im = 0) :
    (4 : ℝ) / 5 ≤ ‖jacobiTheta₂ z τ‖ := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hτpos : 0 < τ.im := by linarith
  have hsqrt : (1.73 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hτ2 : (1.73 : ℝ) / 2 ≤ τ.im := by linarith
  have hmul : (3.14 : ℝ) * ((1.73 : ℝ) / 2) ≤ π * τ.im :=
    mul_le_mul hpi.le hτ2 (by norm_num) Real.pi_pos.le
  have hx : (2.6 : ℝ) ≤ π * τ.im := by linarith
  have hρ : Real.exp (2 * π * |z.im| - π * τ.im) ≤ 1 / 11 := by
    have harg : 2 * π * |z.im| - π * τ.im = -(π * τ.im) := by
      rw [hz, abs_zero]
      ring
    rw [harg]
    exact exp_neg_le_one_eleventh hx
  exact norm_jacobiTheta₂_ge_of_rho_le_one_eleventh z hτpos hρ

/-- **Exact certified doubling step:** for `Im τ ≥ √3/2` and all `z : ℂ`,
`ϑ(2z, 2τ) = (ϑ(z,τ)² + ϑ(z+1/2,τ)²) / (2 ϑ(0,2τ))`. -/
theorem jacobiTheta₂_doubling_step_exact (z : ℂ) {τ : ℂ}
    (hτ : Real.sqrt 3 / 2 ≤ τ.im) :
    jacobiTheta₂ (2 * z) (2 * τ) =
      (jacobiTheta₂ z τ ^ 2 + jacobiTheta₂ (z + 1 / 2) τ ^ 2) /
        (2 * jacobiTheta₂ 0 (2 * τ)) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hτpos : 0 < τ.im := by linarith
  have hD : jacobiTheta₂ 0 (2 * τ) ≠ 0 := jacobiTheta₂_zero_double_siegel_ne_zero hτ
  have h := complex_jacobiTheta2_duplication z hτpos
  rw [eq_div_iff (mul_ne_zero (by norm_num) hD)]
  calc jacobiTheta₂ (2 * z) (2 * τ) * (2 * jacobiTheta₂ 0 (2 * τ))
      = 2 * (jacobiTheta₂ (2 * z) (2 * τ) * jacobiTheta₂ 0 (2 * τ)) := by ring
    _ = 2 * ((jacobiTheta₂ z τ ^ 2 + jacobiTheta₂ (z + 1 / 2) τ ^ 2) / 2) := by
          rw [h]
    _ = jacobiTheta₂ z τ ^ 2 + jacobiTheta₂ (z + 1 / 2) τ ^ 2 := by ring

/-! ### 5. Certified Perturbation & Iterated Doubling Error Bounds -/

/-- **Certified perturbation bound for one doubling step**
`T' = (S₁'² + S₂'²)/(2D')` versus `T = (S₁² + S₂²)/(2D)`. -/
theorem doubling_step_perturbation_bound
    {S₁ S₂ D S₁' S₂' D' : ℂ} {c M ε δ : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδc : δ < c)
    (hD : c ≤ ‖D‖) (hS₁ : ‖S₁‖ ≤ M) (hS₂ : ‖S₂‖ ≤ M)
    (hS₁p : ‖S₁' - S₁‖ ≤ ε) (hS₂p : ‖S₂' - S₂‖ ≤ ε) (hDp : ‖D' - D‖ ≤ δ) :
    ‖(S₁' ^ 2 + S₂' ^ 2) / (2 * D') - (S₁ ^ 2 + S₂ ^ 2) / (2 * D)‖ ≤
      ε * (2 * M + ε) / (c - δ) + M ^ 2 * δ / (c * (c - δ)) := by
  have hcd : 0 < c - δ := by linarith
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le hc hD
  have hDne : D ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hDpos
    linarith
  have hD'norm : c - δ ≤ ‖D'‖ := by
    have h := abs_norm_sub_norm_le D' D
    have h2 : |‖D'‖ - ‖D‖| ≤ δ := le_trans h hDp
    have := (abs_le.mp h2).1
    linarith
  have hD'pos : 0 < ‖D'‖ := lt_of_lt_of_le hcd hD'norm
  have hD'ne : D' ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hD'pos
    linarith
  have hS₁'norm : ‖S₁'‖ ≤ M + ε := by
    calc ‖S₁'‖ = ‖S₁ + (S₁' - S₁)‖ := by congr 1; ring
      _ ≤ ‖S₁‖ + ‖S₁' - S₁‖ := norm_add_le _ _
      _ ≤ M + ε := add_le_add hS₁ hS₁p
  have hS₂'norm : ‖S₂'‖ ≤ M + ε := by
    calc ‖S₂'‖ = ‖S₂ + (S₂' - S₂)‖ := by congr 1; ring
      _ ≤ ‖S₂‖ + ‖S₂' - S₂‖ := norm_add_le _ _
      _ ≤ M + ε := add_le_add hS₂ hS₂p
  have hN : ‖S₁ ^ 2 + S₂ ^ 2‖ ≤ 2 * M ^ 2 := by
    calc ‖S₁ ^ 2 + S₂ ^ 2‖ ≤ ‖S₁ ^ 2‖ + ‖S₂ ^ 2‖ := norm_add_le _ _
      _ = ‖S₁‖ ^ 2 + ‖S₂‖ ^ 2 := by simp [norm_pow]
      _ ≤ M ^ 2 + M ^ 2 := add_le_add
            (pow_le_pow_left₀ (norm_nonneg _) hS₁ 2)
            (pow_le_pow_left₀ (norm_nonneg _) hS₂ 2)
      _ = 2 * M ^ 2 := by ring
  have hsq₁ : ‖S₁' ^ 2 - S₁ ^ 2‖ ≤ ε * (2 * M + ε) := by
    have heq : S₁' ^ 2 - S₁ ^ 2 = (S₁' - S₁) * (S₁' + S₁) := by ring
    calc ‖S₁' ^ 2 - S₁ ^ 2‖ = ‖(S₁' - S₁) * (S₁' + S₁)‖ := by rw [heq]
      _ = ‖S₁' - S₁‖ * ‖S₁' + S₁‖ := norm_mul _ _
      _ ≤ ε * (2 * M + ε) := by
          apply mul_le_mul hS₁p _ (norm_nonneg _) hε
          calc ‖S₁' + S₁‖ ≤ ‖S₁'‖ + ‖S₁‖ := norm_add_le _ _
            _ ≤ (M + ε) + M := add_le_add hS₁'norm hS₁
            _ = 2 * M + ε := by ring
  have hsq₂ : ‖S₂' ^ 2 - S₂ ^ 2‖ ≤ ε * (2 * M + ε) := by
    have heq : S₂' ^ 2 - S₂ ^ 2 = (S₂' - S₂) * (S₂' + S₂) := by ring
    calc ‖S₂' ^ 2 - S₂ ^ 2‖ = ‖(S₂' - S₂) * (S₂' + S₂)‖ := by rw [heq]
      _ = ‖S₂' - S₂‖ * ‖S₂' + S₂‖ := norm_mul _ _
      _ ≤ ε * (2 * M + ε) := by
          apply mul_le_mul hS₂p _ (norm_nonneg _) hε
          calc ‖S₂' + S₂‖ ≤ ‖S₂'‖ + ‖S₂‖ := norm_add_le _ _
            _ ≤ (M + ε) + M := add_le_add hS₂'norm hS₂
            _ = 2 * M + ε := by ring
  have hΔN : ‖(S₁' ^ 2 + S₂' ^ 2) - (S₁ ^ 2 + S₂ ^ 2)‖ ≤ 2 * ε * (2 * M + ε) := by
    calc ‖(S₁' ^ 2 + S₂' ^ 2) - (S₁ ^ 2 + S₂ ^ 2)‖
        = ‖(S₁' ^ 2 - S₁ ^ 2) + (S₂' ^ 2 - S₂ ^ 2)‖ := by congr 1; ring
      _ ≤ ‖S₁' ^ 2 - S₁ ^ 2‖ + ‖S₂' ^ 2 - S₂ ^ 2‖ := norm_add_le _ _
      _ ≤ ε * (2 * M + ε) + ε * (2 * M + ε) := add_le_add hsq₁ hsq₂
      _ = 2 * ε * (2 * M + ε) := by ring
  have hdecomp : (S₁' ^ 2 + S₂' ^ 2) / (2 * D') - (S₁ ^ 2 + S₂ ^ 2) / (2 * D)
      = ((S₁' ^ 2 + S₂' ^ 2) - (S₁ ^ 2 + S₂ ^ 2)) / (2 * D')
        + (S₁ ^ 2 + S₂ ^ 2) * (D - D') / (2 * D * D') := by
    field_simp [hDne, hD'ne]
    ring
  have hterm1 : ‖((S₁' ^ 2 + S₂' ^ 2) - (S₁ ^ 2 + S₂ ^ 2)) / (2 * D')‖
      ≤ ε * (2 * M + ε) / (c - δ) := by
    rw [norm_div]
    have h2 : ‖(2 : ℂ) * D'‖ = 2 * ‖D'‖ := by
      rw [norm_mul, Complex.norm_two]
    rw [h2]
    have hstep := div_le_div₀ (a := ‖(S₁' ^ 2 + S₂' ^ 2) - (S₁ ^ 2 + S₂ ^ 2)‖)
      (b := 2 * ‖D'‖) (c := 2 * ε * (2 * M + ε)) (d := 2 * (c - δ))
      (mul_nonneg (mul_nonneg (by norm_num) hε) (by linarith)) hΔN
      (mul_pos (by norm_num) hcd) (by linarith)
    have hval : (2 * ε * (2 * M + ε)) / (2 * (c - δ)) =
        ε * (2 * M + ε) / (c - δ) := by
      have hcdne : c - δ ≠ 0 := ne_of_gt hcd
      field_simp [hcdne]
    linarith [hstep, hval]
  have hδ' : ‖D - D'‖ ≤ δ := by
    rw [show D - D' = -(D' - D) by ring, norm_neg]
    exact hDp
  have hNδ : ‖S₁ ^ 2 + S₂ ^ 2‖ * ‖D - D'‖ ≤ 2 * M ^ 2 * δ := by
    exact mul_le_mul hN hδ' (norm_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg M))
  have hden : 2 * c * (c - δ) ≤ ‖(2 : ℂ) * D * D'‖ := by
    have hnorm : ‖(2 : ℂ) * D * D'‖ = 2 * ‖D‖ * ‖D'‖ := by
      rw [norm_mul, norm_mul, Complex.norm_two]
    rw [hnorm]
    have h1 : c * (c - δ) ≤ ‖D‖ * ‖D'‖ :=
      mul_le_mul hD hD'norm hcd.le hDpos.le
    linarith
  have hterm2 : ‖(S₁ ^ 2 + S₂ ^ 2) * (D - D') / (2 * D * D')‖
      ≤ M ^ 2 * δ / (c * (c - δ)) := by
    have hnorm : ‖(S₁ ^ 2 + S₂ ^ 2) * (D - D') / (2 * D * D')‖
        = ‖S₁ ^ 2 + S₂ ^ 2‖ * ‖D - D'‖ / (2 * ‖D‖ * ‖D'‖) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_two]
    rw [hnorm]
    have hden' : 2 * c * (c - δ) ≤ 2 * ‖D‖ * ‖D'‖ := by
      have h1 : c * (c - δ) ≤ ‖D‖ * ‖D'‖ := mul_le_mul hD hD'norm hcd.le hDpos.le
      linarith
    have hstep := div_le_div₀ (a := ‖S₁ ^ 2 + S₂ ^ 2‖ * ‖D - D'‖)
      (b := 2 * ‖D‖ * ‖D'‖) (c := 2 * M ^ 2 * δ) (d := 2 * c * (c - δ))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) hδ) hNδ
      (mul_pos (mul_pos (by norm_num) hc) hcd) hden'
    have hval : (2 * M ^ 2 * δ) / (2 * c * (c - δ)) =
        M ^ 2 * δ / (c * (c - δ)) := by
      have hcne : c ≠ 0 := ne_of_gt hc
      have hcdne : c - δ ≠ 0 := ne_of_gt hcd
      field_simp [hcne, hcdne]
    linarith [hstep, hval]
  rw [hdecomp]
  exact le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)

/-- One-step quadratic error recurrence for the doubling map. -/
noncomputable def doublingErrorStep (M c ε δ e : ℝ) : ℝ :=
  max e ε * (2 * M + max e ε) / (c - δ) + M ^ 2 * δ / (c * (c - δ))

/-- Exact `d`-fold iterate of the doubling error recurrence. -/
noncomputable def doublingErrorIter (M c ε δ : ℝ) : ℕ → ℝ
  | 0 => ε
  | n + 1 => doublingErrorStep M c ε δ (doublingErrorIter M c ε δ n)

private lemma doublingErrorIter_nonneg {M c ε δ : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδc : δ < c) (n : ℕ) :
    0 ≤ doublingErrorIter M c ε δ n := by
  induction n with
  | zero => exact hε
  | succ n ih =>
      have hcd : 0 < c - δ := by linarith
      have hx : 0 ≤ max (doublingErrorIter M c ε δ n) ε := le_max_of_le_right hε
      have h1 : 0 ≤ max (doublingErrorIter M c ε δ n) ε *
          (2 * M + max (doublingErrorIter M c ε δ n) ε) / (c - δ) :=
        div_nonneg (mul_nonneg hx (by linarith)) hcd.le
      have h2 : 0 ≤ M ^ 2 * δ / (c * (c - δ)) :=
        div_nonneg (mul_nonneg (sq_nonneg M) hδ) (mul_pos hc hcd).le
      show 0 ≤ doublingErrorStep M c ε δ (doublingErrorIter M c ε δ n)
      rw [doublingErrorStep]
      linarith

/-- **Certified iterated doubling error bound:** any `d`-step doubling computation whose true
inputs satisfy `‖S₁‖, ‖S₂‖ ≤ M`, `‖D‖ ≥ c`, whose denominator errors are at most `δ < c`, whose
`S₂` inputs and initial `S₁` error are at most `ε`, and whose steps are exact doubling steps,
has final error at most `doublingErrorIter M c ε δ d`. -/
theorem doubling_iter_error_bound
    (d : ℕ) {M c ε δ : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδc : δ < c)
    {S₁ S₂ D S₁' S₂' D' : ℕ → ℂ}
    (hS₁ : ∀ n < d, ‖S₁ n‖ ≤ M) (hS₂ : ∀ n < d, ‖S₂ n‖ ≤ M)
    (hD : ∀ n < d, c ≤ ‖D n‖)
    (hDp : ∀ n < d, ‖D' n - D n‖ ≤ δ)
    (hS₂p : ∀ n < d, ‖S₂' n - S₂ n‖ ≤ ε)
    (hS₁zero : ‖S₁' 0 - S₁ 0‖ ≤ ε)
    (hstep : ∀ n < d, S₁ (n + 1) = (S₁ n ^ 2 + S₂ n ^ 2) / (2 * D n))
    (hstep' : ∀ n < d, S₁' (n + 1) = (S₁' n ^ 2 + S₂' n ^ 2) / (2 * D' n)) :
    ‖S₁' d - S₁ d‖ ≤ doublingErrorIter M c ε δ d := by
  revert hS₁ hS₂ hD hDp hS₂p hS₁zero hstep hstep'
  induction d with
  | zero =>
      intro hS₁ hS₂ hD hDp hS₂p hS₁zero hstep hstep'
      exact hS₁zero
  | succ d ih =>
      intro hS₁ hS₂ hD hDp hS₂p hS₁zero hstep hstep'
      have hd : d < d + 1 := Nat.lt_succ_self d
      have hErr : ‖S₁' d - S₁ d‖ ≤ doublingErrorIter M c ε δ d :=
        ih (fun n hn => hS₁ n (Nat.lt_trans hn hd))
           (fun n hn => hS₂ n (Nat.lt_trans hn hd))
           (fun n hn => hD n (Nat.lt_trans hn hd))
           (fun n hn => hDp n (Nat.lt_trans hn hd))
           (fun n hn => hS₂p n (Nat.lt_trans hn hd))
           hS₁zero
           (fun n hn => hstep n (Nat.lt_trans hn hd))
           (fun n hn => hstep' n (Nat.lt_trans hn hd))
      have hεmax : 0 ≤ max (doublingErrorIter M c ε δ d) ε := le_max_of_le_right hε
      have hstepb := doubling_step_perturbation_bound
        (S₁ := S₁ d) (S₂ := S₂ d) (D := D d)
        (S₁' := S₁' d) (S₂' := S₂' d) (D' := D' d)
        hc hM hεmax hδ hδc
        (hD d hd) (hS₁ d hd) (hS₂ d hd)
        (le_trans hErr (le_max_left _ _))
        (le_trans (hS₂p d hd) (le_max_right _ _))
        (hDp d hd)
      calc ‖S₁' (d + 1) - S₁ (d + 1)‖
          = ‖(S₁' d ^ 2 + S₂' d ^ 2) / (2 * D' d) -
              (S₁ d ^ 2 + S₂ d ^ 2) / (2 * D d)‖ := by
                rw [hstep' d hd, hstep d hd]
        _ ≤ doublingErrorStep M c ε δ (doublingErrorIter M c ε δ d) := by
              simpa [doublingErrorStep] using hstepb
        _ = doublingErrorIter M c ε δ (d + 1) := by
              rw [doublingErrorIter]

end DbSp2sClean.UnprovedConjectures
