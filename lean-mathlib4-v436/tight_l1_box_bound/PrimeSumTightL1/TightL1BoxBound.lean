import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global Weighted-`ℓ¹` Monomial-Phase Box Bound (`tight_l1`)

Proves the volume-factor-free global weighted-`ℓ¹` transfer inequality over `ℤ^D`:
given a weight `w_D(B, z) = (1 + ‖z‖_∞ / B)^p` (specialized to `p = 4`), an indicator
`indBox B z = 1_{[0, B)^D}(z)`, and a global approximation `A : (Fin D → ℤ) → ℂ` with
`∑' z, w_D(B, z) * ‖A z - indBox B z‖ ≤ ε`, any integrand satisfying
`‖f z‖ ≤ M_f * w_D(B, z)` satisfies
`‖∑' z, f z * (A z - indBox B z)‖ ≤ ε * M_f`,
with no extra `B^D` volume factor.

Also proves:
1. Monomial-phase bound with nonnegative axis shifts `0 ≤ L_shift j ≤ L_max`:
   `‖(∏ j, (z j + L_shift j)^(γ j)) * exp(2πi Φ(z))‖ ≤ (B + L_max)^d_m * w_D(B, z)`
   for `∑ j, γ j ≤ d_m ≤ p` and `1 ≤ B + L_max`.
2. Finite-sum bound over at most `boxes_max` boxes (both summed and disjoint-union forms):
   `≤ (boxes_max : ℝ) * ε * M_f`.
3. Guard-bit absorption check for `boxes_max ≤ 2^11` and `ε ≤ 2^{-(P_0 + 24 + d_m * L_box_bits)}`.
-/

namespace PrimeSumTightL1.TightL1BoxBound

open scoped BigOperators
open Complex Real

/-- `ℓ^∞` norm of an integer lattice point `z : Fin D → ℤ`, valued in `ℝ`. -/
def infNormInt {D : ℕ} (z : Fin D → ℤ) : ℝ :=
  ((Finset.univ.sup fun j : Fin D => (z j).natAbs : ℕ) : ℝ)

lemma infNormInt_nonneg {D : ℕ} (z : Fin D → ℤ) : 0 ≤ infNormInt z := by
  unfold infNormInt
  exact Nat.cast_nonneg _

lemma abs_coord_le_infNormInt {D : ℕ} (z : Fin D → ℤ) (j : Fin D) :
    |(z j : ℝ)| ≤ infNormInt z := by
  unfold infNormInt
  have h1 : (z j).natAbs ≤ Finset.univ.sup fun k : Fin D => (z k).natAbs :=
    Finset.le_sup (f := fun k : Fin D => (z k).natAbs) (Finset.mem_univ j)
  have h2 : |(z j : ℝ)| = ((z j).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  rw [h2]
  exact_mod_cast h1

/-- Generalized polynomial lattice weight `w_{D,p}(B, z) = (1 + ‖z‖_∞ / B)^p`. -/
noncomputable def weightDP {D : ℕ} (p : ℕ) (B : ℝ) (z : Fin D → ℤ) : ℝ :=
  (1 + infNormInt z / B) ^ p

/-- Quartic lattice weight `w_D(B, z) = (1 + ‖z‖_∞ / B)^4`. -/
noncomputable def weightD {D : ℕ} (B : ℝ) (z : Fin D → ℤ) : ℝ :=
  weightDP 4 B z

lemma one_le_one_add_infNorm_div {D : ℕ} {B : ℝ} (hB : 0 < B) (z : Fin D → ℤ) :
    1 ≤ 1 + infNormInt z / B := by
  have : 0 ≤ infNormInt z / B := div_nonneg (infNormInt_nonneg z) hB.le
  linarith

lemma weightDP_nonneg {D : ℕ} (p : ℕ) {B : ℝ} (hB : 0 < B) (z : Fin D → ℤ) :
    0 ≤ weightDP p B z :=
  pow_nonneg (by linarith [one_le_one_add_infNorm_div hB z]) p

/-- Indicator function of the half-open discrete box `[0, B)^D ∩ ℤ^D`, valued in `ℂ`. -/
noncomputable def indBox {D : ℕ} (B : ℝ) (z : Fin D → ℤ) : ℂ :=
  if ∀ j : Fin D, (0 : ℝ) ≤ (z j : ℝ) ∧ (z j : ℝ) < B then 1 else 0

/-- Shifted-coordinate monomial times unit-modulus phase `z^γ * exp(2πi Φ(z))`. -/
noncomputable def monomialPhaseShifted {D : ℕ} (L_shift : Fin D → ℝ) (γ : Fin D → ℕ)
    (Φ : (Fin D → ℤ) → ℝ) (z : Fin D → ℤ) : ℂ :=
  (∏ j : Fin D, ((z j : ℂ) + (L_shift j : ℂ)) ^ (γ j)) *
    Complex.exp (2 * Real.pi * Complex.I * (Φ z : ℂ))

/-- Pointwise shifted-monomial dominance by `max_coord^d_m * w_{D,p}(B, z)`. -/
theorem norm_monomialPhaseShifted_le {D p d_m : ℕ} {B L_max : ℝ}
    {L_shift : Fin D → ℝ} {γ : Fin D → ℕ} (Φ : (Fin D → ℤ) → ℝ)
    (hB : 0 < B) (hL_nonneg : ∀ j, 0 ≤ L_shift j) (hL_le : ∀ j, L_shift j ≤ L_max)
    (hL_max_nn : 0 ≤ L_max) (hM_ge_one : 1 ≤ B + L_max)
    (hdeg : (∑ j : Fin D, γ j) ≤ d_m) (hdp : d_m ≤ p) (z : Fin D → ℤ) :
    ‖monomialPhaseShifted L_shift γ Φ z‖ ≤ (B + L_max) ^ d_m * weightDP p B z := by
  unfold monomialPhaseShifted weightDP
  have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * (Φ z : ℂ))‖ = 1 := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (Φ z : ℂ) = ((2 * Real.pi * Φ z : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hphase, mul_one, norm_prod]
  have hbase_ge_one : 1 ≤ 1 + infNormInt z / B := one_le_one_add_infNorm_div hB z
  have hcoord : ∀ j : Fin D,
      ‖((z j : ℂ) + (L_shift j : ℂ))‖ ≤ (B + L_max) * (1 + infNormInt z / B) := by
    intro j
    have hcast : ((z j : ℂ) + (L_shift j : ℂ)) = (((z j : ℝ) + L_shift j : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have habs : |(z j : ℝ) + L_shift j| ≤ infNormInt z + L_max := by
      calc |(z j : ℝ) + L_shift j|
          ≤ |(z j : ℝ)| + |L_shift j| := abs_add_le _ _
        _ = |(z j : ℝ)| + L_shift j := by rw [abs_of_nonneg (hL_nonneg j)]
        _ ≤ infNormInt z + L_max := add_le_add (abs_coord_le_infNormInt z j) (hL_le j)
    have hlin : infNormInt z + L_max ≤ (B + L_max) * (1 + infNormInt z / B) := by
      have hmul : (B + L_max) * (1 + infNormInt z / B) =
          B + L_max + infNormInt z + L_max * (infNormInt z / B) := by
        field_simp [hB.ne']; ring
      have hnn : 0 ≤ L_max * (infNormInt z / B) :=
        mul_nonneg hL_max_nn (div_nonneg (infNormInt_nonneg z) hB.le)
      linarith
    exact le_trans habs hlin
  calc ∏ j : Fin D, ‖((z j : ℂ) + (L_shift j : ℂ)) ^ (γ j)‖
      = ∏ j : Fin D, ‖((z j : ℂ) + (L_shift j : ℂ))‖ ^ (γ j) := by
        refine Finset.prod_congr rfl fun j _ => norm_pow _ _
    _ ≤ ∏ j : Fin D, ((B + L_max) * (1 + infNormInt z / B)) ^ (γ j) := by
        gcongr with j _
        exact hcoord j
    _ = ((B + L_max) * (1 + infNormInt z / B)) ^ (∑ j : Fin D, γ j) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (B + L_max) ^ (∑ j : Fin D, γ j) * (1 + infNormInt z / B) ^ (∑ j : Fin D, γ j) :=
        mul_pow _ _ _
    _ ≤ (B + L_max) ^ d_m * (1 + infNormInt z / B) ^ p :=
        mul_le_mul (pow_le_pow_right₀ hM_ge_one hdeg)
          (pow_le_pow_right₀ hbase_ge_one (le_trans hdeg hdp))
          (by positivity) (by positivity)

/-- **Single-box global weighted-`ℓ¹` bound (`tight_l1`, no `B^D` volume factor).** -/
theorem tight_l1_single_box_tsum {D p : ℕ} {B M_f ε : ℝ}
    {f A ind : (Fin D → ℤ) → ℂ}
    (hM_nn : 0 ≤ M_f)
    (hf_dom : ∀ z, ‖f z‖ ≤ M_f * weightDP p B z)
    (hsum_err : Summable fun z => weightDP p B z * ‖A z - ind z‖)
    (hε : (∑' z, weightDP p B z * ‖A z - ind z‖) ≤ ε) :
    Summable (fun z => f z * (A z - ind z)) ∧
      ‖∑' z, f z * (A z - ind z)‖ ≤ ε * M_f := by
  have hpoint : ∀ z, ‖f z * (A z - ind z)‖ ≤ M_f * (weightDP p B z * ‖A z - ind z‖) := by
    intro z
    rw [norm_mul]
    calc ‖f z‖ * ‖A z - ind z‖
        ≤ (M_f * weightDP p B z) * ‖A z - ind z‖ :=
          mul_le_mul_of_nonneg_right (hf_dom z) (norm_nonneg _)
      _ = M_f * (weightDP p B z * ‖A z - ind z‖) := by ring
  have hmaj_sum : Summable fun z => M_f * (weightDP p B z * ‖A z - ind z‖) :=
    hsum_err.mul_left M_f
  have hf_sum_norm : Summable fun z => ‖f z * (A z - ind z)‖ :=
    Summable.of_nonneg_of_le (fun z => norm_nonneg _) hpoint hmaj_sum
  have hf_sum : Summable fun z => f z * (A z - ind z) := hf_sum_norm.of_norm
  refine ⟨hf_sum, ?_⟩
  calc ‖∑' z, f z * (A z - ind z)‖
      ≤ ∑' z, ‖f z * (A z - ind z)‖ := norm_tsum_le_tsum_norm hf_sum_norm
    _ ≤ ∑' z, M_f * (weightDP p B z * ‖A z - ind z‖) :=
        hf_sum_norm.tsum_le_tsum hpoint hmaj_sum
    _ = M_f * ∑' z, weightDP p B z * ‖A z - ind z‖ := tsum_mul_left
    _ ≤ M_f * ε := mul_le_mul_of_nonneg_left hε hM_nn
    _ = ε * M_f := mul_comm _ _

/-- **Shifted monomial-phase single-box `tight_l1` theorem with quartic weight `w_D`.** -/
theorem tight_l1_monomial_phase_shifted {D d_m : ℕ} {B L_max ε : ℝ}
    {L_shift : Fin D → ℝ} {γ : Fin D → ℕ} {Φ : (Fin D → ℤ) → ℝ}
    {A : (Fin D → ℤ) → ℂ}
    (hB : 0 < B) (hL_nonneg : ∀ j, 0 ≤ L_shift j) (hL_le : ∀ j, L_shift j ≤ L_max)
    (hL_max_nn : 0 ≤ L_max) (hM_ge_one : 1 ≤ B + L_max)
    (hdeg : (∑ j : Fin D, γ j) ≤ d_m) (hd4 : d_m ≤ 4)
    (hsum_err : Summable fun z => weightD B z * ‖A z - indBox B z‖)
    (hε : (∑' z, weightD B z * ‖A z - indBox B z‖) ≤ ε) :
    ‖∑' z, monomialPhaseShifted L_shift γ Φ z * (A z - indBox B z)‖ ≤
      ε * (B + L_max) ^ d_m :=
  (tight_l1_single_box_tsum (p := 4) (by positivity)
    (norm_monomialPhaseShifted_le Φ hB hL_nonneg hL_le hL_max_nn hM_ge_one hdeg hd4)
    hsum_err hε).2

/-- **Multi-box `tight_l1` bound over at most `boxes_max` boxes (no `B^D` volume factor).** -/
theorem tight_l1_multi_box_tsum {ι : Type*} {D p boxes_max : ℕ} {B M_f ε : ℝ}
    (boxes : Finset ι) (hcard : boxes.card ≤ boxes_max)
    {f A ind : ι → (Fin D → ℤ) → ℂ}
    (hM_nn : 0 ≤ M_f) (hε_nn : 0 ≤ ε)
    (hf_dom : ∀ b ∈ boxes, ∀ z, ‖f b z‖ ≤ M_f * weightDP p B z)
    (hsum_err : ∀ b ∈ boxes, Summable fun z => weightDP p B z * ‖A b z - ind b z‖)
    (hε : ∀ b ∈ boxes, (∑' z, weightDP p B z * ‖A b z - ind b z‖) ≤ ε) :
    ‖∑ b ∈ boxes, ∑' z, f b z * (A b z - ind b z)‖ ≤ (boxes_max : ℝ) * ε * M_f := by
  have hsingle : ∀ b ∈ boxes, ‖∑' z, f b z * (A b z - ind b z)‖ ≤ ε * M_f := fun b hb =>
    (tight_l1_single_box_tsum hM_nn (hf_dom b hb) (hsum_err b hb) (hε b hb)).2
  calc ‖∑ b ∈ boxes, ∑' z, f b z * (A b z - ind b z)‖
      ≤ ∑ b ∈ boxes, ‖∑' z, f b z * (A b z - ind b z)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ boxes, (ε * M_f) := Finset.sum_le_sum hsingle
    _ = (boxes.card : ℝ) * (ε * M_f) := by simp
    _ ≤ (boxes_max : ℝ) * (ε * M_f) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hε_nn hM_nn)
    _ = (boxes_max : ℝ) * ε * M_f := by ring

/-- **Disjoint-box union version:** if `∑ b ∈ boxes, ind b z = indUnion z` pointwise and
`f` is shared across boxes, the total approximation error on the union is `≤ boxes_max * ε * M_f`. -/
theorem tight_l1_disjoint_union_tsum {ι : Type*} {D p boxes_max : ℕ} {B M_f ε : ℝ}
    (boxes : Finset ι) (hcard : boxes.card ≤ boxes_max)
    {f indUnion : (Fin D → ℤ) → ℂ} {A ind : ι → (Fin D → ℤ) → ℂ}
    (hpart : ∀ z, (∑ b ∈ boxes, ind b z) = indUnion z)
    (hM_nn : 0 ≤ M_f) (hε_nn : 0 ≤ ε)
    (hf_dom : ∀ z, ‖f z‖ ≤ M_f * weightDP p B z)
    (hsum_err : ∀ b ∈ boxes, Summable fun z => weightDP p B z * ‖A b z - ind b z‖)
    (hε : ∀ b ∈ boxes, (∑' z, weightDP p B z * ‖A b z - ind b z‖) ≤ ε) :
    ‖∑' z, f z * ((∑ b ∈ boxes, A b z) - indUnion z)‖ ≤ (boxes_max : ℝ) * ε * M_f := by
  have hs : ∀ b ∈ boxes, Summable fun z => f z * (A b z - ind b z) := fun b hb =>
    (tight_l1_single_box_tsum hM_nn hf_dom (hsum_err b hb) (hε b hb)).1
  have hrew : (fun z => f z * ((∑ b ∈ boxes, A b z) - indUnion z)) =
      fun z => ∑ b ∈ boxes, f z * (A b z - ind b z) := by
    funext z
    rw [← hpart z, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hrew, Summable.tsum_finsetSum hs]
  exact tight_l1_multi_box_tsum boxes hcard hM_nn hε_nn (fun _ _ => hf_dom) hsum_err hε

/-- **Guard-bit absorption:** for `boxes_max ≤ 2^11`, `max_coord ≤ 2^L_box_bits`, and
`ε ≤ 2^{-(P_0 + 24 + d_m * L_box_bits)}`, the multi-box error stays `≤ 2^{-(P_0 + 13)}`. -/
theorem tight_l1_guard_absorption {boxes_max d_m P_0 L_box_bits : ℕ} {max_coord ε : ℝ}
    (hbox : boxes_max ≤ 2 ^ 11) (hM_nn : 0 ≤ max_coord)
    (hM_le : max_coord ≤ (2 : ℝ) ^ L_box_bits)
    (hε_nn : 0 ≤ ε)
    (hε_le : ε ≤ (2 : ℝ) ^ (-(P_0 + 24 + d_m * L_box_bits : ℤ))) :
    (boxes_max : ℝ) * ε * max_coord ^ d_m ≤ (2 : ℝ) ^ (-(P_0 + 13 : ℤ)) := by
  have hbox_r : (boxes_max : ℝ) ≤ (2 : ℝ) ^ (11 : ℤ) := by
    have : ((2 : ℝ) ^ (11 : ℤ)) = ((2 ^ 11 : ℕ) : ℝ) := by norm_num
    rw [this]; exact_mod_cast hbox
  have hM_pow : max_coord ^ d_m ≤ (2 : ℝ) ^ (d_m * L_box_bits : ℤ) := by
    calc max_coord ^ d_m
        ≤ ((2 : ℝ) ^ L_box_bits) ^ d_m := pow_le_pow_left₀ hM_nn hM_le d_m
      _ = (2 : ℝ) ^ (L_box_bits * d_m) := (pow_mul _ _ _).symm
      _ = (2 : ℝ) ^ (d_m * L_box_bits : ℤ) := by
          rw [mul_comm, show (d_m * L_box_bits : ℤ) = ((d_m * L_box_bits : ℕ) : ℤ) by push_cast; ring,
              zpow_natCast]
  calc (boxes_max : ℝ) * ε * max_coord ^ d_m
      ≤ (2 : ℝ) ^ (11 : ℤ) * (2 : ℝ) ^ (-(P_0 + 24 + d_m * L_box_bits : ℤ)) *
          (2 : ℝ) ^ (d_m * L_box_bits : ℤ) := by
        refine mul_le_mul (mul_le_mul hbox_r hε_le hε_nn (by positivity))
          hM_pow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((11 : ℤ) + (-(P_0 + 24 + d_m * L_box_bits : ℤ)) +
          (d_m * L_box_bits : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = (2 : ℝ) ^ (-(P_0 + 13 : ℤ)) := by
        congr 1; omega

end PrimeSumTightL1.TightL1BoxBound
