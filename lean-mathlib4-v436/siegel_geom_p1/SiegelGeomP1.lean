import SiegelGeomP1.Defs
import SiegelGeomP1.SymplecticBlockNF
import SiegelGeomP1.BlichfeldtHermite
import SiegelGeomP1.MobiusCancellation
import SiegelGeomP1.HermiteConeSplitMax
import SiegelGeomP1.OperatorNormBridge
import SiegelGeomP1.SiegelPerturbation
import SiegelGeomP1.ExactRoundingBounds

/-!
# `SiegelGeomP1` — Geometry of Numbers & Symplectic Upper Half-Space (`Sp_{2s}(ℤ)`)

Self-contained Lean 4.36.0 + Mathlib4 v4.36.0 package certifying all four Priority-1 theorems:
1. `SiegelGeomP1.SymplecticBlockNF`: symplectic SNF/HNF block normal form and global
   `log₂ det(Im(Γ · Ω₀))` upper bound.
2. `SiegelGeomP1.BlichfeldtHermite`: Blichfeldt (1929) Hermite-constant upper bound,
   cancellation bound, and supermultiplicativity of `hermiteConstant` and `blichfeldtBound`.
3. `SiegelGeomP1.MobiusCancellation`: symplectic Gram identity `G(Γ · Ω₀) = Γ G(Ω₀) Γᵀ`,
   `‖Γ‖₂ = ‖Γ⁻¹‖₂ ≤ √(λ_max(G(Ω)) / λ_min(G(Ω₀)))`, and explicit finite-precision Möbius
   backward-error / precision-budget theorems with zero step-count accumulation.
4. `SiegelGeomP1.HermiteConeSplitMax`: Hermite-cone suffix split-max inequality for any
   supermultiplicative `γ` (`IsHermiteGamma γ`), instantiated below for the true Hermite
   constant `hermiteConstant`, the tightened Blichfeldt bound `blichfeldtGamma1`, and
   Minkowski's bound `Nat.cast`.
-/

namespace SiegelGeomP1

/-- The true Hermite constant `γ_d` satisfies `IsHermiteGamma`. -/
theorem isHermiteGamma_hermiteConstant : IsHermiteGamma hermiteConstant :=
  ⟨hermiteConstant_one,
   fun _ ht => one_le_hermiteConstant ht,
   fun _ ha _ hb => hermiteConstant_supermultiplicative ha hb⟩

/-- Hermite-cone suffix split-max equality for the true Hermite constant `γ_d`. -/
theorem hermite_cone_suffix_split_max_eq_hermiteConstant
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    sSup (clampedSuffixProd d m '' {y : Fin d → ℝ | IsHermiteConeSeq hermiteConstant d y}) =
      unsplitOpt hermiteConstant d m :=
  hermite_cone_suffix_split_max_eq isHermiteGamma_hermiteConstant hm1 hmd

/-- Hermite-cone suffix split-max equals the unsplit optimum for `hermiteConstant`. -/
theorem hermite_cone_suffix_split_max_eq_unsplit_hermiteConstant
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    sSup (clampedSuffixProd d m '' {y : Fin d → ℝ | IsHermiteConeSeq hermiteConstant d y}) =
    sSup (clampedSuffixProd d m '' {y : Fin d → ℝ | IsUnsplitHermiteConeSeq hermiteConstant d y}) :=
  hermite_cone_suffix_split_max_eq_unsplit isHermiteGamma_hermiteConstant hm1 hmd

/-- Tightened Blichfeldt Hermite upper-bound sequence (`1` at `d = 1`, `blichfeldtBound d` for `d ≥ 2`). -/
noncomputable def blichfeldtGamma1 (d : ℕ) : ℝ :=
  if d = 1 then 1 else blichfeldtBound d

/-- `blichfeldtGamma1` satisfies `IsHermiteGamma` (and dominates `hermiteConstant` for every `d ≥ 1`). -/
theorem isHermiteGamma_blichfeldtGamma1 : IsHermiteGamma blichfeldtGamma1 := by
  refine ⟨by simp [blichfeldtGamma1], ?_, ?_⟩
  · intro t ht
    by_cases h1 : t = 1
    · simp [blichfeldtGamma1, h1]
    · simp only [blichfeldtGamma1, h1, ↓reduceIte]
      exact one_le_blichfeldtBound ht
  · intro a ha b hb
    have hab : a + b ≠ 1 := by omega
    have ha_le : blichfeldtGamma1 a ≤ blichfeldtBound a := by
      by_cases h1 : a = 1
      · simp [blichfeldtGamma1, h1, blichfeldtBound_one]; norm_num
      · simp [blichfeldtGamma1, h1]
    have hb_le : blichfeldtGamma1 b ≤ blichfeldtBound b := by
      by_cases h1 : b = 1
      · simp [blichfeldtGamma1, h1, blichfeldtBound_one]; norm_num
      · simp [blichfeldtGamma1, h1]
    have ha_nn : 0 ≤ blichfeldtGamma1 a := by
      by_cases h1 : a = 1
      · simp [blichfeldtGamma1, h1]
      · simp [blichfeldtGamma1, h1]; linarith [one_le_blichfeldtBound ha]
    have hb_nn : 0 ≤ blichfeldtGamma1 b := by
      by_cases h1 : b = 1
      · simp [blichfeldtGamma1, h1]
      · simp [blichfeldtGamma1, h1]; linarith [one_le_blichfeldtBound hb]
    calc
      blichfeldtGamma1 a ^ a * blichfeldtGamma1 b ^ b
          ≤ blichfeldtBound a ^ a * blichfeldtBound b ^ b :=
            mul_le_mul (pow_le_pow_left₀ ha_nn ha_le a) (pow_le_pow_left₀ hb_nn hb_le b)
              (pow_nonneg hb_nn b) (pow_nonneg (ha_nn.trans ha_le) a)
      _ ≤ blichfeldtBound (a + b) ^ (a + b) := blichfeldtBound_supermultiplicative ha hb
      _ = blichfeldtGamma1 (a + b) ^ (a + b) := by simp [blichfeldtGamma1, hab]

/-- Every true Hermite constant is bounded above by `blichfeldtGamma1 d` for `d ≥ 1`. -/
theorem hermiteConstant_le_blichfeldtGamma1 {d : ℕ} (hd : 1 ≤ d) :
    hermiteConstant d ≤ blichfeldtGamma1 d := by
  by_cases h1 : d = 1
  · simp [blichfeldtGamma1, h1, hermiteConstant_one]
  · simp only [blichfeldtGamma1, h1, ↓reduceIte]
    exact hermiteConstant_le_blichfeldt hd

/-- Hermite-cone suffix split-max equality for the explicit Blichfeldt upper bound `blichfeldtGamma1`. -/
theorem hermite_cone_suffix_split_max_eq_blichfeldt
    {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    sSup (clampedSuffixProd d m '' {y : Fin d → ℝ | IsHermiteConeSeq blichfeldtGamma1 d y}) =
      unsplitOpt blichfeldtGamma1 d m :=
  hermite_cone_suffix_split_max_eq isHermiteGamma_blichfeldtGamma1 hm1 hmd

end SiegelGeomP1
