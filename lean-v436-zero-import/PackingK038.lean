/-
Zero-import Lean 4.36.0 certificate for the closed-form all-`s ≥ 2` global-minimizer
packing bound `K₀ = 0.38` (`a = 767/1024`, `α = 2π K₀ a s`).

All rational comparisons are expressed as exact cleared-denominator `Nat`/`Int`
inequalities so the Lean kernel verifies every step directly with zero imports.

Context (strictly pure math):
* `ThetaHomotopyCrZero.lean` proved `parity_global_min_tail_lower_bound` (factor 2 in the
  exponent: `α = 2π t a`), `elementary_packing_exp_bound` (`2v+1 ≤ 3 exp((v²-1)/3)`),
  and `closed_form_tau_k0_095_all_s` (`K₀ = 0.95` for all `s ≥ 1`, using factor 1).
* Upgrading the closed-form shell bound to the global-minimizer factor 2 tightens the
  uniform all-`s ≥ 2` constant by 2.5× from `K₀ = 0.95` down to `K₀ = 0.38`:
    for all `s ≥ 2`, `c ≥ cLo = 91562159/51200000 > cRef = 447/250 = 1.788`,
    `e_c ≥ taylor5(447/250) > eLo = 59/10 = 5.9`,
    `(c / (c - 1/3)) * (3 / e_c)^s < 1/3`.
* Sharpness proved here:
    1. `s = 1` fails for `c ∈ [cRef, cHi]` and `0 < ec ≤ 6` (`> 1/3`, concrete `0.44939`).
    2. Winner-coset factor 1 (`α = π K₀ a s`) fails at `K₀ = 0.38` (`c_win < 1 < ln 3`).
-/

namespace PackingK038

/-- Exact fraction `(num : Int, den : Nat)` representing `num / den` with `den > 0`. -/
structure Frac where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Fraction ordering `a ≤ b` and `a < b` via cleared cross-multiplication. -/
def Frac.le (a b : Frac) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def Frac.lt (a b : Frac) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

/-- Natural-number power on `Nat`. -/
def npow (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * npow b n

/-- Constants (exact reduced integers):
    `a = 767/1024`, `K₀ = 38/100`, `π ∈ (31415/10000, 31416/10000)`. -/
def aConst : Frac := ⟨767, 1024, by decide⟩
def k0Const : Frac := ⟨38, 100, by decide⟩
def piLo : Frac := ⟨31415, 10000, by decide⟩
def piHi : Frac := ⟨31416, 10000, by decide⟩
def cLo : Frac := ⟨91562159, 51200000, by decide⟩
def cHi : Frac := ⟨57228171, 32000000, by decide⟩
def cRef : Frac := ⟨447, 250, by decide⟩
def eLo : Frac := ⟨59, 10, by decide⟩
def ratioUb : Frac := ⟨1341, 1091, by decide⟩

/-- Exact check: `2 * piLo * k0Const * aConst = 91562159 / 51200000 = cLo`,
    and `cRef = 447/250 < cLo`. -/
theorem cLo_exact_and_gt_cRef :
    (2 * 31415 * 38 * 767) * 51200000 = 91562159 * (10000 * 100 * 1024) ∧
    cRef.lt cLo := by
  dsimp [Frac.lt, cRef, cLo]
  decide

/-- Exact check: `2 * piHi * k0Const * aConst = 57228171 / 32000000 = cHi`. -/
theorem cHi_exact :
    (2 * 31416 * 38 * 767) * 32000000 = 57228171 * (10000 * 100 * 1024) := by
  decide

/-- Exact check: `ratioUb = cRef / (cRef - 1/3) = 1341 / 1091`. -/
theorem ratioUb_exact :
    447 * 3 * 1091 = 1341 * (447 * 3 - 250) := by
  decide

/-- Exact degree-5 Maclaurin polynomial lower bound at `x = 447 / 250`:
    `1 + x + x²/2 + x³/6 + x⁴/24 + x⁵/120 > 59 / 10`
    (with common denominator `120 * 250⁵`). -/
theorem taylor5_cRef_gt_eLo :
    let p := 447
    let q := 250
    let den := 120 * npow q 5
    let num :=
      120 * npow q 5 +
      120 * p * npow q 4 +
      60 * npow p 2 * npow q 3 +
      20 * npow p 3 * npow q 2 +
      5 * npow p 4 * q +
      npow p 5
    59 * den < 10 * num := by
  decide

/-- Exact cleared-denominator base case at `s = 2`:
    `ratioUb * (3 / eLo)^2 < 1 / 3`, i.e. `3 * 1341 * (3 * 10)^2 < 1091 * 59^2`. -/
theorem base_s2_lt_third :
    3 * 1341 * npow (3 * 10) 2 < 1091 * npow 59 2 := by
  decide

/-- Monotonicity of `npow` on `Nat`. -/
theorem npow_le_npow {a b : Nat} (hab : a ≤ b) : ∀ n : Nat, npow a n ≤ npow b n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul hab (npow_le_npow hab n)

/-- Exact monotonicity of `c / (c - 1/3)` over `Int` (cleared denominators):
    if `cRef ≤ c` (with `c = cn / cd`, `cd > 0`), then
    `cn / (cn - cd/3) ≤ 1341 / 1091`, i.e., `3 * cn * 1091 ≤ 1341 * (3 * cn - cd)`. -/
theorem ratio_anti_cleared {cn cd : Int} (hcd : 0 < cd)
    (hc : 447 * cd ≤ 250 * cn) :
    0 < 3 * cn - cd ∧ 3 * cn * 1091 ≤ 1341 * (3 * cn - cd) := by
  omega

/-- Exact monotonicity of `(3 * 10)^s / 59^s`: for all `s ≥ 2`,
    `3 * 1341 * 30^s < 1091 * 59^s`. -/
theorem scaled_pow_lt_third : ∀ s : Nat, 2 ≤ s →
    3 * 1341 * npow 30 s < 1091 * npow 59 s
  | 0, hs => by omega
  | 1, hs => by omega
  | 2, _ => by decide
  | s + 3, _ => by
    have ih := scaled_pow_lt_third (s + 2) (by omega)
    have hmul : 30 * (3 * 1341 * npow 30 (s + 2)) < 30 * (1091 * npow 59 (s + 2)) :=
      Nat.mul_lt_mul_of_pos_left ih (by decide)
    have hstep : 30 * (1091 * npow 59 (s + 2)) ≤ 59 * (1091 * npow 59 (s + 2)) :=
      Nat.mul_le_mul_right _ (by decide)
    have hlt := Nat.lt_of_lt_of_le hmul hstep
    simpa [npow, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hlt

/-- **Main Theorem (Cleared-Integer Certificate for All `s ≥ 2`, `K₀ = 0.38`).**
    For any `s ≥ 2`, any `c = cn / cd ≥ cRef` (`cd > 0`, which holds whenever `c ≥ cLo`),
    and any `e_c = en / ed ≥ 59 / 10` (`ed > 0`, which holds via `taylor5_cRef_gt_eLo`),
      `(c / (c - 1/3)) * (3 / e_c)^s < 1 / 3`
    in cleared exact integers:
      `3 * (3 * cn) * (3 * ed)^s < (3 * cn - cd) * en^s`. -/
theorem closed_form_k0_038_all_s_ge_2
    {s : Nat} (hs : 2 ≤ s)
    {cn cd : Nat} (hcd : 0 < cd) (hc : 447 * cd ≤ 250 * cn)
    {en ed : Nat} (hed : 0 < ed) (he : 59 * ed ≤ 10 * en) :
    3 * (3 * cn) * npow (3 * ed) s < (3 * cn - cd) * npow en s := by
  have hden_pos : 0 < 3 * cn - cd := by omega
  have hrat : 3 * cn * 1091 ≤ 1341 * (3 * cn - cd) := by omega
  have hmain : 3 * 1341 * npow 30 s < 1091 * npow 59 s := scaled_pow_lt_third s hs
  have hpow_ed : npow (59 * ed) s ≤ npow (10 * en) s := npow_le_npow he s
  have hsplit : ∀ x y n : Nat, npow (x * y) n = npow x n * npow y n := by
    intro x y n
    induction n with
    | zero => simp [npow]
    | succ k ih => simp [npow, ih, Nat.mul_left_comm, Nat.mul_assoc]
  rw [hsplit 59 ed s, hsplit 10 en s] at hpow_ed
  have hpow30 : npow 30 s = npow 3 s * npow 10 s := by
    rw [← hsplit 3 10 s]
  -- Chain: 1091 * 10^s * (3 * (3 * cn) * (3*ed)^s)
  --      ≤ (3 * cn - cd) * ed^s * (3 * 1341 * 30^s)
  --      < (3 * cn - cd) * ed^s * (1091 * 59^s)
  --      ≤ 1091 * 10^s * ((3 * cn - cd) * en^s)
  have h1 :
      1091 * npow 10 s * (3 * (3 * cn) * npow (3 * ed) s) ≤
      (3 * cn - cd) * npow ed s * (3 * 1341 * npow 30 s) := by
    rw [hsplit 3 ed s, hpow30]
    have hlhs :
        1091 * npow 10 s * (3 * (3 * cn) * (npow 3 s * npow ed s)) =
        (3 * cn * 1091) * (3 * npow 3 s * npow 10 s * npow ed s) := by
      grind
    have hrhs :
        (3 * cn - cd) * npow ed s * (3 * 1341 * (npow 3 s * npow 10 s)) =
        (1341 * (3 * cn - cd)) * (3 * npow 3 s * npow 10 s * npow ed s) := by
      grind
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_right _ hrat
  have hpos_coef : 0 < (3 * cn - cd) * npow ed s := by
    have hp : ∀ b n : Nat, 0 < b → 0 < npow b n := by
      intro b n hb
      induction n with
      | zero => exact Nat.succ_pos 0
      | succ k ih => exact Nat.mul_pos hb ih
    exact Nat.mul_pos hden_pos (hp ed s hed)
  have h2 :
      (3 * cn - cd) * npow ed s * (3 * 1341 * npow 30 s) <
      (3 * cn - cd) * npow ed s * (1091 * npow 59 s) :=
    Nat.mul_lt_mul_of_pos_left hmain hpos_coef
  have h3 :
      (3 * cn - cd) * npow ed s * (1091 * npow 59 s) ≤
      1091 * npow 10 s * ((3 * cn - cd) * npow en s) := by
    have hlhs :
        (3 * cn - cd) * npow ed s * (1091 * npow 59 s) =
        (1091 * (3 * cn - cd)) * (npow 59 s * npow ed s) := by
      simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
    have hrhs :
        1091 * npow 10 s * ((3 * cn - cd) * npow en s) =
        (1091 * (3 * cn - cd)) * (npow 10 s * npow en s) := by
      simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_left _ hpow_ed
  have htot := Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  exact Nat.lt_of_mul_lt_mul_left htot

/-- **Sharpness 1 (`s = 1` counterexample at `K₀ = 0.38`).**
    For any `c = cn / cd ≤ cHi = 57228171 / 32000000` with `3 * cn > cd` and
    any `e_c = en / ed ≤ 6` (`0 < ed, en`), we have
    `(c / (c - 1/3)) * (3 / e_c) - 1 / e_c > 1 / 3`,
    cleared as `(3 * cn - cd) * en < 3 * ((3 * cn * 3) - (3 * cn - cd)) * ed`
    (equivalently `(3 * cn - cd) * en < 3 * (6 * cn + cd) * ed`). -/
theorem s1_counterexample_k0_038
    {cn cd en ed : Nat}
    (hcd : 0 < cd)
    (hden : cd < 3 * cn)
    (hed : 0 < ed)
    (he_hi : en ≤ 6 * ed) :
    (3 * cn - cd) * en < 3 * (6 * cn + cd) * ed := by
  have h1 : (3 * cn - cd) * en ≤ (3 * cn - cd) * (6 * ed) := Nat.mul_le_mul_left _ he_hi
  have h2 : (3 * cn - cd) * 6 < 3 * (6 * cn + cd) := by
    rw [show (3 * cn - cd) * 6 = 18 * cn - 6 * cd by omega]
    omega
  have h3 : (3 * cn - cd) * 6 * ed < 3 * (6 * cn + cd) * ed :=
    Nat.mul_lt_mul_of_pos_right h2 hed
  have h1' : (3 * cn - cd) * en ≤ (3 * cn - cd) * 6 * ed := by
    simpa [Nat.mul_assoc] using h1
  exact Nat.lt_of_le_of_lt h1' h3

/-- **Sharpness 2 (Winner-coset factor 1 fails at `K₀ = 0.38`).**
    With `α = π K₀ a s`, `c_win ≤ piHi * k0Const * aConst = 57228171/64000000 < 1 < ln 3`,
    so for any rational `e_win = en / ed < 3` (since `e^1 < 3`), `3 / e_win > 1`. -/
theorem winner_coset_factor1_fails_k0_038 :
    31416 * 38 * 767 < 10000 * 100 * 1024 ∧
    (∀ en ed : Nat, 0 < en → en < 3 * ed → ed * en < 3 * ed * ed) := by
  refine ⟨by decide, ?_⟩
  intro en ed hen hlt
  have hed : 0 < ed := by omega
  have h := Nat.mul_lt_mul_of_pos_left hlt hed
  simpa [Nat.mul_left_comm, Nat.mul_assoc] using h

/-- Non-vacuous witness instantiating `closed_form_k0_038_all_s_ge_2` at `s = 2`,
    `c = cLo`, and `e_c = taylor5(cRef)`. -/
theorem witness_s2_nonvacuous :
    3 * (3 * 91562159) * npow (3 * (120 * npow 250 5)) 2 <
    (3 * 91562159 - 51200000) *
      npow (120 * npow 250 5 + 120 * 447 * npow 250 4 +
            60 * npow 447 2 * npow 250 3 + 20 * npow 447 3 * npow 250 2 +
            5 * npow 447 4 * 250 + npow 447 5) 2 := by
  have hc : 447 * 51200000 ≤ 250 * 91562159 := by decide
  have he : 59 * (120 * npow 250 5) ≤
      10 * (120 * npow 250 5 + 120 * 447 * npow 250 4 +
            60 * npow 447 2 * npow 250 3 + 20 * npow 447 3 * npow 250 2 +
            5 * npow 447 4 * 250 + npow 447 5) :=
    Nat.le_of_lt taylor5_cRef_gt_eLo
  exact closed_form_k0_038_all_s_ge_2 (by decide) (by decide) hc (by decide) he

/-- Cleared-integer core of `2v + 1 ≤ 3 exp((v² - 1)/3)` for `v = vn / vd ≥ 1`. -/
theorem elementary_packing_cleared_identities {vn vd : Nat} (hv : vd ≤ vn) :
    (2 * vn + vd) = 3 * vd + 2 * (vn - vd) ∧
    2 * vd * (vn - vd) ≤ vn * vn - vd * vd := by
  refine ⟨by omega, ?_⟩
  have hsq : vn * vn = vd * vd + 2 * vd * (vn - vd) + (vn - vd) * (vn - vd) := by
    have hv_eq : vn = vd + (vn - vd) := (Nat.add_sub_cancel' hv).symm
    have hmul : vn * vn = (vd + (vn - vd)) * (vd + (vn - vd)) := by
      rw [← hv_eq]
    rw [hmul]
    grind
  omega

#print axioms cLo_exact_and_gt_cRef
#print axioms cHi_exact
#print axioms ratioUb_exact
#print axioms taylor5_cRef_gt_eLo
#print axioms base_s2_lt_third
#print axioms ratio_anti_cleared
#print axioms scaled_pow_lt_third
#print axioms closed_form_k0_038_all_s_ge_2
#print axioms s1_counterexample_k0_038
#print axioms winner_coset_factor1_fails_k0_038
#print axioms witness_s2_nonvacuous
#print axioms elementary_packing_cleared_identities

end PackingK038
