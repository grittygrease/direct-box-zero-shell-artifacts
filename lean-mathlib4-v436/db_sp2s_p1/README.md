# DB-Sp2s P1: Siegel `S_1` Reduction and Degree-2/4 Moment Extraction

Lean 4.36.0 + Mathlib4 project (`DbSp2sP1/SiegelAndMoments.lean`):

- `min_Q_ge_sqrt3_div_2_of_svp_and_abs_ge_one`
- `det_drop_of_abs_omega11_lt_one`
- `centralSecondDiff_eq_of_natDegree_le_four` (`h²/12` leading term)
- `centralSecondDiff_eq_deriv2_of_natDegree_le_three` (exact, zero error)
- `centralFourthDiff_eq_of_natDegree_le_six` (`h²/6` leading term)
- `centralFourthDiff_eq_deriv4_of_natDegree_le_five` (exact, zero error)
- `mixedCentralDiff_eq_of_totalDegree_le_four` (`h²/6` leading term)
- `mixedCentralDiff_eq_of_totalDegree_le_three` (exact, zero error)
- `card_momentIndex` (`Nat.choose (s+d) d`), `card_momentIndex_two`, `card_momentIndex_four`

0 `sorry`, 0 `admit`, 0 `native_decide`, and 0 custom axioms (`AxiomAudit.lean` verifies `#print axioms`).
