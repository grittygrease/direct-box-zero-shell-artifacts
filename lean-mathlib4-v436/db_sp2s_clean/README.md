# DB-Sp2s Clean Lean 4 Formalization (Canonical 11-Module Bundle)

Canonical, wrapper-free 11-module Lean `v4.36.0` and Mathlib4 `v4.36.0` formalization:

1. **`VeluDiscriminant.lean` and `ModularCurveY1.lean`:**
   - Proves `odd_velu_disc_ratio_isSquare_ell3_uncond` for `l = 3` in every field of characteristic not `2`, derived from `velu_ell3_curve_eq`, `velu_ell3_x0_ne_root`, and `velu_ell3_xMap_injective` with zero `hr'_fac` hypothesis.
   - Adds `veluYMap`, `velu_x_sum_eq_group_sum`, `velu_y_sum_eq_group_sum`, `cubicPoly_eq_prod_of_three_distinct_roots`, `veluXMap_hr'_fac_of_isogeny`, and `odd_velu_disc_ratio_isSquare_of_isogeny` for arbitrary odd-`l` Velu isogenies.
2. **`UnprovedConjectures.lean`:**
   - Proves theta-2 non-vanishing and numerical stability bounds on the Siegel domain `Im tau >= sqrt(3)/2`, including `norm_jacobiTheta2_sub_one_le`, `jacobiTheta2_ne_zero_of_rho_lt_one_third`, `norm_jacobiTheta2_zero_siegel_ge`, `norm_jacobiTheta2_strip_siegel_ge`, `jacobiTheta2_doubling_step_exact`, and `doubling_iter_error_bound`.
3. **`ExplicitPNT.lean` and `WeilCharacterSums.lean`:**
   - Connects Mathlib4 `WeakPNT` to explicit `ExplicitThetaZeroFreeBound` and `RosserSchoenfeldFiniteRange`, proving Rosser-Schoenfeld Thm. 9 and Thm. 10 tails plus Abel transfer `pi_le_of_rosser_schoenfeld_thm9`.
   - Formalizes Stepanov Hasse-derivative bounds, isolates `StepanovAuxPolyExists`, proves `weil_bound_of_stepanov_aux_deg34`, and discharges `hyperellipticWeilBound_of_deg_one` and `hyperellipticWeilBound_of_deg_two`.
4. **`ThetaEllipticNet.lean`:**
   - Connects `JacobiDerivative.lean` to `EllipticNets.lean` and `VeluDiscriminant.lean` via `sigmaNormProd` and `theta1Prod`, proving quasi-periodicity, cusp degeneration, `theta1Prod_eq_deriv_mul_sigmaNormProd`, `theta1Prod_deriv_zero_pow_eight_eq_256_discriminant`, `fourFactorVeluLink_theta1_ratio`, and `WeierstrassThreeTermIdentity`.

## Build and Axiom Summary

- **Build command:** `lake exe cache get && lake build` across all `12` targets.
- **Axioms:** `[Classical.choice, Quot.sound, propext]` only, verified via `#print axioms` with `0` custom axioms, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `unsafe`, and `0` `partial`.

## Module Inventory

| Module (`DbSp2sClean/`) | Lines | Bytes | SHA-256 (prefix) | Scope |
| --- | ---: | ---: | --- | --- |
| `NodalDenominator.lean` | 459 | 23,226 | `158e823da34fd7bc` | `5x5` Weierstrass-to-Tate Hensel Jacobian |
| `VeluDiscriminant.lean` | 1,502 | 80,735 | `270dd141ae41aab6` | Unconditional `l = 3` QR and odd-`l` `veluYMap` |
| `SymplecticGauss.lean` | 515 | 25,439 | `8bacca96b4be3b04` | General-`s` `Sp_{2s}(R)` and Schur LDU |
| `ScalingAndAssumptions.lean` | 153 | 7,659 | `9bd9c0c63c7b4c85` | Real scaling inequalities |
| `ModularCurveY1.lean` | 417 | 20,213 | `89caa70f645fd118` | Universal Tate normal form `E_{b,c}` |
| `JacobiDerivative.lean` | 1,159 | 62,725 | `23de1cde151cc86e` | Jacobi triple product and `Delta = (theta_1'(0)/2)^8` |
| `EllipticNets.lean` | 430 | 22,577 | `e83090190ce3fd17` | Rank-`r` elliptic nets |
| `WeilCharacterSums.lean` | 743 | 39,768 | `955314350f22f6e2` | Stepanov Hasse-derivative bounds |
| `ExplicitPNT.lean` | 397 | 20,188 | `4905a6d90b60c6a1` | `WeakPNT` and Rosser-Schoenfeld tails |
| `UnprovedConjectures.lean` | 1,228 | 64,063 | `d4f4e1aa48b7ee4d` | Siegel strip non-vanishing and `d`-step stability |
| `ThetaEllipticNet.lean` | 1,198 | 59,622 | `8e91efc115e7685f` | `theta_1/theta_1'(0)` to `IsEllipticNet` bridge |
| **Module Total (11 files)** | **8,201** | **426,215** | `--` | **12/12 targets** including `DbSp2sClean.lean` (`58` L) |

## Remaining Explicit `Prop` / Structure Boundaries

- `FourFactorVeluLink.c4_sq_eq` in `VeluDiscriminant.lean`: manuscript link `c4^2 = l^{-8} Delta(E')/Delta(E)`.
- General odd-`l >= 5` Velu curve equation `velu_eq` and `E[2]` injectivity `hinj` in `odd_velu_disc_ratio_isSquare_of_isogeny`; `l = 3` is proved unconditionally without them.
- General-level Deligne-Rapoport and Katz-Mazur `Y_1(l)` representability for `l >= 13` in `ModularCurveY1.lean`.
- `StangeTateIdentification` in `EllipticNets.lean` and `WeierstrassThreeTermIdentity q` in `ThetaEllipticNet.lean`; the cusp `q = 0` is proved unconditionally.
- `StepanovAuxPolyExists` in `WeilCharacterSums.lean`: minimal auxiliary-polynomial existence core smaller than `HyperellipticWeilBound`.
- `ExplicitThetaZeroFreeBound` and `RosserSchoenfeldFiniteRange` in `ExplicitPNT.lean` covering `|vartheta(x) - x| <= 0.2 x / (log x)^2` for `x >= 3,594,641` and finite ranges `0 < x < 3,594,641`.
- `StripHolomorphyConjecture` and `PadeNonsingularityConjecture` in `UnprovedConjectures.lean`.
