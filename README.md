# Direct-Box Zero-Shell Verification Artifacts (`Lean 4` and `Python`)

Standalone formalization and parameter-sweep repository accompanying *Direct-Box Zero-Shell Elliptic Curve Logarithms and Quartic-Jet Crossovers* by Nick Sullivan, December 2026:
- **[Full Preprint (`v1` PDF)](paper/direct-box-zero-shell-ecdlp-v1.pdf)**
- **[Two-Page Overview (`v1` PDF)](paper/direct-box-zero-shell-ecdlp-v1-2pager.pdf)**

## Repository Layout

- **`paper/`**: Compiled `v1` full preprint (`paper/direct-box-zero-shell-ecdlp-v1.pdf`) and two-page specialist overview (`paper/direct-box-zero-shell-ecdlp-v1-2pager.pdf`).
- **`lean/`**: `9` standalone zero-import Lean `4.36.0` modules totaling `28,686` lines and `1,389` theorems, split across `1,087` algebraic/structural and `302` scalar `Nat`/`Int` statements. All nine compile under `-DwarningAsError=true` with `0` `sorry`, `0` `native_decide`, `0` custom axioms, and `0` `Classical.choice`.
- **`lean-v436-zero-import/`**: `6` standalone zero-import Lean `4.36.0` cores totaling `1,792` lines: `OddFftP0Two.lean`, `ShiftedVoronoi6sAndChoiceC.lean`, `ShiftUniversal6s.lean`, `MobiusBlaschkeCore.lean`, `CubicPencil8ptDeg.lean`, and `PackingK038.lean`. Each compiles under `-DwarningAsError=true` with zero external imports.
- **`lean-mathlib4-v436/`**: `36` companion Lean `4.36.0` and Mathlib4 `v4.36.0` subdirectories (`35` Lean libraries totaling `274` `.lean` files and `241,085` lines, plus `python_checks/`). Every `lakefile.toml` manifest pins Mathlib4 `rev = "v4.36.0"` directly from GitHub with zero hardcoded local paths. All modules compile at default `maxHeartbeats = 200000` with `0` `sorry`, `0` `native_decide`, `0` custom axioms, and `#print axioms` inside `[propext, Classical.choice, Quot.sound]`; see `lean-mathlib4-v436/LOCAL_REBUILD_RECEIPT.md` and the `v1.1` update section below for exact verification scope.
- **`scripts/`**: Pure-stdlib Python verifiers and outward-rounded FP48 `DB-Sp2s-HKZ` parameter sweeps. Generated outputs live in `scripts/paper25_numbers.tex`, `scripts/paper25_hkz_numbers.tex`, `scripts/paper25_verified_tables.json`, and `scripts/results_bal.json`.

## Zero-Import Lean `4.36.0` Modules

| File | Lines | Theorems | Algebraic / Scalar | Scope |
| --- | ---: | ---: | ---: | --- |
| `DirectBoxZeroShellTheorems.lean` | 2,356 | 118 | 57 / 61 | Prefix-box bijections, quartic-jet counts, Farey/conformal cores, and `Q_Ward` conservation. |
| `Wave2ObstructionTheorems.lean` | 2,286 | 72 | 53 / 19 | `beta = 2` CRT-period obstruction, Artinian unit-homomorphism floors, and tropical min-plus rank bounds. |
| `Stage0AndWaveATheorems.lean` | 2,476 | 152 | 139 / 13 | Gauge cancellation, signed-permutation Schur averaging, Clifford abelianization, and `5x5` Hensel roots. |
| `DirectBoxQuarticAndBarrierTheorems.lean` | 6,151 | 257 | 229 / 28 | Formal log/exp rings `R[t]/(t^5)`, Hensel `l`-th root uniqueness, Walsh cancellation, `a = 4` witness, and conditional Velu/Weil wrappers. |
| `DirectBoxFP48AndCollisionTheorems.lean` | 1,526 | 92 | 54 / 38 | FP48 interval soundness, `fp48_add_l2` threshold sharpness, CGK18/GLV scaling, six radix-`B` collision congruences, and odd-moment vanishing. |
| `DirectBoxGeneralWalshAndDegreeTheorems.lean` | 2,525 | 109 | 77 / 32 | General-`a` Walsh branch index, Steinitz cocycle rank, `Q_indep` vs. `Q_dep`, Pade Mobius invariance, Fourier support bounds, and cuspidal `S`-degree bounds. |
| `DirectBoxDbSp2sAndTateJetTheorems.lean` | 4,703 | 251 | 224 / 27 | `sigma(z(t))/t mod t^5`, 4D orthogonal kernel `det M = +-l^2`, `x_sec` recovery, odd-prime Velu algebra, `Sp_{2s}(Z)` preservation, and `L_q[2/3, 0]` balance. |
| `DirectBoxEnv18UniformBounds.lean` | 2,919 | 134 | 81 / 53 | Uniform cleared `Env-1/8` alias/Fourier-tail inequalities, `/32` counterexample at `m_eff in {18..21}`, and ATAP Thm. 19.3 node thresholds. |
| `DirectBoxSp2sPrecisionBounds.lean` | 3,744 | 204 | 173 / 31 | Schur-complement preservation under `S_1`, uniform all-flip `U_t` and `S_{sh,t}` bounds, `g_step` dominance, and the P-256 `209.83`-bit counterexample. |

## Companion Lean `4.36.0` Cores and Mathlib4 Libraries

- **Zero-import Lean `4.36.0` cores in `lean-v436-zero-import/`**: `OddFftP0Two.lean` (`323` L), `ShiftedVoronoi6sAndChoiceC.lean` (`378` L), and `ShiftUniversal6s.lean` (`418` L). Also includes `MobiusBlaschkeCore.lean` (`147` L), `CubicPencil8ptDeg.lean` (`260` L), and `PackingK038.lean` (`266` L).
- **Lattice, HKZ, and shifted-CVP libraries in `lean-mathlib4-v436/`**: `hkz_sp2s_and_siegel_geom/` (`OperatorNormBridge.lean`), `siegel_geom_p1/` (`SiegelPerturbation.lean`, `ExactRoundingBounds.lean`), `siegel_lll_full_lean/`, `dynrange_invariant/`, and `delsarte_theta_tail_lean4/`. Shifted-Voronoi modules live in `odd_dft_and_delsarte_lean4/`, `voronoi_gauge/`, and `voronoi_halving_6s_full_lean4/` (`ShiftCVP.lean`, `RationalEpsBitComplexity.lean`, `FullBitComplexityModel.lean`, `HeapTraceSimulation.lean`).
- **Homotopy, quadrature, and Dirichlet libraries in `lean-mathlib4-v436/`**: `theta_homotopy_analytic_lean4/` (`RieszBlaschkeRayFull.lean`, `ChainedDiskLogRay.lean`, `TightRayPhase.lean`, `MultiLevelDyadicRecursion.lean`), `theta_homotopy_cr_zero/`, `closed_orbit_dup_lean4/` (`SpdL2Differences.lean`), `continuous_phase_dup_lean4/`, `conformal_strip_quadrature/`, and `p4_and_cubic_pencil/`. Windowing packages: `gaussian_dirichlet_l1/`, `win_wall_lean/`, `win_breakthrough_lean/`, `win_rigorous_lean/` (`Piece3GLClosure.lean`, `CertifiedLamWeightsClosure.lean`, `CertifiedWcClosure.lean`), `oversampled_weights_lean/`, and `tight_l1_box_bound/`.
- **Curve, Velu, and prime-sum libraries in `lean-mathlib4-v436/`**: `db_sp2s_clean/`, `db_sp2s_bridges/`, `db_sp2s_p1/`, `paper25_cores/`, `db_sp2s_ant_bridge/`, `db_sp2s_velu_bridge/`, `ant_prime_weil/`, and `gln_imports/`. Point-count and modular packages: `weil_hasse_all_char/`, `cubic_point_bound/`, `bklnw_ant_prime_bridge/`, `classical_elliptic_modular/` (`Y1GmQuotient.lean`, `Y1ConnectednessAnd11.lean`, `TateNodalFormalSeries.lean`, `Rank3UniformizationProved.lean`), `balanced_box_net_lean4/`, `velu_disc_ratio/`, and `velu_half2/`.

## Post-`v1` Lean `4.36.0` Updates (`v1.1` Artifacts)

The PDFs in `paper/` remain the frozen `v1` preprint and two-page overview. On top of `v1`, this archive adds audited Lean `4.36.0` modules (`289` `.lean` files, `271,563` lines total across the repository; each package bundles `AXIOMS_VERBATIM.txt` where applicable):

- **`win_rigorous_lean/`** (`8` files, `16,901` L): adds `IntervalArith.lean`, `Piece3GLClosure.lean` (`piece3GL_unconditional` closing `Piece3GLHyp`), `CertifiedLamWeightsClosure.lean` (`certifiedLamWeights_false_as_stated` and `CertifiedLamWeightsExact`), and `CertifiedWcClosure.lean` (`certifiedLamWeightsExact_lam100`, `certifiedLamWeightsExact_lam035`; `22/22` exports in standard axioms). Note: `WfExact` infinite-sum truncation bridge and `EndToEndPointsAD.lean` wiring remain open.
- **`theta_homotopy_analytic_lean4/`** (`12` files, `12,339` L, `106/106` std axioms): adds `TightRayPhase.lean` (linear ray phase variation) and `MultiLevelDyadicRecursion.lean` (Mobius bijection, Bessel-Blichfeldt majorant, and parameterized multi-level bound). Note: `fStep_multiLevel_step` remains hypothesis-driven; full Whitney-cover recursion stays open.
- **`voronoi_halving_6s_full_lean4/`** (`10` files, `13,641` L, `45/45` std axioms): adds `FullBitComplexityModel.lean` and `HeapTraceSimulation.lean` (indexed min-heap Step-1 simulation and working-memory bit bounds retaining `L_G`). Note: `MVVoronoiConstruction` is a parameter struct and Steps 2 through 4 are cost folds without state mutation.
- **`classical_elliptic_modular/`** (`18` files, `20,700` L, `55/55` std axioms): adds `Y1GmQuotient.lean`, `Y1GmQuotientProps.lean` (degree-0 `G_m`-invariant `Y1InvSubalgebra`, Laurent splitting, smooth/flat/finite-presentation, Kahler relative dim `1`), `Y1ConnectednessAnd11.lean` (`Y_1(11)` and `Y_1(13)` Bezout certs and connectedness), `TateNodalFormalSeries.lean`, and `Y1QuotientBridges.lean` (unconditional `l = 5` Velu discriminant ratio). Note: `Y1LiteralRing11` and `Y1_13_Ring` are not yet linked via `AlgHom` to `Y1InvSubalgebra`, complex connectedness for general `l >= 5` takes `ComplexWeierstrassSurjective`, and `Y1DescentBridge` / formal Tate `S = 1` remain open.
- **`conformal_strip_quadrature/`** (`6` files, `12,584` L, `23/23` std axioms): adds `jacobiSn`-coupled `gl_err_of_Mt_jacobiSn` consuming `hGL.strip` and small-`L_t/d` sharpness witness. Not yet wired into `WinRigorousLean`'s `arcsin-sn` interface.
- **`siegel_geom_p1/`** (`9` files, `11,208` L, `80/80` std axioms): standalone `SiegelPerturbation.lean` (matching `HKZSp2s.SiegelPerturbation` signatures verbatim and bridged to `OperatorNormBridge`) and `ExactRoundingBounds.lean` (concrete dyadic and fixed-point rounding). Namespace mirror collides if imported directly alongside `HKZSp2s`.
- **`closed_orbit_dup_lean4/`** (`8` files, `7,829` L, `89/89` std axioms, `0` warnings): adds `SpdL2Differences.lean` proving the SPD `|D_{L2}| < p` Bertrand-prime dichotomy (refutation for `s >= 6` plus `s = 4, 5` witnesses, and positive tie-free proof).

## Explicit Verification Boundary

- Inside `lean/DirectBoxQuarticAndBarrierTheorems.lean`, the Velu discriminant and prime-order collapse lemmas are `[IntDomain]` and `[CommRing]` cancellation wrappers. They take `l^8 c_4^2 Delta(E) = Delta(E')` and `Delta(E') != 0` as explicit hypotheses. The `[CD]` lower-bound wrapper likewise takes Weil's bound as an integer hypothesis.
- Open formalization boundaries are inventoried in Appendix A of the accompanying paper and in `lean-mathlib4-v436/LOCAL_REBUILD_RECEIPT.md`.
  - Multi-level Whitney-cover gluing, Mobius half-plane-to-disk mapping, and Cauchy-Taylor degree recursion in the Riesz-Blaschke `c_R = 0` homotopy. `ThetaHomotopyAnalyticLean4` formalizes the single-disk ray bound, `mod 2*pi` wrapped-angle selection, and the single-level chained overlapping-disk holomorphic log and phase branch along `[0, R_j]`.
  - Full bit-level runtime of `shift_universal_6s` covering priority-queue extract-min, Micciancio-Voulgaris Voronoi construction, and Steps 2 through 4. `ShiftCVP.lean` and `RationalEpsBitComplexity.lean` formalize `D_2` entry bounds, rational `epsRat(G, q) <= epsFinal(G, q)` denominator bit bounds, `(s * 3^s) * coordBits` coordinate-array bit width, and `< 2 * 6^s` edge relaxation steps.
  - `WinRigorousLean` `arcsin-sn` quadrature interface glue, `VeluHalf2.Y1DescentBridge` instantiation, geometric connectedness on `Y_1(l)` for `l >= 13`, and formal Tate `S = 1`. Remaining boundaries cover `BanaszczykTailBound` under `y_1^* >= 767/1024` (versus Siegel `c_0 = sqrt(767/1024)` certified through `s = 84`). Five literature `IEANTN` prime-sum leaf bounds in `BklnwAntPrimeBridge` and `HKZSp2s.SiegelPerturbation` linkage to `OperatorNormBridge` also remain open.
  - Comparison-tier assumptions covering complex `theta`-duplication, `< 16^s` all-coset batch-CVP, and Pade `H_K(lambda_cd) != 0`.

## Reproduction

```bash
# 1. Verify repository file checksums
shasum -a 256 -c SHA256SUMS

# 2. Replay zero-import Lean 4.36.0 modules
for f in lean/*.lean; do
  lean +leanprover/lean4:v4.36.0 -DwarningAsError=true "$f"
done

# 3. Replay zero-import Lean 4.36.0 cores
for f in lean-v436-zero-import/*.lean; do
  lean +leanprover/lean4:v4.36.0 -DwarningAsError=true "$f"
done

# 4. Run pure-stdlib Python verifiers and outward-rounded FP48 sweeps
python3 -I -B scripts/verify_paper25_direct_box.py --mode core
python3 -I -B scripts/sweep_cr0_v2_bal.py --mode core
python3 -I -B scripts/verify_env18_uniform.py
python3 -I -B scripts/verify_sp2s_precision_bound.py
python3 -I -B scripts/exp_b1_e4_live_prejet_bridge.py
python3 -I -B scripts/cleanroom_check.py
```

To rebuild any of the `31` Lake-configured Mathlib4 `v4.36.0` packages under `lean-mathlib4-v436/<pkg>/`, enter the package directory and run `lake exe cache get && lake build`. Four standalone module directories without `lakefile.toml` (`p4_and_cubic_pencil`, `win_rigorous_lean`, `voronoi_gauge`, and `dynrange_invariant`) compile directly via `lean` against a Mathlib4 `v4.36.0` `LEAN_PATH`.

## License and Acknowledgments

Code in this repository is dual-licensed under either the MIT License in `LICENSE-MIT` or the Apache License, Version 2.0 in `LICENSE-APACHE`, at your option. Third-party Lean 4 adaptations under `lean-mathlib4-v436/gln_imports/` and `lean-mathlib4-v436/velu_disc_ratio/AbelianVarieties/` retain upstream Apache-2.0 licensing from `github.com/constantterm/gln`; see `LICENSE` for details.

Thanks to Javier Gonzalez for help with the technical setup.
