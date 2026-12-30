import DbSp2sClean.NodalDenominator
import DbSp2sClean.VeluDiscriminant
import DbSp2sClean.SymplecticGauss
import DbSp2sClean.ScalingAndAssumptions
import DbSp2sClean.ModularCurveY1
import DbSp2sClean.JacobiDerivative
import DbSp2sClean.EllipticNets
import DbSp2sClean.WeilCharacterSums
import DbSp2sClean.ExplicitPNT
import DbSp2sClean.UnprovedConjectures
import DbSp2sClean.ThetaEllipticNet
import DbSp2sClean.CleanAlgebraicNarrowingV6

/-!
# DB-Sp2s Clean Lean 4 Formalization Umbrella (Canonical 11-Module Bundle)

Re-exports all eleven modules of `db_sp2s_clean/`:

## Core 4 Modules (Wrapper-Free Upgraded Versions)
- `DbSp2sClean.NodalDenominator` — derived Weierstrass-to-Tate 5×5 Hensel system,
  formal `MvPolynomial.pderiv` Jacobian (`det = -a₁⁹`, **`-1`** at `S = 0` in every char),
  exact back-substitution uniqueness/existence, nodal family, Lagrange projectors,
  and sign-invariant denominator clearing.
- `DbSp2sClean.VeluDiscriminant` — certified `126`-decl module (`v_all = 0` for `p ≥ 7`,
  `w_all = 0` for `p ≥ 11`, `h = 1`, exact `ℓ = 3, 5` ratios, `ℓ = 2` contrast, and
  general odd-`ℓ` Galois 2-torsion QR; `FourFactorVeluLink` & `hr'_fac` explicitly conditional).
- `DbSp2sClean.SymplecticGauss` — general-`s` `Sp_{2s}(R)` group theory (`det(J_s) = 1`,
  explicit inverse `-J_s Mᵀ J_s`, block characterization, Siegel generators),
  general-dimension block Schur-complement LDU & quadratic-form completion of squares,
  `PosDef` Schur complement, nested ellipsoid peeling, universal `n`-D coordinate bound
  `(v i)² ≤ R * G⁻¹ i i`, and `Sp_{2s}(ℝ)` congruence invariance.
- `DbSp2sClean.ScalingAndAssumptions` — genuine real-analysis proofs (`2 < √12 < 4√2 < 8`,
  `Filter.Tendsto` hierarchy, `-log₂(1 - δ) < 1/10`), reported-crossover arithmetic,
  and `Prop`-only conjecture interfaces (shallow `conditional_speedup_crossovers` wrapper removed).

## Extended 7 Modules (Incl. Unconditional Upgrades & `ThetaEllipticNet`)
- `DbSp2sClean.ModularCurveY1` — universal Tate normal form `E_{b,c}` over any `CommRing`,
  exact integral affine models `Y₁(5)`, `Y₁(7)`, `Y₁(11)`, base ring `ℤ[1/6, 1/ℓ]`,
  universal mod-`p` reduction, canonical `c₄/c₆` short model, and `VariableChange` descent.
- `DbSp2sClean.JacobiDerivative` — Mathlib4 `Δ` & `η` product/modularity theorems,
  mod-`q⁷` Euler cube truncation, **full unconditional infinite Jacobi Triple Product**,
  **unconditional `jacobiTripleProductDeriv_proved : JacobiTripleProductDeriv`**, and
  **unconditional `Δ = (θ₁'(0)/2)⁸` corollaries** on `ball 0 1`.
- `DbSp2sClean.EllipticNets` — Stange (2011) rank-`r` elliptic nets, additive & nodal-cubic
  nets over any `CommRing`, rank-1 EDS & doubling recurrences, Mathlib4 `preΨ₄`/`Ψ₂Sq` bridge,
  and rank-2 Tate pairing scale law (`StangeTateIdentification` explicitly conditional).
- `DbSp2sClean.WeilCharacterSums` — exact linear/quadratic character sums over odd `𝔽_q`,
  hyperelliptic point counts, Gauss/Jacobi sums, and norm-form Hasse–Weil bound
  (`HyperellipticWeilBound` explicitly conditional).
- `DbSp2sClean.ExplicitPNT` — unconditional explicit Chebyshev bounds, Abel-summation
  transfers, and `Dusart2018Bounds` corollaries (`Dusart2018Bounds` explicitly conditional).
- `DbSp2sClean.UnprovedConjectures` — **full unconditional infinite complex Landen/Jacobi
  duplication** (`theta3 q ^ 2 + theta4 q ^ 2 = 2 * theta3 (q ^ 2) ^ 2` for `‖q‖ < 1`,
  two-variable `jacobiTheta₂` duplication for all `z : ℂ, 0 < τ.im`, and
  `complex_theta_duplication_conj_proved`), Cauchy exponential derivative decay on
  `horizontalStrip σ`, Padé uniqueness, and Stieltjes Hankel positivity (`det H_K ≠ 0`)
  (`StripHolomorphyConjecture` & `PadeNonsingularityConjecture` explicitly conditional).
- `DbSp2sClean.ThetaEllipticNet` — connects `JacobiDerivative` (`Δ = (θ₁'(0)/2)⁸`) to
  `EllipticNets` (`IsEllipticNet`, `IsQuadraticScaler`) and `FourFactorVeluLink`:
  normalized sigma product `sigmaNormProd`, `theta1Prod`, `z + 1`/`z + τ` quasi-periodicity,
  cusp degeneration, `HasDerivAt (sigmaNormProd q) 1 0`, `theta1Prod = θ₁'(0) * σ`,
  and `WeierstrassThreeTermIdentity q` (cusp witness proved unconditionally).
-/
