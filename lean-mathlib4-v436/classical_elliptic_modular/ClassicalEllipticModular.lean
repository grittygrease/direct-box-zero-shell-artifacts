import ClassicalEllipticModular.FormalLogSigma
import ClassicalEllipticModular.Rank3EllipticNet
import ClassicalEllipticModular.ModularCurveY1General
import ClassicalEllipticModular.ModularCurveY1Cleanup
import ClassicalEllipticModular.OddDegreeDisc
import ClassicalEllipticModular.Y1ElevenAudit
import ClassicalEllipticModular.Y1RigidDimAudit
import ClassicalEllipticModular.Y1GaugeFixedCurve
import ClassicalEllipticModular.WeierstrassPUniformization
import ClassicalEllipticModular.Rank3UniformizationBridge
import ClassicalEllipticModular.Rank3UniformizationProved
import ClassicalEllipticModular.TateNodalQuotient
import ClassicalEllipticModular.Y1GmQuotient
import ClassicalEllipticModular.Y1GmQuotientProps
import ClassicalEllipticModular.Y1ConnectednessAnd11
import ClassicalEllipticModular.TateNodalFormalSeries
import ClassicalEllipticModular.Y1QuotientBridges

/-!
# Classical Algebraic Curves, Formal Groups & Modular Curve `Y₁(ℓ)` (`ClassicalEllipticModular`)

Self-contained pure-mathematics Lean 4.36.0 + Mathlib4 v4.36.0 package covering:
1. `FormalLogSigma`: From Mathlib's `WeierstrassCurve` (`y² = x³ + A x + B`), all-degrees
   existence and uniqueness of the formal logarithm `z(t) = t + (2/5) A t⁵ + (3/7) B t⁷ + O(t⁹)`
   and normalized Weierstrass sigma power series `σ_W(z) = z + (1/60) A z⁵ + (1/210) B z⁷ + O(z⁹)`,
   plus complex curve-identification scaling `Δ(E_q) = 256 Δ(q)` and
   `Δ(E_q / ⟨…⟩) = ℓ¹² · 256 Δ(q^ℓ)` for `0 < ‖q‖ < 1` and odd prime `ℓ ≥ 5`.
2. `Rank3EllipticNet`: Unconditional rank-1/2/3 elliptic-net uniqueness (`rank3_elliptic_net_unique_slice_one`),
   self-contained normalized Weierstrass sigma product & three-term identity, normalized rank-3 sigma
   net `sigma3Net`, Mathlib division-polynomial identification, and Stange (2011) Theorem 3.7
   (`stange_2011_thm_3_7`: `W_{(u, v, 1)}(P, Q, Z) = σ_3(z_P, z_Q, z; u, v, 1)`).
3. `ModularCurveY1General`: Over `ℤ[1/6, 1/ℓ]`, unconditional standard smoothness, flatness, and
   complex base-change injectivity of the universal rigid moduli ring `Y1RigidRing ℓ` for arbitrary
   prime `ℓ ≥ 5` (via explicit `Algebra.SubmersivePresentation` + Jacobian determinant); unconditional
   smoothness, flatness, and geometric connectedness of `Y₁(5)` and `Y₁(7)`; `SL₂(ℤ) → SL₂(ℤ/ℓℤ)`
   surjectivity and transitivity on primitive `ℓ`-torsion; complex Nullstellensatz for reduced
   finite-type `ℂ`-algebras; and specialization of regular-function relations `F² = G` from
   `Y₁(ℓ)(ℂ)` to `Y₁(ℓ)(𝔽_p)` for all primes `p ≥ 5, p ≠ ℓ`.
4. `ModularCurveY1Cleanup`: Unconditional reducedness of `ℂ ⊗[ℤ[1/6ℓ]] Y1RigidRing ℓ`
   for every `ℓ ≥ 1` (discharging the hypothesis of `specialize_sq_relation_y1RigidRing`)
   and an unconditional `KatzMazurY1Curve 11` witness via `v² + v = u³ - u²` localized at `2v + 1`.
5. Priority 3 additions (`OddDegreeDisc`, `Y1ElevenAudit`, `Y1RigidDimAudit`,
   `WeierstrassPUniformization`, `Rank3UniformizationBridge`, `TateNodalQuotient`).
6. Priority 13 additions: the genuine degree-0 `𝔾_m`-invariant quotient `Y1InvSubalgebra ℓ`
   (`Y1GmQuotient`, `Y1GmQuotientProps`: Laurent splitting, smoothness, flatness, relative
   dimension one, complex reducedness, `discInv`); connectedness and discriminant Bézout
   certificates (`Y1ConnectednessAnd11`); formal nodal series and Vélu discriminant-ratio
   specialization (`TateNodalFormalSeries`); and quotient bridges (`Y1QuotientBridges`).
-/
