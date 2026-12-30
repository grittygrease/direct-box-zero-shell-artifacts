import ContinuousPhaseDupLean4.ThetaDefs
import ContinuousPhaseDupLean4.DuplicationIdentity
import ContinuousPhaseDupLean4.AbsoluteErrorControl
import ContinuousPhaseDupLean4.AdversarialPhaseCancellation

/-!
# `ContinuousPhaseDupLean4`

Root module for the certified core of Priority C (`continuous_phase_dup_lean4`).

The currently certified module is `ContinuousPhaseDupLean4.ThetaDefs`, which
defines the Siegel upper half-space data, the real and complex quadratic forms,
the standard and normalized Siegel theta series with real/characteristic phases,
the lattice tail, and proves unconditional absolute summability of all theta
terms under the uniform lower-eigenvalue hypothesis `HasMinEigGe Y μ`, `μ > 0`.
-/
