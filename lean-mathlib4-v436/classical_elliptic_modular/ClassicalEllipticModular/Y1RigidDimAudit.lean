import ClassicalEllipticModular.ModularCurveY1General

open ClassicalEllipticModular.ModularCurveY1General

namespace Y1RigidDimAudit

theorem y1RigidRing_isStandardSmoothOfRelativeDimension_two (ℓ : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension 2 (baseRingZ16L ℓ) (Y1RigidRing ℓ) :=
  (y1SubmersivePresentation ℓ).isStandardSmoothOfRelativeDimension (by
    unfold Algebra.Presentation.dimension
    simp)

#print axioms Y1RigidDimAudit.y1RigidRing_isStandardSmoothOfRelativeDimension_two

end Y1RigidDimAudit
