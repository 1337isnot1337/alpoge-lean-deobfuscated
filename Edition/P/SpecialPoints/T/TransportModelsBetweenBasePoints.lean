/- Reading edition
Transfers a coordinate model and its effective companion between base points in the same
Hermitian domain while preserving their numerical parameters.
-/

import P.SpecialPoints.T.TwoVarietyUniformityPrerequisites
import P.SpecialPoints.H.HermitianDomainBasepointInvariance

set_option autoImplicit false
namespace PureShimuraBounds2.G
open PureShimura2 PureShimuraBounds2.U.CoordPolynomial

theorem sigma_equivariant : transferAcrossDomain := fun n L J _ J' m M R r θ' ζ k a b => by
  have h := hermitian_domain_eq_of_mem L m
  obtain ⟨θ, p, q⟩ : ∃ θ, ThetaModelOnDomain L (hermitianDomain2 L J) (complexDimension2 L J) (level2 L J) θ M R ζ ∧
      scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) θ = scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') θ' := by
    rw [← h, ← complex_dimension_eq_of_mem L m, ← congruence_subgroup_eq_of_domain_eq h]
    exact ⟨θ', (model_iff_model_on_domain L).1 a, rfl⟩
  refine ⟨θ, (model_iff_model_on_domain L).2 p, ?_⟩
  unfold EffectiveSubspaceAndDenominatorBounds Over isMinimalLieSpan at b ⊢
  rwa [show cone2 L J θ = cone2 L J' θ' from q, ← h, ← congruence_subgroup_eq_of_domain_eq h, ← lie_domain_eq_of_domain_eq h]

end PureShimuraBounds2.G
