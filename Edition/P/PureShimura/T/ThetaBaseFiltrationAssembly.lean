/- Reading edition
Combines theta base existence, prime filtration families, theta algebraicity from torsion
and local finiteness hypotheses to derive the main conditional statement of this branch.
-/

import P.PureShimura.I.IsotropicLinesAndTorusEigenvalueInputs
import P.PureShimura.R.RationalStructureOfDomainProjection
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius.BoundedIntegralPresentations
open Matrix

theorem main_statement_of_theta_inputs (bs : ThetaBaseExistence) (hInput30 : PrimeFiltrationFamily) (al : ThetaAlgebraicityFromTorsion) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (minLie : F.MinimalLieDomainProperties) : AdjointBasisCongruenceSpan := fun D M M0 hBoundArg t x => by
  obtain ⟨U, u, s, sp⟩ := scaleFactor5.RationalProjection2.rowSchedule bs hInput30 al fieldInput2 minLie D M M0 hBoundArg
  have top := ((minLie D ⊤ _).2 t).2.2 U _ u.1 fun y hy => s.ge hy.1
  refine Submodule.span_le.2 ?_ (sp x (top trivial))
  rintro _ ⟨γ, g, rfl⟩
  refine sub_mem (Submodule.subset_span ⟨γ, g, rfl⟩) (Submodule.subset_span ⟨1, one_mem (D.level2 M), ?_⟩)
  simp [castMap2]

end PureShimura2.ModPFrobenius.BoundedIntegralPresentations
