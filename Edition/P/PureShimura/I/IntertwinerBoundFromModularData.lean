/- Reading edition
Derives the intertwiner entry bound, which controls integral matrices relating two
Siegel-type regions linearly in a trace bound, from a modular finiteness statement
supplying suitable theta data.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.T.ThetaBaseFromNondegenerateJets

set_option autoImplicit false
namespace PureShimura2.scaleFactor5.IntertwinerBoundFromModularData

theorem standardProductBasis (h : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight) : IntertwinerEntryBound := fun D M k M0 hLevelCondition hTraceCongruenceLifting => by
  obtain ⟨r, θ, 𝒯, ⟨a, b, _, ⟨j, rfl⟩, c, d⟩, e⟩ := h D M k M0 hLevelCondition hTraceCongruenceLifting
  exact ⟨j, r, θ, ⟨𝒯, e, a⟩, c, fun i => mul_one (k * j) ▸ (d 1 _).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ =>
    (MvPolynomial.eval_X i).symm⟩, b, fun j f => (d j f).1⟩

end PureShimura2.scaleFactor5.IntertwinerBoundFromModularData
