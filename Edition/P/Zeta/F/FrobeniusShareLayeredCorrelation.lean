/- Reading edition
Derives a layered correlation bound for the Frobenius share system of a number field L
from unbounded limit data, a base quantitative estimate, and an analytic log-derivative
decomposition.
-/

module

public import P.Zeta.L.LayeredCorrelationAlternate
public import P.Zeta.W.WeightedExplicitBoundAssembly
public import P.Zeta.I.IndependentSitesFromFinitePlaces
public import P.Zeta.C.ChebotarevFromLogDerivative

@[expose] public section

noncomputable section

namespace ZetaTheory

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem frobeniusShare_layered_bound (hw : ZeroEstimates.Field.Quantitative2.HasUnboundedLimitData L) (hq : profileFamilyStatement)
    (hD : Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L))) : layeredCorrelationBound (ZeroEstimates.frobeniusShare L) :=
  layeredCorrelation_of_unbounded L hw hq
    (weightedExplicitBound_of_inputs L (bandApproximant_exists_field L) ScalarExtensionEquiv.exists_independent_sites (chebotarev_of_logDerivData (ZeroEstimates.frobeniusShare_isShare L) hD))

end ZetaTheory
