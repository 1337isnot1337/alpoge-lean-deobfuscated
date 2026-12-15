/- Reading edition
Combines the analytic hypothesis for Hecke L-series with the quotient index bound and
reduction to faithful characters to obtain Galois character realization.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.ReductionToFaithfulGaloisCharacters
import P.Analytic.F.FaithfulCharacterPrincipalReciprocity
import P.Analytic.C.CyclicRayNormQuotientLowerBound
import P.Analytic.G.GaloisQuotientIndexBound

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

theorem character_realization_of_hecke (hH : heckeAnalyticContinuation) : galoisCharacterRealization :=
  realization_of_faithful_characters fun K M _ _ _ _ _ _ ψ hψ =>
    principal_reciprocity_of_injective hH cyclic_ray_norm_lower_bound (quotient_index_bound_of_hecke hH) K M ψ hψ

end RayNormReciprocity

end Deduction2
