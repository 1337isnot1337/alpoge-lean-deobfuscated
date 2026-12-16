/- Reading edition
Combines the normalized number field height formula, a coordinate height comparison and
two auxiliary hypotheses to obtain a further canonical height statement.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.AdditionalResults.F.FinitenessOfZeroHeightParameters
set_option autoImplicit false

theorem CanonicalHeights2.P.consequence_of_height_comparison (he : CanonicalHeights2.HeightNormalization) (hk : CanonicalHeights2.ProjectiveHeightLaws) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (height_comparison_of_addition_law : CanonicalHeights2.CanonicalHeightComparison) : CanonicalHeights2.FiniteRationalZeroHeightSet := CanonicalHeights2.P.ThreeTerm.finite_corresponds_and_canonicalHeight_eq_zero he hk mod height_comparison_of_addition_law
