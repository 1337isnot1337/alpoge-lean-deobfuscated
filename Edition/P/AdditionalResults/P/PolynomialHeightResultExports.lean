/- Reading edition
Exports the Lang–Silverman statement, polynomial bounds, a height gap and subgroup
count, properties of CM fields, a companion statement and the ground field result.
-/

import P.Heights.P.PolynomialGroundRelationAssembly

namespace PolynomialHeightResults
theorem importedLangSilvermanProof : CanonicalHeights2.Poly.ImportedLangSilverman := CanonicalHeights2.Poly.importedLangSilvermanProof
theorem auxiliary_polynomial_bound : CanonicalHeights2.Poly.heightBound_of_small_generators := CanonicalHeights2.Poly.auxiliary_polynomial_bound
theorem importedHeightGapProof : CanonicalHeights2.Poly.HeightGapAndSubgroupCount := CanonicalHeights2.Poly.importedHeightGapProof
theorem additional_polynomial_bound : CanonicalHeights2.Poly.regulatorBounds := CanonicalHeights2.Poly.additional_polynomial_bound
theorem cmFieldPropertiesProof : CanonicalHeights2.CMFieldProperties2 := CanonicalHeights2.Poly.cmFieldPropertiesProof
theorem polynomial_companion_statement : CanonicalHeights2.BoundedHeightFiniteness2 := CanonicalHeights2.Poly.polynomial_companion_statement
theorem importedOverGroundProof : CanonicalHeights2.Poly.ImportedOverGround := CanonicalHeights2.Poly.importedOverGroundProof
end PolynomialHeightResults
