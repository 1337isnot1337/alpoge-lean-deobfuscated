/- Reading edition
Combines optimal subvariety, Lie, form and finiteness inputs to show that form separation,
coordinate embedding and domain correspondence together imply distinguished sets are
subvarieties.
-/

import P.Shimura.D.DistinguishedSetsAreSubvarietiesProof
import P.Shimura.C.ChartInputAssembly
import P.Shimura.A.AssemblyOfPeriodFrameResults

set_option autoImplicit false
namespace MixedShimura3.Sc
theorem subvarieties_of_inputs (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) (idealUnit : domainAutomorphismProperties) (gp : compatibleLevelsExist) :
    formClosureAndSeparation → coordinateEmbeddingExists → embeddingDomainCorrespondence → distinguishedSetsAreSubvarieties := distinguished_sets_are_subvarieties a y (LocalUniformization.anchor a) d t lc quadratic_limit_of_bounded_defect al idealUnit gp (PeriodFrames.den a y idealUnit) (PeriodFrames.assemble_polynomial_frame_result a y idealUnit) (PeriodFrames.imag_part_invariant_aut a idealUnit)
end MixedShimura3.Sc
