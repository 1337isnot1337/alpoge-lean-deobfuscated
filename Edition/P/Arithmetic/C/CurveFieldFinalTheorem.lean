/- Reading edition
Instantiates the full assembly with each proved reduction step to conclude that the
toolkit and uniform coordinate bounds imply the genus, good family, low degree generator
and pairing gap statements.
-/

import P.Arithmetic.C.CurveFieldReductionAssembly
import P.Arithmetic.L.LowDegreeUniversalGenerator
import P.Arithmetic.R.RigidConstantsAndUniversalElements
import P.Arithmetic.G.GenusBoundFromNondegeneratePairing
import P.Arithmetic.G.GoodFamilyGenusBound
import P.Arithmetic.L.LowDegreeGeneratorForGoodFamilies
import P.Arithmetic.F.FrameDegreeDescentProof
import P.Arithmetic.E.ExtendingHomsFromUniversalRing
import P.Arithmetic.S.StrictPairingGapProof
import P.Arithmetic.P.PairingNondegeneracyAfterExtension

namespace ArithmeticCore.ValuedFunctionFields.Slope3

theorem done : GaloisBasis → IntegralityCriterion → GenusFrameDegreeBound ∧ GenusBoundedByGoodFamilyDegree ∧ GoodFamilyLowDegreeGenerator ∧ GenericCurveDescent :=
  point_bounds_of_inputs genus_frame_bound_of_toolkit frame_degree_descent pairing_nondegenerate_after_extension scalar_descent_of_inputs extend_hom_from_universal universal_generator_low_degree genus_bound_of_good_family good_family_low_degree_generator strict_pairing_gap_of_toolkit

end ArithmeticCore.ValuedFunctionFields.Slope3
