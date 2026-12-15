/- Reading edition
Feeds addition-law data into an auxiliary parameter estimate package to obtain both an
independent differential extension and a generic specialization extension.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

theorem AuxiliaryParameterEstimates.independent_and_generic_extension (s : AuxiliaryParameterEstimates) (additionLawsExistIff : BoxEstimates) : L2ExtensionFromSlice ∧ PointwiseL2Interpolation :=
  s.top additionLawsExistIff.hyperbolic_inputs_hold.leviForm2 additionLawsExistIff.hyperbolic_inputs_hold.holomorphicDiscAlgebra additionLawsExistIff.hyperbolic_inputs_hold.weak additionLawsExistIff.hyperbolic_inputs_hold.main4 additionLawsExistIff.hAddition3 additionLawsExistIff.mass additionLawsExistIff.slice

end ArithmeticCore.MilnorWood2.TensorValuationExtension
