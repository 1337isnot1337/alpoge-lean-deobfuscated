/- Reading edition
Collects the integral closure properties, the dimension estimate for spaces with
bounded poles, regularity under reduction and the lifting of integral residues.
-/

import P.GeometricBounds.P.PoleBoundedDimensionLowerBound
import P.GeometricBounds.F.FunctionFieldClosureProperties
import P.GeometricBounds.R.ReductionDimensionBound
import P.GeometricBounds.I.IntegralResidueLift
import P.GeometricBounds.R.RegularReductionAssembly
import P.Curves.C.CurveArithmeticDependencyAssembly

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2.Field

theorem field_arithmetic_inputs : FieldArithmeticInputs := ⟨integral_closure_properties,
    PoleBoundedDimension.pole_bounded_finrank_bounds integral_closure_properties, regular_reduction,
  integral_lifts_of_dimension_preservation integral_closure_properties regular_reduction
      (MilnorWood2.Field.reduction_dimension_of_scaled_periods integral_closure_properties regular_reduction)⟩

end ArithmeticCore.SmoothCurveData
