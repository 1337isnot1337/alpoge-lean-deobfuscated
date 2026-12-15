/- Reading edition
Combines analytic coordinates, arithmetic computability, bounded kernel generators and
section span hypotheses with an additional input to obtain a field representation result.
-/

import P.UniformPoints.A.AdmissibleSetupCollisionAssembly
import P.UniformPoints.U.UniformRationalGeneratorBounds
set_option autoImplicit false

namespace UniformPoints2.BoundedFieldRepresentations
theorem field_representation_of_bounded_spans (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) (computability3 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (rel : UniformPoints2.BoundedSeminormKernelGenerators) (sections_in_bounded_span : UniformPoints2.sectionsInBoundedSpan) (bounded_field_representations : UniformPoints2.largeWeightRatiosGenerate) : UniformPoints2.boundedRationalGenerators := exists_uniform_bounded_rational_presentation left_supplement_of_base computability3 rel sections_in_bounded_span bounded_field_representations
end UniformPoints2.BoundedFieldRepresentations
