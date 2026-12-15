/- Reading edition
Obtains the form size bound over field extensions by applying a doubled height ratio
estimate to the field-embedding transfer of solution sets for forms.
-/

import P.Varieties.T.TransformedFormHeightAssemblies
import P.Varieties.F.FieldEmbeddingTransferForForms

namespace ProjectiveVarieties2.E
open SmoothHypersurfaces2.Vojta

theorem form_size_bound_over_extension : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → IntegralJacobianEncoding → FieldModelFromSymmetry → JacobianParameterHeightBound → UniformlyBounded2 BoundedJacobianCase → FormSizeBoundOverExtension :=
  fun o e => TransferLemmas3.uniform_bound_of_effective_data o e (field_embedding_transfer_forms o e)

end ProjectiveVarieties2.E
