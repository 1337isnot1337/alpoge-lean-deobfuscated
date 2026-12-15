/- Reading edition
Combines monotone computable majorants, a solvability characterisation, integral Jacobian
encoding, height transfer and embedding invariance with a uniform witness bound to derive
the main effective statement.
-/

import P.Varieties.T.TransformedFormHeightAssemblies
import P.Varieties.F.FieldEmbeddingTransferForForms

namespace ProjectiveVarieties2.E

theorem main_of_uniform_witness_bound : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant → EffectiveDataCriterion → IntegralJacobianEncoding → FieldModelFromSymmetry → FrameDataEmbeddingInvariant → FrameHeightBound2 → UniformlyBounded2 BoundedFrameCase → PositiveShiftFieldModel :=
  fun o e => TransferLemmas3.genericPointModels_of_tools o e (field_embedding_transfer_forms o e)

end ProjectiveVarieties2.E
