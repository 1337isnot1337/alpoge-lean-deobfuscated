/- Reading edition
Derives the transfer of normalized exponential uniformizations between complex embeddings
from the main reduction statement for complex uniformization.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.U.UniformizationAndLatticeConsequences
import P.AdditionalResults.E.ExponentialCoordinatesAndUniqueness
import P.AdditionalResults.C.ComplexUniformizationAndTorsionStatements

namespace Hypotheses

open AbelianVarietyArithmetic Filter Topology CategoryTheory AlgebraicGeometry Limits TorsionInertia ComplexPoints Matrix TensorProduct ComplexUniformization
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exponential_transfer_across_embeddings : ExponentialTransferAcrossEmbeddings := fun _ _ _ _ _ τ _ h => (ComplexUniformization.reduction_main h).2.1 τ

end Hypotheses
