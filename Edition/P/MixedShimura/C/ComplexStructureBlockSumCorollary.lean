/- Reading edition
Given the complex-structure equivariance hypothesis, shows that the complex structure
attached to a block sum of mixed Siegel points equals the block sum of their complex
structures.
-/

import P.MixedShimura.C.ComplexStructureOnBlockSums
import P.MixedShimura.M.MixedSiegelBlockSumInvariants

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LT.BlockSum
open Matrix Complex Siegel2

variable {g₁ r₁ g r : ℕ}

theorem complexStructure_siegelBlockSum (h4 : ComplexStructureEquivariance) (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (hX : reindexedBlockDiagonal s T ∈ siegelBlockMatrices (g₁ + g) (r₁ + r)) :
    inducedMap (reindexedBlockDiagonal s T) = left_auxiliary_condition_proof (inducedMap s) (inducedMap T) :=
  complexStructure_siegelBlockSum_of_mem h4 ((siegelBlockSum_mem_mixed_iff s T).1 hX).1 ((siegelBlockSum_mem_mixed_iff s T).1 hX).2 hX

end MixedShimura2.LT.BlockSum
