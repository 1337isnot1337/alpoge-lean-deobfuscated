/- Reading edition
Records how the interleaving index equivalence sends each of the four coordinate ranges
and shows that the block sum of mixed points evaluated through it gives block-diagonal
entries.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LT.BlockSum
open Matrix Complex Siegel2

variable {g₁ r₁ g r : ℕ}

@[simp] theorem boxComm_inl_castAdd (i : Fin g₁) : blockIndexEquiv g₁ r₁ g r (.inl (Fin.castAdd r₁ i)) = Fin.castAdd (r₁ + r) (Fin.castAdd g i) := by
  simp [blockIndexEquiv, Equiv.sumSumSumComm]
@[simp] theorem boxComm_inl_natAdd (j : Fin r₁) : blockIndexEquiv g₁ r₁ g r (.inl (Fin.natAdd g₁ j)) = Fin.natAdd (g₁ + g) (Fin.castAdd r j) := by
  simp [blockIndexEquiv, Equiv.sumSumSumComm]
@[simp] theorem boxComm_inr_castAdd (i : Fin g) : blockIndexEquiv g₁ r₁ g r (.inr (Fin.castAdd r i)) = Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i) := by
  simp [blockIndexEquiv, Equiv.sumSumSumComm]
@[simp] theorem boxComm_inr_natAdd (j : Fin r) : blockIndexEquiv g₁ r₁ g r (.inr (Fin.natAdd g j)) = Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j) := by
  simp [blockIndexEquiv, Equiv.sumSumSumComm]

theorem siegelBlockSum_apply_boxComm (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (a b) :
    reindexedBlockDiagonal s T (blockIndexEquiv g₁ r₁ g r a) (blockIndexEquiv g₁ r₁ g r b) = fromBlocks s 0 0 T a b := by
  simp [reindexedBlockDiagonal, reindex_apply]

end MixedShimura2.LT.BlockSum
