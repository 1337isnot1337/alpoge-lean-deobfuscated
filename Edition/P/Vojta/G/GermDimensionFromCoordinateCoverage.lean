/- Reading edition
Uses injectivity of a germ’s transcendence basis and coverage by a coordinate family to
bound both the dimension and family cardinality by a².
-/

import P.Vojta.G.GermMatrixTransferInterfaces

namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open Fintype (card)

theorem germ_dimension_le_sq_of_coverage : CoordinateCountBound := by
  intro F _ 𝒢 σ _ d a c hle hT
  have hinj : Function.Injective 𝒢.T := 𝒢.basis.1.injective
  choose g hg using hT
  have hginj : Function.Injective g := fun i j h => hinj (by rw [← hg i, ← hg j, h])
  have hs : 𝒢.s ≤ card σ * d := by simpa using Fintype.card_le_of_injective g hginj
  have hsq : card σ * d ≤ a ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨hs.trans hsq, hsq⟩

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
