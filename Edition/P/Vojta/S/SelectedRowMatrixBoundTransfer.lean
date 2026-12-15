/- Reading edition
Identifies selected rows of a matrix product with products of selected rows and applies a
sum estimate to transfer bounds to the resulting matrix.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open Matrix

private theorem submatrix_mul_apply_row {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl

theorem selected_row_bound_of_sum_estimate : TangentPlaceBoundExistence := by
  intro hSum2 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM hWitness4 hy hJetIndex hBSpec s I
  exact hSum2 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM hWitness4 hy hJetIndex
    (fun w i => by rw [submatrix_mul_apply_row]; exact hBSpec w (I i))

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
