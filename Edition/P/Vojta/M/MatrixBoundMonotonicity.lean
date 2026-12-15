/- Reading edition
Shows that increasing the logarithmic bound preserves the condition on a number field
point and matrix by monotonicity of the exponential.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open NumberField ArithmeticCore.V.AtlasAssembly

theorem point_matrix_bound_mono : TangentPlaceBoundMono := by
  intro F _ _ s ι N Λ Λ' x Z hΛ hDataZ
  exact ⟨fun w a l => (hDataZ.1 w a l).trans (Real.exp_le_exp.mpr hΛ), hDataZ.2⟩

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
