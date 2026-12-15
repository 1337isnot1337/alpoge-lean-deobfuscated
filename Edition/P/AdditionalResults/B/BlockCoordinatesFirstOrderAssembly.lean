/- Reading edition
Combines a counting-bound input with a block-movement input to prove the first-order
block-coordinates statement, choosing witnesses for each field, level and degree before
assembling the uniform bound.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents

set_option autoImplicit false
namespace UniformBounds2.FieldTensorLift
theorem block_coordinates_first_order_holds : UniformBounds2.blockCoordinatesFirstOrder := by
  intro hPowBound hCountBound k _ _ _ N δ d
  choose μ hμ using hPowBound k N
  obtain ⟨B, hB⟩ := hCountBound μ k N δ d
  refine ⟨B, fun t ht K hK X hX => ?_⟩
  obtain ⟨𝒵, a, b, c⟩ := hB t ht K hK X hX
  refine ⟨𝒵, a, b, fun Z hZMem => ?_⟩
  obtain ⟨i, e, l, hTBounds, n⟩ := c Z hZMem
  exact ⟨i, hTBounds.imp fun T h => ⟨fun A m => (h.1 A m).trans l, h.2⟩, fun e' h => n (hμ e Z hTBounds e' h)⟩
end UniformBounds2.FieldTensorLift
