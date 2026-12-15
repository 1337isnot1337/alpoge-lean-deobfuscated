/- Reading edition
Assembles three previously established component lemmas to prove that frames at field
places satisfy the Gauss property, meaning polynomial values have valuation equal to the
maximum coefficient valuation.
-/

module
public import P.AbelianHeights.G.GaussValuationFromDerivationFrame
public import P.AbelianHeights.D.DualDerivationsForFrames
public import P.AbelianHeights.D.DegreeReductionViaFrobenius

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual

public theorem gauss_property_of_frames : localNormStep :=
  GaussValuationFrame.gauss_valuation_of_frame GaussValuationFrame.dual_derivations_exist2 GaussValuationFrame.degree_reduction_holds2

end ArithmeticCore.AbelianHeights2.Dual
