/- Reading edition
Assembles the ideal atlas inequality transfer from the pair transfer and height sum
hypotheses.
-/

module
public import P.Arithmetic.A.AtlasHeightInequalityAssembly

@[expose] public section

namespace ArithmeticCore.Complete2
open ArithmeticCore.V.Vojta

theorem ideal_atlas_inequality_transfer : AtlasInequalityTransfer := by
  intro hPL hHeightSum hCastEq hFE hCF G G' hL hS hG hBC hCAux hNormLe hUAux hEntropyB
  exact ⟨fun pairLocalSum => AtlasInequalityTransfer.atlas_height_inequality_of_pair_sum hPL hHeightSum hCastEq hFE hCF hL.1 hS hG hBC hCAux hNormLe hUAux hEntropyB pairLocalSum
      (fun g d => (AtlasInequalityTransfer.lift_degreeAdjustedGrowth_bounds hL g d).1) (fun g d L hLift63 => (AtlasInequalityTransfer.lift_degreeAdjustedGrowth_bounds hL g d).2 L hLift63),
    fun pairLocalSum => AtlasInequalityTransfer.atlas_height_inequality_of_pair_sum hPL hHeightSum hCastEq hFE hCF hL.1 hS hG hBC hCAux hNormLe hUAux hEntropyB pairLocalSum
      (fun g d => (AtlasInequalityTransfer.growth_lift_bounds hL g d).1) (fun g d L hLift63 => (AtlasInequalityTransfer.growth_lift_bounds hL g d).2 L hLift63)⟩

end ArithmeticCore.Complete2
