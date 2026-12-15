/- Reading edition
Shows that the coordinate property defined over an algebra transfers back along an
injective algebra map T → L, assuming each relevant module is flat over the base ring B.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence

theorem descends_along_injective_algHom : nonzeroDivisorDescends := by
  intro B K ι T L _ _ _ _ _ _ _ y j hj hf hr a c
  have hinj : Function.Injective
      (Algebra.TensorProduct.map j (AlgHom.id B (chart2 B y c))) :=
    Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
  refine comap_nonZeroDivisors_le_of_injective hinj ?_
  simpa using hr a c

end ArithmeticCore.AbelianHeights2.LogChartPatching
