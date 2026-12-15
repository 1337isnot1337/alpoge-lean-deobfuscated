/- Reading edition
Proves the common basis to sup norm statement by decomposing tensor elements into finite
sums of pure tensors with controlled factors and checking both required directions.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights
import P.Arithmetic.N.NormalizationReductionAndDualFunctionals

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem common_basis_to_sup_norm_holds : IntersectionHypothesis := by
  intro k V V' _ _ _ _ _ U'
  refine ⟨fun I U s hs h => ?_, fun U => ?_⟩
  · obtain ⟨r, u, q, -, hq, -, hqSpec, rfl⟩ := normalization_reduction_holds k V V' ⊤ U' s hs
    obtain ⟨g, -, hg⟩ := exists_coord_functionals_of_linearIndependent hq
    refine Submodule.sum_mem _ fun l _ => tmul_mem_box ((Submodule.mem_iInf _).2 fun p => ?_) (hqSpec l)
    have := box_induction_on (p := fun s => TensorProduct.rid k V ((g l).lTensor V s) ∈ U p)
      (fun u hu q _ => by simpa using (U p).smul_mem _ hu) (fun s t h1 h2 => by simpa using add_mem h1 h2) (h p)
    simpa [hg] using this
  · have e := LinearEquiv.ofInjective (TensorProduct.mapIncl U U')
      (Module.Flat.tensorProduct_mapIncl_injective_of_right U U')
    rw [show LinearMap.range (TensorProduct.mapIncl U U') = box U U' from TensorProduct.range_mapIncl U U'] at e
    exact ⟨by rw [← e.finrank_eq, finrank_tensorProduct], fun _ _ => Module.Finite.equiv e⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
