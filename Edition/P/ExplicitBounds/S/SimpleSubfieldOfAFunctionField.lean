/- Reading edition
Defines the inclusion of a simple intermediate field and establishes the function field
and separating generator properties under the given hypothesis.
-/

import P.ExplicitBounds.R.ResiduesOfExactAndLogarithmicForms
import P.AdditionalResults.F.FunctionFieldNormOrdersAndResidues
import P.AdditionalResults.T.TraceResiduesAndDifferentialPullback

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
def simpleSubfieldInclusion (x : F) : FunctionFieldMorphism k k⟮x⟯ k F := FunctionFieldMorphism.baseChange3 (IntermediateField.val k⟮x⟯)

variable {x : F} (hx : isSeparatingParameter k x)
include hx

theorem simple_subfield_is_function_field : hasGraphSizeBound k k⟮x⟯ := by
  refine hasGraphSizeBound.sub2 _ fun e => hx.1 ?_
  have hmem : x ∈ (⊥ : IntermediateField k F) := e ▸ IntermediateField.mem_adjoin_simple_self k x
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem adjoin_simple_gen_is_separating : isSeparatingParameter k (IntermediateField.AdjoinSimple.gen k x) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).1 ?_, ⟨fun y => ?_⟩⟩
  · rw [AdjoinSimple.algebraMap_gen]
    exact hx.1
  · have hy : y ∈ k⟮AdjoinSimple.gen k x⟯ := by
      have hMapAdjoinGen : ((k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯)) = k⟮x⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val,
          AdjoinSimple.coe_gen]
      have : (y : F) ∈ (k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯) := by
        rw [hMapAdjoinGen]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 this
      exact (Subtype.ext hzy : z = y) ▸ hz
    exact isSeparable_algebraMap (F := k⟮AdjoinSimple.gen k x⟯) ⟨y, hy⟩

end ArithBounds.FunctionFields2
