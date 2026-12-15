/- Reading edition
Specializes the trivial-subfield property and combines dimension comparisons with
height-elimination inputs to show that the bottom and top invariant fields are saturated
under small-height hypotheses.
-/

import P.AdditionalResults.T.TopLevelHyperbolicityAssembly

set_option autoImplicit false
namespace Bound2.W
def IsBottomField : FieldPredicate3 := fun _ K => K = ⊥
def BottomTopSaturated : Prop := ∀ (A : Bound2.A.HeightStructureWithFiniteness) (W : DynamicalFieldData) (O : W.V), IsAdmissible18 (toHeightFunction2 A) O → IsInvarianceSaturated (⊥ : W.F) ⊤ → IsCompatibleWithAllModels (⊥ : W.F) ⊤ → IsSaturated2 O ⊥ ⊤
theorem bottom_top_saturated_of_inputs (periodLattice5 : FieldAndCenterDimensionProperties) (hRegular42 : ∀ A, CounterexampleYieldsFiltrationData IsBottomField (toHeightFunction2 A)) (heightElim : HeightElimination) (e : BoundaryOrNontrivialSymmetry) (galoisCoords2 : InvariantDirectionRigidity) (descentInput2 : ObstructionOfFullJetSpace) (closingInput : BoxFamilyObstruction) : BottomTopSaturated := by
  intro A W O hO m r
  by_contra n
  obtain ⟨j, q⟩ := ((periodLattice5 W ⊥ ⊥ m.1 m.1).2 O hO.1).1.exists
  refine saturation_obstruction_of_auxiliary_results (hRegular42 A) heightElim e galoisCoords2 descentInput2 closingInput W O ⊥ ⊥ ⊤ hO m ⟨m.1, le_rfl, rfl, fun _ h _ => h⟩ ⟨j, j, q, q, rfl⟩ (fun K k l s => ?_) r
  rcases (bot_le : ⊥ ≤ K).eq_or_lt with rfl | lt
  · exact n s
  · exact m.2.2.2 K k lt l
end Bound2.W
