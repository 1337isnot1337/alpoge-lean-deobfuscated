/- Reading edition
Uses cell splitting for disjoint generators and their generated submodules to establish
grading cancellation on a transported filtration under singleton support hypotheses.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2
import P.PrimeCoordinates.G.GaussianIndependenceAndCenteredIndicators

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace SupportedStepCancellation
open PrimeCoordinates
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]

private theorem is_cell_split_of_mem_disjoint_generators {I : Finset CoordSlot} {x x' : W.M.F} (h :
    Filtration2.IsOpposite x x') (hx : SupportedOn I x)
    (hx' : SupportedOn I x') {U : W.M.Sub Unit} (hU : U ∈ disjointGenerators W I) : Filtration2.IsCellSplit x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, SupportedOn I y → ∀ a, FiniteRankModel.relativeDimension (U ⊓ y.step a) =
      FiniteRankModel.relativeDimension U * FiniteRankModel.relativeDimension (y.step a) := fun hy a => by
    have := dim_inf_eq_mul_of_supported hU (hy.stepsDisjointGenerated hd.symm a)
    rwa [SubmoduleModel.Sub.pow_unit, inf_comm, mul_comm] at this
  rw [Filtration2.IsCellSplit, gram_indicator_of_dim_inf_mul (indep hx), gram_indicator_of_dim_inf_mul (indep hx'), h.firstMoment]
  ring

private theorem is_cell_split_of_is_disjoint_generated {I : Finset CoordSlot} {x x' : W.M.F} (h :
    Filtration2.IsOpposite x x') (hx : SupportedOn I x)
    (hx' : SupportedOn I x') {S : W.M.Sub Unit} (hS : IsDisjointGenerated W I S) : Filtration2.IsCellSplit x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      Filtration2.IsCellSplit x x' U ↔ Filtration2.IsCellSplit (x.translate2 (-x.firstMoment)) (x'.translate2 (-(-x.firstMoment))) U := fun {U} => by
    rw [Filtration2.IsCellSplit, Filtration2.IsCellSplit, Filtration2.inner_translate_right, Filtration2.inner_translate_right]
    constructor <;> intro e <;> linarith
  have mass : mass2 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FiniteRankModel.cell_split_of_mem_generated_closure (h.translate2 _) ?_ (fun U hU =>
      shift.1 (is_cell_split_of_mem_disjoint_generators h hx hx' hU)) hS)
  rw [Filtration2.firstMoment_translate, mass]
  ring

end SupportedStepCancellation

theorem supported_step_cancellation : SupportedStepCancellation := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up hUpAux
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.is_tame]
  obtain ⟨d, on⟩ := S.exists_supported_outsideOutputs ok hN
  exact fun t => SupportedStepCancellation.is_cell_split_of_is_disjoint_generated n.up_down_opposite up hUpAux
      (on.stepsDisjointGenerated disjoint_singleton_outsideOutputs t)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
