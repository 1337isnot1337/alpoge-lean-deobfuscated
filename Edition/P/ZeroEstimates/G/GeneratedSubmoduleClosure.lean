/- Reading edition
Proves that the generated submodule predicate is preserved under binary block sums, finite
indexed tensor products of unit submodules, and finite powers of a single unit submodule.
-/

module
public import P.ZeroEstimates.S.ShiftedSubmoduleSlicesAndEvalRow
public import P.ZeroEstimates.F.FrobeniusScoreInjectiveMatrixBound
public import P.Auxiliary.G.GradedProductCompatibility
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace Cells2
open CellComplex
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem generated_blockSum {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.Generated S) (hS' : h.W.Generated S') : h.W.Generated (S.blockSum S') := by
  exact SubmoduleModel.Generated.blockSum hS hS'

theorem generated_sigmaTensor {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.Generated (U j)) :
    h.W.Generated (LocalModels.productSub U) := by
  exact LocalModels.FiltrationTheory2.generated_sigma_tensor2 hU

theorem generated_pow {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.Generated U) :
    h.W.Generated (SubmoduleModel.Sub.pow κ U) := by
  rw [← LocalModels.LinearProducts.productSub_const]
  exact LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => hU

end Cells2
end ZeroEstimates.Field
