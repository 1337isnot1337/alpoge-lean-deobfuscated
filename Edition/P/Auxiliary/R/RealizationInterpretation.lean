/- Reading edition
Builds a model realization from a shift-data realization via its pair model. Identifying
the shifted base on Unit with levelSub transfers the generation, shift and volume laws.
Existence of a shift-data realization then gives existence of a model realization.
-/

module

public import P.Auxiliary.S.ShiftDataRealizationExistence
import P.Auxiliary.S.ShiftedPairRealizationModel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

theorem Realization2.interpretation_nonempty {τ : ShiftData T} (R : τ.Realization2) : Nonempty τ.ModelRealization := by
  have hO : ∀ φ, R.pairModel.measuredLattice.shiftedBase φ Unit = R.levelSub φ := fun φ =>
      (R.pairModel_level_pow φ Unit).trans (SubmoduleModel.Sub.pow_unit _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.pairModel.measuredLattice.shiftedBase p.2 Unit) = R.pairModel.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.pairModel.measuredLattice, R.shiftChainCondition, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.pairModel.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.pairModel.pairModel_shift_generator ϑ (l, φ) _
  · rw [R.pairModel_level_pow]
    exact R.volume_span_sup_level φ v l
theorem interpretation_nonempty : Nonempty τ.ModelRealization := τ.realization_nonempty.elim Realization2.interpretation_nonempty
end ShiftData

end AuxiliaryTheory
