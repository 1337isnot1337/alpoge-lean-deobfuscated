/- Reading edition
Shows that an element with finitely many step values, each lying in the distinguished
class, satisfies a further regularity property by choosing finite index sets witnessing
each step.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.A.AgreementSetoidsAndGeneratedSupport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.isFiniteBasic.finitely_supported {y : h.W.M.F} (hy : h.isFiniteBasic y) : FinitelySupported y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset CoordSlot, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact exists_finite_support_generated (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, supported_of_steps_in_approx_closure fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact FiniteRankModel.generated_closure_mono (supported_steps_mono (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (FiniteRankModel.generated_mem_closure (hf _ hm))

end ZeroEstimates.Field
