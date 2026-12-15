/- Reading edition
Derives the field base change condition from existence of degree theories using a rational
basis of each Galois number field.
-/

module
public import P.AuxiliaryBounds.D.DescentOfScalarExtensionAlongBasis
public import P.AuxiliaryBounds.S.ScalarExtensionOfSubmoduleSystems
public import P.AuxiliaryBounds.S.ScalarDefectPadicValuation
public import P.AuxiliaryBounds.R.ReductionCompatibilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

theorem base_change_of_degree_theory (hIndexWeightEq : ∀ A : ArithmeticModel, Nonempty (DegreeTheory A)) : scalarExtensionExists := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨instanceData⟩ := ScalarExtensionData2.nonempty_of_card_le2 L b A
  obtain ⟨deg⟩ := hIndexWeightEq A
  refine ⟨b, hb, instanceData, fun S hS => instanceData.generated_e S hS, fun U hU => instanceData.generated_ext U hU,
    fun S ε hε => instanceData.exists_generated_dist_lt2 S ε hε, fun ℓ _ _ _ S a ha => instanceData.valuation_eq_padicVal_norm_mul_dim ω hb deg ℓ S a ha,
    fun P _ ι => instanceData.reduceSub_compatibilities ω hb P ι⟩

end ZeroEstimates.Field
