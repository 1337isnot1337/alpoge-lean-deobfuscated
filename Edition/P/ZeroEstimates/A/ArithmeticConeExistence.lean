/- Reading edition
Construct an arithmetic model with a filtration that preserves
joins and with Frobenius-invariant reduction dimension. Use the
Gaussian filtration and the existence of the required limits.
-/

module

public import P.ZeroEstimates.U.UnconditionalInputsAssembly
public import P.ZeroEstimates.F.FieldReductionBasics
import P.Auxiliary.A.AlgClosureBaseChangeAndConeInput

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

theorem exists_arithmetic_cone_with_field_data : ∃ A : ArithmeticModel, FiltrationPreservesJoins A ∧ Field.FrobeniusInvariantReductionDim A := by
  obtain ⟨m⟩ := has_gaussian_filtration_model
  obtain ⟨m'⟩ := m.toPointModel2.nonempty_pairIndex_of_binary
  obtain ⟨P⟩ := m'.limitConstruction_nonempty
  obtain ⟨Z⟩ := P.limitConstruction_full_nonempty
  obtain ⟨A, h1, h2⟩ := Z.exists_cone_input_sup_and_frobenius
  exact ⟨A, h1, fun P _ _ _ _ t S => h2 P t S⟩

end ZeroEstimates
