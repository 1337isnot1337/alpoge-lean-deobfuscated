/- Reading edition
Combines arithmetic existence, degree estimates, parameter conditions and base change to
establish the field criterion at one half for every number field.
-/

module
public import P.AuxiliaryBounds.F.FieldInputsFromGaussianModels
public import P.AuxiliaryBounds.A.ArithmeticConeWithFieldCompatibility
public import P.AuxiliaryBounds.F.FieldBaseChangeFromDegreeTheory
public import P.AuxiliaryBounds.U.UnboundedGaloisLimitData
public import P.AuxiliaryBounds.F.FieldCriterionFromUnboundedLimits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2

theorem main_hypotheses_hold : MainHypotheses :=
  ⟨ZeroEstimates.exists_arithmetic_cone_with_field_data, ZeroEstimates.field_theory_inputs.degree, ZeroEstimates.field_theory_inputs.additionLawsExistIff, ZeroEstimates.field_theory_inputs.uniform_zilber_pink_of_reduction,
    ZeroEstimates.Field.base_change_of_degree_theory ZeroEstimates.field_theory_inputs.degree⟩

theorem _root_.ZeroEstimates.main_statement_proof : ZeroEstimates.dedekindZeroFreeRightOfHalf :=
  field_criterion_of_main_hypotheses main_hypotheses_hold

end ZeroEstimates.Field.Quantitative2
