/- Reading edition
The field criterion gives a nonvanishing continuation of (s − 1)ζ_K(s) to Re s > 1/2. Its
inputs include an arithmetic cone with field data and base change from degree theory.
-/

module
public import P.ZeroEstimates.U.UnconditionalInputsAssembly
public import P.ZeroEstimates.A.ArithmeticConeExistence
public import P.ZeroEstimates.B.BaseChangeFromDegreeTheory
public import P.ZeroEstimates.M.MainHypothesesToUnboundedLimitData
public import P.ZeroEstimates.F.FieldCriterionFromMainHypotheses

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2

theorem main_hypotheses_hold : MainHypotheses :=
  ⟨ZeroEstimates.exists_arithmetic_cone_with_field_data, ZeroEstimates.field_theory_inputs.degree, ZeroEstimates.field_theory_inputs.additionLawsExistIff, ZeroEstimates.field_theory_inputs.uniform_zilber_pink_of_reduction,
    ZeroEstimates.Field.base_change_of_degree_theory ZeroEstimates.field_theory_inputs.degree⟩

theorem _root_.ZeroEstimates.main_statement_proof : ZeroEstimates.dedekindZeroFreeRightOfHalf :=
  field_criterion_of_main_hypotheses main_hypotheses_hold

end ZeroEstimates.Field.Quantitative2
