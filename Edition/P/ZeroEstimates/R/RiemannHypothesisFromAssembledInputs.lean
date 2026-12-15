/- Reading edition
Applies the implication from the required inputs to the assembled input data to derive the
Riemann hypothesis.
-/

module

public import P.ZeroEstimates.R.RiemannHypothesisFinalAssembly
public import P.ZeroEstimates.U.UnconditionalInputsAssembly

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem riemann_hypothesis : RiemannHypothesis := riemannHypothesis_of_inputs field_theory_inputs

end ZeroEstimates
