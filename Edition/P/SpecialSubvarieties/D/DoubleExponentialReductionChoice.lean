/- Reading edition
Shows that under the analytic hypotheses one may assume reduction inputs together with a
double exponential basis bound, by choosing a source and iterating the scale function nine
hundred times.
-/

import P.SpecialSubvarieties.U.UniformModelBoundsAssembly

set_option autoImplicit false
namespace ZilberPinkAssembly4
open PureShimuraBounds2 PureShimuraBounds2.J TwoVarietyReduction
theorem exists_reduction_with_double_exp_bound (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) {P : Prop} (k : ∀ F, ReductionInputs F → hBetaLe5.BoundedFormProperty F → P) : P :=
  have o : Hypotheses := ⟨h⟩
  (exists_choice_with_source (core_implication_chain o)).elim fun S n => use 14 fun F e g l => k (hxPolar^[900] F)
    ⟨⟨scaled_pair_bound_of_family_equation.at g l 900, iterated_base_le_ack_eighteen e 900⟩, core_implication_chain o, (frame_scheme_setup o).at g l 900, (scheme_level_count_bound o S n).at g l 900, (source_torsion_level o S n).at g l 900⟩
    ((frame_descent_shifted o).at g l 900)
end ZilberPinkAssembly4
