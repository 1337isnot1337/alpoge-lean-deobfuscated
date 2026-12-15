/- Reading edition
Combines three auxiliary hypotheses with a transcendence basis extraction and a dimension
estimate to prove that generic sets are eventually bounded, in the sense of an imported
predicate.
-/

import P.AdditionalResults.U.UniformPreperiodicClosureBounds
import P.AdditionalResults.D.DimensionCountingForPrimeIdeals
set_option autoImplicit false
noncomputable section
namespace Complexes.GenericBoundAssembly
open MvPolynomial Filter Bound2.A

theorem genericSet_eventually_bounded (dot_killing_invariant : GenericFilterBasicFacts) (dom : GenericFilterMapOfRationalEvaluation) (spanGrowth : GradedSpanGrowth) : Complexes.GenericSetEventuallyBounded := by
  intro ι _ p Z h zp hNonzero
  obtain ⟨r, π, v, l, i⟩ := x_transcendence_basis_of_generators h
  obtain ⟨B, hBMem, hB⟩ := exists_principal_open_subset_image dot_killing_invariant dom h i hNonzero
  obtain ⟨a, e, h1, h2⟩ := bounded_relations_and_elimination_mod_ideal spanGrowth v
  have z : ∀ x ∈ Z, ∀ g ∈ p, eval x g = 0 := fun x q g o => zp q o
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop a, eventually_ge_atTop e, eventually_ge_atTop B.totalDegree] with b b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size
  refine ⟨r, b1, a, b2, ⟨π, B, l, hBMem, first_construction_cost_le_size, hB⟩, fun π' l' => ?_, fun A dA => or_iff_not_imp_left.2 fun n π' l' => ?_⟩
  · obtain ⟨C, C0, hCPos12, q⟩ := h1 π' l'
    exact ⟨C, C0, hCPos12, fun x o => (transfer_coefficient_sum_vanishing π' C x).symm.trans (z x o _ q)⟩
  · obtain ⟨C, C0, hCPos12, Q, q⟩ := h2 A (fun o => n fun x u => z x u A o) dA π' l'
    refine ⟨C, C0, hCPos12.trans first_index_card_le_two_pow_T, fun x o => ?_⟩
    have := z x o.1 _ q
    rwa [map_sub, map_mul, o.2, zero_mul, zero_sub, neg_eq_zero, transfer_coefficient_sum_vanishing] at this

end Complexes.GenericBoundAssembly
