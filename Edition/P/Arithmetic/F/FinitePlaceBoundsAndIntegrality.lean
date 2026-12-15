/- Reading edition
Bounds ramification indices and fiber cardinalities by the extension degree and proves
that regularity at every finite place implies integrality over the parameter algebra.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework
import P.AdditionalResults.F.FunctionFieldGenusAndDivisorSpaces

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private theorem has_graph_size_bound_of_saturated_filtration (C : SaturatedFiltration Ω) : coordinateData.V.hasGraphSizeBound AlgNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem adjoin_sub_algebra_map_eq (C : SaturatedFiltration Ω) (b : AlgNumbers) : AlgNumbers⟮C.t - algebraMap AlgNumbers Ω b⟯ = AlgNumbers⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self AlgNumbers C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self AlgNumbers (C.t - algebraMap AlgNumbers Ω b))
      (IntermediateField.algebraMap_mem AlgNumbers⟮C.t - algebraMap AlgNumbers Ω b⟯ b)

private theorem transcendental_sub_algebra_map (C : SaturatedFiltration Ω) (b : AlgNumbers) : Transcendental AlgNumbers (C.t - algebraMap AlgNumbers Ω b) := by
  have := has_graph_size_bound_of_saturated_filtration C
  rw [coordinateData.V.transcendental_iff_not_constant]
  rintro ⟨a, h⟩
  exact (coordinateData.V.transcendental_iff_not_constant.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem degree_pos_part_shifted_coord_eq_degree (C : SaturatedFiltration Ω) (b : AlgNumbers) :
    (coordinateData.V.principalDivisorOfFunction AlgNumbers (C.t - algebraMap AlgNumbers Ω b))⁺.degree = C.coveringDegree := by
  have := has_graph_size_bound_of_saturated_filtration C
  rw [coordinateData.V.degree_zero_divisor_eq_finrank (transcendental_sub_algebra_map C b)]
  exact_mod_cast congrArg (fun L : IntermediateField AlgNumbers Ω => finrank L Ω) (adjoin_sub_algebra_map_eq C b)

private theorem pos_part_shifted_coord_eq_ramification (C : SaturatedFiltration Ω) {v : coordinateData.V.Place2 AlgNumbers Ω} {b : AlgNumbers} {e : ℕ} (h : C.Over v b e) :
    (coordinateData.V.principalDivisorOfFunction AlgNumbers (C.t - algebraMap AlgNumbers Ω b))⁺ v = e := by
  have := has_graph_size_bound_of_saturated_filtration C
  change (coordinateData.V.principalDivisorOfFunction AlgNumbers (C.t - algebraMap AlgNumbers Ω b) v)⁺ = e
  rw [coordinateData.V.principal_divisor_apply, coordinateData.V.ord_eq_neg_of_valuation_eq_exp h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem sum_le_degree_of_nonneg {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem finite_place_bounds_and_integrality : FinitePlaceBoundsAndIntegrality := by
  intro Ω _ _ C
  have := has_graph_size_bound_of_saturated_filtration C
  change (∀ v : coordinateData.V.Place2 AlgNumbers Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : coordinateData.V.Place2 AlgNumbers Ω) b e, C.Over v b e → e ≤ C.coveringDegree) ∧
    (∀ b, {v : coordinateData.V.Place2 AlgNumbers Ω | ∃ e, C.Over v b e}.encard ≤ C.coveringDegree) ∧
    ∀ w : Ω, (∀ v : coordinateData.V.Place2 AlgNumbers Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgNumbers {C.t}) w
  refine ⟨fun P hWitness => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.valuation_sub_ev_lt_one (f := C.t) hWitness
    have h0 : C.t - algebraMap AlgNumbers Ω (P.ev C.t) ≠ 0 := fun e =>
      transcendental_sub_algebra_map C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.order_pos_iff_valuation_lt_one h0).2 hb
    refine ⟨P.ev C.t, (P.ord2 (C.t - algebraMap AlgNumbers Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.v_eq_sum_V h0, Int.toNat_of_nonneg hpos.le]
  · have hle := sum_le_degree_of_nonneg (posPart_nonneg (coordinateData.V.principalDivisorOfFunction AlgNumbers (C.t - algebraMap AlgNumbers Ω b))) {v}
    rw [Finset.sum_singleton, pos_part_shifted_coord_eq_ramification C h, degree_pos_part_shifted_coord_eq_degree] at hle
    exact_mod_cast hle
  · set D := (coordinateData.V.principalDivisorOfFunction AlgNumbers (C.t - algebraMap AlgNumbers Ω b))⁺ with hD
    have hsub : {v : coordinateData.V.Place2 AlgNumbers Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (coordinateData.V.Place2 AlgNumbers Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, pos_part_shifted_coord_eq_ramification C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := sum_le_degree_of_nonneg (posPart_nonneg (coordinateData.V.principalDivisorOfFunction AlgNumbers (C.t - algebraMap AlgNumbers Ω b))) hfin.toFinset
    rw [degree_pos_part_shifted_coord_eq_degree] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v hWitness => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 hWitness
      rw [hD, pos_part_shifted_coord_eq_ramification C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact coordinateData.V.isIntegral_of_valuation_bounds _ (fun P hP => hw P (hP _ (Algebra.self_mem_adjoin_singleton AlgNumbers C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton AlgNumbers C.t, C.transcendental⟩

end ArithmeticCore.PlaneModel2
