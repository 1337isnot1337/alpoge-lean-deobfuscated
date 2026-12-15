/- Reading edition
Combines integral parameter bounds, two uniform bound hypotheses and valuation compactness
to obtain finitely many logarithmic Jacobian witnesses and controlling constants.
-/

import P.AdditionalResults.I.IntegralSpecializationsAndDescent
import P.AdditionalResults.P.PartialHomomorphismsOnGenerators
import P.AdditionalResults.L.LocalToGlobalLogFormHeights
import P.AdditionalResults.J.JacobianValuationsAndUnitCoordinates
set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms.FiniteJacobianWitnesses
open Set BoundContext UniformBounds2 DerivationHeights.Frame2.J
theorem finite_log_jacobian_witnesses (unit_bound_at_integral_parameters : PartialHomomorphisms.UnitBoundAtIntegralParameters) (hPartialHom2 : UniformBounds2.LocalMonomialFactorization) (hCompactLift : UniformBounds2.ControlAssignmentProperties) (hCompact2 : PartialHomomorphisms.ValuationCompactnessAndBounds) : PartialHomomorphisms.FiniteLogJacobianWitnesses := by
  intro Ω R _ _ _ _ n z D co ι _ J x ⟨j₀, _, x₀⟩ m m0 g hBound kl
  have key : ∀ O : ValuationSubring R, Over Ω O → ∃ u : Fin n → R, (IsAdapted J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧
      ∃ _ : Unit, O.valuation g ≤ O.valuation (logJacobianDet2 D u ^ m) := fun O o => by
    by_cases hStepAux5 : g = 0
    · exact ⟨1, fun _ _ => map_one _, (), by rw [hStepAux5, map_zero]; exact zero_le⟩
    by_cases off : IsAdapted J O.valuation x
    · obtain ⟨j, hjMem, l⟩ := off
      have xj : x j ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 x₀).trans_le (l j₀))
      have q : ∀ (V : ValuationSubring R) i, x i / x j ∈ V ↔ V.valuation (x i) ≤ V.valuation (x j) := fun V i => by
        rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 xj)]
      have a := ((hCompactLift Ω R co.1 _ z D co.homogeneous_coefficients _ m _).2.2 g hBound).2.2 _ (fun i => x ((Fintype.equivFin ι).symm i) / x j) fun V _ h => by
        have b : IsAdapted J V.valuation x := ⟨j, hjMem, fun i => (q V i).1 (by simpa using h (Fintype.equivFin ι i))⟩
        exact ite_eq_left fun _ => b
      obtain ⟨u, hu2, b⟩ := unit_bound_at_integral_parameters Ω R n z D co m m0 _ _ m g (fun V v => (a V v).mono (one_mul _).le) O o fun i => (q O _).2 (l _)
      rw [one_mul] at b
      obtain ⟨y, -, hyProp, y2⟩ := JacobianValuationComparisons.exists_units_with_log_jacobian_val (D := D) hu2 fun e => hStepAux5 (by simpa [e, m0.ne'] using b)
      exact ⟨y, fun _ => hyProp, (), by rwa [map_pow, y2]⟩
    obtain ⟨l, e, h, hlProp, -, q⟩ := hPartialHom2 Ω R co.1 _ z D co.homogeneous_coefficients m m0 g hStepAux5 kl O o
    have h0 : ∏ c, h c ≠ 0 := fun a => hStepAux5 (by rw [q, a, div_zero, zero_pow m0.ne', mul_zero])
    refine ⟨h, fun a => absurd a off, (), ?_⟩
    rw [q, JacobianValuationComparisons.jacobian_eq_prod_mul_log_jacobian fun j => Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j), mul_div_cancel_left₀ _ h0, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => hlProp j))
  obtain ⟨U, T, H⟩ := LogFormHeightTransfer.embedInterval (Ω := Ω) hCompact2 J x (fun u : Fin n → R => u) g (fun u (_ : Unit) => logJacobianDet2 D u ^ m) key
  refine ⟨U, T, fun O => ?_⟩
  obtain ⟨u, hu, a, c, c1, -, b⟩ := H O
  refine ⟨u, hu, b.trans ?_, a⟩
  rw [map_mul, map_pow]
  refine mul_le_mul' ?_ le_rfl
  rcases c1 with rfl | c1
  · rw [map_one, map_one]
    exact one_le_height7 _ _
  · exact valuation_le_inv_height (fun c : T => algebraMap Ω R c) O ⟨c, c1⟩
end PartialHomomorphisms.FiniteJacobianWitnesses
