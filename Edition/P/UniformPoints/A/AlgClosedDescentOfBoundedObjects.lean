/- Reading edition
Shows elements algebraic with bounded witnesses over an algebraically closed image lie in
that image, and uses monotonicity to prove bounded objects descend along such embeddings.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.M.MonomialWordRepresentation

set_option autoImplicit false
namespace UniformPoints2.ParameterBoundComposition
open MvPolynomial Set

theorem mem_range_of_bounded_annihilator {k L ι : Type} [Field k] [IsAlgClosed k] [Field L] [Fintype ι] (ψ : k →+* L) (y : ι → k) (n : ℕ) (t : L) (H : SmoothHypersurfaces2.Vojta.HasBoundedAlgebraicRelation n (ψ ∘ y) t) : t ∈ ψ.range := by
  obtain ⟨a, a0, v, h⟩ := H
  choose P _ e using v
  obtain rfl : (fun i => ψ (aeval y (P i))) = a := funext fun i => (map_aeval_int3 ψ y (P i)).trans (e i)
  exact mem_range_of_nontrivial_power_sum_eq_zero ψ (a := fun i => aeval y (P i)) (fun z => a0 (funext fun i => (congrArg ψ (congrFun z i)).trans (map_zero ψ))) h

theorem exists_finite_generators3 (grw : UniformPoints2.boundedPredicatesMonotone) : UniformPoints2.boundedObjectsDescend := by
  intro k K _ _ _ _ _ φ ι _ y ψ
  clear_value ψ
  have al := mem_range_of_bounded_annihilator ψ y
  refine ⟨al, fun σ _ => ⟨fun n P ⟨a, h, e⟩ => ?_, fun e he Q => ?_⟩⟩
  · choose b hb using fun w => RingHom.mem_range.1 (al n _ (h w))
    obtain rfl : (fun w => ψ (b w)) = a := funext hb
    exact ⟨_, indexWeight b, e.trans (map_sum_const_mul_prod_option ψ b).symm⟩
  · have m : MapsTo ψ (range y ∪ range e) (range (ψ ∘ y) ∪ range (ψ ∘ e)) := fun x hx =>
      Or.imp (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) hx
    filter_upwards [Filter.eventually_ge_atTop Q.totalDegree, (Filter.eventually_all_finset Q.support.powerset).2 fun T _ =>
      ((grw ℂ ι (ψ ∘ y) (ψ (∑ α ∈ T, Q.coeff α))).2 (ψ ∘ e)).2 (translateWitt ψ m (he.isAlgebraic _))] with n d h
    obtain ⟨a, a1, a2⟩ := rep Q d
    refine ⟨fun w => ψ (a w), fun w => ?_, (congrArg (map ψ) a2).trans (map_sum_const_mul_prod_option ψ a)⟩
    obtain ⟨T, t, u⟩ := a1 w
    exact (congrArg (fun x => SmoothHypersurfaces2.Vojta.HasBoundedAlgebraicRelation n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ x)) u).mpr (h T t)
end UniformPoints2.ParameterBoundComposition
