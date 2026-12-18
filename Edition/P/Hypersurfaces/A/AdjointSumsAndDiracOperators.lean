/- Reading edition
Shows sums of commuting products of adjoint pairs form adjoint pairs, and combines this
with model axioms to derive the stated properties of the associated paired operators.
-/

import P.Hypersurfaces.P.PolynomialOperatorAnticommutators
set_option autoImplicit false

namespace SmoothHypersurfaces2.OperatorModel
open MvPolynomial
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}
theorem ProductExpansionNormBounds.adjoint_pair_sum_mul_of_commute {e e' a a' : ι → Module.End ℂ S} (he : ∀ i, IsAdjointPair2 (e i) (e' i)) (ha : ∀ i, IsAdjointPair2 (a i) (a' i)) (c : ∀ i, Commute (e' i) (a' i)) :
    IsAdjointPair2 (∑ i, e i * a i) (∑ i, e' i * a' i) := fun u v => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(c i).eq, Module.End.mul_apply, Module.End.mul_apply, he i, ha i]
theorem ProductExpansionNormBounds.add (h : IsAdjointPair2 X X') (h' : IsAdjointPair2 Y Y') : IsAdjointPair2 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h u v, h' u v]
theorem ProductExpansionNormBounds.sub2 (h : IsAdjointPair2 X X') (h' : IsAdjointPair2 Y Y') : IsAdjointPair2 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h u v, h' u v]

theorem operator_pair_properties : SmoothnessLaws → LaplacianIdentity → ModelTwinDiffOperators := by
  intro l _ n S _ _ M F
  have l := l n S M
  obtain ⟨⟨a1, a2⟩, ⟨hScaledLe, hCapacityLe, hCardLe, hCostLe⟩, c1, c2, hFiniteness, hSlotLabels⟩ := OperatorAnticommutators.all (OperatorAnticommutators.gradient_hessian_relations l F) (D := M.D F) (D' := M.D' F) (P := M.P F) (P' := M.P' F) rfl rfl rfl rfl rfl
  exact ⟨ProductExpansionNormBounds.sub2 (ProductExpansionNormBounds.adjoint_pair_sum_mul_of_commute (fun i => M.isActiveSlot.adj (.inl i)) (fun i => M.mAdjoint (pderiv i F)) fun i => (l.em _ _).2.2.2)
      (ProductExpansionNormBounds.adjoint_pair_sum_mul_of_commute (fun i => M.isActiveSlot.adj (.inr i)) (fun i => (l.adjointsP i).symm) fun i => (l.ep_commute _ _).2.2.1), hScaledLe,
    ProductExpansionNormBounds.add (ProductExpansionNormBounds.adjoint_pair_sum_mul_of_commute (fun i => M.isActiveSlot.adj (.inl i)) l.adjointsP fun i => (l.ep_commute _ _).2.2.2)
      (ProductExpansionNormBounds.adjoint_pair_sum_mul_of_commute (fun i => M.isActiveSlot.adj (.inr i)) (fun i => (M.mAdjoint (pderiv i F)).symm) fun i => (l.em _ _).2.2.1), hCapacityLe, hCardLe, hCostLe, c1, c2, (add_comm _ _).trans hFiniteness, hSlotLabels, a2.trans a1.symm⟩
end SmoothHypersurfaces2.OperatorModel
