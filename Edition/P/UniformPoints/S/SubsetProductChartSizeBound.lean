/- Reading edition
Bounds the size expression for subset products and bounded power ratios by the growth
function at parameter 100 and assembles the associated criterion.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.S.SubsetProductValuationCharts

set_option autoImplicit false
namespace UniformPoints2.GradedDimensionBounds.W
open Set
open UniformPoints2.W (Control E Db AdaptedChart)
theorem subset_product_chart_size_le_e (s : ℕ) : 2 ^ (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) + (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) * (s ^ 4 + 1 + (s ^ 4 + 1)) ≤ E (100 ^ 1) s := by
  have t : Control 7 3 s (s ^ 4 + 1) := .succ_of_scale_by_q (.pow .pairSub .discriminant_estimates_le_bound)
  have n : Control 7 7 s (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) := .add (.pairSub le_rfl) (.mul (.pairSub le_rfl) (.mul (.pairSub le_rfl) (.mul t t)))
  exact Control.mono (j := 9) (.add (.pow .discriminant_estimates_le_bound n) (.mul n (Control.add t t).mono))
theorem chart_bound_of_height_inputs (hAdapted25 : UniformBounds2.adaptedBasisProperties) (uniform_height_bound_rules : UniformPoints2.W.HeightDominationRules) (transcendence_heights_main : UniformPoints2.W.RestrictedValuationCriterion) : UniformPoints2.W.BoundedAdmissibleExtension := by
  refine ⟨_, subset_product_chart_size_le_e, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D hDCondition ι _ ξ top cs x1 rel hRelCondition
  obtain ⟨μ, _, w, hWProperty, r1, r2, hTransportCondition⟩ := exists_family_with_bounded_power_ratios (n := s ^ 4) ξ
  replace hWProperty := hWProperty.trans_le (Nat.add_le_add cs (Nat.mul_le_mul cs (Nat.mul_le_mul_right _ cs)))
  obtain ⟨x, e, hXProperty, ch⟩ := prods2 w
  have d := uniform_height_bound_rules k K
  have d1 : ∀ a, Db k ξ 1 ![ξ a] := ((d ι ι ξ ξ 1 1).2.1 ((d ι ι ξ ξ 1 1).1 (subset_insert _ _))).2.1
  have d2 : ∀ a p, Db k ξ (p * 1) ![ξ a ^ p] := fun a => ((d ι ι ξ ξ 1 1).2.2.2 _ _ (d1 a) (d1 a)).2.2.2
  have d3 : ∀ i, Db k ξ (s ^ 4 + 1 + (s ^ 4 + 1)) ![w i] := fun i => by
    rcases hTransportCondition i with ⟨a, h⟩ | ⟨a, b, p, l, q, l', h⟩ <;> rw [h]
    · exact ((d ι (Fin 1) ξ _ 1 _).2.1 (d1 a)).1 (by omega)
    · exact ((d ι (Fin 1) ξ _ _ _).2.1 ((d ι ι ξ ξ _ _).2.2.2 _ _ (d2 a p) (d2 b q)).2.1).1 (by omega)
  have hXConsequence := ((d ι (Finset μ) ξ _ _ 1).2.1 ((d ι μ ξ w _ 0).2.2.1 d3).2).2.2 _ x ((d (Finset μ) _ _ x 0 0).1 (e.le.trans (subset_insert _ _)))
  refine ⟨_, le_add_right (Nat.pow_le_pow_right two_pos hWProperty), x, r1.trans hXProperty, ((d ι _ ξ x _ _).2.1 hXConsequence).1 ((mul_one _).trans_le (le_add_left (Nat.mul_le_mul_right _ hWProperty))),
    fun m g h => transcendence_heights_main k K fg σ z D hDCondition ι ξ top s m g x1 rel hRelCondition fun O u y i hPlaceData c => ?_⟩
  obtain ⟨b, hBProperty, hBCondition, hb⟩ := ch O
  have hPlaceCondition := (hAdapted25 k K fg σ O u i hPlaceData).2.1
  rcases c with ⟨c1, c2, hYConditions⟩ | c
  · choose J hIndexJ using fun a => hb (y a) (r1 (c2 (mem_range_self a))) (hYConditions.1 a)
    obtain rfl : (fun a => x (J a) / x b) = y := funext hIndexJ
    exact h O b J ⟨⟨hBProperty, hBCondition, u, i, hPlaceData, fun j n => hb _ (r1 (c1 j n)) (hPlaceCondition j)⟩, .inl hYConditions⟩
  · have hUMemRange : ∀ j, u j ∈ range w := fun j => by
      obtain ⟨a, a', p, l, q, l', h⟩ := c j
      exact h ▸ r2 a a' p l q l'
    choose J hIndexJ using fun a => hb (u a) (hUMemRange a) (hPlaceCondition a)
    obtain rfl : (fun a => x (J a) / x b) = u := funext hIndexJ
    exact h O b J ⟨⟨hBProperty, hBCondition, _, i, hPlaceData, fun j _ => ⟨J j, rfl⟩⟩, .inr ⟨range_subset_iff.2 fun j => hXProperty (hUMemRange j), i, hPlaceData⟩⟩
end UniformPoints2.GradedDimensionBounds.W
