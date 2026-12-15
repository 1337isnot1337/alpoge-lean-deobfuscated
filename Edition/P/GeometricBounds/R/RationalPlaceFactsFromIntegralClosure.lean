/- Reading edition
Derives the description of functions regular away from a place and the characterization of
its valuation ring from integral closure hypotheses.
-/

import P.GeometricBounds.V.ValuationCriteriaAndLaurentOrders

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

theorem adjoin_membership_iff : ClosureGivesPlaceFacts := by
  intro _ k K _ _ _ _ g j _ _
  refine ⟨fun y => ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => Algebra.subset_adjoin ⟨f, hf, e⟩⟩, fun P hk hP y hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap a => exact ⟨algebraMap k K a, fun P h _ => h a, j.commutes a⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f + h, fun P a b => P.add_mem _ _ (hf P a b) (hh P a b), map_add j f h⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f * h, fun P a b => P.mul_mem _ _ (hf P a b) (hh P a b), map_mul j f h⟩
  · obtain ⟨a, rfl | ha⟩ := exists_constant_sub_order_pos_or_eq j hy
    · exact hk a
    obtain h | h := P.mem_or_inv_mem (y - algebraMap k K a)
    · simpa using P.add_mem _ _ h (hk a)
    · have := hP _ h
      rw [order_map_inv] at this
      omega

end ArithmeticCore.MilnorWood2.Field
