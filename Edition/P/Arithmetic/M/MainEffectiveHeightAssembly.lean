/- Reading edition
Combines transfer, section, growth, regularity, chart and counting hypotheses to obtain
conditional computable bounds for both ordinary and sharp discriminant heights.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem exists_pow_eval_lower_bound : HeightBoundReduction := by
  intro alg_of_size_finite_card_le2 transfer sections sectionData3 regular combine_lifted_inequalities hStepRule lang regularAux count pointCountBound2
  refine ⟨fun ⟨h₀, hc, jump_iterate_property⟩ => ?_, fun ⟨h₀, hc, jump_iterate_property⟩ => ?_⟩
  · have hIter8 := holds_above_iterate_one jump_iterate_property
    have ce := h₀.holds_above_succ_of_lift 0 fun _ h => alg_of_size_finite_card_le2 _ _ h
    have hTransfer := h₀.holds_above_succ_of_lift 0 fun _ h =>
      transfer _ _ h (hIter8.at h₀ 0).height_bounds_of_growth_lift.1 (hIter8.at h₀ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.1
    have hLifted2 := h₀.holds_above_succ_of_lift 1 fun _ h =>
      combine_lifted_inequalities _ _ h (hIter8.at h₀ 1).height_bounds_of_growth_lift.1 (ce.at h₀ 1) (hTransfer.at h₀ 1)
    have hFirstLift := h₀.holds_above_succ_of_lift 2 fun _ h =>
      (hStepRule _ _ h (hIter8.at h₀ 2).height_bounds_of_growth_lift.1 (hIter8.at h₀ 2).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hLifted2.at h₀ 2)).1
        (hIter8.at h₀ 2).firstStep2
    have hs := h₀.holds_above_succ_of_lift 0 fun _ h => sections _ _ h (hIter8.at h₀ 0).height_bounds_of_growth_lift.1
      (hIter8.at h₀ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hIter8.at h₀ 0).hSections5
    have la := h₀.holds_above_succ_of_lift 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (hFirstLift.at h₀ 3)
    have hRegular := h₀.holds_above_succ_of_lift 4 fun _ h => regularAux regular _ _ h (la.at h₀ 4)
    have pc := h₀.holds_above_succ_of_lift 0 fun _ h => count _ _ h
    have lc := h₀.holds_above_succ_of_lift 5 fun _ h =>
      pointCountBound2 _ _ h (pc.at h₀ 5) (la.at h₀ 5) (hRegular.at h₀ 5)
    have top : ∀ b, (jump2 weakAckermannBound)^[99 ^ 0] b ≤ weakAckermannJump b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨sectionData3 _ hc, (hFirstLift.next h₀) _ top, (la.next h₀) _ top, (hRegular.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have hIter8 := holds_above_iterate_one jump_iterate_property
    have hLifted2 := h₀.holds_above_succ_of_lift 0 fun _ h =>
      combine_lifted_inequalities _ _ h (hIter8.at h₀ 0).weak.height_bounds_of_growth_lift.1 (hIter8.at h₀ 0).alg_of_size_finite_card_le2 (hIter8.at h₀ 0).transfer
    have hFirstLift := h₀.holds_above_succ_of_lift 1 fun _ h => (hStepRule _ _ h (hIter8.at h₀ 1).weak.height_bounds_of_growth_lift.1
      (hIter8.at h₀ 1).weak.height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hLifted2.at h₀ 1)).2 (hIter8.at h₀ 1).firstStep2
    have hs := h₀.holds_above_succ_of_lift 0 fun _ h => sections _ _ h (hIter8.at h₀ 0).weak.height_bounds_of_growth_lift.1
      (hIter8.at h₀ 0).weak.height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hIter8.at h₀ 0).weak.hSections5
    have la := h₀.holds_above_succ_of_lift 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (hFirstLift.at h₀ 2)
    have top : ∀ b, (jump2 strongAckermannBound)^[99 ^ 0] b ≤ sharpHeightConstant b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨sectionData3 _ hc, (hFirstLift.next h₀) _ top, (la.next h₀) _ top⟩

end ArithmeticCore.EffectiveHeights
