/- Reading edition
Uses finite generation to obtain a finite tuple witnessing the required condition from
tests over every valuation subring containing the base field.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.V.ValuationBoundsToSubmodulePowers
import P.AdditionalResults.V.ValuativeSpanPowerBounds
set_option autoImplicit false

namespace UniformPoints2.IntermediateFieldBounds.C
open Set UniformPoints2.C
theorem finite_witness_of_valuation_tests : UniformPoints2.C.GeneratingFamilyOfLocalCharts := by
  intro F K _ _ _ _ fg σ _ _ y D hDSpec ι κ _ Θ b f m h
  obtain ⟨Z₀, hGenerators⟩ := id fg
  obtain ⟨M, x, q, X, u, h1, h2, h3⟩ := UniformBounds2.ValuationSpanBounds.exists_bounded_monomial_family (F := F) (α := {S : Set K // S.Finite}) (fun O _ _ _ s => UniformBounds2.ValuativePowerInclusions.valuation_prod_le_prod_outside O s) (fun u => ∀ A, u.1 ⊆ A → JacobianNormalizationAlternative D Θ b m f A)
    (fun u => u.1) (fun u => u.2) (fun O o => by
      rcases h O o with a | ⟨ε, l, g, B, a1, a2, a3, hBoundCond, hPairMem13, hImageSub7⟩
      · exact ⟨⟨_, finite_range f⟩, fun _ => .inl, a⟩
      refine ⟨⟨_, (((finite_range fun i => l ^ B * g i).union (finite_range fun i => l ^ B / g i)).union
        (((finite_range f).insert 1).image (· / (ε * hLabel D g / Θ) ^ m))).insert l⟩, fun A s => .inr ⟨ε, l, g, B, a1, a2, s (.inl rfl), hBoundCond,
          fun i => ⟨s (.inr (.inl (.inl ⟨i, rfl⟩))), s (.inr (.inl (.inr ⟨i, rfl⟩)))⟩, fun a v => s (.inr (.inr ⟨a, v, rfl⟩))⟩, ?_⟩
      exact insert_subset a3 (union_subset (union_subset (range_subset_iff.2 fun i => (hPairMem13 i).1) (range_subset_iff.2 fun i => (hPairMem13 i).2)) (image_subset_iff.2 hImageSub7))) Z₀.finite_toSet
  refine ⟨M, x, h1 (.inl rfl), top_le_iff.1 (hGenerators.ge.trans (IntermediateField.adjoin.mono _ _ _ ((subset_insert _ _).trans h1))), q, X, fun i => ?_, h3⟩
  obtain ⟨c, x0, t⟩ := h2 i
  exact ⟨x0, mul_one (X i) ▸ t 1 (.inl rfl), c _ fun a v => ⟨_, t a (.inr v), mul_div_cancel_left₀ a x0⟩⟩
end UniformPoints2.IntermediateFieldBounds.C
