/- Reading edition
Shows that ideals saturated from homogeneous degree d generators with logarithmic
coefficient heights at most B form a finite set of size at most exp(16[K:ℚ]²((d+1)^N)²B).
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.C.CoefficientNormBoundsForPolynomials
set_option autoImplicit false

namespace ProjectiveVarieties2.E
open MvPolynomial

theorem bounded_height_ideal_count : DirectionsIncluded → ArithmeticToolkit → BoundedHeightIdealCount := by
  classical
  intro _ e N d K _ _ B hBProp
  obtain ⟨T, t1, t2⟩ := e.heightCounting K B hBProp
  obtain ⟨S, s1, s2⟩ := CoefficientNormBounds.count2 N d T (t2 0 (Height.logHeight₁_zero.le.trans (zero_le_one.trans hBProp)))
  refine ⟨(S.image hom_isSaturated).filter fun J => ∃ G : Set (Poly2 N K), (∀ f, f ∈ J ↔ IsSaturated2 (Ideal.span G) f) ∧
    ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B, ?_, fun J => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨G, g1, g2⟩ =>
      Finset.mem_image.2 ⟨_, s2 G fun f m => ⟨(g2 f m).1, fun α => t2 _ ((g2 f m).2 α)⟩, Ideal.ext fun f => (g1 f).symm⟩)⟩
  refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans s1))).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end ProjectiveVarieties2.E
