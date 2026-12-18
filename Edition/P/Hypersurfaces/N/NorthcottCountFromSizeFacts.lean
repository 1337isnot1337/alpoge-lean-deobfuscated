/- Reading edition
For B ≥ 1, cover the elements of a number field K of logarithmic height at most B by a finite set
of size at most exp(16 [K : ℚ]² B). Use the size comparison to control denominators and conjugates.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.N.NorthcottCounting

set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta

theorem northcott_card_le_exp : SizeHeightComparison → BoundedHeightCounting := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := NorthcottCounting.exists_nat_between_exp_bounds hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := NorthcottCounting.exists_finset_cover_of_bounded_conjugates K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, hbProd, hScaledLe, hTagCapacity⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, hbProd, hScaledLe.trans e, hTagCapacity⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end SmoothHypersurfaces2.Vojta
