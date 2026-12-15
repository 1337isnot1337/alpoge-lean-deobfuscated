/- Reading edition
Shows that the forms height bound is monotone in its parameter and combines base change
with the pair height bound to transfer point height estimates with an added constant.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3

private theorem formsLe_mono {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hh : FormsLe2 m A h) (hle : h ≤ h') : FormsLe2 m A h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem point_height_from_pair_height : PointHeightFromPairHeight := by
  intro hBase2 hRatCase g r ε B hg hAssume F E _ _ _ _ _ hr A S hA hS m hm
  obtain ⟨hChiSpec5, hHeightBound4⟩ := hBase2 F E g A
    ((1 + ε) * (primeSum2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B) ⟨hA.2.1, hA.2.2⟩
  refine formsLe_mono (hRatCase E g m (extend2 A E) _ hg hm hChiSpec5 (hHeightBound4 (hAssume F hr A S hA hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have hFinrank2 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [hFinrank2]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end ArithmeticCore.MilnorWood2.Approximation3
