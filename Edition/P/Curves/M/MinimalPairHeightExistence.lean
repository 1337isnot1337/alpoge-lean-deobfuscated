/- Reading edition
Compares Weil and discriminant heights and shows that the discriminant height is a family height. For a hyperbolic
pair this height is the infimum of the admissible bounds. The theorem does not assert that the infimum is attained.
-/

import P.Curves.F.FamilyHeightAndFourPointAssembly
import P.Curves.I.InfimumDiscHeightAndConductorBounds
import P.Arithmetic.S.StagedHypothesisAssembly
import P.Arithmetic.S.SmoothCurveStageBoundAssembly

namespace ArithmeticCore.SmoothCurveData

theorem importedDiscsOfWeil : DiscsOfWeil2 := Pipeline.smooth_curve_shifted_bound Pipeline.holds_all_stages

theorem importedDiscIsPsi : DiscIsPsi2 := disc_height_family_of_comparisons importedWeilOfDiscs importedDiscsOfWeil

theorem importedDiscHeightIsGLB (F : Type) [Field F] [NumberField F] (P : Pair F) (hyp : 2 < 2 * P.C.genus2 + P.degree3) :
    IsGLB {h | P.DiscLe2 h} (discHeight2 F P) := by
  obtain ⟨N, Φ, hΦ⟩ := importedComplete _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := importedWeilOfDiscs _ _ hyp (Φ i).toPointedFamily2 _ _ _ _ _ (Φ i).isAmple (Φ i).pos (Φ i).presentation
  obtain ⟨c', hc'⟩ := importedDiscsOfWeil _ _ hyp (Φ i).toPointedFamily2 _ _ _ _ _ (Φ i).isAmple (Φ i).pos (Φ i).presentation
  exact isGLB_csInf ⟨_, hc' F P w rfl hw⟩ ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩

end ArithmeticCore.SmoothCurveData
