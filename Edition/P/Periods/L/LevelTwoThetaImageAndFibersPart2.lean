/- Reading edition
Provides a positive degree defining the projective level-two theta image and shows that
proportional theta values imply a doubled period difference.
-/

import P.Periods.T.ThetaSeriesRatiosSeparatePoints
import P.Periods.H.HomogeneousEquationsForThetaImages
import P.AdditionalResults.N.NineModuleCoreAggregatorPart2

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

theorem level_two_theta_image_equations : LevelTwoThetaImageCharacterized := fun g => ⟨relationDegree2 g 2, by
  unfold relationDegree2
  positivity, fun _ h _ _ => exists_theta_preimage_of_equations h two_ne_zero even_two⟩

theorem theta_level_two_equiv_translate_proof : thetaLevelTwoEquivTranslate := by
  rintro g τ z z' h ⟨κ, -, e⟩
  obtain ⟨P, hP⟩ := CellAssignment.exists_differential_equiv_rat h
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨a', rfl⟩ := P.surjective z'
  obtain ⟨d, -, hd⟩ := exists_common_theta_series_factor (M := 2) h a
  obtain ⟨d', d₀, hd'⟩ := exists_common_theta_series_factor (M := 2) h a'
  obtain ⟨l, hl⟩ := sub_eq_level_smul_of_proportional h two_ne_zero even_two (a := a') (a' := a) (c := κ * d / d') (funext fun b => by
    have := congrFun e b
    simp only [thetaVector, hP, hd, hd', Pi.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (a := d' * thetaCharacteristicPhase b) (mul_ne_zero d₀ (ex_ne_zero2 _)) (this.trans ?_)
    field_simp)
  refine ⟨l.1, l.2, ?_⟩
  rw [eq_add_of_sub_eq' hl, map_add, hP, periodMap_smul]
  rfl

end PeriodLatticeRealization
