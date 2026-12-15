/- Reading edition
Combines curve base change, rational place facts, and the comparison between curve and
frame bounds to derive effective frame height estimates.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.D.DegreeEstimateInputsCompleted

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial Vojta
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem frame_heights_of_curve_comparison (hBaseChange21 : SmoothCurveData.CurveBaseChangeProperties2) (hPL : PlaceProperties) (hEvalDetBound : EvaluationDetSupBound) (hTranslation3 : CurveFrameVolumeBoundEquivalence)
    (hHeightComparison5 : PresentationPreservedUnderBaseChange) : FirstPluriformHeightBound := by
  obtain ⟨c₁, t₁, hEvalDetBound⟩ := hEvalDetBound
  refine ⟨fun p => c₁ (p.1, (p.1 + 1) ^ 2, 1, p.2.1, p.2.2), by fun_prop, fun N₀ g ε hε => ?_⟩
  obtain ⟨A, e₁, hA⟩ := hEvalDetBound N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, e₁, ?_⟩
  clear e₁
  intro F K _ _ _ _ _ _ C j hj n P X s b V hP hX2 hExistsF h hh
  obtain ⟨f, Z, hf, hZ2, hV⟩ := hExistsF
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hX2 hf hZ2
  obtain ⟨E, _, _, _, hFE, hUnionProp⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', hGamma, hGammaPrime⟩ := hZ' E hFE (fun a ha => hUnionProp a (by simp [ha])) T
  have hVE := hV E T (fun a ha => hUnionProp a (by simp [ha]))
  let _ : Algebra F E := (frame_height_bounds_holds2.inclusionHom3 hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := frame_height_bounds_holds2.up_fieldEmbedding_eq hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := hBaseChange21 F E C
  obtain ⟨j', hjSpec, hMemRangeJ⟩ := hHeightComparison5 F K C j hj n P hP E C' p hcomp hp
  have hXE : P.IsDefinedOver E X.x := by
    intro σ hσ
    apply hX2.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (hMemRangeJ _).1 hXE
  have hvol := (hTranslation3 E K C' j' hjSpec X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have hSetEqRangeJ : {y | P.IsDefinedOver E y} = Set.range j' := Set.ext hMemRangeJ
  rw [hSetEqRangeJ] at hGamma
  have hle := hvol g f γ γ' hGamma
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at hVE hGammaPrime
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.HodgeIndexProperty

theorem effective_frame_heights : FirstHeightReduction := fun g l =>
  DefectWitness.frame_heights_of_curve_comparison g.change g.place l (curve_bound_iff_frame_bound g.saturated_of_lift_base g.place g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyData g.varietyBounds g.valuationExtension
    g.schemeExtension (embedding_sum_eq_of_restriction g.scheme_inputs_hold)) (curve_field_embedding_after_base_change g.scheme_inputs_hold g.place)

end ArithmeticCore.Vojta
