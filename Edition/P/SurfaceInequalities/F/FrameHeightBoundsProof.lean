/- Reading edition
Builds a ring embedding between number fields from inclusion of definability predicates,
then combines the valuation gradient, translation and base change statements to bound
frame heights.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace frame_height_bounds_holds2

variable {F E : Type} [Field F] [Field E] [Algebra F Qbar] [Algebra E Qbar]

def pull2 (hFE : IsInBaseField F ≤ IsInBaseField E) (a : F) : E := (hFE _ ⟨a, rfl⟩ : IsInBaseField E (up a)).choose

theorem algebraMap_representative_eq (hFE : IsInBaseField F ≤ IsInBaseField E) (a : F) :
    algebraMap E Qbar (pull2 hFE a) = algebraMap F Qbar a :=
  (hFE _ ⟨a, rfl⟩ : IsInBaseField E (up a)).choose_spec

def inclusionHom3 (hFE : IsInBaseField F ≤ IsInBaseField E) : F →+* E where
  toFun := pull2 hFE
  map_one' := (algebraMap E Qbar).injective (by rw [algebraMap_representative_eq, map_one, map_one])
  map_mul' a b := (algebraMap E Qbar).injective (by
    rw [map_mul, algebraMap_representative_eq, algebraMap_representative_eq, algebraMap_representative_eq, map_mul])
  map_zero' := (algebraMap E Qbar).injective (by rw [algebraMap_representative_eq, map_zero, map_zero])
  map_add' a b := (algebraMap E Qbar).injective (by
    rw [map_add, algebraMap_representative_eq, algebraMap_representative_eq, algebraMap_representative_eq, map_add])

theorem up_fieldEmbedding_eq (hFE : IsInBaseField F ≤ IsInBaseField E) (a : F) : up (inclusionHom3 hFE a) = up a := algebraMap_representative_eq hFE a

end frame_height_bounds_holds2

theorem frame_height_bounds_holds2 : FrameHeightStep := by
  intro hC hPL hExistsA hExtraHyp hFiber N₀ g ε hε
  obtain ⟨A, hA⟩ := hExistsA N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, ?_⟩
  intro F K _ _ _ _ _ _ C j hj n P X s b V hP hX2 hExistsF h hh
  obtain ⟨f, Z, hf, hZ2, hV⟩ := hExistsF
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hX2 hf hZ2
  obtain ⟨E, _, _, _, hFE, hUnionProp⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', hGamma, hGammaPrime⟩ := hZ' E hFE (fun a ha => hUnionProp a (by simp [ha])) T
  have hVE := hV E T (fun a ha => hUnionProp a (by simp [ha]))
  let _ : Algebra F E := (frame_height_bounds_holds2.inclusionHom3 hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := frame_height_bounds_holds2.up_fieldEmbedding_eq hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := hC F E C
  obtain ⟨j', hjSpec, hMemRangeJ⟩ := hFiber F K C j hj n P hP E C' p hcomp hp
  have hXE : P.IsDefinedOver E X.x := by
    intro σ hσ
    apply hX2.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (hMemRangeJ _).1 hXE
  have hvol := (hExtraHyp E K C' j' hjSpec X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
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

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
