import P.M57609
import P.M07586
import P.M89801

/-!
# Lift a translated threshold

Apply the cell symmetry to return to an untranslated half-space.
Intersecting with the truncated strip measures exactly the difference
of the two lengths in the lift estimate. To bound the missing length,
move the threshold inward and charge the difference to a Gaussian slab.
The polynomial operator is a unit, so its image preserves length.

Reading edition of project 11, P.M16142.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open MeasureTheory
open w357961.w560388.w846893.v411299 renaming w265309 → representative_constant
open w357961.v747052.Sub renaming v945542 → imageOf
open w357961 renaming w322504 → ValuedSpace
open w357961.w322504 renaming w553964 → lengthOf, w168669 → length_mono
open w357961.w560388.w779380 renaming w646443 → ResidueField, v080436 → PairSample,
  w733344 → gaussianPairs, v957874 → weightedSum, w340883 → pairSum, w344779 → indicator,
  w478944 → BoxParameters, w207321 → GeometricPoint, w957165 → level, v834982 → coordinatesOver
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx
open w439130.w873140 renaming v394629 → boxParameters, w614340 → gridCoordinateWeight,
  w185648 → originalAtom, w976117 → ThresholdBoundInput
open w357961.w560388.w779380.w602720 renaming w847327 → FixedCell, w336172 → measurable_halfspace,
  w949993 → weightedSum_first, w525428 → weightedSum_single_second,
  w888395 → weightedSum_single_both, w570403 → cell_length, w945650 → sum_indicator
open w357961.w904066 renaming w345205 → length_image_of_injective
open w357961.w919496 renaming rel → relativeLength, w668624 → relative_triangle,
  w650781 → relative_sup_right
open w357961.w560388.w779380.w478944 renaming w178482 → outerRegion, w207015 → strip,
  w682062 → truncatedStrip, w352401 → measurable_outerRegion, w041753 → measurable_truncatedStrip
open w357961.w560388.w779380.w207321 renaming v436134 → discardedCell, v129527 → tailCell,
  w536150 → zero_shift
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, w020777 → gridRange_mono,
  v796781 → gridRange_le
open w357961.w420018 renaming w391559 → cell_inter
open w357961.v747052.Sub renaming w702029 → image_preimage
open w439130.w873140.w128386 renaming v452872 → liftedAtom
open w439130.w873140.v272186 renaming w895121 → lift_restrict
open w357961.w560388.w779380.w602720.w847327 renaming v189769 → fixed_iInter,
  v021713 → fixed_iUnion, v003453 → fixed_inter, v005054 → fixed_union

-- Project 11 · P.M16142 · lines 14–36
-- Separate the two ways to leave the strip while staying in the outer region.
section Sets
variable {B : Type}

private theorem outer_diff_strip (P : BoxParameters) : (outerRegion P) \ (truncatedStrip P) = (outerRegion P) ∩
    ((⋃ β : B, {ω : PairSample B | P.A + P.Δ ≤ pairSum ω β}) ∪
      ⋃ β : B, {ω : PairSample B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [outerRegion, truncatedStrip, strip, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨hStrip, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (hStrip β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem strip_subset_outer (P : BoxParameters) : (truncatedStrip P : Set (PairSample B)) ⊆ outerRegion P :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

-- Project 11 · P.M16142 · lines 38–61
-- Both the outer region and the discarded cell are fixed by the translating symmetry.
section Symmetry
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ValuedSpace.{0} (ResidueField p)} {κ : ℝ}

private theorem translation_fixes_cells (X : GeometricPoint p Ω j κ) (P : BoxParameters) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, lengthOf (g S) = lengthOf S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (discardedCell X P) = discardedCell X P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → FixedCell X.C g {ω | c ≤ weightedSum s t ω} := fun s t c h =>
    ⟨measurable_halfspace s t c, by rw [← zero_shift X, hg, X.fix z s t c h]⟩
  have v : ∀ β c, FixedCell X.C g {ω | c ≤ pairSum ω β} := fun β c => by
    simpa only [weightedSum_single_both] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, FixedCell X.C g {ω : PairSample B | c ≤ (ω β).2} := fun β c => by
    simpa only [weightedSum_single_second] using level 0 (Pi.single β 1) c zero_le
  have M : FixedCell X.C g (outerRegion P) := by
    have : (outerRegion P) = ⋂ β : B, ({ω : PairSample B | P.A ≤ pairSum ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [outerRegion]
    rw [this]
    exact fixed_iInter fun β => fixed_inter (v β P.A) (x β 0)
  have K : FixedCell X.C g ((outerRegion P) \ (truncatedStrip P)) := by
    rw [outer_diff_strip]
    exact fixed_inter M (fixed_union (fixed_iUnion fun β => v β _) (fixed_iUnion fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

-- Project 11 · P.M16142 · lines 63–80
-- Subtract the discarded mass before comparing with the lift.
private theorem cell_length_difference (X : GeometricPoint p Ω j κ) (P : BoxParameters) {E : Set (PairSample B)}
    (hE : MeasurableSet E) :
    lengthOf (X.C.cell E ⊓ X.M P) - lengthOf (X.C.cell E ⊓ discardedCell X P) =
      (gaussianPairs j κ).real (E ∩ truncatedStrip P) := by
  have hM := measurable_outerRegion P (B := B)
  have hK := hM.diff (measurable_truncatedStrip P (B := B))
  rw [GeometricPoint.M, discardedCell, ← cell_inter X.C _ _ hE hM, ← cell_inter X.C _ _ hE hK,
    cell_length X (hE.inter hM), cell_length X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (strip_subset_outer P))
      (hE.inter (measurable_truncatedStrip P))]
  ring

private theorem translated_length_difference (X : GeometricPoint p Ω j κ) (P : BoxParameters)
    (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    lengthOf (X.Y z s t c ⊓ X.M P) - lengthOf (X.Y z s t c ⊓ discardedCell X P) =
      (gaussianPairs j κ).real ({ω | c ≤ weightedSum s t ω} ∩ truncatedStrip P) := by
  obtain ⟨g, len, hg, hM, hK⟩ := translation_fixes_cells X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, zero_shift X]
  exact cell_length_difference X P (measurable_halfspace s t c)
end Symmetry

-- Project 11 · P.M16142 · lines 82–88
-- An inverse in the operator algebra supplies a left inverse on vectors.
private theorem injective_of_unit {p : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} (ResidueField p)}
    {f : M.tov747052.w775052} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.tov747052.w775052).1) fun x => ?_
  calc (↑u⁻¹ : M.tov747052.w775052).1 ((u : M.tov747052.w775052).1 x)
      = ((↑u⁻¹ * ↑u : M.tov747052.w775052)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

-- Project 11 · P.M16142 · lines 90–179
-- Translate the threshold, estimate the slab and account for the three lift errors.
theorem liftThresholdBounds : ThresholdBoundInput := by
  intro _ shift len slabBound weightBounds p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (WittCoordIdx dep)
  set P := boxParameters b n a e σ
  let X := S.X.tow207321
  obtain ⟨hDiscarded, hTail, -⟩ := weightBounds p ι dep n a e σ S
  have hKM : discardedCell X P ≤ S.X.M P := hDiscarded.trans hTail
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    injective_of_unit ((shift p ι dep S.Z.tow404550).2 _ (representative_constant hd z))
  set U := coordinatesOver dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (WittCoordIdx dep → ℕ) :=
    {t | ∑ β ∈ U, (gridCoordinateWeight p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (indicator U) 0 c
  -- The chosen grid region maps into the lift of the translated threshold.
  have hQ : imageOf f (gridRange S.Z.G H) ≤ S.Z.L.lift Y := by
    refine (image_preimage f).l_le (gridRange_le S.Z.G fun t ht => (image_preimage f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - gridCoordinateWeight p t β) +
        ∑ β ∈ U, (gridCoordinateWeight p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (gridCoordinateWeight p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have hLiftAtom : S.Z.L.lift Y ≤ S.Z.L.lift (originalAtom X P (.t z T θ)) := by
    rw [← lift_restrict S.Z.L Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le hDiscarded)
  simp only [liftedAtom, originalAtom]
  refine ⟨sup_le (hQ.trans hLiftAtom) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (level dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 X P S.Z.G (gridCoordinateWeight p)
    S.Z.L (Y ⊓ S.X.M P ⊔ discardedCell X P) (tailCell X P) (sup_le inf_le_right hKM)).1
      le_sup_right hDiscarded hTail).2
  have join : Y ⊓ S.X.M P ⊔ discardedCell X P ⊔ tailCell X P =
      S.X.M P ⊓ Y ⊔ tailCell X P := by
    rw [sup_assoc, sup_eq_right.2 hDiscarded, inf_comm]
  rw [join, lift_restrict S.Z.L] at two
  have hUpper := (S.Z.L.length Y).2
  have hLength := translated_length_difference X P (fun β => z β.1.1) (indicator U) 0 c
  -- Moving the cut by 9 per selected coordinate pays for 6 in the threshold and 3 in the lift.
  set E' := {ω : PairSample (WittCoordIdx dep) | c + 9 * U.card ≤ weightedSum (indicator U) 0 ω}
  have mE' : MeasurableSet E' := measurable_halfspace _ _ _
  have hLower := (S.Z.L.length (S.X.C.cell E')).1
  have hDeepLength := cell_length_difference X P mE'
  have hIndicator : ∀ ω : PairSample (WittCoordIdx dep), weightedSum (indicator U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [weightedSum_first, sum_indicator]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ gridRange S.Z.G H := by
    refine (S.Z.L.lift_le E' mE').trans (gridRange_mono S.Z.G fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, hNear⟩ := ht
    have hDeep : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← hIndicator]; exact hω
    have hCoord : ∀ β ∈ U, gridCoordinateWeight p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (hNear β)).1
      simp only [BoxParameters.y] at this
      linarith
    have total := Finset.sum_le_sum hCoord
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (gridCoordinateWeight p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have hImageLength : lengthOf (imageOf f (gridRange S.Z.G H)) = lengthOf (gridRange S.Z.G H) :=
    length_image_of_injective inj _
  have hMono := length_mono hsub
  have hSlab := slabBound _ (level dep) σ c (9 * U.card) U hσ (by positivity) hUne
  -- The part missed by the deeper half-space fits inside one Gaussian slab.
  have cover : {ω | c ≤ weightedSum (indicator U) 0 ω} ∩ truncatedStrip P ⊆ (E' ∩ truncatedStrip P) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ weightedSum (indicator U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have hLevel : c ≤ weightedSum (indicator U) 0 ω := hω
      rw [hIndicator] at hLevel deep
      exact .inr ⟨hLevel, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := gaussianPairs (level dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hTriangle := relative_triangle (S.Z.L.lift (S.X.M P ⊓ Y ⊔ tailCell X P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (tailCell X P)) (imageOf f (gridRange S.Z.G H) ⊔ S.Z.L.lift (tailCell X P))
  have hSup := relative_sup_right (S.Z.L.lift Y) (imageOf f (gridRange S.Z.G H)) (S.Z.L.lift (tailCell X P))
  have hDiff : relativeLength (S.Z.L.lift Y) (imageOf f (gridRange S.Z.G H)) =
      lengthOf (S.Z.L.lift Y) - lengthOf (imageOf f (gridRange S.Z.G H)) := by
    rw [relativeLength, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  -- Combine the slab estimate with the lift error and twice that error for a join.
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end RationalAbcReading.Original
