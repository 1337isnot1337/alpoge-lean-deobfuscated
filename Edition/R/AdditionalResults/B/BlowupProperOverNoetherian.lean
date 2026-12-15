/- Reading edition
Proves blowups of locally Noetherian schemes are proper, quasi-compact and locally of
finite type, first over affine Noetherian spectra and then by Zariski locality on the
target.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.R.ReesBlowupStructureMapProper
import R.AdditionalResults.R.ReesBlowupUniversalProperty
import R.AdditionalResults.R.ReesBlowupIdealOnAffineCharts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry

private theorem of_ideal_top_ideal_eq {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (I.ideal ⟨⊤, isAffineOpen_top X⟩) = I :=
  Scheme.IdealSheafData.ext_of_isAffine (by simp)

private theorem map_inv_map_hom_eq {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal ↑A) :
    Ideal.map (CommRingCat.Hom.hom e.inv) (Ideal.map (CommRingCat.Hom.hom e.hom) K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private theorem exists_proper_blowup_spec (A : Type u) [CommRing A]
    [IsNoetherianRing A] (I : (Spec (CommRingCat.of A)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of A)),
      isBlowup π I ∧ AlgebraicGeometry.IsProper π := by
  obtain ⟨J, hIndexJ⟩ : ∃ J : Ideal A, SchemeGeometry.specIdealSheaf J = I := by
    refine ⟨Ideal.map (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
      (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩), ?_⟩
    rw [SchemeGeometry.spec_ideal_sheaf_def, map_inv_map_hom_eq (Scheme.ΓSpecIso (CommRingCat.of A))]
    exact of_ideal_top_ideal_eq I
  refine ⟨SchemeGeometry.blowup J, SchemeGeometry.ReesBlowup.structureMap3 J, ?_,
    SchemeGeometry.rees_structure_map_proper J⟩
  rw [← hIndexJ]
  exact SchemeGeometry.rees_blowup_is_blowup J

theorem exists_proper_blowup_affine (R : CommRingCat.{u}) [IsNoetherianRing ↑R]
    (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), isBlowup π I ∧ AlgebraicGeometry.IsProper π :=
  exists_proper_blowup_spec (↑R) I

theorem is_proper_of_blowup_affine {Y B : Scheme.{u}} [IsAffine Y]
    [IsNoetherianRing Γ(Y, ⊤)] (J : Y.IdealSheafData) {p : B ⟶ Y} (h : isBlowup p J) :
    AlgebraicGeometry.IsProper p := by
  obtain ⟨Y', π, hπ, hProper⟩ :=
    exists_proper_blowup_affine Γ(Y, ⊤) (J.comap Y.isoSpec.inv)
  have hq : isBlowup (p ≫ Y.isoSpec.hom) (J.comap Y.isoSpec.inv) := h.comp_iso2 Y.isoSpec
  obtain ⟨b, hb⟩ := hπ.nonempty_lift_int (p ≫ Y.isoSpec.hom) hq.1
  obtain ⟨a, ha⟩ := hq.nonempty_lift_int π hπ.1
  have hab : a ≫ b = 𝟙 Y' := by
    refine hπ.lift_injective3 hπ.1 ?_ ?_
    · rw [Category.assoc, hb, ha]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 B := by
    refine hq.lift_injective3 hq.1 ?_ ?_
    · rw [Category.assoc, ha, hb]
    · rw [Category.id_comp]
  have : IsIso b := ⟨a, hba, hab⟩
  have : AlgebraicGeometry.IsProper π := hProper
  have hp : b ≫ π ≫ Y.isoSpec.inv = p := by
    rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hp]
  infer_instance

private theorem is_proper_restrict_of_pullback {X X' : Scheme.{u}} (f : X' ⟶ X)
    (U : X.Opens) (h : AlgebraicGeometry.IsProper (pullback.snd f U.ι)) :
    AlgebraicGeometry.IsProper (AlgebraicGeometry.morphismRestrict f U) := by
  have key : (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
      AlgebraicGeometry.morphismRestrict f U = pullback.snd f U.ι := by
    simp [AlgebraicGeometry.morphismRestrict]
  have h2 : AlgebraicGeometry.IsProper
      ((AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
        AlgebraicGeometry.morphismRestrict f U) := by
    rw [key]; exact h
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.IsProper)
    (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom
    (AlgebraicGeometry.morphismRestrict f U)).mp h2

private theorem noetherian_sections_affine_open {X : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (U : X.affineOpens) :
    IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := by
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv ((U : X.Opens).topIso)).symm

theorem blowup_properness_holds : BlowupProperness.{u} := by
  intro X X' hX π Z hDataZ
  have := hX
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.IsProper)
    (fun U : X.affineOpens => (U : X.Opens)) (AlgebraicGeometry.iSup_affineOpens_eq_top X) ?_
  intro U
  have : AlgebraicGeometry.IsAffine (U : X.Opens).toScheme := U.2
  have : IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := noetherian_sections_affine_open U
  exact is_proper_restrict_of_pullback π (U : X.Opens)
    (is_proper_of_blowup_affine (Z.comap (U : X.Opens).ι)
      (hDataZ.pullback_openImmersion (U : X.Opens).ι))

theorem is_proper_of_is_blowup {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) : AlgebraicGeometry.IsProper π :=
  blowup_properness_holds X X' π I h

theorem locally_finite_type_of_is_blowup {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) : AlgebraicGeometry.LocallyOfFiniteType π := by
  have := is_proper_of_is_blowup h
  infer_instance

theorem quasi_compact_of_is_blowup {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) : AlgebraicGeometry.QuasiCompact π := by
  have := is_proper_of_is_blowup h
  infer_instance

end SchemeGeometry
