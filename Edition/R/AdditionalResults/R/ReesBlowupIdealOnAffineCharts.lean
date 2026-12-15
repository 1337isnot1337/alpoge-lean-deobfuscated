/- Reading edition
Identifies sections on standard Rees algebra charts with homogeneous localizations and
shows that the pulled-back ideal is generated there by the corresponding chart element.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry

universe u

variable {R : Type u} [CommRing R]

def specIdealSheaf (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)

theorem spec_ideal_sheaf_def (I : Ideal R) :
    specIdealSheaf I =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I) := rfl

theorem spec_ideal_sheaf_ideal_top (I : Ideal R) :
    (specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I :=
  Scheme.IdealSheafData.of_ideal_top_ideal_top _

def reesChartSectionsIso (I : Ideal R) (a : ↥I) :
    CommRingCat.of (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) ≅
      Γ(blowup I, chartInclusion I a ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).symm ≪≫
    ((chartInclusion I a).appIso ⊤).symm

theorem rees_chart_sections_iso_hom (I : Ideal R) (a : ↥I) :
    (reesChartSectionsIso I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).inv ≫
        ((chartInclusion I a).appIso ⊤).inv := rfl

theorem rees_chart_sections_iso_hom_apply (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :
    (reesChartSectionsIso I a).hom.hom x =
      ((chartInclusion I a).appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso
            (CommRingCat.of
              (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).inv.hom x) := rfl

private theorem restrict_to_top_eq_of_heq {Z : Scheme.{u}} {A : CommRingCat.{u}} (U : Z.Opens) (hU : U = ⊤)
    (φ : A ⟶ Γ(Z, U)) (h : (⊤ : Z.Opens) ≤ U) (ψ : A ⟶ Γ(Z, (⊤ : Z.Opens)))
    (hφ : HEq φ ψ) : φ ≫ Z.presheaf.map (homOfLE h).op = ψ := by
  subst hU
  obtain rfl : φ = ψ := eq_of_heq hφ
  rw [show (homOfLE h : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 (⊤ : Z.Opens) from rfl]
  simp

private theorem app_le_top_eq_app_top_aux {Z S : Scheme.{u}} (f : Z ⟶ S)
    (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  restrict_to_top_eq_of_heq (f ⁻¹ᵁ (⊤ : S.Opens)) (le_antisymm le_top h) (f.app ⊤) h f.appTop HEq.rfl

private theorem app_le_comp_app_iso_hom {Z X S : Scheme.{u}} (g : Z ⟶ X)
    [IsOpenImmersion g] (p : X ⟶ S)
    (e : (g ''ᵁ (⊤ : Z.Opens)) ≤ p ⁻¹ᵁ (⊤ : S.Opens)) :
    p.appLE ⊤ (g ''ᵁ ⊤) e ≫ (g.appIso ⊤).hom = (g ≫ p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact app_le_top_eq_app_top_aux (g ≫ p) _

theorem rees_chart_map_comp_sections_iso (I : Ideal R) (a : ↥I) :
    CommRingCat.ofHom (polynomialMap I a) ≫ (reesChartSectionsIso I a).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (ReesBlowup.structureMap3 I).appLE ⊤ (chartInclusion I a ''ᵁ ⊤)
          (le_top.trans_eq (Scheme.Hom.preimage_top (ReesBlowup.structureMap3 I)).symm) := by
  rw [rees_chart_sections_iso_hom, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    app_le_comp_app_iso_hom, chart_inclusion_comp_structure_map, algebra_map_eq_chart_ring_map]
  exact Scheme.ΓSpecIso_inv_naturality _

theorem comap_ideal_on_rees_chart_eq_span (I : Ideal R) (a : ↥I)
    (hW : IsAffineOpen (chartInclusion I a ''ᵁ ⊤)) :
    ((specIdealSheaf I).comap (ReesBlowup.structureMap3 I)).ideal ⟨_, hW⟩ =
      Ideal.span {(reesChartSectionsIso I a).hom.hom (polynomialMap I a (a : R))} := by
  have hcomp := congrArg CommRingCat.Hom.hom (rees_chart_map_comp_sections_iso I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  have key : Ideal.map ((ReesBlowup.structureMap3 I).appLE ⊤ (chartInclusion I a ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (ReesBlowup.structureMap3 I)).symm)).hom
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
      = Ideal.span {(reesChartSectionsIso I a).hom.hom (polynomialMap I a (a : R))} := by
    rw [Ideal.map_map, ← hcomp, ← Ideal.map_map, map_chart_ring_map_eq_span, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.IdealSheafData.comap_ideal_eq_map (specIdealSheaf I) (ReesBlowup.structureMap3 I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (ReesBlowup.structureMap3 I)).symm)]
  rw [spec_ideal_sheaf_ideal_top]
  exact key

theorem rees_blowup_comap_is_cartier (I : Ideal R) :
    isEffectiveCartierIdeal ((specIdealSheaf I).comap (ReesBlowup.structureMap3 I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (chartInclusion I a).base :=
    ⟨(affineChartCover I).idx x, (affineChartCover I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a))))).image_of_isOpenImmersion
      (chartInclusion I a)
  refine ⟨⟨_, hW⟩, (reesChartSectionsIso I a).hom.hom (polynomialMap I a (a : R)), ?_, ?_,
    comap_ideal_on_rees_chart_eq_span I a hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact mem_nonZeroDivisors_of_iso (reesChartSectionsIso I a) (chart_generator_mem_nonZeroDivisors I a)

end SchemeGeometry
