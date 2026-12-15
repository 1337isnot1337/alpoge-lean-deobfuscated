/- Reading edition
Refines the cover by local top schemes into affine charts and uses smoothness of their
ring maps to establish global smoothness over the field.
-/

import Mathlib
import R.AdditionalResults.L.LocalCoversOfBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace LocalSequenceCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence2 X}

theorem local_top_map_comp_structure (d : LocalSequenceCover k f s) (j : d.cover.I₀) :
    d.topMap j ≫ (s.finalMap ≫ f) = (d.seq j).finalMap ≫ (d.cover.f j ≫ f) := by
  rw [← Category.assoc, d.topMap_comm j, Category.assoc]

private theorem smooth_appTop_of_smooth_affine_cover {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (hg : AlgebraicGeometry.Smooth g) (i : 𝒲.I₀) :
    RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom) :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mp hg i

private theorem smooth_of_affine_cover_appTop {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (h : ∀ i : 𝒲.I₀, RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom)) :
    AlgebraicGeometry.Smooth g :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mpr h

private theorem smooth_local_top_over_field (d : LocalSequenceCover k f s) (j : d.cover.I₀) :
    AlgebraicGeometry.Smooth (d.topMap j ≫ (s.finalMap ≫ f)) := by
  rw [d.local_top_map_comp_structure j]
  exact (d.hCoverSpec2 j).1

private theorem smooth_local_affine_chart_appTop (d : LocalSequenceCover k f s) (j : d.cover.I₀)
    (a : ((d.seq j).top.affineCover).I₀) :
    RingHom.Smooth (((((d.seq j).top.affineCover).f a ≫ d.topMap j)
      ≫ (s.finalMap ≫ f)).appTop.hom) := by
  have h := smooth_appTop_of_smooth_affine_cover (d.topMap j ≫ (s.finalMap ≫ f))
    ((d.seq j).top.affineCover) (smooth_local_top_over_field d j) a
  rw [Category.assoc]
  exact h

theorem smooth_global_top_over_field (d : LocalSequenceCover k f s) :
    AlgebraicGeometry.Smooth (s.finalMap ≫ f) := by
  have hCover3 : ∀ i : (d.topOpenCover.bind fun j => (d.topOpenCover.X j).affineCover).I₀,
      AlgebraicGeometry.IsAffine
        ((d.topOpenCover.bind fun j => (d.topOpenCover.X j).affineCover).X i) := by
    rintro ⟨j, a⟩
    exact inferInstanceAs (AlgebraicGeometry.IsAffine (((d.topOpenCover.X j).affineCover).X a))
  refine smooth_of_affine_cover_appTop (s.finalMap ≫ f)
    (d.topOpenCover.bind fun j => (d.topOpenCover.X j).affineCover) ?_
  rintro ⟨j, a⟩
  exact smooth_local_affine_chart_appTop d j a

end LocalSequenceCover

end SchemeGeometry

end
