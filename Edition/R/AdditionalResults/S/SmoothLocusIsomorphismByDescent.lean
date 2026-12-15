/- Reading edition
Constructs an open cover of the smooth locus and uses the local pullback squares to prove
the restricted global morphism is an isomorphism.
-/

import Mathlib
import R.AdditionalResults.L.LocalCoversOfBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace LocalSequenceCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence2 X}

theorem isPullback_local_sequence (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    IsPullback (d.topMap i) ((d.seq i).finalMap) s.finalMap (d.cover.f i) := by
  have hsq : CommSq ((d.seq i).finalMap) (d.topMap i) (d.cover.f i) s.finalMap :=
    ⟨(d.topMap_comm i).symm⟩
  have h : IsPullback ((d.seq i).finalMap) (d.topMap i) (d.cover.f i) s.finalMap :=
    IsPullback.of_iso_pullback hsq (d.topIso2 i) (d.topIso_hom_fst i)
      (d.topMap_eq i).symm
  exact h.flip

private theorem isIso_smooth_locus_pullback_snd (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    IsIso (pullback.snd (s.finalMap ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
  have hp := isPullback_morphismRestrict s.finalMap f.smoothLocus
  have hc := isPullback_morphismRestrict (d.cover.f i) f.smoothLocus
  have ht := isPullback_morphismRestrict ((d.seq i).finalMap) (d.cover.f i ⁻¹ᵁ f.smoothLocus)
  have hPowLe := ht.paste_vert (d.isPullback_local_sequence i).flip
  have hw : (((d.seq i).finalMap ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) ≫
        (d.cover.f i ∣_ f.smoothLocus)) ≫ f.smoothLocus.ι
      = ((((d.seq i).finalMap ⁻¹ᵁ (d.cover.f i ⁻¹ᵁ f.smoothLocus)).ι) ≫ d.topMap i)
        ≫ s.finalMap := by
    rw [Category.assoc, hc.w]
    exact hPowLe.w
  have hsq : IsPullback ((d.seq i).finalMap ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus))
      (hp.lift _ _ hw) (d.cover.f i ∣_ f.smoothLocus) (s.finalMap ∣_ f.smoothLocus) := by
    refine IsPullback.of_bot ?_ ?_ hp
    · rw [hp.lift_snd, hc.w]
      exact hPowLe
    · rw [hp.lift_fst]
  have hiso : IsIso ((d.seq i).finalMap ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) := by
    rw [d.preimage_smoothLocus i]
    exact (d.hCoverSpec2 i).2.2.1
  have hcomp : IsIso (hsq.flip.isoPullback.hom ≫
      pullback.snd (s.finalMap ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
    rw [hsq.flip.isoPullback_hom_snd]
    exact hiso
  exact IsIso.of_isIso_comp_left hsq.flip.isoPullback.hom
    (pullback.snd (s.finalMap ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus))

private theorem restricted_cover_jointly_surjective (d : LocalSequenceCover k f s) :
    ∀ x : ↥(f.smoothLocus.toScheme), ∃ (i : d.cover.I₀)
      (y : ↥((d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)),
        (d.cover.f i ∣_ f.smoothLocus) y = x := by
  intro x
  have hsup : (⨆ i, (d.cover.f i).opensRange) = ⊤ := d.cover.iSup_opensRange
  have hx : (x.1 : ↥X) ∈ (⨆ i, (d.cover.f i).opensRange : X.Opens) := by
    rw [hsup]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hi' : (x.1 : ↥X) ∈ Set.range (d.cover.f i).base := hi
  obtain ⟨y₀, hy₀⟩ := hi'
  have hmem : y₀ ∈ (d.cover.f i ⁻¹ᵁ f.smoothLocus) := by
    show (d.cover.f i).base y₀ ∈ f.smoothLocus
    rw [hy₀]
    exact x.2
  refine ⟨i, ⟨y₀, hmem⟩, ?_⟩
  have h2 := congrFun (morphismRestrict_base (d.cover.f i) f.smoothLocus) ⟨y₀, hmem⟩
  refine h2.trans (Subtype.ext ?_)
  exact hy₀

private def smoothLocusCover (d : LocalSequenceCover k f s) :
    Scheme.OpenCover.{u, u} (f.smoothLocus.toScheme) :=
  Scheme.Cover.mkOfCovers d.cover.I₀
    (fun i => (d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)
    (fun i => d.cover.f i ∣_ f.smoothLocus)
    (restricted_cover_jointly_surjective d)
    (fun i => show IsOpenImmersion (d.cover.f i ∣_ f.smoothLocus) from inferInstance)

theorem isIso_restrict_smooth_locus (d : LocalSequenceCover k f s) :
    IsIso (s.finalMap ∣_ f.smoothLocus) := by
  have hh : ∀ i : d.cover.I₀, MorphismProperty.isomorphisms Scheme.{u}
      (Scheme.Cover.pullbackHom (smoothLocusCover d) (s.finalMap ∣_ f.smoothLocus) i) := by
    intro i
    exact isIso_smooth_locus_pullback_snd d i
  have key : MorphismProperty.isomorphisms Scheme.{u} (s.finalMap ∣_ f.smoothLocus) :=
    IsZariskiLocalAtTarget.of_openCover (smoothLocusCover d) hh
  exact key

end LocalSequenceCover

end SchemeGeometry

end
