/- Reading edition
Identifies each pullback of the global sequence morphism with its local counterpart and
deduces global properness from the open cover.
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

def pullbackIsoLocalTop (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    ((pullback s.finalMap (d.cover.f i) : Scheme.{u}) ≅ (d.seq i).top) :=
  (pullbackSymmetry s.finalMap (d.cover.f i)).trans (d.topIso2 i).symm

theorem pullback_iso_hom_comp_local_map (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    (d.pullbackIsoLocalTop i).hom ≫ (d.seq i).finalMap = pullback.snd s.finalMap (d.cover.f i) := by
  rw [pullbackIsoLocalTop]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← d.topIso_hom_fst i, Iso.inv_hom_id_assoc]
  exact pullbackSymmetry_hom_comp_fst _ _

theorem isProper_of_local_sequences (d : LocalSequenceCover k f s) : IsProper s.finalMap := by
  have key : ∀ i : d.cover.I₀, IsProper (d.seq i).finalMap := by
    intro i
    obtain ⟨-, h, -⟩ := d.hCoverSpec2 i
    exact h
  obtain ⟨-, h2⟩ := (inferInstance :
    MorphismProperty.IsLocalAtTarget (@IsProper) Scheme.zariskiPrecoverage)
  refine h2 (R := d.cover.presieve₀) d.cover.mem₀ ?_
  intro U g _inst hg
  obtain ⟨i⟩ := hg
  rw [← d.pullback_iso_hom_comp_local_map i]
  have := key i
  infer_instance

end LocalSequenceCover

end SchemeGeometry

end
