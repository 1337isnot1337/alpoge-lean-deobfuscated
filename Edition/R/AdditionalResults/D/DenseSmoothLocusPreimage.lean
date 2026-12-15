/- Reading edition
Uses the local sequence data to establish density of the inverse image of the smooth locus
in the global top scheme.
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

theorem dense_preimage_smooth_locus (d : LocalSequenceCover k f s) :
    Dense ((s.finalMap ⁻¹ᵁ f.smoothLocus : TopologicalSpace.Opens ↥(s.top)) : Set ↥(s.top)) := by
  rw [dense_iff_inter_open]
  intro V hV hVNonempty
  obtain ⟨x, hxV⟩ := hVNonempty
  obtain ⟨i, y, hy⟩ := d.exists_topMap_preimage x
  have hres := (d.hCoverSpec2 i).2.2.2.1
  have hW : IsOpen (((d.topMap i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) :=
    ((d.topMap i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top))).2
  have hyMemPreimage : y ∈ (((d.topMap i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) := by
    show (d.topMap i).base y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨z, hzMemW, hz2⟩ := dense_iff_inter_open.mp hres _ hW ⟨y, hyMemPreimage⟩
  refine ⟨(d.topMap i).base z, hzMemW, ?_⟩
  have hmem : ((d.seq i).finalMap).base z ∈ (d.cover.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [d.preimage_smoothLocus i]
    exact hz2
  have hbase : (s.finalMap).base ((d.topMap i).base z)
      = (d.cover.f i).base (((d.seq i).finalMap).base z) := by
    have h := congrArg (fun m : (d.seq i).top ⟶ X => m.base z) (d.topMap_comm i)
    simpa using h
  show (s.finalMap).base ((d.topMap i).base z) ∈ f.smoothLocus
  rw [hbase]
  exact hmem

end LocalSequenceCover

end SchemeGeometry

end
