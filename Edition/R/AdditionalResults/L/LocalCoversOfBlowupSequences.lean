/- Reading edition
Defines open covers whose pieces carry blowup sequences pulled back from a global one,
extracts reindexing and stage isomorphisms, and assembles the top-stage maps into an open
cover of the final blown-up scheme.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.R.ResolutionSequenceValidity
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

section BlowupAux

variable {X : Scheme.{u}}

theorem BlowupSequence2.transition_refl3 (s : BlowupSequence2 X) (i : ℕ) :
    s.dropUnit (le_refl i) = 𝟙 (s.modelOver i) := by
  rw [s.transition_eq_tower_map]
  simp

def BlowupSequence2.stageIsoOfEq (s : BlowupSequence2 X) {i j : ℕ} (h : i = j) : s.modelOver i ≅ s.modelOver j :=
  eqToIso (congrArg s.modelOver h)

theorem BlowupSequence2.stageIsoOfEq_hom_comp (s : BlowupSequence2 X) {i j : ℕ} (h : i = j) :
    (s.stageIsoOfEq h).hom ≫ s.structureMap2 j = s.structureMap2 i := by
  subst h
  simp [BlowupSequence2.stageIsoOfEq]

end BlowupAux

structure PullbackWitness {S T : Scheme.{u}} (φ : T ⟶ S) (s' : BlowupSequence2 T)
    (s : BlowupSequence2 S) where
  reindex : ℕ → ℕ
  iso : ∀ i : ℕ, i ≤ s'.length →
    (s'.modelOver i ≅ (pullback φ (s.structureMap2 (reindex i)) : Scheme.{u}))
  reindex_length : reindex s'.length = s.length
  reindexSpec : ∀ i : ℕ, i < s.length →
    ((∃ j : ℕ, ∃ _ : j < s'.length, reindex j = i) ↔
      ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support)
  iso_hom_fst : ∀ (i : ℕ) (h : i ≤ s'.length),
    (iso i h).hom ≫ pullback.fst φ (s.structureMap2 (reindex i)) = s'.structureMap2 i
  center_eq : ∀ (i : ℕ) (h : i < s'.length),
    s'.center i =
      (s.center (reindex i)).comap
        ((iso i h.le).hom ≫ pullback.snd φ (s.structureMap2 (reindex i)))

theorem nonempty_pullbackWitness {S T : Scheme.{u}} (φ : T ⟶ S) (s' : BlowupSequence2 T)
    (s : BlowupSequence2 S) (h : isPullbackAfterOmittingEmptyCenters φ s' s) : Nonempty (PullbackWitness φ s' s) := by
  unfold isPullbackAfterOmittingEmptyCenters at h
  obtain ⟨r, e, hlt, hmono, hlen, hSeqEq, hfst, hStepSpec, hInvariant3⟩ := h
  have hReindex4 : ∀ i : ℕ, i < s.length →
      ((∃ j : ℕ, ∃ _ : j < s'.length, r j = i) ↔
        ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support) := by
    intro i hi
    refine ⟨fun hj => (hSeqEq i hi).2 ?_, fun hx => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := hj
      exact ⟨j, hj1, hj2⟩
    · obtain ⟨j, hj1, hj2⟩ := (hSeqEq i hi).1 hx
      exact ⟨j, hj1, hj2⟩
  exact ⟨⟨r, e, hlen, hReindex4, hfst, hInvariant3⟩⟩

structure LocalSequenceCover (k : Type u) [instField6 : Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (s : BlowupSequence2 X) where
  cover : Scheme.OpenCover.{u, u} X
  seq : ∀ i : cover.I₀, BlowupSequence2 (cover.X i)
  isPullback : ∀ i : cover.I₀, isPullbackAfterOmittingEmptyCenters (cover.f i) (seq i) s
  finiteType : ∀ i : cover.I₀, LocallyOfFiniteType (cover.f i ≫ f)
  hCoverSpec2 : ∀ i : cover.I₀,
    @IsResolutionSequence k instField6 (cover.X i) (cover.f i ≫ f) (finiteType i) (seq i)

attribute [instance] LocalSequenceCover.finiteType

namespace LocalSequenceCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence2 X}

def pullbackWitness (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    PullbackWitness (d.cover.f i) (d.seq i) s :=
  (nonempty_pullbackWitness (d.cover.f i) (d.seq i) s (d.isPullback i)).some

def reindex3 (d : LocalSequenceCover k f s) (i : d.cover.I₀) : ℕ → ℕ := (d.pullbackWitness i).reindex

def stageIso2 (d : LocalSequenceCover k f s) (i : d.cover.I₀) (j : ℕ) (hj : j ≤ (d.seq i).length) :
    ((d.seq i).modelOver j ≅ (pullback (d.cover.f i) (s.structureMap2 (d.reindex3 i j)) : Scheme.{u})) :=
  (d.pullbackWitness i).iso j hj

theorem reindex_length (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    d.reindex3 i (d.seq i).length = s.length :=
  (d.pullbackWitness i).reindex_length

theorem stageIso_hom_fst (d : LocalSequenceCover k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j ≤ (d.seq i).length) :
    (d.stageIso2 i j hj).hom ≫ pullback.fst (d.cover.f i) (s.structureMap2 (d.reindex3 i j))
      = (d.seq i).structureMap2 j :=
  (d.pullbackWitness i).iso_hom_fst j hj

theorem center_eq_comap (d : LocalSequenceCover k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j < (d.seq i).length) :
    (d.seq i).center j =
      (s.center (d.reindex3 i j)).comap
        ((d.stageIso2 i j hj.le).hom ≫
          pullback.snd (d.cover.f i) (s.structureMap2 (d.reindex3 i j))) :=
  (d.pullbackWitness i).center_eq j hj

theorem reindex_hits_iff_support_nonempty (d : LocalSequenceCover k f s) (i : d.cover.I₀) (j : ℕ) (hj : j < s.length) :
    ((∃ l : ℕ, ∃ _ : l < (d.seq i).length, d.reindex3 i l = j) ↔
      ∃ x, x ∈ ((s.center j).comap (pullback.snd (d.cover.f i) (s.structureMap2 j))).support) :=
  (d.pullbackWitness i).reindexSpec j hj

theorem pullback_top_eq (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    (pullback (d.cover.f i) (s.structureMap2 (d.reindex3 i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) s.finalMap : Scheme.{u}) := by
  have h1 : (pullback (d.cover.f i) (s.structureMap2 (d.reindex3 i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) (s.structureMap2 s.length) : Scheme.{u}) :=
    congrArg (fun n : ℕ => (pullback (d.cover.f i) (s.structureMap2 n) : Scheme.{u}))
      (d.reindex_length i)
  have h2 : (pullback (d.cover.f i) (s.structureMap2 s.length) : Scheme.{u})
      = (pullback (d.cover.f i) s.finalMap : Scheme.{u}) :=
    congrArg (fun g : s.top ⟶ X => (pullback (d.cover.f i) g : Scheme.{u}))
      s.top_map_eq_stage_map_length.symm
  exact h1.trans h2

def topIso2 (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    ((d.seq i).top ≅ (pullback (d.cover.f i) s.finalMap : Scheme.{u})) :=
  (d.stageIso2 i (d.seq i).length le_rfl).trans (eqToIso (d.pullback_top_eq i))

private theorem eqToHom_pullback_fst {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (φ : X₁ ⟶ X₀)
    {g : Y₀ ⟶ X₀} {g' : Y₁ ⟶ X₀} (hY : Y₀ = Y₁) (hg : eqToHom hY ≫ g' = g)
    (e : (pullback φ g : Scheme.{u}) = (pullback φ g' : Scheme.{u})) :
    eqToHom e ≫ pullback.fst φ g' = pullback.fst φ g := by
  subst hY
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  simp

private theorem comp_base_apply2 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : ↥A) :
    (a ≫ b).base t = b.base (a.base t) := by
  simp

theorem topIso_hom_fst (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    (d.topIso2 i).hom ≫ pullback.fst (d.cover.f i) s.finalMap = (d.seq i).finalMap := by
  have hg : eqToHom (congrArg s.modelOver (d.reindex_length i)) ≫ s.finalMap
      = s.structureMap2 (d.reindex3 i (d.seq i).length) := by
    rw [s.top_map_eq_stage_map_length]
    exact s.stageIsoOfEq_hom_comp (d.reindex_length i)
  have key := eqToHom_pullback_fst (d.cover.f i)
    (congrArg s.modelOver (d.reindex_length i)) hg (d.pullback_top_eq i)
  have e1 : (d.topIso2 i).hom
      = (d.stageIso2 i (d.seq i).length le_rfl).hom ≫ eqToHom (d.pullback_top_eq i) := rfl
  rw [e1, Category.assoc, key, d.stageIso_hom_fst i (d.seq i).length le_rfl,
    (d.seq i).top_map_eq_stage_map_length]

def topMap (d : LocalSequenceCover k f s) (i : d.cover.I₀) : (d.seq i).top ⟶ s.top :=
  (d.topIso2 i).hom ≫ pullback.snd (d.cover.f i) s.finalMap

theorem topMap_eq (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    d.topMap i = (d.topIso2 i).hom ≫ pullback.snd (d.cover.f i) s.finalMap :=
  rfl

theorem isOpenImmersion_topMap (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.topMap i) := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  rw [d.topMap_eq i]
  infer_instance

instance instIsOpenImmersionTopMap (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.topMap i) :=
  d.isOpenImmersion_topMap i

theorem topMap_comm (d : LocalSequenceCover k f s) (i : d.cover.I₀) :
    d.topMap i ≫ s.finalMap = (d.seq i).finalMap ≫ d.cover.f i := by
  rw [d.topMap_eq i, Category.assoc, ← pullback.condition, ← Category.assoc,
    d.topIso_hom_fst i]

theorem exists_topMap_preimage (d : LocalSequenceCover k f s) (x : ↥(s.top)) :
    ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.topMap i).base y = x := by
  obtain ⟨w, hw⟩ := d.cover.covers (s.finalMap.base x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  refine ⟨d.cover.idx (s.finalMap.base x), (d.topIso2 _).inv.base p, ?_⟩
  have h2 : (d.topIso2 (d.cover.idx (s.finalMap.base x))).inv ≫
      d.topMap (d.cover.idx (s.finalMap.base x))
      = pullback.snd (d.cover.f (d.cover.idx (s.finalMap.base x))) s.finalMap := by
    rw [d.topMap_eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 := congrArg
    (fun m : (pullback (d.cover.f (d.cover.idx (s.finalMap.base x))) s.finalMap : Scheme.{u}) ⟶ s.top
      => m.base p) h2
  simp only [comp_base_apply2] at h3
  exact h3.trans hp2

private theorem topMap_covers (d : LocalSequenceCover k f s) :
    ∀ x : ↥(s.top), ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.topMap i) y = x :=
  fun x => d.exists_topMap_preimage x

def topOpenCover (d : LocalSequenceCover k f s) : Scheme.OpenCover.{u, u} s.top :=
  Scheme.Cover.mkOfCovers d.cover.I₀ (fun i => (d.seq i).top)
    (fun i => d.topMap i) d.topMap_covers
    (fun i => d.isOpenImmersion_topMap i)

theorem preimage_smoothLocus (d : LocalSequenceCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i) ⁻¹ᵁ f.smoothLocus = (d.cover.f i ≫ f).smoothLocus := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  exact Scheme.Hom.preimage_smoothLocus_eq _ _

theorem preimage_nonSmoothLocus (d : LocalSequenceCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i).base ⁻¹' ((nonSmoothLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((nonSmoothLocus (d.cover.f i ≫ f) :
          TopologicalSpace.Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have h : ((d.cover.f i).base ⁻¹' (f.smoothLocus : Set ↥X))
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i)) :=
    congrArg (fun U : TopologicalSpace.Opens ↥(d.cover.X i) => (U : Set ↥(d.cover.X i)))
      (d.preimage_smoothLocus i)
  show (d.cover.f i).base ⁻¹' ((f.smoothLocus : Set ↥X))ᶜ
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i))ᶜ
  rw [Set.preimage_compl, h]

end LocalSequenceCover

end SchemeGeometry

end
