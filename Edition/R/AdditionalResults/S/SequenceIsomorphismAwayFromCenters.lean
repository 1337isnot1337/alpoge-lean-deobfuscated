/- Reading edition
Shows that a sequence restricts to an isomorphism away from the images of its centers and
specializes this result to the smooth locus.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemeGeometry

private theorem isIso_restrict_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opens)
    (h1 : IsIso (f ∣_ (g ⁻¹ᵁ V))) (h2 : IsIso (g ∣_ V)) : IsIso ((f ≫ g) ∣_ V) := by
  have := h1
  have := h2
  have h : IsIso (f ∣_ (g ⁻¹ᵁ V) ≫ g ∣_ V) := inferInstance
  rw [morphismRestrict_comp]
  exact h

private theorem isIso_stage_map_away_from_centers {X : Scheme.{u}} (s : BlowupSequence2 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.centersSupportedOver S)
    (i : ℕ) (hi : i ≤ s.length) :
    IsIso (s.structureMap2 i ∣_ U) := by
  revert hi
  induction i with
  | zero =>
    intro _
    show IsIso (s.structureMap2 0 ∣_ U)
    have h0 : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (op (0 : ℕ)) := rfl
    have : IsIso (s.structureMap2 0) := by
      rw [BlowupSequence2.stage_map_eq_transition_comp_iso, BlowupSequence2.transition_eq_tower_map, h0, CategoryTheory.Functor.map_id,
        Category.id_comp]
      infer_instance
    infer_instance
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h2 : IsIso (s.structureMap2 i ∣_ U) := ih (Nat.le_of_succ_le hi)
    have hcomp : s.stepMap2 i ≫ s.structureMap2 i = s.structureMap2 (i + 1) :=
      s.transition_comp_structure_map (Nat.le_succ i)
    have hb : isBlowup (s.stepMap2 i) (s.center i) := s.step_center_spec i hi'
    have hres := hb.restrict2 (s.structureMap2 i ⁻¹ᵁ U)
    have htop : (s.center i).comap (s.structureMap2 i ⁻¹ᵁ U).ι = ⊤ := by
      apply comap_eq_top_of_avoids_support
      intro x hx
      have h1 := hs i hi' ((s.structureMap2 i ⁻¹ᵁ U).ι.base x) hx
      have hxV : (s.structureMap2 i ⁻¹ᵁ U).ι.base x
          ∈ ((s.structureMap2 i ⁻¹ᵁ U : (s.modelOver i).Opens) : Set (s.modelOver i)) := by
        rw [← Scheme.Opens.range_ι]
        exact Set.mem_range_self x
      have h2' : (s.structureMap2 i).base ((s.structureMap2 i ⁻¹ᵁ U).ι.base x) ∈ (U : Set X) := hxV
      exact Set.disjoint_left.mp hU h2' h1
    rw [htop] at hres
    have h1 : IsIso (s.stepMap2 i ∣_ (s.structureMap2 i ⁻¹ᵁ U)) := hres.isIso_of_top
    have key : IsIso ((s.stepMap2 i ≫ s.structureMap2 i) ∣_ U) :=
      isIso_restrict_comp (s.stepMap2 i) (s.structureMap2 i) U h1 h2
    rw [hcomp] at key
    exact key

theorem isIso_top_map_away_from_centers {X : Scheme.{u}} (s : BlowupSequence2 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.centersSupportedOver S) :
    IsIso (s.finalMap ∣_ U) := by
  rw [BlowupSequence2.top_map_eq_stage_map_length]
  exact isIso_stage_map_away_from_centers s S U hU hs s.length le_rfl

theorem isIso_smooth_locus_of_center_support {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation f] (s : BlowupSequence2 X)
    (hs : s.centersSupportedOver ((nonSmoothLocus f : TopologicalSpace.Closeds X) : Set X)) :
    IsIso (s.finalMap ∣_ f.smoothLocus) := by
  refine isIso_top_map_away_from_centers s _ f.smoothLocus ?_ hs
  show Disjoint (f.smoothLocus : Set X) ((f.smoothLocus : Set X)ᶜ)
  exact disjoint_compl_right

end SchemeGeometry
