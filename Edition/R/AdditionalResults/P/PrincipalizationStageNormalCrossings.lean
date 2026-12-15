/- Reading edition
Uses transport along isomorphisms and stage structure maps to establish smoothness,
Noetherianity and preservation of simple normal crossings throughout a principalization
sequence.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem normal_crossings_at_comap_iso {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData) (x₀ : X₀)
    (h : HasNormalCrossingsAt p E (e.hom.base x₀)) :
    HasNormalCrossingsAt (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) x₀ := by
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h.exists_adapted_coordinates
  have hiso : IsIso (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  have hEtale : AlgebraicGeometry.Etale c.map := c.etale2
  have hResEtale : AlgebraicGeometry.Etale (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := inferInstance
  have hmem : x₀ ∈ e.hom ⁻¹ᵁ U := hxU
  refine normal_crossings_at_of_chart
    ⟨e.hom ⁻¹ᵁ U, hmem, m,
      ⟨e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map, ?_, inferInstance⟩, a, ?_, ?_, ?_⟩
  · rw [Category.assoc, c.map_comp2, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  · intro i hi j hj t hiLt6 hRel
    exact h1 i (by simpa using hi) j (by simpa using hj) t hiLt6 hRel
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    have hGetEq : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [hGetEq,
      restrict_ideal_comap e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
      h2 i hi' hnone]
    simp
  · intro i hi t hiLt6
    have hi' : i < E.length := by simpa using hi
    have key : restrictIdeal2 ((E[i]'hi').comap e.hom) (e.hom ⁻¹ᵁ U)
        = (coordinateSubspaceIdeal k m {t}).comap
            (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map) := by
      rw [restrict_ideal_comap e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
        h3 i hi' t hiLt6, EtaleCoordinateChart.coordinate_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
    have hGetEq : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [hGetEq]
    exact key

theorem simple_normal_crossings_comap_iso {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData)
    (h : IsSimpleNormalCrossings p E) :
    IsSimpleNormalCrossings (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) := by
  obtain ⟨-, hESpec⟩ := (simple_normal_crossings_iff p E).mp h
  refine (simple_normal_crossings_iff _ _).mpr
    ⟨?_, fun x₀ => normal_crossings_at_comap_iso p e E x₀ (hESpec (e.hom.base x₀))⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine smooth_cartier_of_local_coordinate _ ?_
  intro x
  obtain ⟨U₀, hxMemUZero, n, c₀, a, hAdjoint, hkAddTwo, hLower⟩ :=
    (normal_crossings_at_comap_iso p e E x (hESpec (e.hom.base x))).exists_adapted_coordinates
  refine ⟨U₀, hxMemUZero, n, c₀, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (hkAddTwo i hi hai)
  · exact Or.inr ⟨t, hLower i hi t hai⟩

namespace ControlledBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

theorem stage_structure_map_zero (s : ControlledBlowupSequence p I E) :
    s.stageStructureMap2 0 = s.toBlowupSequence2.isoZero.hom ≫ p := by
  rw [stage_structure_map_def, BlowupSequence2.stage_map_zero]

theorem stage_structure_map_succ (s : ControlledBlowupSequence p I E) (i : ℕ) :
    s.stageStructureMap2 (i + 1) = s.toBlowupSequence2.stepMap2 i ≫ s.stageStructureMap2 i := by
  rw [stage_structure_map_def, stage_structure_map_def, BlowupSequence2.step_eq_transition, ← Category.assoc,
    BlowupSequence2.transition_comp_structure_map]

theorem smooth_stage_structure_map [AlgebraicGeometry.Smooth p] (s : ControlledBlowupSequence p I E) (i : ℕ)
    (hi : i ≤ s.toBlowupSequence2.length) :
    AlgebraicGeometry.Smooth (s.stageStructureMap2 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [stage_structure_map_zero]
    infer_instance
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSequence2.length := hi
    have := ih (le_of_lt hn)
    rw [stage_structure_map_succ]
    exact smooth_blowup_of_normal_crossings (s.center_boundary_compatible n hn)
      (s.toBlowupSequence2.step_center_spec n hn)

theorem is_simple_normal_crossings_boundary [AlgebraicGeometry.Smooth p] (s : ControlledBlowupSequence p I E)
    (hE : IsSimpleNormalCrossings p E)
    (hN : ∀ i, i ≤ s.toBlowupSequence2.length → NoetherianSpace ↥(s.toBlowupSequence2.obj2 i)) :
    ∀ i, i ≤ s.toBlowupSequence2.length → IsSimpleNormalCrossings (s.stageStructureMap2 i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.toBlowupSequence2.isoZero.hom) := by
      rw [s.boundary_zero, BlowupSequence2.stage_map_zero]
    rw [hb, stage_structure_map_zero]
    exact simple_normal_crossings_comap_iso p s.toBlowupSequence2.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSequence2.length := hi
    have : NoetherianSpace ↥(s.toBlowupSequence2.obj2 (n + 1)) := hN (n + 1) hi
    have key := simple_normal_crossings_blowup (s.stageStructureMap2 n)
      (s.toBlowupSequence2.stepMap2 n) (s.toBlowupSequence2.center n) (s.boundary n)
      (s.toBlowupSequence2.step_center_spec n hn) (ih (le_of_lt hn))
      (s.center_boundary_compatible n hn)
    rw [stage_structure_map_succ, s.boundary_succ n hn]
    exact key

theorem isNoetherian_modelOver [AlgebraicGeometry.IsNoetherian X] (s : ControlledBlowupSequence p I E) (i : ℕ)
    (hi : i ≤ s.toBlowupSequence2.length) :
    AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 i) :=
  noetherian_model_over s.toBlowupSequence2 i hi

theorem snc_stages_of_noetherian [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.IsNoetherian X] (s : ControlledBlowupSequence p I E) (hE : IsSimpleNormalCrossings p E) :
    ∀ i, i ≤ s.toBlowupSequence2.length → IsSimpleNormalCrossings (s.stageStructureMap2 i) (s.boundary i) := by
  refine is_simple_normal_crossings_boundary s hE ?_
  intro i hi
  have := s.isNoetherian_modelOver i hi
  infer_instance

end ControlledBlowupSequence

end SchemeGeometry

end
