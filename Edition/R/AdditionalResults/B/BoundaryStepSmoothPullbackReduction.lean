/- Reading edition
Derives smooth pullback compatibility for boundary steps from lower-dimensional tower
compatibility and boundary hypotheses, and handles the case where the pulled-back order
locus disappears.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepSmoothPullbackAssembly
import R.AdditionalResults.B.BoundaryStepPullbackCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

def SmoothPullbackBelowDimension (n : ℕ) (L : ResolutionAlgorithm.{u}) : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      ∀ (E' : List Y.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
        ((T.pullbackAlong Y q h).withBoundary E').dim < n →
        isPullbackAfterOmittingEmptyCenters h (L ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
          (L T).toBlowupSequence2

theorem smooth_pullback_below_of_tower (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) : SmoothPullbackBelowDimension n L := by
  intro T hV hdim Y q h hSmooth31 hq E' hBoundaryEquiv hV' hDimLe15
  have := hSmooth31
  exact hL.smoothPullback T hV hdim Y q h hq E' hBoundaryEquiv hV' hDimLe15

theorem sequence_compat_of_zero_lengths (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : BlowupSequence2 X')
    (B : BlowupSequence2 X) (hB' : B'.length = 0) (hB : B.length = 0) : isPullbackAfterOmittingEmptyCenters φ B' B := by
  unfold isPullbackAfterOmittingEmptyCenters
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.structureMap2 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.structureMap2 0))).symm).hom ≫
          Limits.pullback.fst φ (B.structureMap2 0) = B'.structureMap2 0
      simp [BlowupSequence2.stage_map_zero]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem drop_unit_roundtrip_induction {X : Scheme.{u}} (s : BlowupSequence2 X) :
    ∀ (j i : ℕ) (h : i ≤ j), (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit h = s.dropUnit h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (BlowupSequence2.transition_refl _ h).trans (BlowupSequence2.transition_refl s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (BlowupSequence2.transition_refl _ h).trans (BlowupSequence2.transition_refl s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit (Nat.le_succ k) = s.dropUnit (Nat.le_succ k) := by
        have e1 : (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.stepMap2 k = s.stepMap2 k :=
          (BlowupSequenceData.toBlowupSequence_stepMap (BlowupSequenceData.ofBlowupSequence s) k).trans (BlowupSequenceData.ofBlowupSequence_map s k)
        exact ((BlowupSequence2.step_eq_transition _ k).symm.trans e1).trans
          (BlowupSequence2.step_eq_transition s k)
      have hTransitionComp : (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit h
          = (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit (Nat.le_succ k) ≫
            (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit hik :=
        (BlowupSequence2.transition_comp _ hik (Nat.le_succ k)).symm
      have E2 : s.dropUnit h = s.dropUnit (Nat.le_succ k) ≫ s.dropUnit hik :=
        (BlowupSequence2.transition_comp s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit hik) hb
      have c2 := congrArg (fun g => s.dropUnit (Nat.le_succ k) ≫ g) (ih i hik)
      exact hTransitionComp.trans ((c1.trans c2).trans E2.symm)

private theorem drop_unit_roundtrip {X : Scheme.{u}} (s : BlowupSequence2 X) {i j : ℕ} (h : i ≤ j) :
    (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit h = s.dropUnit h :=
  drop_unit_roundtrip_induction s j i h

private theorem tower_roundtrip {X : Scheme.{u}} (s : BlowupSequence2 X) :
    (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.expTower = s.expTower := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.expTower.map f
      = (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit (leOfHom f.unop) := by
    rw [BlowupSequence2.transition_eq_tower_map, hf]
  have h2 : s.expTower.map f = s.dropUnit (leOfHom f.unop) := by
    rw [BlowupSequence2.transition_eq_tower_map, hf]
  have key : (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.expTower.map f = s.expTower.map f :=
    h1.trans ((drop_unit_roundtrip s (leOfHom f.unop)).trans h2.symm)
  have hTowerMapId : s.expTower.map f
      = 𝟙 (s.expTower.obj a) ≫ s.expTower.map f ≫ 𝟙 (s.expTower.obj b) := by
    simp
  exact key.trans hTowerMapId

private theorem blowup_sequence_ext {X : Scheme.{u}} (s t : BlowupSequence2 X)
    (ht : s.expTower = t.expTower) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have hiHeq : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq hiHeq
  obtain rfl := eq_of_heq hc'
  rfl

private theorem to_blowup_sequence_of_blowup_sequence {X : Scheme.{u}} (s : BlowupSequence2 X) :
    (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence = s :=
  blowup_sequence_ext _ _ (tower_roundtrip s) rfl (HEq.refl _) (HEq.refl _)

theorem marked_data_compat_of_resolution (A B : ResolutionProblem.{u})
    (φ : A.scheme ⟶ B.scheme) (hResA2 : A.Resolution3) (hResB : B.Resolution3)
    (hs : isPullbackAfterOmittingEmptyCenters φ hResA2.toBlowupSequence2 hResB.toBlowupSequence2) :
    isPullbackAfterOmittingEmptyCenters φ (MarkedBlowupSequenceData.ofMarkedSequence hResA2).toBlowupSequenceData.toBlowupSequence
      (MarkedBlowupSequenceData.ofMarkedSequence hResB).toBlowupSequenceData.toBlowupSequence := by
  have hA : (MarkedBlowupSequenceData.ofMarkedSequence hResA2).toBlowupSequenceData.toBlowupSequence = hResA2.toBlowupSequence2 :=
    to_blowup_sequence_of_blowup_sequence _
  have hB : (MarkedBlowupSequenceData.ofMarkedSequence hResB).toBlowupSequenceData.toBlowupSequence = hResB.toBlowupSequence2 :=
    to_blowup_sequence_of_blowup_sequence _
  rw [hA, hB]
  exact hs

private theorem problem_mk_congr_ideal {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@ResolutionProblem.mk k inst X p I₁ m E) = (@ResolutionProblem.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem algorithm_pullback_congr_problem (L : ResolutionAlgorithm.{u})
    {X : Scheme.{u}} (B : BlowupSequence2 X) (S S' : ResolutionProblem.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : isPullbackAfterOmittingEmptyCenters φ (L S).toBlowupSequence2 B) :
    isPullbackAfterOmittingEmptyCenters φ' (L S').toBlowupSequence2 B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem restricted_boundary_smooth_pullback (n : ℕ) (L : ResolutionAlgorithm.{u})
    (hL : SmoothPullbackBelowDimension n L) (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u})
    (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (hSmooth31 : AlgebraicGeometry.Smooth h) (hq : h ≫ T.structureMap2 = q)
    (E' : List Y.IdealSheafData) (hIndexLt7 : j < E'.length)
    (hD : E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (newBoundary : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (hRestrictedEquiv : ResolutionProblem.BoundaryEquiv
      (List.take (E'.length - 1) (newBoundary.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (hStandard13 : (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).Valid3)
    (hDimLt4 : (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).dim < n)
    (hBoundaryStep : (BoundaryStepCompatibility.restrictedBoundaryProblem ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7
      I₀' newBoundary).Valid3)
    (hSizeAux13 : (BoundaryStepCompatibility.restrictedBoundaryProblem ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7
      I₀' newBoundary).dim < n) :
    isPullbackAfterOmittingEmptyCenters (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)
      (L (BoundaryStepCompatibility.restrictedBoundaryProblem ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7
        I₀' newBoundary)).toBlowupSequence2
      (L (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀)).toBlowupSequence2 := by
  have := hSmooth31
  have hSmoothBoundary : AlgebraicGeometry.Smooth
      (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD) :=
    hbc.smooth_snd_of_is_pullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, hIndexLt7⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, hIndexLt7⟩).subschemeι h
      (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)
      ((hbc.comap_subscheme_isPullback T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, hIndexLt7⟩) hD).flip) hSmooth31
  have hic : (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ h :=
    BoundaryStepCompatibility.subscheme_map_comm h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD
  have a1 : (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2)
      = ((BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structureMap2 :=
    (Category.assoc _ _ _).symm
  have a2 : ((BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structureMap2
      = ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ h) ≫ T.structureMap2 :=
    congrArg (fun g => g ≫ T.structureMap2) hic
  have a3 : ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ h) ≫ T.structureMap2
      = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (h ≫ T.structureMap2) := Category.assoc _ _ _
  have hDivisorStrMap : (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ (h ≫ T.structureMap2)
      = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ g) hq
  have hq₀ : (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD) ≫
      (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).structureMap2
      = (E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans hDivisorStrMap))
  have hIdealComap : ((BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).ideal).comap
      (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)
      = I₀'.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι := by
    rw [hI]
    exact BoundaryStepCompatibility.comap_subscheme_comap_map h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hIndexLt7⟩) hD I₀
  have heq : (((BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (newBoundary.eraseIdx j))))
      = BoundaryStepCompatibility.restrictedBoundaryProblem ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 I₀' newBoundary :=
    problem_mk_congr_ideal hIdealComap
  have hRestrictedBoundaryEq : ResolutionProblem.BoundaryEquiv
      (((BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
        (List.take (E'.length - 1) (newBoundary.eraseIdx j))) :=
    (BoundaryStepCompatibility.boundary_equiv_subscheme_comap h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, hIndexLt7⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (newBoundary.eraseIdx j)) hRestrictedEquiv).symm
  have hRestrictedPullback : ((((BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (newBoundary.eraseIdx j))))).Valid3 := by
    rw [heq]; exact hBoundaryStep
  have hd₀ : ((((BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
        (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
          (List.take (E'.length - 1) (newBoundary.eraseIdx j))))).dim < n := by
    rw [heq]; exact hSizeAux13
  have hLRestricted := hL (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀) hStandard13 hDimLt4
    (E'.get ⟨j, hIndexLt7⟩).subscheme ((E'.get ⟨j, hIndexLt7⟩).subschemeι ≫ q)
    (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, hIndexLt7⟩).subschemeι)
      (List.take (E'.length - 1) (newBoundary.eraseIdx j))) hRestrictedBoundaryEq hRestrictedPullback hd₀
  exact algorithm_pullback_congr_problem L
    (L (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀)).toBlowupSequence2 _ _ heq _ _
    (HEq.refl (BoundaryStepCompatibility.boundaryRestrictionMap T j hj I₀ E₀ Y h (E'.get ⟨j, hIndexLt7⟩) hD)) hLRestricted

theorem boundary_step_of_smooth_pullback
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u})
    (hdt : BoundaryStepCompatibility.IdentityBlowupOffCenter.{u})
    (n : ℕ) (L : ResolutionAlgorithm.{u}) (j : ℕ) (hL : SmoothPullbackBelowDimension n L) :
    BoundaryStepCompatibility.BoundaryStepInductionHypotheses n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO hDiffPower2 hj hcs Y q h hSmooth31 hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' hDataZ hZc
      hZ'
    have := hSmooth31
    have hIc : BoundaryStepCompatibility.identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E')
        = (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj).comap h := by
      rw [BoundaryStepCompatibility.identity_comap_ideal_base_change T Y q h E']
      exact (hdt.identity_transform_comap_off_center T hV hO j hj Y h hZc).symm
    have hTakeRel : ResolutionProblem.BoundaryEquiv
        (List.take (E'.length - 1)
          ((BoundaryStepCompatibility.identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((BoundaryStepCompatibility.identityBlowupBoundary T j hj).eraseIdx j))) :=
      (BoundaryStepCompatibility.erased_boundary_equiv_comap T j hj Y q h E' hBoundaryEquiv hTakeEq2 hIndexLt7).trans
        (hdt.identity_boundary_comap_off_center T hV j hj Y h hZc).symm
    exact restricted_boundary_smooth_pullback n L hL hbc T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
      (BoundaryStepCompatibility.identityBlowupBoundary T j hj) Y q h hSmooth31 hq E' hIndexLt7
      (BoundaryStepCompatibility.boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)
      (BoundaryStepCompatibility.identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E'))
      (BoundaryStepCompatibility.identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E'))
      hIc hTakeRel
      (hAlgorithm.stageCondition T hV hO hDiffPower2 j hj hDataZ)
      (lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hcs j hj
        (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)) hdim)
      (hAlgorithm.fibreStep ((T.pullbackAlong Y q h).withBoundary E') hV' hOrderBound11 hDerivRatioTwo j hIndexLt7 hZ')
      (lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hIndexLt7
        (BoundaryStepCompatibility.identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E'))
        (BoundaryStepCompatibility.identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E'))) hDimLe15)
  · intro T hV hdim hO hDiffPower2 hj hcs Y q h hSmooth31 hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' hDataZ hZ'
    have := hSmooth31
    exact restricted_boundary_smooth_pullback n L hL hbc T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
      (BoundaryStepCompatibility.identityPullbackBoundary T) Y q h hSmooth31 hq E' hIndexLt7
      (BoundaryStepCompatibility.boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)
      (BoundaryStepCompatibility.identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E'))
      (BoundaryStepCompatibility.identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E'))
      (BoundaryStepCompatibility.identity_comap_ideal_base_change T Y q h E')
      (BoundaryStepCompatibility.erased_boundary_equiv_comap T j hj Y q h E' hBoundaryEquiv hTakeEq2 hIndexLt7)
      (hAlgorithm.fibreStep T hV hO hDiffPower2 j hj hDataZ)
      (lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hcs j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)) hdim)
      (hAlgorithm.fibreStep ((T.pullbackAlong Y q h).withBoundary E') hV' hOrderBound11 hDerivRatioTwo j hIndexLt7 hZ')
      (lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hIndexLt7
        (BoundaryStepCompatibility.identityPullbackIdeal ((T.pullbackAlong Y q h).withBoundary E'))
        (BoundaryStepCompatibility.identityPullbackBoundary ((T.pullbackAlong Y q h).withBoundary E'))) hDimLe15)
  · intro T hV hdim hO hDiffPower2 hj hcs Y q h hSmooth31 hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' hDataZ hZc
      hZ'
    have := hSmooth31
    have hPullbackNeTop : BoundaryStepCompatibility.boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact restricted_boundary_smooth_pullback n L hL hbc T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
      (BoundaryStepCompatibility.identityBlowupBoundary T j hj) Y q h hSmooth31 hq E' hIndexLt7
      (BoundaryStepCompatibility.boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)
      (BoundaryStepCompatibility.identityBlowupTransformIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)
      (BoundaryStepCompatibility.identityBlowupBoundary ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)
      (hbc.baseChangeDim T hV Y q h hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV' hO hZ')
      (hbc.baseChangeSmooth T hV Y q h hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV' hO hZ')
      (hAlgorithm.stageCondition T hV hO hDiffPower2 j hj hDataZ)
      (lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hcs j hj
        (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)) hdim)
      (hAlgorithm.stageCondition ((T.pullbackAlong Y q h).withBoundary E') hV' hOrderBound11 hDerivRatioTwo j hIndexLt7 hPullbackNeTop)
      (lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hIndexLt7
        (BoundaryStepCompatibility.identityBlowupTransformIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)
        (BoundaryStepCompatibility.identityBlowupBoundary ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)) hDimLe15)

theorem boundary_step_of_tower_compat
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u})
    (hdt : BoundaryStepCompatibility.IdentityBlowupOffCenter.{u})
    (n : ℕ) (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ) :
    BoundaryStepCompatibility.BoundaryStepInductionHypotheses n L j :=
  boundary_step_of_smooth_pullback hres hAlgorithm hbc hdt n L j
    (smooth_pullback_below_of_tower n L O hL)

theorem empty_locus_compat_of_zero_pullback (hres : BlowupRestrictionProperty.{u})
    (L : ResolutionAlgorithm.{u}) (j : ℕ)
    (hInductive : ∀ (T : ResolutionProblem.{u}) (_hV : T.Valid3) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structureMap2 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
        (orderLocus T.ideal T.mult).Nonempty →
        orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : BlowupSequence2 Y), B'.length = 0 →
          isPullbackAfterOmittingEmptyCenters h B' (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2)) :
    BoundaryStepCompatibility.BoundaryStepPullbackHypotheses hres L j :=
  { stepCase := hInductive
    sequence_compat_of_zero_lengths := fun X X' φ B' B hB' hB =>
      sequence_compat_of_zero_lengths X X' φ B' B hB' hB
    standardCompat := fun A B φ hResA2 hResB hs =>
      marked_data_compat_of_resolution A B φ hResA2 hResB hs }

end SchemeGeometry
