/- Reading edition
Combines invariance under ambient isomorphisms with stable affine embedding equivalence
and hypotheses on block inclusions to compare induced blowup sequences for reduced affine
schemes.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.L.LocallyCoordinateClosedEmbeddings
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AmbientEnlargementOfEmbeddedResolutions
import R.AdditionalResults.E.EmbeddedSequenceInducedBaseChange
import R.AdditionalResults.E.EmbeddedSequenceFlatBaseChange
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.I.InducedAlgorithmBasicProperties
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.A.AffineCoordinateBlockClosedImmersions
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private def affineSpaceReindexIso (k : Type u) [Field k] {N M : Type u} (σ : N ≃ M) :
    affineSpaceOverField k M ≅ affineSpaceOverField k N where
  hom := AffineSpace.reindex σ (Spec (CommRingCat.of k))
  inv := AffineSpace.reindex σ.symm (Spec (CommRingCat.of k))
  hom_inv_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      simp
  inv_hom_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      simp

private def uliftFinAddEquivSum (n m : ℕ) :
    ULift.{u, 0} (Fin (n + m)) ≃ ULift.{u, 0} (Fin n ⊕ Fin m) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans Equiv.ulift.symm)

private theorem affine_projection_locallyOfFiniteType (k : Type u) [Field k] (N : Type u)
    [Finite N] : AlgebraicGeometry.LocallyOfFiniteType (affineSpaceProjection k N) := by
  unfold affineSpaceProjection
  infer_instance

private theorem affine_projection_quasiCompact (k : Type u) [Field k] (N : Type u) :
    AlgebraicGeometry.QuasiCompact (affineSpaceProjection k N) := by
  unfold affineSpaceProjection
  infer_instance

private theorem affine_space_irreducible (k : Type u) [Field k] (N : Type u) :
    IrreducibleSpace ↥(affineSpaceOverField k N) := by
  have : IrreducibleSpace ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  infer_instance

private theorem flat_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : CategoryTheory.IsIso f) :
    AlgebraicGeometry.Flat f := by
  have := hf
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  infer_instance

private theorem blowup_sequence_eq_of_ideal_boundary_eq (algorithm3 : PrincipalizationAlgorithm.{u}) (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) (q : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (I J : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (hIndexJ : SupportContainsNoComponent J) (E F : List X.IdealSheafData) (hE : IsSimpleNormalCrossings q E)
    (hF : IsSimpleNormalCrossings q F) (hIJ : I = J) (hEF : E = F) :
    (algorithm3 k X q I hI E hE).toBlowupSequence2 = (algorithm3 k X q J hIndexJ F hF).toBlowupSequence2 := by
  subst hIJ
  subst hEF
  rfl

theorem smooth_affine_projection_fin_sum (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u)
    [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u, 0} (Fin n ⊕ Fin m))) := by
  have hs : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u, 0} (Fin (n + m)))) :=
    hSmooth31 k (n + m)
  have h : AffineSpace.reindex (uliftFinAddEquivSum n m) (Spec (CommRingCat.of k)) ≫
      affineSpaceProjection k (ULift.{u, 0} (Fin (n + m))) =
      affineSpaceProjection k (ULift.{u, 0} (Fin n ⊕ Fin m)) := by
    simp [affineSpaceProjection]
  have : CategoryTheory.IsIso (AffineSpace.reindex (uliftFinAddEquivSum n m) (Spec (CommRingCat.of k))) :=
    ⟨AffineSpace.reindex (uliftFinAddEquivSum n m).symm (Spec (CommRingCat.of k)),
      (affineSpaceReindexIso k (uliftFinAddEquivSum n m)).hom_inv_id,
      (affineSpaceReindexIso k (uliftFinAddEquivSum n m)).inv_hom_id⟩
  have hiso : AlgebraicGeometry.Smooth
      (AffineSpace.reindex (uliftFinAddEquivSum n m) (Spec (CommRingCat.of k))) :=
    inferInstance
  rw [← h]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) _ _ hiso hs

theorem induced_sequence_iso_of_ambient_iso (algorithm3 : PrincipalizationAlgorithm.{u}) (hAlg : PrincipalizationRequirements algorithm3)
    (hw : inducesBlowups algorithm3) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : EmbeddingDatum k Y p)
    (Φ : D.ambient2 ≅ D'.ambient2) (hΦ : Φ.hom ≫ D'.ambientStructureMap = D.ambientStructureMap)
    (hClosedEmbed : D.emb ≫ Φ.hom = D'.emb) :
    (inducedReducedAlgorithm algorithm3 hw k Y p D).IsSequenceIso (inducedReducedAlgorithm algorithm3 hw k Y p D') := by
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hiso : CategoryTheory.IsIso Φ.inv := ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have : AlgebraicGeometry.Flat Φ.inv := flat_of_isIso Φ.inv hiso
  have : AlgebraicGeometry.Smooth Φ.inv := inferInstance
  have hsq : D'.emb ≫ Φ.inv = D.emb := by
    rw [← hClosedEmbed, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  have hEmbPullback : IsPullback (𝟙 Y) D'.emb D.emb Φ.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hsq]⟩
  have hKerEq : D'.emb.ker = D.emb.ker.comap Φ.inv := ker_eq_comap_of_flat_pullback hEmbPullback
  have hInvComp : Φ.inv ≫ D.ambientStructureMap = D'.ambientStructureMap := by
    rw [← hΦ, ← Category.assoc, Φ.inv_hom_id, Category.id_comp]
  have hI' : SupportContainsNoComponent (D.emb.ker.comap Φ.inv) := by
    rw [← hKerEq]
    exact D'.kernel_eq
  have hKerAlg := hAlg.smoothPullback k D.ambient2 D.ambientStructureMap D.emb.ker
    D.kernel_eq ([] : List D.ambient2.IdealSheafData) D.evalCompat
    D'.ambient2 D'.ambientStructureMap Φ.inv hInvComp hI' D'.evalCompat
  have hseq : (algorithm3 k D'.ambient2 D'.ambientStructureMap D'.emb.ker D'.kernel_eq
        ([] : List D'.ambient2.IdealSheafData) D'.evalCompat).toBlowupSequence2 =
      (algorithm3 k D'.ambient2 D'.ambientStructureMap (D.emb.ker.comap Φ.inv) hI'
        (List.map (fun Z => Z.comap Φ.inv) ([] : List D.ambient2.IdealSheafData))
        D'.evalCompat).toBlowupSequence2 :=
    blowup_sequence_eq_of_ideal_boundary_eq algorithm3 k D'.ambient2 D'.ambientStructureMap _ _ _ _ _ _ _ _ hKerEq rfl
  have hCompat : isPullbackAfterOmittingEmptyCenters Φ.inv (D'.toEmbeddedData algorithm3).blowupSequence
      (D.toEmbeddedData algorithm3).blowupSequence := by
    rw [EmbeddingDatum.toEmbeddedData_sequence, EmbeddingDatum.toEmbeddedData_sequence, hseq]
    exact hKerAlg
  have hModelEmbPullback : IsPullback (𝟙 Y) (D'.toEmbeddedData algorithm3).emb (D.toEmbeddedData algorithm3).emb Φ.inv :=
    hEmbPullback
  have hIsoInv : CategoryTheory.IsIso
      (show (D'.toEmbeddedData algorithm3).ambient2 ⟶ (D.toEmbeddedData algorithm3).ambient2 from Φ.inv) :=
    ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have hInvFlat : AlgebraicGeometry.Flat
      (show (D'.toEmbeddedData algorithm3).ambient2 ⟶ (D.toEmbeddedData algorithm3).ambient2 from Φ.inv) :=
    flat_of_isIso _ hIsoInv
  have hres : isPullbackAfterOmittingEmptyCenters (𝟙 Y) (inducedReducedAlgorithm algorithm3 hw k Y p D')
      (inducedReducedAlgorithm algorithm3 hw k Y p D) :=
    EmbeddedSequenceBaseChange.normalized_induced_sequence_compat
      (ofBlowupSequencePullback (D.toEmbeddedData algorithm3) (D'.toEmbeddedData algorithm3) Φ.inv (𝟙 Y)
        hModelEmbPullback hCompat) (hw k Y p D) (hw k Y p D')
  exact (sequence_iso_of_id_compat _ _ hres
    (induced_reduced_has_nonunit_centers algorithm3 hw k Y p D)).symm

def SmoothCoordinateCutCriterion : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (q : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] (c : ℕ),
    HasSmoothLocalEquations q τ c → IsLocallyCoordinateSubspace q τ c

def BlockInclusionCoordinateCuts : Prop :=
  ∀ (k : Type u) [Field k] (n m : ℕ),
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (leftBlockInclusion k n m) m ∧
      HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (rightBlockInclusion k n m) n

theorem induced_sequence_iso_of_affine_lifts (algorithm3 : PrincipalizationAlgorithm.{u}) (hAlg : PrincipalizationRequirements algorithm3)
    (hw : inducesBlowups algorithm3) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hcmp : StableAffineEmbeddingEquivalence.{u}) (hCutCriterion : SmoothCoordinateCutCriterion.{u})
    (hBlockCuts : BlockInclusionCoordinateCuts.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : EmbeddingDatum k Y p)
    (P : HomogeneousAffineEmbedding D) (P' : HomogeneousAffineEmbedding D') :
    (inducedReducedAlgorithm algorithm3 hw k Y p D).IsSequenceIso (inducedReducedAlgorithm algorithm3 hw k Y p D') := by
  have hsA : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim))) :=
    hSmooth31 k P.dim
  have hProjSmooth : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim))) :=
    hSmooth31 k P'.dim
  have hsB : AlgebraicGeometry.Smooth
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))) :=
    smooth_affine_projection_fin_sum hSmooth31 k P.dim P'.dim
  have := affine_projection_locallyOfFiniteType k (ULift.{u, 0} (Fin P.dim))
  have := affine_projection_locallyOfFiniteType k (ULift.{u, 0} (Fin P'.dim))
  have := affine_projection_locallyOfFiniteType k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := affine_projection_quasiCompact k (ULift.{u, 0} (Fin P.dim))
  have := affine_projection_quasiCompact k (ULift.{u, 0} (Fin P'.dim))
  have := affine_projection_quasiCompact k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := affine_space_irreducible k (ULift.{u, 0} (Fin P.dim))
  have := affine_space_irreducible k (ULift.{u, 0} (Fin P'.dim))
  have := affine_space_irreducible k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have hLeftClosedImmersion : AlgebraicGeometry.IsClosedImmersion (leftBlockInclusion k P.dim P'.dim) :=
    left_block_closed_immersion k P.dim P'.dim
  have hRightClosedImmersion : AlgebraicGeometry.IsClosedImmersion (rightBlockInclusion k P.dim P'.dim) :=
    right_block_closed_immersion k P.dim P'.dim
  have : AlgebraicGeometry.IsClosedImmersion (D.emb ≫ P.toAffine) := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion (D'.emb ≫ P'.toAffine) := inferInstance
  have hNoComp : SupportContainsNoComponent (Scheme.Hom.ker (D.emb ≫ P.toAffine)) :=
    no_component_ker_comp_of_irreducible D.emb P.toAffine D.kernel_eq
  have hRightKernel : SupportContainsNoComponent (Scheme.Hom.ker (D'.emb ≫ P'.toAffine)) :=
    no_component_ker_comp_of_irreducible D'.emb P'.toAffine D'.kernel_eq
  have hEmptyBoundary : IsSimpleNormalCrossings (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim)))
      ([] : List (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim))).IdealSheafData) :=
    simple_normal_crossings_nil_of_smooth (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim)))
  have hAffineRight : IsSimpleNormalCrossings (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim)))
      ([] : List (affineSpaceOverField k (ULift.{u, 0} (Fin P'.dim))).IdealSheafData) :=
    simple_normal_crossings_nil_of_smooth (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim)))
  have hAffineSum : IsSimpleNormalCrossings (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      ([] : List
        (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))).IdealSheafData) :=
    simple_normal_crossings_nil_of_smooth (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
  have hLeftAffineCondition : IsLocallyCoordinateSubspace (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim)))
      P.toAffine P.degree7 :=
    hCutCriterion k D.ambient2 (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.degree7
      P.homogeneous3
  have hRightAffineCondition : IsLocallyCoordinateSubspace (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim)))
      P'.toAffine P'.degree7 :=
    hCutCriterion k D'.ambient2 (affineSpaceOverField k (ULift.{u, 0} (Fin P'.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.degree7
      P'.homogeneous3
  have hNoCompProd : SupportContainsNoComponent
      (Scheme.Hom.ker ((D.emb ≫ P.toAffine) ≫ leftBlockInclusion k P.dim P'.dim)) :=
    no_component_ker_comp_of_irreducible (D.emb ≫ P.toAffine) (leftBlockInclusion k P.dim P'.dim) hNoComp
  have hRightCompositeKernel : SupportContainsNoComponent
      (Scheme.Hom.ker ((D'.emb ≫ P'.toAffine) ≫ rightBlockInclusion k P.dim P'.dim)) :=
    no_component_ker_comp_of_irreducible (D'.emb ≫ P'.toAffine) (rightBlockInclusion k P.dim P'.dim) hRightKernel
  have hProdProp : IsLocallyCoordinateSubspace
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (leftBlockInclusion k P.dim P'.dim) P'.dim :=
    hCutCriterion k (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim)))
      (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (leftBlockInclusion k P.dim P'.dim) P'.dim (hBlockCuts k P.dim P'.dim).1
  have hProdProp2 : IsLocallyCoordinateSubspace
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (rightBlockInclusion k P.dim P'.dim) P.dim :=
    hCutCriterion k (affineSpaceOverField k (ULift.{u, 0} (Fin P'.dim)))
      (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (rightBlockInclusion k P.dim P'.dim) P.dim (hBlockCuts k P.dim P'.dim).2
  have hLeftCompositeClosed : AlgebraicGeometry.IsClosedImmersion
      (show (D.enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim)))
            (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp
            hNoComp hEmptyBoundary).ambient2 ⟶
          affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        leftBlockInclusion k P.dim P'.dim) :=
    left_block_closed_immersion k P.dim P'.dim
  have hRightCompositeClosed : AlgebraicGeometry.IsClosedImmersion
      (show (D'.enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P'.dim)))
            (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp
            hRightKernel hAffineRight).ambient2 ⟶
          affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        rightBlockInclusion k P.dim P'.dim) :=
    right_block_closed_immersion k P.dim P'.dim
  have e1 := D.enlarge_ring_reduced_sequence_iso algorithm3 hAlg hw
    (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim)))
    (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp hNoComp hEmptyBoundary
    P.degree7 P.degree_pos3 hLeftAffineCondition
  have e2 := (D.enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp hNoComp
      hEmptyBoundary).enlarge_ring_reduced_sequence_iso algorithm3 hAlg hw
      (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (leftBlockInclusion k P.dim P'.dim) (left_block_inclusion_over_base k P.dim P'.dim) hNoCompProd hAffineSum
      P'.dim P'.hDimPos2 hProdProp
  have hEmbedded := D'.enlarge_ring_reduced_sequence_iso algorithm3 hAlg hw
    (affineSpaceOverField k (ULift.{u, 0} (Fin P'.dim)))
    (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp hRightKernel
    hAffineRight P'.degree7 P'.degree_pos3 hRightAffineCondition
  have hModel := (D'.enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P'.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp hRightKernel
      hAffineRight).enlarge_ring_reduced_sequence_iso algorithm3 hAlg hw
      (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (rightBlockInclusion k P.dim P'.dim) (right_block_inclusion_over_base k P.dim P'.dim) hRightCompositeKernel hAffineSum
      P.dim P.hDimPos2 hProdProp2
  have hc1 : (D.emb ≫ P.toAffine) ≫ affineSpaceProjection k (ULift.{u, 0} (Fin P.dim)) = p := by
    rw [Category.assoc, P.toAffine_comp, D.comp_eq]
  have hCompEq : (D'.emb ≫ P'.toAffine) ≫ affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim)) = p := by
    rw [Category.assoc, P'.toAffine_comp, D'.comp_eq]
  obtain ⟨Φ, hPhiComm, hPhiProp⟩ :=
    hcmp k Y p P.dim P'.dim (D.emb ≫ P.toAffine) (D'.emb ≫ P'.toAffine) hc1 hCompEq
  have hLeftCompositeEq : (D.emb ≫ P.toAffine) ≫ leftBlockInclusion k P.dim P'.dim =
      AffineSpace.homOfVector p (leftBlockCoords P.dim P'.dim (D.emb ≫ P.toAffine)) :=
    comp_left_block_inclusion P.dim P'.dim p (D.emb ≫ P.toAffine) hc1
  have hRightCompositeEq : (D'.emb ≫ P'.toAffine) ≫ rightBlockInclusion k P.dim P'.dim =
      AffineSpace.homOfVector p (rightBlockCoords P.dim P'.dim (D'.emb ≫ P'.toAffine)) :=
    comp_right_block_inclusion P.dim P'.dim p (D'.emb ≫ P'.toAffine) hCompEq
  have hfin : ((D.emb ≫ P.toAffine) ≫ leftBlockInclusion k P.dim P'.dim) ≫ Φ.hom =
      (D'.emb ≫ P'.toAffine) ≫ rightBlockInclusion k P.dim P'.dim := by
    rw [hLeftCompositeEq, hRightCompositeEq]
    exact hPhiProp
  have hCompare := induced_sequence_iso_of_ambient_iso algorithm3 hAlg hw k Y p
    ((D.enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim)))
        (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.toAffine_comp hNoComp
        hEmptyBoundary).enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (leftBlockInclusion k P.dim P'.dim) (left_block_inclusion_over_base k P.dim P'.dim) hNoCompProd hAffineSum)
    ((D'.enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P'.dim)))
        (affineSpaceProjection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.toAffine_comp hRightKernel
        hAffineRight).enlargeAmbient (affineSpaceOverField k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affineSpaceProjection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (rightBlockInclusion k P.dim P'.dim) (right_block_inclusion_over_base k P.dim P'.dim) hRightCompositeKernel hAffineSum)
    Φ hPhiComm hfin
  exact e1.trans (e2.trans (hCompare.trans (hEmbedded.trans hModel).symm))

theorem induced_embedding_independence (algorithm3 : PrincipalizationAlgorithm.{u}) (hAlg : PrincipalizationRequirements algorithm3)
    (hw : inducesBlowups algorithm3) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hcmp : StableAffineEmbeddingEquivalence.{u}) (hCutCriterion : SmoothCoordinateCutCriterion.{u})
    (hBlockCuts : BlockInclusionCoordinateCuts.{u}) :
    (inducedReducedAlgorithm algorithm3 hw).IsIndependentOfEmbedding := by
  intro k _ _ Y p _ _ _ _ D D' P P'
  exact induced_sequence_iso_of_affine_lifts algorithm3 hAlg hw hSmooth31 hcmp hCutCriterion hBlockCuts k Y p D D' P P'

end SchemeGeometry

end
