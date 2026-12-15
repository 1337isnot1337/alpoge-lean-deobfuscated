/- Reading edition
Shows that adjoining p zero coordinates to a closed immersion with c smooth local
equations gives c + p smooth local equations, assuming smooth affine space projections.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.S.SmoothLocalEquationTransport
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineOriginAndBlockInclusionIdeals
import R.AdditionalResults.A.AffineSpaceCoordinateProducts
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.A.AffineCoordinateBlockClosedImmersions
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.B.BoundaryComponentsUnderFlatFieldPullback
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem exists_iso_subscheme_of_ker_eq {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (I : X.IdealSheafData) (hI : Scheme.Hom.ker i = I) :
    ∃ e : Z ≅ I.subscheme, e.hom ≫ I.subschemeι = i := by
  subst hI
  exact ⟨asIso i.toImage, i.toImage_imageι⟩

theorem exists_pullback_of_ker_eq_comap {Z X Z' X' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i'] (g : X' ⟶ X)
    (h : Scheme.Hom.ker i' = (Scheme.Hom.ker i).comap g) :
    ∃ c : Z' ⟶ Z, IsPullback c i' i g := by
  obtain ⟨e, he⟩ := exists_iso_subscheme_of_ker_eq i (Scheme.Hom.ker i) rfl
  obtain ⟨e', hePrimeSpec⟩ := exists_iso_subscheme_of_ker_eq i' ((Scheme.Hom.ker i).comap g) h
  have h1 : IsPullback e'.hom i' ((Scheme.Hom.ker i).comap g).subschemeι (𝟙 X') :=
    IsPullback.of_horiz_isIso ⟨by rw [hePrimeSpec, Category.comp_id]⟩
  have h2 := subschemeComapMap_isPullback (Scheme.Hom.ker i) g
  have h3 : IsPullback e.inv (Scheme.Hom.ker i).subschemeι i (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
  refine ⟨(e'.hom ≫ subschemeComapMap2 (Scheme.Hom.ker i) g) ≫ e.inv, ?_⟩
  have h4 := (h1.paste_horiz h2).paste_horiz h3
  rwa [Category.id_comp, Category.comp_id] at h4

abbrev leftProjectionPreimage (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) :
    (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (affineSumLeftProjection k M p).base).obj U

theorem left_inclusion_range_subset_preimage (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ leftBlockInclusion k M p) ⊆ Set.range ⇑(leftProjectionPreimage k M p U).ι := by
  have hcomp : (U.ι ≫ leftBlockInclusion k M p) ≫ affineSumLeftProjection k M p = U.ι := by
    rw [Category.assoc, leftBlockInclusion_leftProjection, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (affineSumLeftProjection k M p) ((U.ι ≫ leftBlockInclusion k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ leftBlockInclusion k M p) x ∈ leftProjectionPreimage k M p U := by
    show (affineSumLeftProjection k M p) ((U.ι ≫ leftBlockInclusion k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ leftBlockInclusion k M p) x, hmem⟩, rfl⟩

private theorem exists_restricted_zero_section (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (leftProjectionPreimage k M p U).ι = U.ι ≫ leftBlockInclusion k M p ∧
      z ≫ (affineSumLeftProjection k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (leftProjectionPreimage k M p U).ι (U.ι ≫ leftBlockInclusion k M p)
        (left_inclusion_range_subset_preimage k M p U) ≫ (affineSumLeftProjection k M p ⁻¹ᵁ U).ι =
      U.ι ≫ leftBlockInclusion k M p :=
    IsOpenImmersion.lift_fac (leftProjectionPreimage k M p U).ι (U.ι ≫ leftBlockInclusion k M p)
      (left_inclusion_range_subset_preimage k M p U)
  refine ⟨IsOpenImmersion.lift (leftProjectionPreimage k M p U).ι (U.ι ≫ leftBlockInclusion k M p)
      (left_inclusion_range_subset_preimage k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, leftBlockInclusion_leftProjection, Category.comp_id]

def restrictedZeroSection (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) :=
  (exists_restricted_zero_section k M p U).choose

@[simp]
theorem restricted_zero_section_comm (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) :
    restrictedZeroSection k M p U ≫ (leftProjectionPreimage k M p U).ι = U.ι ≫ leftBlockInclusion k M p :=
  (exists_restricted_zero_section k M p U).choose_spec.1

@[simp]
theorem restricted_zero_comm_assoc (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin p)) ⟶ Z) :
    restrictedZeroSection k M p U ≫ (leftProjectionPreimage k M p U).ι ≫ g = U.ι ≫ leftBlockInclusion k M p ≫ g := by
  rw [← Category.assoc, restricted_zero_section_comm, Category.assoc]

@[simp]
theorem restricted_zero_section_comp_proj (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) :
    restrictedZeroSection k M p U ≫ (affineSumLeftProjection k M p ∣_ U) = 𝟙 _ :=
  (exists_restricted_zero_section k M p U).choose_spec.2

@[simp]
theorem restricted_zero_section_proj_assoc (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : (U : Scheme.{u}) ⟶ Z) :
    restrictedZeroSection k M p U ≫ (affineSumLeftProjection k M p ∣_ U) ≫ g = g := by
  rw [← Category.assoc, restricted_zero_section_comp_proj, Category.id_comp]

theorem zero_section_extension_is_pullback (k : Type u) [Field k] (M p c : ℕ)
    (U : (affineSpaceOverField k (ULift.{u, 0} (Fin M))).Opens)
    (q : ↑U ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin c)))
    (hq : q ≫ affineSpaceProjection k (ULift.{u, 0} (Fin c)) =
      U.ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M))) :
    IsPullback (restrictedZeroSection k M p U) q (extendByRightCoordinates k M p c U q) (leftBlockInclusion k c p) := by
  have hcomm : restrictedZeroSection k M p U ≫ extendByRightCoordinates k M p c U q = q ≫ leftBlockInclusion k c p := by
    refine (is_pullback_affine_sum_projections k c p).hom_ext ?_ ?_
    · rw [Category.assoc, ← restrict_left_comp_eq_extend_left k M p c U q hq]
      simp
    · rw [Category.assoc, extend_by_right_comp_right_projection, restricted_zero_comm_assoc,
        leftBlockInclusion_rightProjection, Category.assoc, leftBlockInclusion_rightProjection,
        ← Category.assoc, ← Category.assoc, hq]
  have hs : IsPullback (restrictedZeroSection k M p U ≫ (affineSumLeftProjection k M p ∣_ U)) q q
      (leftBlockInclusion k c p ≫ affineSumLeftProjection k c p) := by
    rw [restricted_zero_section_comp_proj, leftBlockInclusion_leftProjection]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right hs hcomm (is_pullback_extend_by_right k M p c U q hq).flip

private theorem pullback_coord_comp {k : Type u} [Field k] {T Y : Scheme.{u}}
    {n : Type u} (a : T ⟶ Y) (g : Y ⟶ affineSpaceOverField k n) (i : n) :
    pullbackCoord (a ≫ g) i = a.appTop (pullbackCoord g i) := rfl

theorem proj_inclusion_eq_of_right_coords_zero (k : Type u) [Field k] (M p : ℕ) {T : Scheme.{u}}
    (a : T ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin p)))
    (ha : ∀ j : Fin p, pullbackCoord a ⟨Sum.inr j⟩ = 0) :
    a ≫ affineSumLeftProjection k M p ≫ leftBlockInclusion k M p = a := by
  have hCompEq : (a ≫ affineSumLeftProjection k M p ≫ leftBlockInclusion k M p) ≫
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin p)) =
      a ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin p)) := by
    simp only [Category.assoc, left_block_inclusion_over_base, left_projection_comp_structure]
  have hCoordEq : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin p),
      pullbackCoord (a ≫ affineSumLeftProjection k M p ≫ leftBlockInclusion k M p) i = pullbackCoord a i := by
    rintro ⟨i | j⟩
    · rw [pullback_coord_comp, pullback_coord_comp,
        pullback_coord_left_block_inl, left_projection_app_top_coord, pullbackCoord_eq]
    · rw [pullback_coord_comp, pullback_coord_comp,
        pullback_coord_left_block_inr, ha j]
      simp
  exact AffineSpace.hom_ext hCompEq hCoordEq

def liftedFinSumEquiv (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

theorem lifted_fin_sum_equiv_inl (c p : ℕ) (i : Fin c) :
    liftedFinSumEquiv.{u} c p ⟨Sum.inl i⟩ = ⟨Fin.castAdd p i⟩ :=
  rfl

theorem lifted_fin_sum_equiv_inr (c p : ℕ) (j : Fin p) :
    liftedFinSumEquiv.{u} c p ⟨Sum.inr j⟩ = ⟨Fin.natAdd c j⟩ :=
  rfl

private theorem pullback_coord_reindex_iso (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) (i : m) :
    pullbackCoord (affineSpaceReindexIso e (Spec (CommRingCat.of k))).hom i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (e.symm i) := by
  simp [pullbackCoord]

theorem origin_left_inclusion_reindex (k : Type u) [Field k] (c p : ℕ) :
    affineOrigin2 k c ≫ leftBlockInclusion k c p ≫
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom =
      affineOrigin2 k (c + p) := by
  refine eq_affineOrigin_of_coords_zero k (c + p) _ ?_ ?_
  · simp
  · intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = liftedFinSumEquiv.{u} c p j :=
      ⟨(liftedFinSumEquiv.{u} c p).symm i, ((liftedFinSumEquiv.{u} c p).apply_symm_apply i).symm⟩
    have h1 : pullbackCoord (leftBlockInclusion k c p ≫
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom)
          (liftedFinSumEquiv.{u} c p j) = pullbackCoord (leftBlockInclusion k c p) j := by
      rw [pullback_coord_comp, pullback_coord_reindex_iso,
        Equiv.symm_apply_apply, pullbackCoord_eq]
    rw [pullback_coord_comp, h1]
    obtain ⟨a | b⟩ := j
    · rw [pullback_coord_left_block_inl]
      exact affineOrigin_appTop_coord k c (ULift.up a)
    · rw [pullback_coord_left_block_inr]
      simp

theorem ker_origin_left_inclusion (k : Type u) [Field k] (c p : ℕ) :
    Scheme.Hom.ker (affineOrigin2 k c ≫ leftBlockInclusion k c p) =
      (coordinateSubspaceIdeal k (c + p) Finset.univ).comap
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom := by
  have hsq : IsPullback (𝟙 (Spec (CommRingCat.of k)))
      (affineOrigin2 k c ≫ leftBlockInclusion k c p) (affineOrigin2 k (c + p))
      (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso
      ⟨by
        rw [Category.id_comp, Category.assoc,
          origin_left_inclusion_reindex k c p]⟩
  have h1 := ker_eq_comap_of_flat_pullback hsq
  rw [affineOrigin_ker] at h1
  exact h1

namespace HasSmoothLocalEquations

private theorem ker_eq_comap_of_pullback {Z X X' W : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (g : X' ⟶ X) (j : W ⟶ X') (a : W ⟶ Z)
    (H : IsPullback a j i g) :
    Scheme.Hom.ker j = (Scheme.Hom.ker i).comap g := by
  rw [← H.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem comp_left_block_inclusion2 (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) ρ c) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin p)))
      (ρ ≫ leftBlockInclusion k M p) (c + p) := by
  intro x
  obtain ⟨U, hxU, q, hqSmooth, hqProp, hqKer⟩ := h x
  have : AlgebraicGeometry.Smooth q := hqSmooth
  have hKerComap : (Scheme.Hom.ker ρ).comap U.ι = (coordinateSubspaceIdeal k c Finset.univ).comap q := hqKer
  have hs : IsPullback (restrictedZeroSection k M p U ≫ (affineSumLeftProjection k M p ∣_ U)) U.ι U.ι
      (leftBlockInclusion k M p ≫ affineSumLeftProjection k M p) := by
    rw [restricted_zero_section_comp_proj, leftBlockInclusion_leftProjection]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hA : IsPullback (restrictedZeroSection k M p U) U.ι (leftProjectionPreimage k M p U).ι (leftBlockInclusion k M p) :=
    IsPullback.of_right hs (restricted_zero_section_comm k M p U)
      (isPullback_morphismRestrict (affineSumLeftProjection k M p) U)
  obtain ⟨a₀, hB⟩ := exists_pullback_of_ker_eq_comap ρ
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι U.ι (Scheme.IdealSheafData.ker_subschemeι ..)
  have hPasteH := hB.flip.paste_horiz hA
  have hKerEq2 : Scheme.Hom.ker ((Scheme.Hom.ker ρ).comap U.ι).subschemeι =
      (Scheme.Hom.ker (affineOrigin2 k c)).comap q := by
    rw [Scheme.IdealSheafData.ker_subschemeι, affineOrigin_ker]
    exact hKerComap
  obtain ⟨c₁, hC⟩ := exists_pullback_of_ker_eq_comap (affineOrigin2 k c)
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι q hKerEq2
  have hPasteC := hC.flip.paste_horiz (zero_section_extension_is_pullback k M p c U q hqProp)
  have hIdPullback : IsPullback (𝟙 (leftProjectionPreimage k M p U).toScheme) (extendByRightCoordinates k M p c U q)
      (extendByRightCoordinates k M p c U q ≫
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom)
      (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have hCompHom : (affineOrigin2 k c ≫ leftBlockInclusion k c p) ≫
      (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom =
      affineOrigin2 k (c + p) := by
    rw [Category.assoc, origin_left_inclusion_reindex]
  have hPasted := hPasteC.paste_horiz hIdPullback
  rw [Category.comp_id, hCompHom] at hPasted
  refine ⟨leftProjectionPreimage k M p U, ?_, extendByRightCoordinates k M p c U q ≫
      (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom, ?_, ?_, ?_⟩
  · show (affineSumLeftProjection k M p) ((ρ ≫ leftBlockInclusion k M p) x) ∈ U
    have hx1 : (affineSumLeftProjection k M p) ((ρ ≫ leftBlockInclusion k M p) x) = ρ x :=
      congrArg (fun f : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M)) => ⇑f x)
        (show (ρ ≫ leftBlockInclusion k M p) ≫ affineSumLeftProjection k M p = ρ by
          rw [Category.assoc, leftBlockInclusion_leftProjection, Category.comp_id])
    rw [hx1]
    exact hxU
  · have : AlgebraicGeometry.Smooth (extendByRightCoordinates k M p c U q) :=
      smooth_extend_by_right hSmooth31 k M p c U q hqProp
    infer_instance
  · rw [Category.assoc, reindex_iso_hom_comp_field_projection, extend_by_right_comp_structure]
  · show (Scheme.Hom.ker (ρ ≫ leftBlockInclusion k M p)).comap (leftProjectionPreimage k M p U).ι =
      (coordinateSubspaceIdeal k (c + p) Finset.univ).comap (extendByRightCoordinates k M p c U q ≫
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom)
    rw [← ker_eq_comap_of_pullback (ρ ≫ leftBlockInclusion k M p)
        (leftProjectionPreimage k M p U).ι _ _ hPasteH.flip,
      ker_eq_comap_of_pullback (affineOrigin2 k (c + p))
        (extendByRightCoordinates k M p c U q ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} c p) (Spec (CommRingCat.of k))).hom) _ _ hPasted.flip,
      affineOrigin_ker]

theorem comp_left_block_inclusion_reindex (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin M))) ρ c) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (M + p))))
      (ρ ≫ leftBlockInclusion k M p ≫
        (affineSpaceReindexIso (liftedFinSumEquiv.{u} M p) (Spec (CommRingCat.of k))).hom) (c + p) := by
  have h1 := comp_left_block_inclusion2 hSmooth31 k ρ p h
  have h2 := h1.postcomp_iso
    (affineSpaceReindexIso (liftedFinSumEquiv.{u} M p) (Spec (CommRingCat.of k)))
    (affineSpaceProjection k (ULift.{u, 0} (Fin (M + p))))
    (reindex_iso_hom_comp_field_projection k (liftedFinSumEquiv.{u} M p))
  rwa [Category.assoc] at h2

end HasSmoothLocalEquations

end SchemeGeometry

end
