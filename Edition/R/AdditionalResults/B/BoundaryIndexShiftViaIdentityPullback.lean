/- Reading edition
Compares restricted resolution sequences for matching boundary entries at different
indices and derives index shift compatibility from stage comparisons over the identity
morphism.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepPullbackCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem map_comap_id (X : Scheme.{u}) (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Scheme.IdealSheafData.comap_id, ih]

theorem get_eq_comap_id_of_get_eq {X : Scheme.{u}} (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (heq : E₁.get ⟨j₁, hj₁⟩ = E₂.get ⟨j₂, hj₂⟩) :
    E₂.get ⟨j₂, hj₂⟩ = (E₁.get ⟨j₁, hj₁⟩).comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id, heq]

private theorem eq_comap_id_of_eq {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]; exact h

private theorem boundary_equiv_map_comap_id {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv A B) :
    ResolutionProblem.BoundaryEquiv A (B.map fun D => D.comap (𝟙 X)) := by
  rw [map_comap_id]; exact h

private theorem get_append_cons_at_length {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData)
    (h : E₁.length < (E₁ ++ D :: E₂).length) :
    (E₁ ++ D :: E₂).get ⟨E₁.length, h⟩ = D := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem erase_idx_append_cons_at_length {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData) :
    (E₁ ++ D :: E₂).eraseIdx E₁.length = E₁ ++ E₂ := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem sequence_iso_of_pullback_id {X : Scheme.{u}} (A B : BlowupSequence2 X)
    (h : IsSequencePullback (𝟙 X) A B) : A.IsSequenceIso B := by
  unfold IsSequencePullback at h
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ A.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hh : σ 0 hi = A.isoZero.hom ≫ B.isoZero.inv := by
          rw [Iso.eq_comp_inv]
          simpa using h0
        rw [hh]
        infer_instance
    | succ k ih =>
        intro hi
        have hk : k < A.length := hi
        exact (hpb k hk).isIso_fst_of_isIso (ih (le_of_lt hk))
  unfold BlowupSequence2.IsSequenceIso
  exact ⟨hlen, fun i hi => @asIso Scheme _ _ _ (σ i hi) (hiso i hi), by simpa using h0,
    fun i hi => (hpb i hi).w, fun i hi => (hc i hi).symm⟩

namespace BoundaryStepCompatibility

theorem boundary_component_eq_of_get_eq (T : ResolutionProblem.{u})
    (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ)
    (hj₂ : j₂ < L₂.length) (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    boundaryComponentIdeal (T.withBoundary L₁) j₁ hj₁ = boundaryComponentIdeal (T.withBoundary L₂) j₂ hj₂ := by
  rw [boundary_ideal_eq_component_locus (T.withBoundary L₁) j₁ hj₁,
    boundary_ideal_eq_component_locus (T.withBoundary L₂) j₂ hj₂]
  show componentLocusIdeal T.ideal T.mult (L₁.get ⟨j₁, hj₁⟩)
      = componentLocusIdeal T.ideal T.mult (L₂.get ⟨j₂, hj₂⟩)
  rw [heq]

structure IdentityBoundaryComparisonHypotheses : Prop where
  smoothId : ∀ X : Scheme.{u}, AlgebraicGeometry.Smooth (𝟙 X)
  surjective_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Surjective (𝟙 X)
  identity_transform_eq_of_get_eq :
    ∀ (T : ResolutionProblem.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      identityBlowupTransformIdeal (T.withBoundary L₂) j₂ hj₂ = identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj₁
  identity_boundary_equiv_of_erase :
    ∀ (T : ResolutionProblem.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      ResolutionProblem.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      ResolutionProblem.BoundaryEquiv
        (List.take (L₂.length - 1) ((identityBlowupBoundary (T.withBoundary L₂) j₂ hj₂).eraseIdx j₂))
        (List.take (L₁.length - 1) ((identityBlowupBoundary (T.withBoundary L₁) j₁ hj₁).eraseIdx j₁))

private theorem restricted_pullback_of_tower_compat (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O)
    (S : ResolutionProblem.{u}) (j : ℕ) (hj : j < S.boundary.length)
    (I₀ : S.scheme.IdealSheafData) (E₀ : List S.scheme.IdealSheafData)
    (D' : S.scheme.IdealSheafData)
    (ψ : D'.subscheme ⟶ (restrictedBoundaryProblem S j hj I₀ E₀).scheme)
    [AlgebraicGeometry.Smooth ψ] [AlgebraicGeometry.Surjective ψ]
    (hq : ψ ≫ (restrictedBoundaryProblem S j hj I₀ E₀).structureMap2 = D'.subschemeι ≫ S.structureMap2)
    (I₀' : S.scheme.IdealSheafData) (F : List S.scheme.IdealSheafData)
    (hComapEq8 : (I₀.comap (S.boundary.get ⟨j, hj⟩).subschemeι).comap ψ = I₀'.comap D'.subschemeι)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv
      (List.map (fun centerFamily => centerFamily.comap ψ)
        (List.map (fun centerFamily => centerFamily.comap (S.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (S.boundary.length - 1) (E₀.eraseIdx j))))
      (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F))
    (hV₁ : (restrictedBoundaryProblem S j hj I₀ E₀).Valid3)
    (hd₁ : (restrictedBoundaryProblem S j hj I₀ E₀).dim < n)
    (hV₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.structureMap2) (I₀'.comap D'.subschemeι)
      (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F)).Valid3)
    (hd₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.structureMap2) (I₀'.comap D'.subschemeι)
      (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F)).dim < n) :
    IsSequencePullback ψ
      (L (S.subst D'.subscheme (D'.subschemeι ≫ S.structureMap2) (I₀'.comap D'.subschemeι)
        (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F))).toBlowupSequence2
      (L (restrictedBoundaryProblem S j hj I₀ E₀)).toBlowupSequence2 := by
  rw [← hComapEq8] at hV₂ hd₂ ⊢
  have hValid : ResolutionProblem.BoundaryEquiv
      ((restrictedBoundaryProblem S j hj I₀ E₀).pullbackAlong D'.subscheme
        (D'.subschemeι ≫ S.structureMap2) ψ).boundary
      (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F) := hBoundaryEquiv
  have hBoundaryEq2 : (((restrictedBoundaryProblem S j hj I₀ E₀).pullbackAlong D'.subscheme
      (D'.subschemeι ≫ S.structureMap2) ψ).withBoundary
      (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F)).Valid3 := hV₂
  have hBoundaryEq : (((restrictedBoundaryProblem S j hj I₀ E₀).pullbackAlong D'.subscheme
      (D'.subschemeι ≫ S.structureMap2) ψ).withBoundary
      (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F)).dim < n := hd₂
  exact hL.dimStep (restrictedBoundaryProblem S j hj I₀ E₀) hV₁ hd₁ D'.subscheme
    (D'.subschemeι ≫ S.structureMap2) ψ hq (List.map (fun centerFamily => centerFamily.comap D'.subschemeι) F)
    hValid hBoundaryEq2 hBoundaryEq

theorem restricted_pullback_of_matching_entry
    (hbc : BoundaryBaseChangeHypotheses.{u}) (hStructure11 : IdentityBoundaryComparisonHypotheses.{u})
    (n : ℕ) (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O)
    (T : ResolutionProblem.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : T.scheme.IdealSheafData) (boundaryList3 : List T.scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (𝟙 T.scheme))
    (hE : ResolutionProblem.BoundaryEquiv
      (List.take (L₂.length - 1) (boundaryList3.eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) (E₀.eraseIdx j₁))))
    (hV₁ : (restrictedBoundaryProblem (T.withBoundary L₁) j₁ hj₁ I₀ E₀).Valid3)
    (hd₁ : (restrictedBoundaryProblem (T.withBoundary L₁) j₁ hj₁ I₀ E₀).dim < n)
    (hV₂ : (restrictedBoundaryProblem (T.withBoundary L₂) j₂ hj₂ I₀' boundaryList3).Valid3)
    (hd₂ : (restrictedBoundaryProblem (T.withBoundary L₂) j₂ hj₂ I₀' boundaryList3).dim < n) :
    IsSequencePullback
      (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id_of_get_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (restrictedBoundaryProblem (T.withBoundary L₂) j₂ hj₂ I₀' boundaryList3)).toBlowupSequence2
      (L (restrictedBoundaryProblem (T.withBoundary L₁) j₁ hj₁ I₀ E₀)).toBlowupSequence2 := by
  have hD : L₂.get ⟨j₂, hj₂⟩ = (L₁.get ⟨j₁, hj₁⟩).comap (𝟙 T.scheme) :=
    get_eq_comap_id_of_get_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq
  have hSmoothId : AlgebraicGeometry.Smooth (𝟙 T.scheme) := hStructure11.smoothId T.scheme
  have hSurjId : AlgebraicGeometry.Surjective (𝟙 T.scheme) := hStructure11.surjective_id T.scheme
  have hsq := boundary_restriction_is_pullback hbc (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme
    (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩) hD
  have hComparisonSmooth : AlgebraicGeometry.Smooth
      (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    hbc.smooth_snd_of_is_pullback T.scheme T.scheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsq.flip hSmoothId
  have hsur : AlgebraicGeometry.Surjective
      (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    @surjective_of_pullback T.scheme T.scheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hSurjId hsq.flip
  have hw : (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι := by
    simpa using hsq.w
  have h2 : ((boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι)
        ≫ (T.withBoundary L₁).structureMap2
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.withBoundary L₁).structureMap2 :=
    congrArg (fun f => f ≫ (T.withBoundary L₁).structureMap2) hw
  have hq : (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ (restrictedBoundaryProblem (T.withBoundary L₁) j₁ hj₁ I₀ E₀).structureMap2
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.withBoundary L₁).structureMap2 :=
    (Category.assoc _ _ _).symm.trans h2
  refine @restricted_pullback_of_tower_compat n L O hL (T.withBoundary L₁) j₁ hj₁ I₀ E₀
    (L₂.get ⟨j₂, hj₂⟩)
    (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) hComparisonSmooth hsur hq I₀'
    (List.take (L₂.length - 1) (boundaryList3.eraseIdx j₂)) ?_ ?_ hV₁ hd₁ hV₂ hd₂
  · rw [hI]
    exact comap_subscheme_comap_map (𝟙 T.scheme) ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩)
      (L₂.get ⟨j₂, hj₂⟩) hD I₀
  · exact (boundary_equiv_subscheme_comap (𝟙 T.scheme)
      ((T.withBoundary L₁).boundary.get ⟨j₁, hj₁⟩) (L₂.get ⟨j₂, hj₂⟩) hD
      (List.take (L₁.length - 1) (E₀.eraseIdx j₁))
      (List.take (L₂.length - 1) (boundaryList3.eraseIdx j₂)) hE).symm

theorem top_boundary_pullback_of_index_shift
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O)
    (hbc : BoundaryBaseChangeHypotheses.{u}) (hStructure11 : IdentityBoundaryComparisonHypotheses.{u})
    (T : ResolutionProblem.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).Valid3)
    (hLeftDim : (T.withBoundary L₁).dim ≤ n)
    (hLocal14 : (T.withBoundary L₁).OrderBoundedByMult)
    (hLeftOrder : (T.withBoundary L₁).DifferentialPowerCondition hV₁.locallyOfFiniteType)
    (hNonempty7 : (orderLocus (T.withBoundary L₁).ideal (T.withBoundary L₁).mult).Nonempty)
    (hV₂ : (T.withBoundary L₂).Valid3)
    (hPullDimRight : (T.withBoundary L₂).dim ≤ n)
    (hLocalPrime : (T.withBoundary L₂).OrderBoundedByMult)
    (hRightOrder : (T.withBoundary L₂).DifferentialPowerCondition hV₂.locallyOfFiniteType)
    (hTransNonempty : (orderLocus (T.withBoundary L₂).ideal (T.withBoundary L₂).mult).Nonempty)
    (hDataZ : boundaryComponentIdeal (T.withBoundary L₁) j₁ hj₁ = ⊤) :
    IsSequencePullback
      (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ (identityPullbackIdeal (T.withBoundary L₁))
        (identityPullbackBoundary (T.withBoundary L₁)) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (get_eq_comap_id_of_get_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (boundaryProblemOfTop (T.withBoundary L₂) j₂ hj₂)).toBlowupSequence2
      (L (boundaryProblemOfTop (T.withBoundary L₁) j₁ hj₁)).toBlowupSequence2 := by
  have hBoundaryTop2 : boundaryComponentIdeal (T.withBoundary L₂) j₂ hj₂ = ⊤ := by
    rw [← boundary_component_eq_of_get_eq T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact hDataZ
  have hLenErase : (L₁.eraseIdx j₁).length = L₁.length - 1 := by
    simp [List.length_eraseIdx, hj₁]
  have hLenEraseSnd : (L₂.eraseIdx j₂).length = L₂.length - 1 := by
    simp [List.length_eraseIdx, hj₂]
  have ht₁ : List.take (L₁.length - 1) (L₁.eraseIdx j₁) = L₁.eraseIdx j₁ := by
    rw [← hLenErase]; simp
  have ht₂ : List.take (L₂.length - 1) (L₂.eraseIdx j₂) = L₂.eraseIdx j₂ := by
    rw [← hLenEraseSnd]; simp
  have hI : identityPullbackIdeal (T.withBoundary L₂)
      = (identityPullbackIdeal (T.withBoundary L₁)).comap (𝟙 T.scheme) :=
    (Scheme.IdealSheafData.comap_id _).symm
  have hE : ResolutionProblem.BoundaryEquiv
      (List.take (L₂.length - 1) ((identityPullbackBoundary (T.withBoundary L₂)).eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) ((identityPullbackBoundary (T.withBoundary L₁)).eraseIdx j₁))) := by
    rw [identity_pullback_boundary_eq (T.withBoundary L₂), identity_pullback_boundary_eq (T.withBoundary L₁)]
    show ResolutionProblem.BoundaryEquiv (List.take (L₂.length - 1) (L₂.eraseIdx j₂))
        (List.map (fun D => D.comap (𝟙 T.scheme)) (List.take (L₁.length - 1) (L₁.eraseIdx j₁)))
    rw [ht₁, ht₂, map_comap_id]
    exact hBoundaryEquiv
  have hStandardOne : (boundaryProblemOfTop (T.withBoundary L₁) j₁ hj₁).Valid3 :=
    hAlgorithm.fibreStep (T.withBoundary L₁) hV₁ hLocal14 hLeftOrder j₁ hj₁ hDataZ
  have hStandardTwo : (boundaryProblemOfTop (T.withBoundary L₂) j₂ hj₂).Valid3 :=
    hAlgorithm.fibreStep (T.withBoundary L₂) hV₂ hLocalPrime hRightOrder j₂ hj₂ hBoundaryTop2
  have hda : (boundaryProblemOfTop (T.withBoundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt (T.withBoundary L₁) hV₁ hNonempty7 j₁ hj₁
      (identityPullbackIdeal (T.withBoundary L₁)) (identityPullbackBoundary (T.withBoundary L₁))) hLeftDim
  have hdb : (boundaryProblemOfTop (T.withBoundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt (T.withBoundary L₂) hV₂ hTransNonempty j₂ hj₂
      (identityPullbackIdeal (T.withBoundary L₂)) (identityPullbackBoundary (T.withBoundary L₂))) hPullDimRight
  exact restricted_pullback_of_matching_entry hbc hStructure11 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (identityPullbackIdeal (T.withBoundary L₁)) (identityPullbackBoundary (T.withBoundary L₁))
    (identityPullbackIdeal (T.withBoundary L₂)) (identityPullbackBoundary (T.withBoundary L₂))
    hI hE hStandardOne hda hStandardTwo hdb

theorem non_top_boundary_pullback_of_index_shift
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O)
    (hbc : BoundaryBaseChangeHypotheses.{u}) (hStructure11 : IdentityBoundaryComparisonHypotheses.{u})
    (T : ResolutionProblem.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).Valid3)
    (hLeftDim : (T.withBoundary L₁).dim ≤ n)
    (hLocal14 : (T.withBoundary L₁).OrderBoundedByMult)
    (hLeftOrder : (T.withBoundary L₁).DifferentialPowerCondition hV₁.locallyOfFiniteType)
    (hNonempty7 : (orderLocus (T.withBoundary L₁).ideal (T.withBoundary L₁).mult).Nonempty)
    (hV₂ : (T.withBoundary L₂).Valid3)
    (hPullDimRight : (T.withBoundary L₂).dim ≤ n)
    (hLocalPrime : (T.withBoundary L₂).OrderBoundedByMult)
    (hRightOrder : (T.withBoundary L₂).DifferentialPowerCondition hV₂.locallyOfFiniteType)
    (hTransNonempty : (orderLocus (T.withBoundary L₂).ideal (T.withBoundary L₂).mult).Nonempty)
    (hDataZ : boundaryComponentIdeal (T.withBoundary L₁) j₁ hj₁ ≠ ⊤) :
    IsSequencePullback
      (boundaryRestrictionMap (T.withBoundary L₁) j₁ hj₁ (identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj₁)
        (identityBlowupBoundary (T.withBoundary L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (get_eq_comap_id_of_get_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (boundaryProblemOfNonTop (T.withBoundary L₂) j₂ hj₂)).toBlowupSequence2
      (L (boundaryProblemOfNonTop (T.withBoundary L₁) j₁ hj₁)).toBlowupSequence2 := by
  have hBoundaryTop2 : boundaryComponentIdeal (T.withBoundary L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← boundary_component_eq_of_get_eq T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact hDataZ
  have hI := eq_comap_id_of_eq (hStructure11.identity_transform_eq_of_get_eq T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := boundary_equiv_map_comap_id (hStructure11.identity_boundary_equiv_of_erase T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBoundaryEquiv)
  have hStandardOne : (boundaryProblemOfNonTop (T.withBoundary L₁) j₁ hj₁).Valid3 :=
    hAlgorithm.stageCondition (T.withBoundary L₁) hV₁ hLocal14 hLeftOrder j₁ hj₁ hDataZ
  have hStandardTwo : (boundaryProblemOfNonTop (T.withBoundary L₂) j₂ hj₂).Valid3 :=
    hAlgorithm.stageCondition (T.withBoundary L₂) hV₂ hLocalPrime hRightOrder j₂ hj₂ hBoundaryTop2
  have hda : (boundaryProblemOfNonTop (T.withBoundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt (T.withBoundary L₁) hV₁ hNonempty7 j₁ hj₁
      (identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj₁)
      (identityBlowupBoundary (T.withBoundary L₁) j₁ hj₁)) hLeftDim
  have hdb : (boundaryProblemOfNonTop (T.withBoundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt (T.withBoundary L₂) hV₂ hTransNonempty j₂ hj₂
      (identityBlowupTransformIdeal (T.withBoundary L₂) j₂ hj₂)
      (identityBlowupBoundary (T.withBoundary L₂) j₂ hj₂)) hPullDimRight
  exact restricted_pullback_of_matching_entry hbc hStructure11 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj₁) (identityBlowupBoundary (T.withBoundary L₁) j₁ hj₁)
    (identityBlowupTransformIdeal (T.withBoundary L₂) j₂ hj₂) (identityBlowupBoundary (T.withBoundary L₂) j₂ hj₂)
    hI hE hStandardOne hda hStandardTwo hdb

structure BoundaryStageComparison (hres : BlowupRestrictionProperty.{u}) (n : ℕ)
    (L : ResolutionAlgorithm.{u}) : Prop where
  stageComparison :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (L₁ L₂ : List T.scheme.IdealSheafData)
      (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      ResolutionProblem.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      (T.withBoundary L₁).Valid3 → (T.withBoundary L₂).Valid3 →
      IsSequencePullback (𝟙 T.scheme)
        (((resolutionComponents hres).stepAlgorithm L j₂ (T.withBoundary L₂)).toBlowupSequence2)
        (((resolutionComponents hres).stepAlgorithm L j₁ (T.withBoundary L₁)).toBlowupSequence2)

theorem index_shift_compat_of_stage_comparison (hres : BlowupRestrictionProperty.{u}) (n : ℕ)
    (L : ResolutionAlgorithm.{u}) (hStructure11 : BoundaryStageComparison hres n L) :
    BoundaryIndexShiftCompatibility (fun d => d ≤ n) fun j => (resolutionComponents hres).stepAlgorithm L j := by
  refine ⟨?_⟩
  intro T hdim hO hft hHeightSum E₁ E₂ E₁' E₂' D hDAux hEAux hV1 hV2
  have hFirstIdxLt : E₁.length < (E₁ ++ D :: E₂).length := by simp
  have hSecondIdxLt : E₁'.length < (E₁' ++ D :: E₂').length := by simp
  have hGetD : (E₁' ++ D :: E₂').get ⟨E₁'.length, hSecondIdxLt⟩
      = (E₁ ++ D :: E₂).get ⟨E₁.length, hFirstIdxLt⟩ := by
    rw [get_append_cons_at_length, get_append_cons_at_length]
  have hbe : ResolutionProblem.BoundaryEquiv ((E₁ ++ D :: E₂).eraseIdx E₁.length)
      ((E₁' ++ D :: E₂').eraseIdx E₁'.length) := by
    rw [erase_idx_append_cons_at_length, erase_idx_append_cons_at_length]
    exact hDAux.append5 hEAux
  have hWithBoundary := hStructure11.stageComparison (T.withBoundary (E₁' ++ D :: E₂')) hV2
    hdim hO hHeightSum (E₁' ++ D :: E₂') (E₁ ++ D :: E₂) E₁'.length hSecondIdxLt E₁.length hFirstIdxLt
    hGetD hbe hV2 hV1
  exact sequence_iso_of_pullback_id _ _ hWithBoundary

end BoundaryStepCompatibility

end SchemeGeometry

end
