/- Reading edition
Defines presentation data for a smooth pullback chart giving, beyond a threshold, closed
immersions into affine space with smooth local equations of controlled degree, and shows
such data exists under stated hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.S.SmoothLocalEquationsUnderZeroExtension
import R.AdditionalResults.E.EventualAffineEmbeddingEquations
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.B.BasicOpenReciprocalEmbedding
import R.AdditionalResults.L.LocalSmoothEmbeddingPullbackCharts
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure SmoothPullbackPresentation {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} {hDimV : V ⟶ Spec (CommRingCat.of k)}
    {G : EmbeddingDatum k Y hDimY} (P : HomogeneousAffineEmbedding G) (H : EmbeddingDatum k V hDimV)
    (u : V ⟶ Y) (r : ℕ) (y : ↥V) extends SmoothEmbeddingPullbackChart G H u y where
  threshold : ℕ
  presentation : ∀ N : ℕ, threshold ≤ N →
    ∃ σ : ambient2 ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin (P.dim + N + 1))),
      AlgebraicGeometry.IsClosedImmersion σ ∧
      σ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin (P.dim + N + 1))) = ambientStructureMap ∧
      HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
        (P.degree7 + (N - r) + 1)
  hThreshold8 : r ≤ threshold

theorem smooth_pullback_presentation_nonempty (hS : EventualAffineEmbeddingProperty.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) (hDimV : V ⟶ Spec (CommRingCat.of k))
    (G : EmbeddingDatum k Y hDimY) (P : HomogeneousAffineEmbedding G) (H : EmbeddingDatum k V hDimV)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ hDimY = hDimV) (y : ↥V) :
    Nonempty (SmoothPullbackPresentation P H u r y) := by
  classical
  obtain ⟨V₀, hMemVZero, hVZeroAffine, A', hCombo12Le, hAPrimeAux, hAPrimeMap, hAPrimeCompat, hAPrimeSpec, gg, hScale, hgp, chartMap, hjSpec,
      hPresAux, N₀, hNZero, hpres⟩ :=
    hS k Y V G.ambient2 hDimY hDimV G.ambientStructureMap G.emb G.comp_eq P.dim P.degree7 P.toAffine
      P.toAffine_comp P.homogeneous3 r u hu y
  have := hAPrimeAux
  have := hAPrimeMap
  have := hAPrimeCompat
  have := hAPrimeSpec
  have := hScale
  have := hjSpec
  obtain ⟨σ₀, hSigmaZero3, hSigmaZeroCompat, hSigmaZeroSpec⟩ := hpres N₀ le_rfl
  have := hSigmaZero3
  have hEmbClosed : AlgebraicGeometry.IsClosedImmersion H.emb := H.kerTrivial
  have hind := H.emb.isClosedEmbedding.toIsEmbedding.toIsInducing
  obtain ⟨Ω, hOmegaOpen, hOmegaPreimage⟩ := hind.isOpen_iff.mp V₀.isOpen
  have hEmbMemOmega : H.emb.base y ∈ Ω := by
    have h0 : y ∈ ⇑H.emb.base ⁻¹' Ω := by rw [hOmegaPreimage]; exact hMemVZero
    exact h0
  obtain ⟨basicNeighborhood, hNbhdBasic, hyU, hNbhdLe⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen H.ambient2)
      (U := (⟨Ω, hOmegaOpen⟩ : H.ambient2.Opens)) (x := H.emb.base y) hEmbMemOmega
  obtain ⟨func, rfl⟩ := hNbhdBasic
  have hYMemPreimage : y ∈ (H.emb ⁻¹ᵁ H.ambient2.basicOpen func) := hyU
  have hsub : (H.emb ⁻¹ᵁ H.ambient2.basicOpen func) ≤ V₀ := by
    intro x hx
    have hx1 : H.emb.base x ∈ H.ambient2.basicOpen func := hx
    have hx2 : x ∈ ⇑H.emb.base ⁻¹' Ω := hNbhdLe hx1
    rw [hOmegaPreimage] at hx2
    exact hx2
  obtain ⟨L, hL⟩ : ∃ L : Γ(affineSpaceOverField k (ULift.{u, 0} (Fin (P.dim + N₀))), ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (chartMap ≫ σ₀))) L
        = (ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func :=
    ⟨_, pullback_ambient_section_lift k (P.dim + N₀) (chartMap ≫ σ₀) _⟩
  obtain ⟨basicSec, hopen⟩ : ∃ basicSec : Γ(A', ⊤),
      chartMap ⁻¹ᵁ (A'.basicOpen basicSec) = V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambient2.basicOpen func) := by
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L, ?_⟩
    have eA : A'.basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L)
        = σ₀ ⁻¹ᵁ ((affineSpaceOverField k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) :=
      (Scheme.preimage_basicOpen σ₀ L).symm
    have e1 : chartMap ⁻¹ᵁ
          (σ₀ ⁻¹ᵁ ((affineSpaceOverField k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L))
        = (chartMap ≫ σ₀) ⁻¹ᵁ
          ((affineSpaceOverField k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) := rfl
    have eB : (chartMap ≫ σ₀) ⁻¹ᵁ
          ((affineSpaceOverField k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (chartMap ≫ σ₀))) L) :=
      Scheme.preimage_basicOpen _ _
    have e2 : V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambient2.basicOpen func)
        = (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.ambient2.basicOpen func) := rfl
    have hPreimageEq : (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.ambient2.basicOpen func)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func) :=
      Scheme.preimage_basicOpen _ _
    rw [eA, e1, eB, hL, e2, hPreimageEq]
  obtain ⟨θ, hθ⟩ : ∃ θ : (H.emb ⁻¹ᵁ H.ambient2.basicOpen func).toScheme ≅
      (chartMap ⁻¹ᵁ A'.basicOpen basicSec).toScheme,
      θ.hom ≫ ((chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι ≫ V₀.ι)
        = (H.emb ⁻¹ᵁ H.ambient2.basicOpen func).ι := by
    have hrange : Set.range ⇑(H.emb ⁻¹ᵁ H.ambient2.basicOpen func).ι.base
        = Set.range ⇑((chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι ≫ V₀.ι).base := by
      have hcomp : Set.range ⇑((chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι ≫ V₀.ι).base
          = ⇑V₀.ι.base '' Set.range ⇑(chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι.base := by
        simp [Set.range_comp]
      rw [hcomp, hopen, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      have h4 : (↑(V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambient2.basicOpen func)) : Set ↥V₀.toScheme)
          = ⇑V₀.ι.base ⁻¹' (↑(H.emb ⁻¹ᵁ H.ambient2.basicOpen func) : Set ↥V) := rfl
      rw [h4, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact (Set.inter_eq_self_of_subset_left (fun x hx => hsub hx)).symm
    exact ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq _ _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have hCompEq : (θ.hom ≫ (chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι) ≫ V₀.ι
      = (H.emb ⁻¹ᵁ H.ambient2.basicOpen func).ι := by
    rw [Category.assoc]; exact hθ
  have hRestrictPullback : CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict chartMap (A'.basicOpen basicSec))
      ((chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι ≫ (V₀.ι ≫ u)) ((A'.basicOpen basicSec).ι ≫ gg) G.emb :=
    (AlgebraicGeometry.isPullback_morphismRestrict chartMap (A'.basicOpen basicSec)).paste_vert hPresAux
  have hcomm : CategoryTheory.CommSq θ.hom
      ((H.emb ⁻¹ᵁ H.ambient2.basicOpen func).ι ≫ u)
      ((chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) := by
    constructor
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, hCompEq]
  have hiso : CategoryTheory.IsPullback θ.hom
      ((H.emb ⁻¹ᵁ H.ambient2.basicOpen func).ι ≫ u)
      ((chartMap ⁻¹ᵁ A'.basicOpen basicSec).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) :=
    CategoryTheory.IsPullback.of_horiz_isIso hcomm
  have hCompPullback : CategoryTheory.IsPullback
      (θ.hom ≫ AlgebraicGeometry.morphismRestrict chartMap (A'.basicOpen basicSec))
      ((H.emb ⁻¹ᵁ H.ambient2.basicOpen func).ι ≫ u)
      ((A'.basicOpen basicSec).ι ≫ gg) G.emb := by
    have h5 := hiso.paste_horiz hRestrictPullback
    rwa [Category.id_comp] at h5
  have hBasicAffine : AlgebraicGeometry.IsAffine (A'.basicOpen basicSec).toScheme :=
    (AlgebraicGeometry.isAffineOpen_top A').basicOpen basicSec
  refine ⟨{
    func := func
    mem_domain := hYMemPreimage
    ambient2 := (A'.basicOpen basicSec).toScheme
    ambientStructureMap := (A'.basicOpen basicSec).ι ≫ hCombo12Le
    fieldInst := hBasicAffine
    evalSmul := by infer_instance
    evalAdd := by infer_instance
    evalMul := by infer_instance
    basicMap := (A'.basicOpen basicSec).ι ≫ gg
    hBasicSmooth := by infer_instance
    comp_eq := by rw [Category.assoc, hgp]
    ambientEmb := θ.hom ≫ AlgebraicGeometry.morphismRestrict chartMap (A'.basicOpen basicSec)
    hClosedImm := by
      have : AlgebraicGeometry.IsClosedImmersion
          (AlgebraicGeometry.morphismRestrict chartMap (A'.basicOpen basicSec)) := by infer_instance
      infer_instance
    isPullback := hCompPullback
    threshold := N₀
    hThreshold8 := hNZero
    presentation := by
      intro N hN
      obtain ⟨σ, hSigmaSpec, hSigmaComp, hSigmaSpec12⟩ := hpres N hN
      have := hSigmaSpec
      refine ⟨basicOpenReciprocalEmbedding k (P.dim + N) σ basicSec ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} (P.dim + N) 1)
            (Spec (CommRingCat.of k))).hom, by infer_instance, ?_, ?_⟩
      · rw [Category.assoc, reindex_iso_hom_comp_field_projection]
        exact reciprocal_embedding_over_base k (P.dim + N) σ basicSec hCombo12Le hSigmaComp
      · exact basic_open_embedding_local_coordinates hSmooth31 k (P.dim + N)
          (P.degree7 + (N - r)) σ basicSec hSigmaSpec12 }⟩

end SchemeGeometry

end
