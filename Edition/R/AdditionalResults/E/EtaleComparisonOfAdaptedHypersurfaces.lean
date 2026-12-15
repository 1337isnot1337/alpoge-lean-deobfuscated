/- Reading edition
Uses penultimate product containment and normal crossings hypotheses to compare two
adapted hypersurfaces by étale maps agreeing on the penultimate subscheme, locally and
over the order locus.
-/

import Mathlib
import R.AdditionalResults.E.EtaleChartOverlapComparison
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.C.CommonChartsForAdaptedHypersurfaces
import R.AdditionalResults.G.GluingAffineEtaleComparisons
import R.AdditionalResults.J.JacobianChartOverlapCompatibility
import R.AdditionalResults.S.StalkIdealEqualitySpreadsLocally

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem comap_comp_eq_of_iterated_comap_eq {A B C : Scheme.{u}} (ι : A ⟶ B) (F G : B ⟶ C)
    (I J : C.IdealSheafData) (h : (I.comap F).comap ι = (J.comap G).comap ι) :
    I.comap (ι ≫ F) = J.comap (ι ≫ G) := by
  have hF : I.comap (ι ≫ F) = (I.comap F).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  have hG : J.comap (ι ≫ G) = (J.comap G).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hF, hG]
  exact h

private theorem comap_comp_open_inclusion {Y Z : Scheme.{u}} (J : Y.IdealSheafData)
    (U : Y.Opens) (g : Z ⟶ U.toScheme) : J.comap (g ≫ U.ι) = (restrictIdeal2 J U).comap g := by
  show J.comap (g ≫ U.ι) = (J.comap U.ι).comap g
  simp [Scheme.IdealSheafData.comap_comp]

private theorem exists_subscheme_comap_map2 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    ∃ θ : (I.comap f).subscheme ⟶ I.subscheme,
      θ ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  have h2 : Scheme.Hom.ker I.subschemeι ≤
      Scheme.Hom.ker ((I.comap f).subschemeι ≫ f) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_comap I f
  exact ⟨AlgebraicGeometry.IsClosedImmersion.lift I.subschemeι _ h2,
    AlgebraicGeometry.IsClosedImmersion.lift_fac I.subschemeι _ h2⟩

private theorem range_subset_preimage_inclusion {T W Z S : Scheme.{u}} (firstMap2 : T ⟶ W) (hG8 : W ⟶ Z)
    (θ : T ⟶ S) (σ : S ⟶ Z) (hθ : θ ≫ σ = firstMap2 ≫ hG8) (openU : Z.Opens)
    (hsub : Set.range ⇑hG8.base ⊆ (openU : Set ↥Z)) :
    Set.range ⇑θ.base ⊆ Set.range ⇑((σ ⁻¹ᵁ openU).ι).base := by
  rw [Scheme.Opens.range_ι]
  rintro z ⟨y, rfl⟩
  show σ.base (θ.base y) ∈ openU
  have hb : (θ ≫ σ).base y = (firstMap2 ≫ hG8).base y := by rw [hθ]
  have hb2 : σ.base (θ.base y) = hG8.base (firstMap2.base y) := hb
  rw [hb2]
  exact hsub ⟨firstMap2.base y, rfl⟩

private theorem comp_eq_of_factorization2 {T W Z S S' Q : Scheme.{u}}
    (firstMap2 : T ⟶ W) (hG8 : W ⟶ Z) (σ : S ⟶ Z) (j : S' ⟶ S) (θ : T ⟶ S) (δ : T ⟶ S')
    (F G : Z ⟶ Q) (hθ : θ ≫ σ = firstMap2 ≫ hG8) (hδ : δ ≫ j = θ)
    (heq : j ≫ σ ≫ F = j ≫ σ ≫ G) :
    firstMap2 ≫ hG8 ≫ F = firstMap2 ≫ hG8 ≫ G := by
  have h1 : firstMap2 ≫ hG8 ≫ F = δ ≫ j ≫ σ ≫ F := by
    rw [← Category.assoc firstMap2 hG8 F, ← hθ, ← hδ]
    simp only [Category.assoc]
  have h2 : firstMap2 ≫ hG8 ≫ G = δ ≫ j ≫ σ ≫ G := by
    rw [← Category.assoc firstMap2 hG8 G, ← hθ, ← hδ]
    simp only [Category.assoc]
  rw [h1, h2, heq]

theorem exists_local_etale_comparison (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : PenultimateProductContainment k p A μ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hBoundaryOne : IsSimpleNormalCrossings p (H₁ :: N)) (hBoundaryTwo : IsSimpleNormalCrossings p (H₂ :: N))
    (hadm₁ : IsAdaptedHypersurface k p A μ H₁)
    (hadm₂ : IsAdaptedHypersurface k p A μ H₂)
    (pt : P) (hPtMem4 : pt ∈ orderLocus A μ) :
    Nonempty (PointedAffineEtaleComparison k p A μ N H₁ H₂ pt) := by
  obtain ⟨V, hAffineOpen, hxMemChart, n, c₁, c₂, γ, j₀, hH₁, hH₂, hChartOne, hChartTwo, hgLeMOne, hgLeMTwo, hSelection, hComponents,
      _, hGammaNe4⟩ :=
    exists_common_adapted_charts A hμ N H₁ H₂ hBoundaryOne hBoundaryTwo hadm₁ hadm₂ pt hPtMem4
  have hLFT2 : LocallyOfFiniteType (overlapFst c₁ c₂ ≫ p) := inferInstance
  have hNoethW : IsLocallyNoetherian (chartOverlap c₁ c₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (f := overlapFst c₁ c₂ ≫ p)
  have hLocNoetherian : IsLocallyNoetherian
      ((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂)).subscheme := by
    have : LocallyOfFiniteType
        (((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂)).subschemeι ≫
          (overlapFst c₁ c₂ ≫ p)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (f := ((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂)).subschemeι ≫
        (overlapFst c₁ c₂ ≫ p))
  obtain ⟨hAgree, openU, hPtMem3, hLocalProperty, _, hProp1, hProp2_2, hProp3_2⟩ :=
    one_coord_overlap_compatibility k p A hμ hinv hAffineOpen c₁ c₂ j₀
      (fun i hi => (hSelection i hi).symm) pt hxMemChart
      ((is_adapted_coordinate_iff_coord_mem k p A μ hAffineOpen c₁ j₀).mp hChartOne)
      ((is_adapted_coordinate_iff_coord_mem k p A μ hAffineOpen c₂ j₀).mp hChartTwo)
      hgLeMOne hgLeMTwo (mem_penultimate_support_of_order_locus k p A hμ hPtMem4)
  obtain ⟨affineOverlap, hU2⟩ : ∃ affineOverlap : (chartOverlap c₁ c₂).affineOpens,
      overlapPointOver c₁ c₂ pt hxMemChart hAgree ∈ affineOverlap.1 := by
    have hx : overlapPointOver c₁ c₂ pt hxMemChart hAgree ∈
        (⨆ U : (chartOverlap c₁ c₂).affineOpens, (U : (chartOverlap c₁ c₂).Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top (chartOverlap c₁ c₂)]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U, hU⟩
  obtain ⟨g, hBasicLe, hBasicLe3⟩ :=
    affineOverlap.2.exists_basicOpen_le (⟨overlapPointOver c₁ c₂ pt hxMemChart hAgree, hPtMem3⟩ : openU) hU2
  have hBasicAffine : IsAffineOpen ((chartOverlap c₁ c₂).basicOpen g) :=
    ((chartOverlap c₁ c₂).affineBasicOpen g).2
  have hEtale1 : AlgebraicGeometry.Etale
      (((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapFst c₁ c₂) := inferInstance
  have hEtale2_2 : AlgebraicGeometry.Etale
      (((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapSnd c₁ c₂) := inferInstance
  have hSmooth1 : AlgebraicGeometry.Smooth
      (((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapFst c₁ c₂) := inferInstance
  have hLFTComp : LocallyOfFiniteType
      ((((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapFst c₁ c₂) ≫ p) := inferInstance
  have e1 : H₁.comap (overlapFst c₁ c₂)
      = (c₁.coordinateIdeal {j₀}).comap (Limits.pullback.fst c₁.map c₂.map) :=
    (comap_comp_open_inclusion H₁ V (Limits.pullback.fst c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.fst c₁.map c₂.map)) hH₁)
  have e2 : H₂.comap (overlapSnd c₁ c₂)
      = (c₂.coordinateIdeal {j₀}).comap (Limits.pullback.snd c₁.map c₂.map) :=
    (comap_comp_open_inclusion H₂ V (Limits.pullback.snd c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.snd c₁.map c₂.map)) hH₂)
  have hComapAgree : H₁.comap (overlapFst c₁ c₂) = H₂.comap (overlapSnd c₁ c₂) :=
    e1.trans (hProp2_2.trans e2.symm)
  refine ⟨{ W := ((chartOverlap c₁ c₂).basicOpen g).toScheme
          , f₁ := ((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapFst c₁ c₂
          , f₂ := ((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapSnd c₁ c₂
          , w := ⟨overlapPointOver c₁ c₂ pt hxMemChart hAgree, hBasicLe3⟩
          , instAffine := hBasicAffine
          , etale1 := hEtale1
          , etale2_2 := hEtale2_2
          , lftComp := hLFTComp
          , base1 := ?_
          , base2_2 := ?_
          , comapA := ?_
          , comapH := ?_
          , comapN := ?_
          , comp_p := ?_
          , subschemeComm := ?_ }⟩
  · exact overlap_fst_point_eq c₁ c₂ pt hxMemChart hAgree
  · exact overlap_snd_point_eq c₁ c₂ pt hxMemChart hAgree
  · refine comap_comp_eq_of_iterated_comap_eq ((chartOverlap c₁ c₂).basicOpen g).ι (overlapFst c₁ c₂)
      (overlapSnd c₁ c₂) A A ?_
    exact restrict_eq_of_stalk_eq _ _ ((chartOverlap c₁ c₂).basicOpen g)
      (fun y hy => hLocalProperty y (hBasicLe hy))
  · refine comap_comp_eq_of_iterated_comap_eq ((chartOverlap c₁ c₂).basicOpen g).ι (overlapFst c₁ c₂)
      (overlapSnd c₁ c₂) H₁ H₂ ?_
    exact congrArg (fun J : (chartOverlap c₁ c₂).IdealSheafData =>
      J.comap ((chartOverlap c₁ c₂).basicOpen g).ι) hComapAgree
  · intro J hJMem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hJMem
    have key : (N[i]'hi).comap (overlapFst c₁ c₂) = (N[i]'hi).comap (overlapSnd c₁ c₂) := by
      obtain ⟨hnone, hsome⟩ := hComponents i hi
      have hComapFst : (N[i]'hi).comap (overlapFst c₁ c₂)
          = (restrictIdeal2 (N[i]'hi) V).comap (Limits.pullback.fst c₁.map c₂.map) :=
        comap_comp_open_inclusion _ V _
      have hComapSnd : (N[i]'hi).comap (overlapSnd c₁ c₂)
          = (restrictIdeal2 (N[i]'hi) V).comap (Limits.pullback.snd c₁.map c₂.map) :=
        comap_comp_open_inclusion _ V _
      rw [hComapFst, hComapSnd]
      cases hγ : γ i with
      | none =>
        rw [hnone hγ, Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]
      | some pivotIndex4 =>
        have hIndexNe : pivotIndex4 ≠ j₀ := by
          intro h
          exact hGammaNe4 i (by rw [hγ, h])
        have hNotMemSingleton : j₀ ∉ ({pivotIndex4} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact fun h => hIndexNe h.symm
        rw [hsome pivotIndex4 hγ, coordinate_ideal_comap_eq c₁ c₂ {pivotIndex4}, hProp3_2 {pivotIndex4} hNotMemSingleton]
    refine comap_comp_eq_of_iterated_comap_eq ((chartOverlap c₁ c₂).basicOpen g).ι (overlapFst c₁ c₂)
      (overlapSnd c₁ c₂) (N[i]'hi) (N[i]'hi) ?_
    exact congrArg (fun J : (chartOverlap c₁ c₂).IdealSheafData =>
      J.comap ((chartOverlap c₁ c₂).basicOpen g).ι) key
  · have hcs := overlap_proj_compatible c₁ c₂
    simp only [Category.assoc] at hcs ⊢
    rw [hcs]
  · have hPenultEq : penultimateIdeal k
          ((((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapFst c₁ c₂) ≫ p)
          (A.comap (((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapFst c₁ c₂)) μ
        = ((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂)).comap
            ((chartOverlap c₁ c₂).basicOpen g).ι := by
      simp only [penultimateIdeal_eq_iterate]
      rw [iterated_deriv_ideal_sheaf_smooth_comap k p
        (((chartOverlap c₁ c₂).basicOpen g).ι ≫ overlapFst c₁ c₂) (μ - 1) A]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hPenultEq]
    obtain ⟨θ, hθ⟩ :=
      exists_subscheme_comap_map2 ((chartOverlap c₁ c₂).basicOpen g).ι
        ((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂))
    have hsub : Set.range ⇑(((chartOverlap c₁ c₂).basicOpen g).ι).base ⊆
        (openU : Set ↥(chartOverlap c₁ c₂)) := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      exact hBasicLe hz
    have hrange := range_subset_preimage_inclusion
      ((((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂)).comap
        ((chartOverlap c₁ c₂).basicOpen g).ι).subschemeι)
      ((chartOverlap c₁ c₂).basicOpen g).ι θ
      (((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂)).subschemeι) hθ openU hsub
    exact comp_eq_of_factorization2 _ _ _
      ((((penultimateIdeal k p A μ).comap (overlapFst c₁ c₂)).subschemeι ⁻¹ᵁ openU).ι)
      θ (IsOpenImmersion.lift _ θ hrange) (overlapFst c₁ c₂) (overlapSnd c₁ c₂)
      hθ (IsOpenImmersion.lift_fac _ θ hrange) hProp1

theorem exists_etale_comparison_of_adapted (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : PenultimateProductContainment k p A μ)
    (hOrdLeMu : ∀ x : P, orderAt A x ≤ (μ : ℕ∞))
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hBoundaryOne : IsSimpleNormalCrossings p (H₁ :: N)) (hBoundaryTwo : IsSimpleNormalCrossings p (H₂ :: N))
    (hadm₁ : IsAdaptedHypersurface k p A μ H₁)
    (hadm₂ : IsAdaptedHypersurface k p A μ H₂) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (hLocallyFiniteType6 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      orderLocus A μ ⊆ Set.range ⇑g₁.base ∧
      orderLocus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@penultimateIdeal k _ _ V (g₁ ≫ p) hLocallyFiniteType6 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@penultimateIdeal k _ _ V (g₁ ≫ p) hLocallyFiniteType6 (A.comap g₁) μ).subschemeι ≫ g₂ :=
  etale_comparison_of_pointwise k p A μ N H₁ H₂
    (fun pt hPtMem4 =>
      exists_local_etale_comparison k p A hμ hinv N H₁ H₂ hBoundaryOne hBoundaryTwo hadm₁ hadm₂ pt hPtMem4)

end SchemeGeometry
