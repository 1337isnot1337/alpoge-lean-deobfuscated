/- Reading edition
Constructs two charts on a common affine neighborhood of an order locus point,
representing adapted hypersurfaces at the same coordinate index while respecting the
boundary.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.J.JacobianChartChangesAndPartialDerivatives
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.B.BoundaryChartsOnNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsCenterExtension
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

section Compare

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

private theorem presheaf_map_eq (X : Scheme.{u}) {A B : (X.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B) :
    X.presheaf.map g₁ = X.presheaf.map g₂ :=
  congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private theorem topIso_appTop_homOfLE {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (w : Γ(U.toScheme, ⊤)) :
    V.topIso.hom.hom ((X.homOfLE h).appTop.hom w)
      = (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom w) := by
  have key : (X.homOfLE h).appTop ≫ V.topIso.hom
      = U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
    simp
    exact Eq.trans (X.presheaf.map_comp _ _).symm
      (Eq.trans (presheaf_map_eq X _ _) (X.presheaf.map_comp _ _))
  have h2 := congrArg (fun f : Γ(U.toScheme, ⊤) ⟶ Γ(X, V) => CommRingCat.Hom.hom f w) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem restrict_mem_ideal_on_affine (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : y ∈ D.ideal ⟨U, hU⟩) :
    (X.presheaf.map (homOfLE h).op).hom y ∈ D.ideal ⟨V, hV⟩ := by
  have hcomap : D.ideal ⟨U, hU⟩
      ≤ (D.ideal ⟨V, hV⟩).comap (X.presheaf.map (homOfLE h).op).hom :=
    D.ideal_le_comap_ideal h
  exact hcomap hy

private theorem ideal_le_on_smaller_affine_open (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D E : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hDE : D.ideal ⟨U, hU⟩ ≤ E.ideal ⟨U, hU⟩) : D.ideal ⟨V, hV⟩ ≤ E.ideal ⟨V, hV⟩ := by
  let _ : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  have : IsNoetherianRing Γ(X, U) :=
    is_noetherian_ring_affine_sections k p ⟨U, hU⟩ (algebraMap_sectionAlgebra k p U)
  obtain ⟨s, hs⟩ : (D.ideal ⟨U, hU⟩).FG := IsNoetherian.noetherian _
  have hs' : Ideal.span (↑s : Set Γ(X, U)) = D.ideal ⟨U, hU⟩ := hs
  have hIdealSpan : D.ideal ⟨V, hV⟩
      = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' (↑s : Set Γ(X, U))) :=
    ideal_restrict_eq_span_image D hU hV h (↑s : Set Γ(X, U)) hs'.symm
  rw [hIdealSpan, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have hyMem : y ∈ D.ideal ⟨U, hU⟩ := by
    rw [← hs']
    exact Ideal.subset_span hy
  exact restrict_mem_ideal_on_affine k p E hU hV h (hDE hyMem)

private theorem coordinate_ideal_eq_of_coord_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c c' : EtaleCoordinateChart p V n) (j : Fin n) (hCoordEq31 : c'.coord2 j = c.coord2 j)
    (D : X.IdealSheafData) (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) :
    restrictIdeal2 D V = c'.coordinateIdeal {j} := by
  have h1 : D.ideal ⟨V, hV⟩
      = Ideal.span (c.coord2 '' ((({j} : Finset (Fin n))) : Set (Fin n))) :=
    c.ideal_eq_span_coords hV D {j} hD
  refine restrict_ideal_eq_of_span_coordinates hV c' D {j} ?_
  rw [h1, Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hCoordEq31]

theorem exists_common_adapted_charts (A : X.IdealSheafData) {μ : ℕ}
    (hμ : 1 ≤ μ) (N : List X.IdealSheafData) (H₁ H₂ : X.IdealSheafData)
    (hBoundaryOne : IsSimpleNormalCrossings p (H₁ :: N)) (hBoundaryTwo : IsSimpleNormalCrossings p (H₂ :: N))
    (hadm₁ : IsAdaptedHypersurface k p A μ H₁)
    (hadm₂ : IsAdaptedHypersurface k p A μ H₂)
    (x : X) (hx : x ∈ orderLocus A μ) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hxV : x ∈ V) (n : ℕ) (c₁ : EtaleCoordinateChart p V n)
      (c₂ : EtaleCoordinateChart p V n) (γ : ℕ → Option (Fin n)) (j₀ : Fin n),
      restrictIdeal2 H₁ V = c₁.coordinateIdeal {j₀} ∧
      restrictIdeal2 H₂ V = c₂.coordinateIdeal {j₀} ∧
      IsAdaptedCoordinate k p A μ c₁ j₀ ∧
      IsAdaptedCoordinate k p A μ c₂ j₀ ∧
      (X.presheaf.germ V x hxV).hom (c₁.coord2 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (X.presheaf.germ V x hxV).hom (c₂.coord2 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (∀ j : Fin n, j ≠ j₀ → c₂.coord2 j = c₁.coord2 j) ∧
      (∀ i : ℕ, ∀ hi : i < N.length,
        (γ i = none → restrictIdeal2 (N[i]'hi) V = ⊤) ∧
          ∀ j : Fin n, γ i = some j → restrictIdeal2 (N[i]'hi) V = c₁.coordinateIdeal {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        γ i = some j → γ i' = some j → i = i') ∧
      (∀ i : ℕ, γ i ≠ some j₀) := by
  classical
  have hxSupp1 : x ∈ H₁.support := hadm₁.order_locus_subset_support hμ hx
  have hxSupp2 : x ∈ H₂.support := hadm₂.order_locus_subset_support hμ hx
  obtain ⟨U₁, hU₁, hxMemU, hLocal1⟩ := (is_adapted_hypersurface_iff k p A μ H₁).mp hadm₁ x
  obtain ⟨n₁, d₁, i₁, hMem1, hChartIdeal⟩ :
      ∃ (n : ℕ) (c : EtaleCoordinateChart p U₁ n) (j : Fin n),
        restrictIdeal2 H₁ U₁ = c.coordinateIdeal {j} ∧ IsAdaptedCoordinate k p A μ c j := by
    rcases hLocal1 with ⟨hdisj, -⟩ | hc
    · exact absurd hxMemU (Set.disjoint_left.mp hdisj hx)
    · exact hc
  obtain ⟨U₂, hU₂, hxMemU2, hLocal2_2⟩ := (is_adapted_hypersurface_iff k p A μ H₂).mp hadm₂ x
  obtain ⟨n₂, d₂, i₂, hMem2_2, hChartIdeal2⟩ :
      ∃ (n : ℕ) (c : EtaleCoordinateChart p U₂ n) (j : Fin n),
        restrictIdeal2 H₂ U₂ = c.coordinateIdeal {j} ∧ IsAdaptedCoordinate k p A μ c j := by
    rcases hLocal2_2 with ⟨hdisj, -⟩ | hc
    · exact absurd hxMemU2 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  have hM₁ : H₁.ideal ⟨U₁, hU₁⟩ ≤ (penultimateIdeal k p A μ).ideal ⟨U₁, hU₁⟩ := by
    have h1 : H₁.ideal ⟨U₁, hU₁⟩
        = Ideal.span (d₁.coord2 '' ((({i₁} : Finset (Fin n₁))) : Set (Fin n₁))) :=
      d₁.ideal_eq_span_coords hU₁ H₁ {i₁} hMem1
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (is_adapted_coordinate_iff_coord_mem k p A μ hU₁ d₁ i₁).mp hChartIdeal
  have hM₂ : H₂.ideal ⟨U₂, hU₂⟩ ≤ (penultimateIdeal k p A μ).ideal ⟨U₂, hU₂⟩ := by
    have h1 : H₂.ideal ⟨U₂, hU₂⟩
        = Ideal.span (d₂.coord2 '' ((({i₂} : Finset (Fin n₂))) : Set (Fin n₂))) :=
      d₂.ideal_eq_span_coords hU₂ H₂ {i₂} hMem2_2
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (is_adapted_coordinate_iff_coord_mem k p A μ hU₂ d₂ i₂).mp hChartIdeal2
  have hAdm1 := (simple_normal_crossings_iff p (H₁ :: N)).mp hBoundaryOne
  have hAdm2_2 := (simple_normal_crossings_iff p (H₂ :: N)).mp hBoundaryTwo
  have hAdmTwo : isEffectiveCartierIdeal H₂ :=
    ((smooth_effective_cartier_divisor_iff p H₂).mp (hAdm2_2.1 H₂ (by simp))).1
  obtain ⟨⟨W₂, hW₂⟩, f₂, hxW2_2, -, hSpecW2⟩ := hAdmTwo x
  obtain ⟨W, hxW, m₀, c₀, a, hainj, hRestrictCoord, hModelProp⟩ := (hAdm1.2 x).exists_adapted_coordinates
  obtain ⟨V₀, hAffV0, hxV3, hV0Le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  have hVAffine2 : IsAffineOpen V₀ := hAffV0
  have hCoordDescr : ∀ i : ℕ, ∀ hi : i < (H₁ :: N).length,
      (a i = none → restrictIdeal2 ((H₁ :: N)[i]'hi) V₀ = ⊤) ∧
        ∀ j : Fin m₀, a i = some j →
          restrictIdeal2 ((H₁ :: N)[i]'hi) V₀ = (c₀.restrict2 hV0Le).coordinateIdeal {j} := by
    intro i hi
    refine ⟨fun hn => restrict_ideal_top_of_le _ hV0Le (hRestrictCoord i hi hn), ?_⟩
    intro j hj
    exact restrict_coordinate_ideal_of_le hV0Le c₀ _ {j} (hModelProp i hi j hj)
  have hInjCond : ∀ i i' : ℕ, i < (H₁ :: N).length → i' < (H₁ :: N).length →
      ∀ j : Fin m₀, a i = some j → a i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    exact hainj i hi i' hi' j h1 h2
  obtain ⟨U', hU', hxMemOpen, n', c', a', hBoundaryRel, hInjective, hBaseChangeAux⟩ :=
    exists_chart_with_vanishing_coords (H₁ :: N) x V₀ hVAffine2 hxV3 (c₀.restrict2 hV0Le) a hCoordDescr hInjCond
  have hLenPos : 0 < (H₁ :: N).length := by simp
  obtain ⟨j₀, hFirstSome⟩ : ∃ t : Fin n', a' 0 = some t := by
    cases h0 : a' 0 with
    | none =>
      exfalso
      have htop := (hBoundaryRel 0 hLenPos).1 h0
      simp only [List.getElem_cons_zero] at htop
      exact not_mem_support_of_restrict_top2 H₁ U' htop x hxMemOpen hxSupp1
    | some t => exact ⟨t, rfl⟩
  have hIdealH1 : restrictIdeal2 H₁ U' = c'.coordinateIdeal {j₀} := by
    have h1 := (hBoundaryRel 0 hLenPos).2 j₀ hFirstSome
    simpa only [List.getElem_cons_zero] using h1
  obtain ⟨γ, hGammaSpec, hGammaSpec7⟩ :
      ∃ γ : ℕ → Option (Fin n'),
        (∀ i : ℕ, i < N.length → γ i = a' (i + 1)) ∧
        (∀ i : ℕ, ¬ i < N.length → γ i = none) :=
    ⟨fun i => if i < N.length then a' (i + 1) else none, fun i hi => if_pos hi,
      fun i hi => if_neg hi⟩
  have hGammaInj : stepIndicesInjective γ N.length := by
    intro i i' hi hi' j hj hj'
    rw [hGammaSpec i hi] at hj
    rw [hGammaSpec i' hi'] at hj'
    have h1 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h2 : i' + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h3 := hInjective (i + 1) (i' + 1) h1 h2 j hj hj'
    omega
  have hGammaNe2 : ∀ i : ℕ, γ i ≠ some j₀ := by
    intro i hcon
    by_cases hi : i < N.length
    · rw [hGammaSpec i hi] at hcon
      have h1 : i + 1 < (H₁ :: N).length := by
        simp only [List.length_cons]
        omega
      have h3 := hInjective (i + 1) 0 h1 hLenPos j₀ hcon hFirstSome
      omega
    · rw [hGammaSpec7 i hi] at hcon
      exact Option.some_ne_none j₀ hcon.symm
  have hCompat17 : boundaryMatchesChart c' γ N := by
    intro i hi
    have hSuccLt2 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have hGetSucc : (H₁ :: N)[i + 1]'hSuccLt2 = N[i]'hi := by simp
    refine ⟨?_, ?_⟩
    · intro hnone
      have ha' : a' (i + 1) = none := by
        rw [← hGammaSpec i hi]
        exact hnone
      have htop := (hBoundaryRel (i + 1) hSuccLt2).1 ha'
      rw [hGetSucc] at htop
      exact htop
    · intro j hj
      have ha' : a' (i + 1) = some j := by
        rw [← hGammaSpec i hi]
        exact hj
      have h2 := (hBoundaryRel (i + 1) hSuccLt2).2 j ha'
      rw [hGetSucc] at h2
      exact h2
  have hCoordIdeal : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n',
      γ i = some j → x ∈ (N[i]'hi).support := by
    intro i hi j hj
    have hSuccLt2 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have ha' : a' (i + 1) = some j := by
      rw [← hGammaSpec i hi]
      exact hj
    have h2 := (hCompat17 i hi).2 j hj
    have hIdealSpan2 : (N[i]'hi).ideal ⟨U', hU'⟩ = Ideal.span {c'.coord2 j} := by
      have h3 := c'.ideal_eq_span_coords hU' (N[i]'hi) {j} h2
      rwa [Finset.coe_singleton, Set.image_singleton] at h3
    refine mem_support_of_ideal_le_prime (N[i]'hi) hU' hxMemOpen ?_
    rw [hIdealSpan2, Ideal.span_le, Set.singleton_subset_iff]
    exact hBaseChangeAux (i + 1) hSuccLt2 j ha'
  obtain ⟨V, hVAffine, hxV, hDeltaV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U' ⊓ U₁ ⊓ U₂ ⊓ W₂ from ⟨⟨⟨hxMemOpen, hxMemU⟩, hxMemU2⟩, hxW2_2⟩)
  have hV : IsAffineOpen V := hVAffine
  have hVU' : V ≤ U' := le_trans hDeltaV (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
  have hVLeUOne : V ≤ U₁ := le_trans hDeltaV (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have hVLeUTwo : V ≤ U₂ := le_trans hDeltaV (le_trans inf_le_left inf_le_right)
  have hVW2 : V ≤ W₂ := le_trans hDeltaV inf_le_right
  have hIdealH1V : restrictIdeal2 H₁ V = (c'.restrict2 hVU').coordinateIdeal {j₀} :=
    restrict_coordinate_ideal_of_le hVU' c' H₁ {j₀} hIdealH1
  have hRestrictCond : boundaryMatchesChart (c'.restrict2 hVU') γ N := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hnone
      exact restrict_ideal_top_of_le (N[i]'hi) hVU' ((hCompat17 i hi).1 hnone)
    · intro j hj
      exact restrict_coordinate_ideal_of_le hVU' c' (N[i]'hi) {j} ((hCompat17 i hi).2 j hj)
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V), H₂.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    refine ⟨(X.presheaf.map (homOfLE hVW2).op).hom f₂, ?_⟩
    have h2 := ideal_restrict_eq_span_image H₂ hW₂ hV hVW2 ({f₂} : Set Γ(X, W₂)) hSpecW2
    rwa [Set.image_singleton] at h2
  obtain ⟨hIntDim, hIntDimSpec, hNotMemPrime⟩ :=
    normal_crossings_generator_at hV (c'.restrict2 hVU') hxV N γ
      H₂ g hRestrictCond hGammaInj (hAdm2_2.2 x) hg hxSupp2 hCoordIdeal
  have hEvalNotMem :
      chartPartial hV (c'.restrict2 hVU') hIntDim g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := hNotMemPrime
  obtain ⟨c'', hRestrictEq9, hCoordEq12, hpd⟩ : ∃ c'' : EtaleCoordinateChart p V n',
      c''.coord2 j₀ = (c'.restrict2 hVU').coord2 j₀ ∧
      (∀ j : Fin n', (∃ i : ℕ, i < N.length ∧ γ i = some j) →
        c''.coord2 j = (c'.restrict2 hVU').coord2 j) ∧
      chartPartial hV c'' j₀ g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    by_cases h0 : chartPartial hV (c'.restrict2 hVU') j₀ g ∈
        (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    · have hNeIndex : j₀ ≠ hIntDim := by
        intro hh
        rw [hh] at h0
        exact hEvalNotMem h0
      obtain ⟨c'', -, hCoordDeriv, hderiv, -⟩ :=
        exists_shear_with_partial_formulas hV (c'.restrict2 hVU') j₀ hIntDim hNeIndex (1 : k)
      refine ⟨c'', hCoordDeriv j₀ hNeIndex, ?_, ?_⟩
      · rintro j ⟨i, hi, hGammaEq⟩
        refine hCoordDeriv j ?_
        intro hEq
        exact hIntDimSpec i hi (by rw [hGammaEq, hEq])
      · rw [hderiv g, map_one, one_mul]
        intro hmem
        apply hEvalNotMem
        have heq : chartPartial hV (c'.restrict2 hVU') hIntDim g
            = chartPartial hV (c'.restrict2 hVU') j₀ g
              - (chartPartial hV (c'.restrict2 hVU') j₀ g
                 - chartPartial hV (c'.restrict2 hVU') hIntDim g) := by ring
        rw [heq]
        exact Submodule.sub_mem _ h0 hmem
    · exact ⟨c'.restrict2 hVU', rfl, fun j _ => rfl, h0⟩
  have hIdealC2 : restrictIdeal2 H₁ V = c''.coordinateIdeal {j₀} :=
    coordinate_ideal_eq_of_coord_eq hV (c'.restrict2 hVU') c'' j₀ hRestrictEq9 H₁ hIdealH1V
  have hCompat2_2 : boundaryMatchesChart c'' γ N := by
    intro i hi
    refine ⟨(hRestrictCond i hi).1, ?_⟩
    intro j hj
    exact coordinate_ideal_eq_of_coord_eq hV (c'.restrict2 hVU') c'' j
      (hCoordEq12 j ⟨i, hi, hj⟩) (N[i]'hi) ((hRestrictCond i hi).2 j hj)
  obtain ⟨V', hV', hVSub, hxMemV, c₂, hcAgree, hChartVp⟩ :=
    jacobian_chart_replace_coord_at hV c'' hxV j₀ g hpd
  have hIdealH1Vp : restrictIdeal2 H₁ V' = (c''.restrict2 hVSub).coordinateIdeal {j₀} :=
    restrict_coordinate_ideal_of_le hVSub c'' H₁ {j₀} hIdealC2
  have hIdeal1Span : H₁.ideal ⟨V', hV'⟩ = Ideal.span {(c''.restrict2 hVSub).coord2 j₀} := by
    have h1 := (c''.restrict2 hVSub).ideal_eq_span_coords hV' H₁ {j₀} hIdealH1Vp
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have hHTwoIdeal : H₂.ideal ⟨V', hV'⟩ = Ideal.span {c₂.coord2 j₀} := by
    have h2 := ideal_restrict_eq_span_image H₂ hV hV' hVSub ({g} : Set Γ(X, V)) hg
    rw [Set.image_singleton] at h2
    rw [h2, hcAgree]
  have hIdealH2Vp : restrictIdeal2 H₂ V' = c₂.coordinateIdeal {j₀} := by
    refine restrict_ideal_eq_of_span_coordinates hV' c₂ H₂ {j₀} ?_
    rw [hHTwoIdeal, Finset.coe_singleton, Set.image_singleton]
  have hGood1 : IsAdaptedCoordinate k p A μ (c''.restrict2 hVSub) j₀ := by
    rw [is_adapted_coordinate_iff_coord_mem k p A μ hV' (c''.restrict2 hVSub) j₀]
    have h1 : H₁.ideal ⟨V', hV'⟩ ≤ (penultimateIdeal k p A μ).ideal ⟨V', hV'⟩ :=
      ideal_le_on_smaller_affine_open k p H₁ (penultimateIdeal k p A μ) hU₁ hV'
        (le_trans hVSub hVLeUOne) hM₁
    refine h1 ?_
    rw [hIdeal1Span]
    exact Ideal.mem_span_singleton_self _
  have hGood2_2 : IsAdaptedCoordinate k p A μ c₂ j₀ := by
    rw [is_adapted_coordinate_iff_coord_mem k p A μ hV' c₂ j₀]
    have h1 : H₂.ideal ⟨V', hV'⟩ ≤ (penultimateIdeal k p A μ).ideal ⟨V', hV'⟩ :=
      ideal_le_on_smaller_affine_open k p H₂ (penultimateIdeal k p A μ) hU₂ hV'
        (le_trans hVSub hVLeUTwo) hM₂
    refine h1 ?_
    rw [hHTwoIdeal]
    exact Ideal.mem_span_singleton_self _
  have hGerm1 : (X.presheaf.germ V' x hxMemV).hom ((c''.restrict2 hVSub).coord2 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : (c''.restrict2 hVSub).coord2 j₀ ∈ H₁.ideal ⟨V', hV'⟩ := by
      rw [hIdeal1Span]
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_mem_stalk_ideal H₁ x ⟨V', hV'⟩ hxMemV hmem
    exact (mem_support_iff_stalk_le_maximal H₁ x).mp hxSupp1 h2
  have hGerm2_2 : (X.presheaf.germ V' x hxMemV).hom (c₂.coord2 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : c₂.coord2 j₀ ∈ H₂.ideal ⟨V', hV'⟩ := by
      rw [hHTwoIdeal]
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_mem_stalk_ideal H₂ x ⟨V', hV'⟩ hxMemV hmem
    exact (mem_support_iff_stalk_le_maximal H₂ x).mp hxSupp2 h2
  have hCoordAgree : ∀ j : Fin n', j ≠ j₀ → c₂.coord2 j = (c''.restrict2 hVSub).coord2 j := by
    intro j hj
    rw [hChartVp j hj, EtaleCoordinateChart.restrict_coord c'' hVSub j]
  have hListV : ∀ i : ℕ, ∀ hi : i < N.length,
      (γ i = none → restrictIdeal2 (N[i]'hi) V' = ⊤) ∧
        ∀ j : Fin n', γ i = some j →
          restrictIdeal2 (N[i]'hi) V' = (c''.restrict2 hVSub).coordinateIdeal {j} := by
    intro i hi
    refine ⟨fun hn => restrict_ideal_top_of_le (N[i]'hi) hVSub ((hCompat2_2 i hi).1 hn), ?_⟩
    intro j hj
    exact restrict_coordinate_ideal_of_le hVSub c'' (N[i]'hi) {j} ((hCompat2_2 i hi).2 j hj)
  exact ⟨V', hV', hxMemV, n', c''.restrict2 hVSub, c₂, γ, j₀, hIdealH1Vp, hIdealH2Vp, hGood1, hGood2_2,
    hGerm1, hGerm2_2, hCoordAgree, hListV, hGammaInj, hGammaNe2⟩

end Compare

end SchemeGeometry
