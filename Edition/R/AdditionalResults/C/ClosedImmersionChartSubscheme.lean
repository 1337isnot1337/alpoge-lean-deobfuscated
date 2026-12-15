/- Reading edition
Studies the subscheme cut out by a coordinate cover ideal in a closed immersion chart,
proving it is smooth, affine, of smaller dimension, and that relevant ideals contain no
irreducible component.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.SmoothClosedSubschemeOrderAndDimension
import R.AdditionalResults.C.ClosedImmersionCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverGeometryAndIdeals
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private def restrictChartToTop {Y : Scheme.{u}} {k : Type u} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {V : Y.Opens} {m : ℕ} (c : EtaleCoordinateChart q V m)
    (hEtale9 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map)) :
    EtaleCoordinateChart (V.ι ≫ q) (⊤ : V.toScheme.Opens) m where
  map := (⊤ : V.toScheme.Opens).ι ≫ c.map
  map_comp2 := by rw [Category.assoc, c.map_comp2]
  etale2 := hEtale9

private theorem restrictIdeal_top_coordinateIdeal {Y : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ Spec (CommRingCat.of k)} {V : Y.Opens} {m : ℕ} (c : EtaleCoordinateChart q V m)
    (hEtale9 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map))
    (S : Finset (Fin m)) :
    restrictIdeal2 (c.coordinateIdeal S) (⊤ : V.toScheme.Opens) = (restrictChartToTop c hEtale9).coordinateIdeal S := by
  simp only [restrict_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem false_of_coordinate_ideal_everywhere {Z : Scheme.{u}} {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (hDataZ : IsAffineOpen (⊤ : Z.Opens)) {m : ℕ}
    (c : EtaleCoordinateChart p (⊤ : Z.Opens) m) (j : Fin m) (D : Z.IdealSheafData)
    (hD : restrictIdeal2 D (⊤ : Z.Opens) = c.coordinateIdeal {j})
    (hsupp : ∀ y : ↥Z, y ∈ D.support) (y₀ : ↥Z) : False := by
  have hnzd := coord_mem_non_zero_divisors hDataZ c j
  have hno : ∀ y : ↥Z, y ∉ Z.basicOpen (c.coord2 j) := by
    intro y hy
    have hu := (Z.mem_basicOpen (c.coord2 j) y trivial).mp hy
    have h1 : stalkIdeal D y ≠ ⊤ := (mem_support_iff_stalk_ne_top D y).mp (hsupp y)
    apply h1
    rw [stalk_eq_span_coord_germ p hDataZ c j D hD y trivial, Ideal.span_singleton_eq_top]
    exact hu
  have hnil : IsNilpotent (c.coord2 j) := by
    rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hDataZ.isCompact]
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd hy (hno y)
  obtain ⟨n, hn⟩ := hnil
  have hOneEqZero : (1 : ↑(Z.presheaf.obj (Opposite.op (⊤ : Z.Opens)))) = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hnzd n)).2 1 (by rw [one_mul, hn])
  have h1 : stalkIdeal D y₀ ≠ ⊤ := (mem_support_iff_stalk_ne_top D y₀).mp (hsupp y₀)
  apply h1
  rw [stalk_eq_span_coord_germ p hDataZ c j D hD y₀ trivial, Ideal.eq_top_iff_one]
  have hStalkOneEqZero : (1 : ↑(Z.presheaf.stalk y₀)) = 0 := by
    have h := congrArg (CommRingCat.Hom.hom (Z.presheaf.germ (⊤ : Z.Opens) y₀ trivial)) hOneEqZero
    simp at h
  rw [hStalkOneEqZero]
  exact Submodule.zero_mem _

theorem no_component_of_local_coordinate_ideals {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (K : Y.IdealSheafData)
    (hfin : (irreducibleComponents ↥Y).Finite)
    (hloc : ∀ y : ↥Y, y ∈ K.support → ∃ (U : Y.Opens) (_ : y ∈ U) (m : ℕ)
      (ch : EtaleCoordinateChart q U m) (S : Finset (Fin m)),
      S.Nonempty ∧ restrictIdeal2 K U = ch.coordinateIdeal S) :
    SupportContainsNoComponent K := by
  rw [support_contains_no_component_iff]
  intro T hT hSubSupport2
  have hTIrred : IsIrreducible T := hT.1
  have hFinite : (irreducibleComponents ↥Y \ {T}).Finite := hfin.subset Set.sdiff_subset
  have hOtherComponentsClosed : IsClosed (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion hFinite
      (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
  have hMemT : ∀ z : ↥Y, z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) → z ∈ T := by
    intro z hz
    by_cases hIndexEq22 : irreducibleComponent z = T
    · rw [← hIndexEq22]
      exact mem_irreducibleComponent
    · exact (hz (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z,
          fun hmem => hIndexEq22 (Set.mem_singleton_iff.mp hmem)⟩,
        mem_irreducibleComponent⟩)).elim
  obtain ⟨x, hxT, hxNotUnion⟩ :
      ∃ x : ↥Y, x ∈ T ∧ x ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    by_contra hcon
    push Not at hcon
    have hsub : T ⊆ ⋃₀ ((hFinite.toFinset : Finset (Set ↥Y)) : Set (Set ↥Y)) := by
      intro t ht
      rw [Set.Finite.coe_toFinset]
      exact hcon t ht
    obtain ⟨C, hCMem, hTSubC⟩ := isIrreducible_iff_sUnion_isClosed.mp hTIrred hFinite.toFinset
      (fun C hC => isClosed_of_mem_irreducibleComponents C (hFinite.mem_toFinset.mp hC).1) hsub
    have hC := hFinite.mem_toFinset.mp hCMem
    exact hC.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hT.2 hC.1.1 hTSubC) hTSubC))
  obtain ⟨U, hxU, m, ch, S, hLocalProp, hKU⟩ := hloc x (hSubSupport2 hxT)
  obtain ⟨j, hjSpec⟩ := hLocalProp
  have hOpenDiff : IsOpen ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) :=
    U.isOpen.inter hOtherComponentsClosed.isOpen_compl
  obtain ⟨V, hVAffine, hxV, hVSub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨(U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ, hOpenDiff⟩ : Y.Opens) from
      ⟨hxU, hxNotUnion⟩)
  have hVSubDiff : (V : Set ↥Y) ⊆ ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) := hVSub
  have hVU : V ≤ U := fun z hz => (hVSubDiff hz).1
  have hVAvoid : ∀ z : ↥Y, z ∈ V → z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) :=
    fun z hz => (hVSubDiff hz).2
  have hKV : restrictIdeal2 K V = (ch.restrict2 hVU).coordinateIdeal S :=
    restrict_coordinate_ideal_of_le hVU ch K S hKU
  have : IsAffine V.toScheme := hVAffine
  have hTopAffine : IsAffineOpen (⊤ : V.toScheme.Opens) := isAffineOpen_top V.toScheme
  have hEtale9 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ (ch.restrict2 hVU).map) := by
    have : AlgebraicGeometry.Etale (ch.restrict2 hVU).map := (ch.restrict2 hVU).etale2
    infer_instance
  have hImageMemV : ∀ y : ↥V.toScheme, (V.ι).base y ∈ V := by
    intro y
    have h : ((V.ι).base y) ∈ (V : Set ↥Y) := by
      rw [← Scheme.Opens.range_ι V]
      exact ⟨y, rfl⟩
    exact h
  have hsupp : ∀ y : ↥V.toScheme,
      y ∈ ((ch.restrict2 hVU).coordinateIdeal ({j} : Finset (Fin m))).support := by
    intro y
    have hyV : (V.ι).base y ∈ V := hImageMemV y
    have hyT : (V.ι).base y ∈ T := hMemT _ (hVAvoid _ hyV)
    have hmem : (V.ι).base y ∈ (K.support : Set ↥Y) := hSubSupport2 hyT
    have h2 : y ∈ ((K.comap V.ι).support : Set ↥V.toScheme) := by
      rw [support_comap_eq_preimage V.ι K]
      exact hmem
    have h3 : y ∈ ((ch.restrict2 hVU).coordinateIdeal S).support := by
      rw [← hKV, restrict_ideal_eq_comap]
      exact h2
    rw [← one_le_order_at_iff_mem_support] at h3 ⊢
    exact le_trans h3 (order_at_antitone
      ((ch.restrict2 hVU).coordinate_ideal_mono (Finset.singleton_subset_iff.mpr hjSpec)) y)
  have y₀ : ↥V.toScheme := (⟨x, hxV⟩ : ↥V)
  exact false_of_coordinate_ideal_everywhere (V.ι ≫ q) hTopAffine (restrictChartToTop (ch.restrict2 hVU) hEtale9) j
    ((ch.restrict2 hVU).coordinateIdeal ({j} : Finset (Fin m)))
    (restrictIdeal_top_coordinateIdeal (ch.restrict2 hVU) hEtale9 ({j} : Finset (Fin m))) hsupp y₀

namespace ClosedImmersionChart

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev subscheme2 (C : ClosedImmersionChart p τ I c) : Scheme.{u} :=
  C.hValid5.coverCoordinateIdeal.subscheme

abbrev subschemeStructure (C : ClosedImmersionChart p τ I c) :
    C.subscheme2 ⟶ Spec (CommRingCat.of k) :=
  C.hValid5.coverCoordinateIdeal.subschemeι ≫ C.proj ≫ p

theorem subscheme_smooth (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.Smooth C.subschemeStructure :=
  ((smooth_effective_cartier_divisor_iff (C.proj ≫ p) C.hValid5.coverCoordinateIdeal).mp
    C.smooth_cartier_of_coordinate_dichotomy).2

theorem subscheme_snc_nil (C : ClosedImmersionChart p τ I c) :
    IsSimpleNormalCrossings C.subschemeStructure ([] : List C.subscheme2.IdealSheafData) := by
  have : AlgebraicGeometry.Smooth C.subschemeStructure := C.subscheme_smooth
  exact simple_normal_crossings_nil_of_smooth C.subschemeStructure

theorem subscheme_isAffine (C : ClosedImmersionChart p τ I c) : IsAffine C.subscheme2 := by
  have : IsAffine C.hValid5.coverScheme := C.is_affine_cover_of_affine_opens
  exact isAffine_of_isAffineHom C.hValid5.coverCoordinateIdeal.subschemeι

instance subschemeIsAffine (C : ClosedImmersionChart p τ I c) : IsAffine C.subscheme2 :=
  C.subscheme_isAffine

theorem pullback_isAffine (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    IsAffine C.pullbackScheme := by
  have : IsAffine C.hValid5.coverScheme := C.is_affine_cover_of_affine_opens
  have := C.is_closed_immersion_pullback
  exact isAffine_of_isAffineHom C.pullbackImmersion

instance pullbackIsAffine (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    IsAffine C.pullbackScheme :=
  C.pullback_isAffine

theorem coverIdeal_no_component (C : ClosedImmersionChart p τ I c)
    [TopologicalSpace.NoetherianSpace ↥C.hValid5.coverScheme] :
    SupportContainsNoComponent C.hValid5.coverCoordinateIdeal := by
  refine no_component_of_local_coordinate_ideals (C.proj ≫ p) C.hValid5.coverCoordinateIdeal
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨i, hi⟩ := C.hValid5.exists_component_open_mem y
  rcases C.hLocalChartCover i with htop | ⟨n, ch, j, hch⟩
  · exfalso
    have h1 : restrictIdeal2 C.hValid5.coverCoordinateIdeal (C.hValid5.componentOpen i) = ⊤ := by
      rw [CoordinateCoverResolution.CoordinateCoverData.restrict_cover_coordinate_ideal, htop]
      simp
    exact not_mem_support_of_restrict_top2 _ _ h1 y hi hy
  · refine ⟨C.hValid5.componentOpen i, hi, n, C.hValid5.componentChart i ch, {j},
      ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
    rw [CoordinateCoverResolution.CoordinateCoverData.restrict_cover_coordinate_ideal, hch,
      CoordinateCoverResolution.CoordinateCoverData.component_chart_coordinate_ideal]

theorem ker_divisorImmersion_le_divisorIdeal (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.divisorImmersion ≤ C.divisorIdeal := by
  rw [C.divisor_ideal_eq_pushforward]
  exact ker_le_map C.divisorImmersion (I.comap C.pullbackProjection)

theorem divisorIdeal_support_subset_ker (C : ClosedImmersionChart p τ I c)
    [IsClosedImmersion τ] :
    (C.divisorIdeal.support : Set ↥C.subscheme2) ⊆
      ((Scheme.Hom.ker C.divisorImmersion).support : Set ↥C.subscheme2) := by
  intro x hx
  have hx' : x ∈ C.divisorIdeal.support := hx
  rw [mem_support_iff_stalk_ne_top] at hx'
  show x ∈ (Scheme.Hom.ker C.divisorImmersion).support
  rw [mem_support_iff_stalk_ne_top]
  intro hKerEq14
  have h1 := stalk_ideal_mono (ker_divisorImmersion_le_divisorIdeal C) x
  rw [hKerEq14, top_le_iff] at h1
  exact hx' h1

theorem ker_divisorImmersion_no_component (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.subscheme2]
    (hloc : ∀ x : ↥C.pullbackScheme, ∃ (W : C.subscheme2.Opens)
      (_ : C.divisorImmersion.base x ∈ W) (m : ℕ) (ch : EtaleCoordinateChart C.subschemeStructure W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ restrictIdeal2 (Scheme.Hom.ker C.divisorImmersion) W = ch.coordinateIdeal S) :
    SupportContainsNoComponent (Scheme.Hom.ker C.divisorImmersion) := by
  refine no_component_of_local_coordinate_ideals C.subschemeStructure (Scheme.Hom.ker C.divisorImmersion)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x : ↥C.pullbackScheme, C.divisorImmersion.base x = y := by
    have hr : ((Scheme.Hom.ker C.divisorImmersion).support : Set ↥C.subscheme2)
        = Set.range (⇑C.divisorImmersion) := by
      rw [Scheme.Hom.support_ker]
      exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
        C.divisorImmersion).isClosed_range.closure_eq
    have hy' : y ∈ Set.range (⇑C.divisorImmersion) := by
      rw [← hr]; exact hy
    exact hy'
  obtain ⟨W, hW, m, ch, S, hS, hres⟩ := hloc x
  exact ⟨W, hx ▸ hW, m, ch, S, hS, hres⟩

theorem divisorIdeal_no_component (C : ClosedImmersionChart p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.subscheme2]
    (hloc : ∀ x : ↥C.pullbackScheme, ∃ (W : C.subscheme2.Opens)
      (_ : C.divisorImmersion.base x ∈ W) (m : ℕ) (ch : EtaleCoordinateChart C.subschemeStructure W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ restrictIdeal2 (Scheme.Hom.ker C.divisorImmersion) W = ch.coordinateIdeal S) :
    SupportContainsNoComponent C.divisorIdeal := by
  have hKerEq14 := C.ker_divisorImmersion_no_component hloc
  rw [support_contains_no_component_iff] at hKerEq14 ⊢
  intro T hT hSubSupport2
  exact hKerEq14 T hT (hSubSupport2.trans (C.divisorIdeal_support_subset_ker))

theorem subscheme_dim_lt (C : ClosedImmersionChart p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [TopologicalSpace.NoetherianSpace ↥C.hValid5.coverScheme]
    [Nonempty ↥C.subscheme2] :
    schemeDimNat C.subscheme2 < schemeDimNat C.hValid5.coverScheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := C.locally_of_finite_type_proj_comp
  have : AlgebraicGeometry.QuasiCompact (C.proj ≫ p) := C.quasi_compact_proj_comp
  have hKerEq14 : SupportContainsNoComponent (Scheme.Hom.ker C.hValid5.coverCoordinateIdeal.subschemeι) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact C.coverIdeal_no_component
  exact dim_lt_of_closed_immersion_no_component (C.proj ≫ p)
    C.hValid5.coverCoordinateIdeal.subschemeι hKerEq14

end ClosedImmersionChart

end SchemeGeometry

end
