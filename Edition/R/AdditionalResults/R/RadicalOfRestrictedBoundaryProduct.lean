/- Reading edition
Expresses a pulled back boundary product locally as a product of distinct chart
coordinates to establish the required normal crossings condition for its radical on the
center.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EtaleCoordinateHyperplaneReducedness
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianCoordinatesToRegularParameters
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.B.BoundaryChartsOnNormalCrossingsCenters
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem top_ideal_on_affine {X : Scheme.{u}} (U : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal U = ⊤ := by simp

private theorem comap_mul_ideal_on_affine {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ g ⁻¹ᵁ (U : Y.Opens)) (I J : Y.IdealSheafData) :
    ((I * J).comap g).ideal V = (I.comap g).ideal V * (J.comap g).ideal V := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map (I * J) g U V e,
    Scheme.IdealSheafData.comap_ideal_eq_map I g U V e,
    Scheme.IdealSheafData.comap_ideal_eq_map J g U V e,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem top_le_preimage_open_inclusion {Y : Scheme.{u}} (V : Y.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (Opens.map V.ι.base).obj V := by
  intro x _
  exact x.2

private theorem inclusion_app_le_eq_top_iso_inv {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V) = V.topIso.inv := by
  simp
  rfl

private theorem open_inclusion_app_le_bijective {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V))) := by
  rw [inclusion_app_le_eq_top_iso_inv]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem ideal_top_of_restrict_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : restrictIdeal2 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have key := Scheme.IdealSheafData.comap_ideal_eq_map D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_open_inclusion V)
  rw [← restrict_ideal_eq_comap, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have hMapEq : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V)))
      (D.ideal ⟨V, hV⟩) = ⊤ := key.symm
  have hbij := open_inclusion_app_le_bijective V
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V)))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V)))
        (D.ideal ⟨V, hV⟩)) = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact hbij
  rw [hMapEq, Ideal.comap_top] at hcomap
  exact hcomap.symm

private theorem coordinate_image_eq_chart_coord {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p V m) (j : Fin m) :
    @coordinateImage k _ m Γ(X, V) _ c.algebra j = c.coord2 j := by
  rw [coordinate_image_def, c.algebra_map_eq_polynomial_map, c.polynomial_map_X]

private theorem app_top_hom_of_le_comp_top_iso2 {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ V'.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel _ _ _).trans (X.presheaf.map_comp _ _))

private theorem restrict_mem_prime_of_mem_prime {X : Scheme.{u}} {V V' : X.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) (x : ↥X)
    (hxV : x ∈ V) (hxV2 : x ∈ V') (s : Γ(X, V))
    (hs : s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom s ∈ (hV'.primeIdealOf ⟨x, hxV2⟩).asIdeal := by
  have hres : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ V' x hxV2
      = X.presheaf.germ V x hxV := X.presheaf.germ_res (homOfLE hle) x hxV2
  have hGermEval := congrArg
    (fun φ : Γ(X, V) ⟶ X.presheaf.stalk x => CommRingCat.Hom.hom φ s) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hGermEval
  have h1 : X.presheaf.germ V x hxV s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (germ_mem_maximal_ideal_iff_mem_prime_ideal hV x hxV s).mpr hs
  refine (germ_mem_maximal_ideal_iff_mem_prime_ideal hV' x hxV2 _).mp ?_
  show (X.presheaf.germ V' x hxV2).hom ((X.presheaf.map (homOfLE hle).op).hom s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  rw [hGermEval]
  exact h1

private theorem boundary_prod_eq_span_coord_prod {Y W : Scheme.{u}} {k : Type u}
    [Field k] {hDimY : Y ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ W) (U : W.affineOpens) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ (U : W.Opens)) {n : ℕ} (c : EtaleCoordinateChart hDimY V n) :
    ∀ (F : List W.IdealSheafData) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ h : i < F.length, γ i = none → restrictIdeal2 ((F[i]'h).comap g) V = ⊤) →
      (∀ i, ∀ h : i < F.length, ∀ j, γ i = some j →
        restrictIdeal2 ((F[i]'h).comap g) V = c.coordinateIdeal {j}) →
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') →
      ∃ J : Finset (Fin n),
        (∀ j ∈ J, ∃ i, ∃ _ : i < F.length, γ i = some j) ∧
        (F.prod.comap g).ideal ⟨V, hV⟩ = Ideal.span {∏ j ∈ J, c.coord2 j} := by
  intro F
  induction F with
  | nil =>
      intro γ _ _ _
      refine ⟨∅, by simp, ?_⟩
      have h1 : (([] : List W.IdealSheafData).prod).comap g = (⊤ : Y.IdealSheafData) := by
        rw [ideal_sheaf_prod_nil]
        simp
      rw [h1, Finset.prod_empty, Ideal.span_singleton_one]
      exact top_ideal_on_affine _
  | cons D F ih =>
      intro γ hnone hsome hinj
      have hlen : ∀ i, i < F.length → i + 1 < (D :: F).length := by
        intro i hi
        simp only [List.length_cons]
        omega
      have hD0 : (0 : ℕ) < (D :: F).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨J', hCover8, hJ'⟩ := ih (fun i => γ (i + 1))
        (fun i h hg => hnone (i + 1) (hlen i h) hg)
        (fun i h j hg => hsome (i + 1) (hlen i h) j hg)
        (fun i i' hi hi' j h1 h2 => by
          have h3 := hinj (i + 1) (i' + 1) (hlen i hi) (hlen i' hi') j h1 h2
          omega)
      have hProdComap : ((D :: F).prod.comap g).ideal ⟨V, hV⟩
          = (D.comap g).ideal ⟨V, hV⟩ * ((F.prod).comap g).ideal ⟨V, hV⟩ := by
        rw [ideal_sheaf_prod_cons]
        exact comap_mul_ideal_on_affine g U ⟨V, hV⟩ e D F.prod
      cases hGammaZero6 : γ 0 with
      | none =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = ⊤ :=
            ideal_top_of_restrict_top _ hV (hnone 0 hD0 hGammaZero6)
          refine ⟨J', ?_, ?_⟩
          · intro j hj
            obtain ⟨i, hi, hInvMem⟩ := hCover8 j hj
            exact ⟨i + 1, hlen i hi, hInvMem⟩
          · rw [hProdComap, hD, hJ', Ideal.top_mul]
      | some elem5 =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {c.coord2 elem5} := by
            have h2 := EtaleCoordinateChart.ideal_eq_span_coords c hV (D.comap g) {elem5}
              (hsome 0 hD0 elem5 hGammaZero6)
            rw [Finset.coe_singleton, Set.image_singleton] at h2
            exact h2
          have hj0 : elem5 ∉ J' := by
            intro hInvBound4
            obtain ⟨i, hi, hInvMem⟩ := hCover8 elem5 hInvBound4
            have h3 := hinj 0 (i + 1) hD0 (hlen i hi) elem5 hGammaZero6 hInvMem
            omega
          refine ⟨insert elem5 J', ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact ⟨0, hD0, hGammaZero6⟩
            · obtain ⟨i, hi, hInvMem⟩ := hCover8 j hj'
              exact ⟨i + 1, hlen i hi, hInvMem⟩
          · rw [hProdComap, hD, hJ', Ideal.span_singleton_mul_span_singleton,
              Finset.prod_insert hj0]

theorem restricted_boundary_radical_property : RestrictedBoundaryRadicalProperty.{u} := by
  intro k _ W p _ E Z hE hSmoothE T hSmoothT hcomp y
  have hSmoothZ : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_of_center_normal_crossings Z E hSmoothE
  have hSmoothComp : AlgebraicGeometry.Smooth (T.ι ≫ (Z.subschemeι ≫ p)) := inferInstance
  obtain ⟨V, hV, hyV, n, c, γ, hγ, hCoordInj, hmem⟩ :=
    exists_vanishing_chart_on_center p E hE Z hSmoothE T hSmoothT hcomp y
  obtain ⟨U, hyU, hU⟩ : ∃ U : W.Opens, (T.ι ≫ Z.subschemeι).base y ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, hUAffine, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
        (show (T.ι ≫ Z.subschemeι).base y ∈ (⊤ : W.Opens) from trivial)
    exact ⟨U, hxU, hUAffine⟩
  have hyMem : y ∈ (V ⊓ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U : (T.toScheme).Opens) := ⟨hyV, hyU⟩
  obtain ⟨fs, hfsMem, hyf⟩ := hV.exists_basicOpen_le ⟨y, hyMem⟩ hyV
  obtain ⟨V', hV', hVSub, hOmegaSub, hyMemChart⟩ :
      ∃ V' : (T.toScheme).Opens, IsAffineOpen V' ∧ V' ≤ V ∧
        V' ≤ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U ∧ y ∈ V' :=
    ⟨T.toScheme.basicOpen fs, hV.basicOpen fs, le_trans hfsMem inf_le_left,
      le_trans hfsMem inf_le_right, hyf⟩
  have hγ' : ∀ i, ∀ h : i < E.length,
      (γ i = none → restrictIdeal2 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V' = ⊤) ∧
      (∀ j, γ i = some j →
        restrictIdeal2 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V'
          = (c.restrict2 hVSub).coordinateIdeal {j}) := by
    intro i h
    refine ⟨fun hg => restrict_ideal_top_of_le _ hVSub ((hγ i h).1 hg), fun j hg => ?_⟩
    exact restrict_coordinate_ideal_of_le hVSub c _ {j} ((hγ i h).2 j hg)
  obtain ⟨J₀, hJSubset, hJ₀⟩ :=
    boundary_prod_eq_span_coord_prod (T.ι ≫ Z.subschemeι) ⟨U, hU⟩ hV' hOmegaSub
      (c.restrict2 hVSub) E γ (fun i h => (hγ' i h).1) (fun i h => (hγ' i h).2) hCoordInj
  have hCoordsMemPrime : ∀ j ∈ J₀,
      (c.restrict2 hVSub).coord2 j ∈ (hV'.primeIdealOf ⟨y, hyMemChart⟩).asIdeal := by
    intro j hj
    obtain ⟨i, hi, hInvMem⟩ := hJSubset j hj
    rw [SchemeGeometry.EtaleCoordinateChart.restrict_coord c hVSub j]
    exact restrict_mem_prime_of_mem_prime hV hV' hVSub y hyV hyMemChart (c.coord2 j) (hmem i hi j hInvMem)
  have hSectionsNontrivial : Nontrivial ↥(T.toScheme.presheaf.obj (op V')) := by
    rcases subsingleton_or_nontrivial ↥(T.toScheme.presheaf.obj (op V')) with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨y, hyMemChart⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have hOneZero : (1 : ↥(T.toScheme.presheaf.obj (op V'))) = 0 := @Subsingleton.elim _ hs 1 0
      rw [hOneZero]
      exact Submodule.zero_mem _
    · exact hs
  have hCoordInj2 : Function.Injective (c.restrict2 hVSub).coord2 := by
    have h := @coordinate_image_injective k _ n ↥(T.toScheme.presheaf.obj (op V')) _
      (c.restrict2 hVSub).algebra ((c.restrict2 hVSub).algebra_etale hV') hSectionsNontrivial
    intro a b hab
    refine h ?_
    simp only [coordinate_image_eq_chart_coord]
    exact hab
  have hAlgebra := @coordinate_product_span_radical k _ n
    ↥(T.toScheme.presheaf.obj (op V')) _ (c.restrict2 hVSub).algebra
    ((c.restrict2 hVSub).algebra_etale hV') J₀
  simp only [coordinate_image_eq_chart_coord] at hAlgebra
  obtain ⟨N, f, hfSpec4, hChartSpec⟩ :=
    exists_parameters_of_coords_in_prime hV' (c.restrict2 hVSub) y hyMemChart
      J₀ hCoordsMemPrime
  choose ι hι using hfSpec4
  have hInjOn : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach,
      (fun j : { x // x ∈ J₀ } => ι j.1 j.2) a = (fun j : { x // x ∈ J₀ } => ι j.1 j.2) b →
        a = b := by
    intro a _ b _ hab
    have h1 : (c.restrict2 hVSub).coord2 a.1 = (c.restrict2 hVSub).coord2 b.1 := by
      rw [← hι a.1 a.2, ← hι b.1 b.2]
      exact congrArg f hab
    exact Subtype.ext (hCoordInj2 h1)
  have hProdImage : (∏ i ∈ J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), f i)
      = ∏ j ∈ J₀, (c.restrict2 hVSub).coord2 j := by
    rw [Finset.prod_image hInjOn, ← Finset.prod_attach J₀ (fun j => (c.restrict2 hVSub).coord2 j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 j.2
  refine ⟨regular_stalk_of_smooth_over_field (T.ι ≫ (Z.subschemeι ≫ p)) y,
    ⟨V', hV'⟩, hyMemChart, N, f, J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), hChartSpec, ?_⟩
  rw [Scheme.IdealSheafData.radical_ideal, hJ₀, hAlgebra.radical, hProdImage]

end SchemeGeometry

end
