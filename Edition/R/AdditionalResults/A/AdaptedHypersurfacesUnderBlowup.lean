/- Reading edition
Combines local coordinate arguments over and away from the center with a penultimate ideal
containment to prove that strict transforms of adapted hypersurfaces remain adapted.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.B.BoundaryChartsOnNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsCenterExtension
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.E.ExceptionalPowerQuotientOrderBound
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

section PenultimateIdeal

variable (k : Type u) [Field k] {P₁ : Scheme.{u}} (q : P₁ ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType q]

def IsAdaptedHypersurfaceAt (A₁ : P₁.IdealSheafData) (m : ℕ) (H₁ : P₁.IdealSheafData) (x : P₁) : Prop :=
  ∃ U : P₁.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (orderLocus A₁ m) (U : Set ↥P₁) ∧ restrictIdeal2 H₁ U = ⊤) ∨
      (∃ (n : ℕ) (c : EtaleCoordinateChart q U n) (j : Fin n),
        restrictIdeal2 H₁ U = c.coordinateIdeal {j} ∧ IsAdaptedCoordinate k q A₁ m c j))

theorem adapted_iff_forall_adapted_at (A₁ : P₁.IdealSheafData) (m : ℕ)
    (H₁ : P₁.IdealSheafData) :
    IsAdaptedHypersurface k q A₁ m H₁ ↔ ∀ x : P₁, IsAdaptedHypersurfaceAt k q A₁ m H₁ x :=
  Iff.rfl

end PenultimateIdeal

section Transport

private theorem ideal_sheaf_eq_of_affine_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ V : Y.affineOpens, A.ideal V = B.ideal V) : A = B :=
  Scheme.IdealSheafData.ext (funext h)

private theorem ideal_sheaf_mul_le_right {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [stalk_ideal_mul]
  exact Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ _ hs

private theorem ideal_sheaf_mul_le_left {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ I := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [stalk_ideal_mul]
  exact Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem restrict_ideal_le_of_open_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    {U V : X.Opens} (hVU : V ≤ U) (h : restrictIdeal2 I U ≤ restrictIdeal2 J U) :
    restrictIdeal2 I V ≤ restrictIdeal2 J V := by
  have hI : ∀ K : X.IdealSheafData,
      restrictIdeal2 K V = (restrictIdeal2 K U).comap (X.homOfLE hVU) := by
    intro K
    rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      Scheme.homOfLE_ι]
  rw [hI I, hI J]
  exact Scheme.IdealSheafData.comap_mono _ h

private theorem saturated_ideal_of_left_eq_top {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (hqc : QuasiCompact (offSupportInclusion F T)) (hF : F = ⊤) :
    saturatedIdeal F T = T := by
  have := hqc
  refine ideal_sheaf_eq_of_affine_eq (fun V => ?_)
  refine saturated_ideal_eq_of_isUnit F T V 1 ?_ isUnit_one
  rw [hF]
  simp

private theorem strict_transform_eq_comap_off_center {P P₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z H : P.IdealSheafData) [QuasiCompact (offCenterInclusion π Z H)] (V : P.Opens)
    (hComapTop : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤) :
    restrictIdeal2 (strictTransformIdeal π Z H) (π ⁻¹ᵁ V) = restrictIdeal2 (H.comap π) (π ⁻¹ᵁ V) := by
  have hqc : QuasiCompact (offSupportInclusion (Z.comap ((π ⁻¹ᵁ V).ι ≫ π))
      (H.comap ((π ⁻¹ᵁ V).ι ≫ π))) := by
    rw [← off_center_inclusion_eq]
    exact quasiCompact_off_center_restrict π Z H (π ⁻¹ᵁ V)
  have hStrictPullback : strictTransformIdeal ((π ⁻¹ᵁ V).ι ≫ π) Z H = H.comap ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [strict_transform_eq_saturated]
    exact saturated_ideal_of_left_eq_top _ _ hqc hComapTop
  rw [restrict_strict_transform π Z H (π ⁻¹ᵁ V), hStrictPullback, restrict_ideal_eq_comap,
    Scheme.IdealSheafData.comap_comp]

private noncomputable def pullbackChartAlongIso {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p V n) [IsIso (π ∣_ V)] : EtaleCoordinateChart (π ≫ p) (π ⁻¹ᵁ V) n where
  map := (π ∣_ V) ≫ c.map
  map_comp2 := by
    rw [Category.assoc, c.map_comp2, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  etale2 := by
    have := c.etale2
    infer_instance

private theorem pullback_chart_coordinate_ideal {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p V n) [IsIso (π ∣_ V)] (T : Finset (Fin n)) :
    (pullbackChartAlongIso π c).coordinateIdeal T = (c.coordinateIdeal T).comap (π ∣_ V) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  show (coordinateSubspaceIdeal k n T).comap ((π ∣_ V) ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

private theorem adapted_local_coordinate_or_top {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : IsAdaptedHypersurface k p A μ H) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 H U = ⊤ ∨ ∃ j, restrictIdeal2 H U = c.coordinateIdeal {j} := by
  obtain ⟨U, hU, hxU, hCases⟩ := hH x
  rcases hCases with ⟨-, htop⟩ | ⟨n, c, j, hIdealEq13, -⟩
  · obtain ⟨V, hVOpen, hxV, hVU, hAffineBasic2, ⟨chart6⟩⟩ := exists_affine_jacobian_chart_inside p x U hxU
    exact ⟨V, hxV, hVOpen, chart6, Or.inl (restrict_ideal_top_of_le H hVU htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, hIdealEq13⟩⟩

private theorem snc_singleton_of_adapted {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]
    (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : IsAdaptedHypersurface k p A μ H) :
    IsSimpleNormalCrossings p [H] := by
  rw [simple_normal_crossings_iff]
  constructor
  · intro D hD
    simp only [List.mem_singleton] at hD
    subst hD
    exact smooth_cartier_of_local_coordinate D
      (fun x => adapted_local_coordinate_or_top p A μ D hH x)
  · intro x
    refine normal_crossings_at_of_chart ?_
    obtain ⟨U, hxU, n, c, hCases⟩ := adapted_local_coordinate_or_top p A μ H hH x
    rcases hCases with htop | ⟨j, hj⟩
    · refine ⟨U, hxU, n, c, (fun _ => none), ?_, ?_, ?_⟩
      · intro i _ i' _ t h1 _
        simp at h1
      · intro i hi _
        have hIndexZero2 : i = 0 := Nat.lt_one_iff.mp hi
        subst hIndexZero2
        simpa using htop
      · intro i _ t h
        simp at h
    · refine ⟨U, hxU, n, c, (fun i => match i with | 0 => some j | _ => none), ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        have e1 : i = 0 := Nat.lt_one_iff.mp hi
        have e2 : i' = 0 := Nat.lt_one_iff.mp hi'
        omega
      · intro i hi h
        have hIndexZero2 : i = 0 := Nat.lt_one_iff.mp hi
        subst hIndexZero2
        exact absurd (show (some j : Option (Fin n)) = none from h) (by simp)
      · intro i hi t h
        have hIndexZero2 : i = 0 := Nat.lt_one_iff.mp hi
        subst hIndexZero2
        have hjEq : j = t := Option.some.inj (show (some j : Option (Fin n)) = some t from h)
        subst hjEq
        simpa using hj

theorem penultimate_comap_le_exceptional_mul (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [AlgebraicGeometry.Smooth (π ≫ p)]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData)
    (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (hFactor40 : exceptionalIdeal π Z ^ μ * A₁ = A.comap π) :
    (penultimateIdeal k p A μ).comap π ≤
      exceptionalIdeal π Z * penultimateIdeal k (π ≫ p) A₁ μ := by
  have hA1 : exceptionalPowerQuotient π Z A μ hπ hA = A₁ :=
    (eq_exceptional_power_quotient π Z A μ hπ hA A₁ hFactor40).symm
  have h : (iteratedDerivIdealSheaf k p (μ - 1) A).comap π ≤
      exceptionalIdeal π Z ^ (μ - (μ - 1)) *
        iteratedDerivIdealSheaf k (π ≫ p) (μ - 1) (exceptionalPowerQuotient π Z A μ hπ hA) :=
    iterated_deriv_blowup_bound k p π Z E hDataZ hπ A μ hA (μ - 1)
      (Nat.sub_le μ 1)
  rw [hA1] at h
  have hμ1 : μ - (μ - 1) = 1 := by omega
  rw [hμ1, pow_one] at h
  rw [penultimateIdeal_eq_iterate, penultimateIdeal_eq_iterate]
  exact h

theorem image_mem_order_locus_of_controlled (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (hFactor40 : exceptionalIdeal π Z ^ μ * A₁ = A.comap π) (y : P₁) (hy : y ∈ orderLocus A₁ μ) :
    π.base y ∈ orderLocus A μ := by
  by_contra hcon
  have hsucc : μ - 1 + 1 = μ := by omega
  have hz : orderAt A (π.base y) ≤ ((μ - 1 : ℕ) : ℕ∞) := by
    rw [order_le_iff_not_mem_succ_locus, hsucc]
    exact hcon
  have hA' : A ≤ Z ^ (μ - 1) := by
    refine le_trans hA ?_
    have hPowSplit : Z ^ μ = Z ^ (μ - 1) * Z := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hPowSplit]
    exact ideal_sheaf_mul_le_left _ _
  have hExcMul : exceptionalIdeal π Z * A₁ = exceptionalPowerQuotient π Z A (μ - 1) hπ hA' := by
    refine eq_exceptional_power_quotient π Z A (μ - 1) hπ hA' _ ?_
    calc exceptionalIdeal π Z ^ (μ - 1) * (exceptionalIdeal π Z * A₁)
        = exceptionalIdeal π Z ^ (μ - 1 + 1) * A₁ := by rw [pow_succ, mul_assoc]
      _ = A.comap π := by rw [hsucc]; exact hFactor40
  have h1 := quotient_order_le_over_point k p π Z E hDataZ hπ A (μ - 1) hA' (π.base y) hz y rfl
  rw [← hExcMul] at h1
  have hle : exceptionalIdeal π Z * A₁ ≤ A₁ := ideal_sheaf_mul_le_right _ _
  have h2 : orderAt A₁ y ≤ ((μ - 1 : ℕ) : ℕ∞) := le_trans (order_at_antitone hle y) h1
  rw [order_le_iff_not_mem_succ_locus, hsucc] at h2
  exact h2 hy

theorem adapted_ideal_le_center (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ orderLocus A μ) (H : P.IdealSheafData)
    (hH : IsAdaptedHypersurface k p A μ H) :
    H ≤ Z := by
  have h1 : (Z.support : Set ↥P) ⊆ (H.support : Set ↥P) :=
    hsupp.trans (hH.order_locus_subset_support hμ)
  have h2 : (Z.support : Set ↥P) ⊆ orderLocus H 1 := by
    intro x hx
    rw [mem_order_locus_one_iff]
    exact h1 hx
  have h3 := le_center_pow_of_order_locus p Z H E hDataZ 1 h2
  rwa [pow_one] at h3

theorem adapted_transform_at_of_coord_chart (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (hFactor40 : exceptionalIdeal π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)] {U' : P.Opens} (hU' : IsAffineOpen U')
    {m : ℕ} (c : EtaleCoordinateChart p U' m) (S : Finset (Fin m)) (j₀ : Fin m) (hMemS12 : j₀ ∈ S)
    (hZU : restrictIdeal2 Z U' = c.coordinateIdeal S)
    (hIdealEq13 : restrictIdeal2 H U' = c.coordinateIdeal {j₀})
    (hCoordEq31 : c.coord2 j₀ ∈ (penultimateIdeal k p A μ).ideal ⟨U', hU'⟩)
    (x₁ : P₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ U') :
    IsAdaptedHypersurfaceAt k (π ≫ p) A₁ μ (strictTransformIdeal π Z H) x₁ := by
  classical
  obtain ⟨s, hs, hsSpec⟩ := exists_mem_coordinate_blowup_chart π c S hπ hZU x₁ hx₁
  set B := coordinateBlowupChart π c S hπ hZU s hs with hBDef
  obtain ⟨V, _, hxV, hVU2, hAffineBasic2, -⟩ :=
    exists_affine_jacobian_chart_inside (π ≫ p) x₁ B.domain hsSpec
  have hE : restrictIdeal2 (exceptionalIdeal π Z) B.domain = B.chart2.coordinateIdeal {s} :=
    B.restrict_exceptional_eq_coord_ideal Z hs hZU
  have hSmoothCoord : isEffectiveCartierIdeal (B.chart2.coordinateIdeal {s}) := by
    refine effective_cartier_of_local_coordinate (p := B.domain.ι ≫ (π ≫ p)) _ (fun x => ?_)
    exact ⟨⊤, trivial, m, B.chart2.restrict5 ⊤,
      Or.inr ⟨s, B.chart2.restrict_coordinate_ideal2 ⊤ {s}⟩⟩
  have key : restrictIdeal2 (H.comap π) B.domain ≤
      B.chart2.coordinateIdeal {s} * restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) B.domain := by
    have h1 : restrictIdeal2 (H.comap π) B.domain
        ≤ restrictIdeal2 ((penultimateIdeal k p A μ).comap π) B.domain := by
      rw [B.restrictIdeal_comap H, B.restrictIdeal_comap (penultimateIdeal k p A μ)]
      refine Scheme.IdealSheafData.comap_mono _ ?_
      rw [hIdealEq13]
      exact (coordinate_ideal_le_iff_coord_mem k p hU' c j₀
        (penultimateIdeal k p A μ)).2 hCoordEq31
    have h2 : restrictIdeal2 ((penultimateIdeal k p A μ).comap π) B.domain ≤
        restrictIdeal2 (exceptionalIdeal π Z * penultimateIdeal k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mono _
        (penultimate_comap_le_exceptional_mul k p π Z E hDataZ hπ A A₁ μ hμ hA hFactor40)
    have hmul : restrictIdeal2 (exceptionalIdeal π Z * penultimateIdeal k (π ≫ p) A₁ μ) B.domain =
        restrictIdeal2 (exceptionalIdeal π Z) B.domain *
          restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mul _ _ _
    rw [hmul, hE] at h2
    exact h1.trans h2
  by_cases hj : j₀ = s
  · have hRestrictH2 : restrictIdeal2 H U' = c.coordinateIdeal {s} := by rw [hIdealEq13, hj]
    have hcomap : restrictIdeal2 (H.comap π) B.domain = B.chart2.coordinateIdeal {s} :=
      B.restrict_comap_coord_ideal_self H hRestrictH2
    have hST : restrictIdeal2 (strictTransformIdeal π Z H) B.domain        = ⊤ :=
      B.strict_transform_of_pivot Z H hs hZU hRestrictH2
    have htop : restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ)       B.domain = ⊤ := by
      refine top_le_iff.1 (hSmoothCoord.le_of_mul_le_mul_left4 ?_)
      rw [Scheme.IdealSheafData.mul_top]
      exact le_trans (le_of_eq hcomap.symm) key
    have hdisj : Disjoint (orderLocus A₁ μ) ((V : Set ↥P₁)) := by
      rw [Set.disjoint_left]
      intro x hxc hxV
      have hx1 : x ∈ (penultimateIdeal k (π ≫ p) A₁ μ).support  :=
        mem_penultimate_support_of_order_locus k (π ≫ p)                              A₁ hμ hxc
      exact not_mem_support_of_restrict_top2 _ B.domain                         htop x (hVU2 hxV) hx1
    exact ⟨V, hAffineBasic2, hxV, Or.inl ⟨hdisj, restrict_ideal_top_of_le     _ hVU2 hST⟩⟩
  · have hcomap : restrictIdeal2 (H.comap π) B.domain =
        B.chart2.coordinateIdeal {j₀} * B.chart2.coordinateIdeal {s} :=
      B.restrict_comap_coord_ideal_mem_center H j₀ hMemS12 hj hIdealEq13
    have hST : restrictIdeal2 (strictTransformIdeal π Z H) B.domain = B.chart2.coordinateIdeal {j₀} :=
      B.strict_transform_of_mem_ne_pivot Z H hs hZU j₀ hMemS12 hj hIdealEq13
    have hPenultEq : B.chart2.coordinateIdeal {j₀} ≤
        restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) B.domain := by
      refine hSmoothCoord.le_of_mul_le_mul_left4 ?_
      rw [mul_comm (B.chart2.coordinateIdeal {s}) (B.chart2.coordinateIdeal {j₀})]
      exact le_trans (le_of_eq hcomap.symm) key
    have hTransformEqComap : restrictIdeal2 (strictTransformIdeal π Z H) V =
        (B.chart2.restrict2 hVU2).coordinateIdeal {j₀} :=
      restrict_coordinate_ideal_of_le hVU2 B.chart2 (strictTransformIdeal π Z H) {j₀} hST
    refine ⟨V, hAffineBasic2, hxV, Or.inr ⟨m, B.chart2.restrict2 hVU2, j₀, hTransformEqComap, ?_⟩⟩
    show (B.chart2.restrict2 hVU2).coordinateIdeal {j₀} ≤
      restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) V
    have h4 : restrictIdeal2 (strictTransformIdeal π Z H) B.domain ≤
        restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) B.domain := by
      rw [hST]; exact hPenultEq
    have h5 := restrict_ideal_le_of_open_le hVU2 h4
    rw [← hTransformEqComap]
    exact h5

theorem adapted_transform_at_over_center (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ orderLocus A μ) (hA : A ≤ Z ^ μ)
    (hFactor40 : exceptionalIdeal π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hH : IsAdaptedHypersurface k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∈ Z.support) :
    IsAdaptedHypersurfaceAt k (π ≫ p) A₁ μ (strictTransformIdeal π Z H) x₁ := by
  classical
  have hPiMem : π.base x₁ ∈ orderLocus A μ := hsupp hx₁
  have hSmoothZ : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_of_center_normal_crossings Z E hDataZ
  have hNilBase : CenterHasNormalCrossings p Z ([] : List P.IdealSheafData) := smooth_center_normal_crossings_nil p Z
  have hHLeZ : H ≤ Z := adapted_ideal_le_center k p Z E hDataZ A μ hμ hsupp H hH
  have hPredH : IsSimpleNormalCrossings p (H :: ([] : List P.IdealSheafData)) :=
    snc_singleton_of_adapted p A μ H hH
  obtain ⟨U, hU, hzMem, m, c, shiftedStep, S, m', c', jIndex, extendedStep, hZU, hIdealEq13, hPointEq, _, hDiag, hj0⟩ :=
    exists_compatible_charts p Z H [] hPredH hNilBase hHLeZ (π.base x₁) hx₁
  have hCoordInPrime : ∀ i ∈ S, c.coord2 i ∈ (hU.primeIdealOf ⟨π.base x₁, hzMem⟩).asIdeal := by
    intro i hi
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (S : Set (Fin m))) :=
      c.ideal_eq_span_coords hU Z S hZU
    have h2 : c.coord2 i ∈ Z.ideal ⟨U, hU⟩ := by
      rw [h1]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact ideal_le_prime_of_mem_support Z hU hzMem hx₁ h2
  obtain ⟨a, hcoeff, j, hjMem, haj, -⟩ :=
    exists_unit_coefficient_combination p hU hzMem c shiftedStep S c' jIndex extendedStep Z H [] hx₁ hPointEq hZU hIdealEq13 hDiag
      hj0 hHLeZ
  obtain ⟨V, hV, hVU, hzV, chart6, hChart, hcj, hRest⟩ :=
    exists_chart_replace_coord p hU c hzMem S a j hjMem hCoordInPrime haj
  have hRestrictEq11 : restrictIdeal2 Z V = chart6.coordinateIdeal S := by
    refine restrict_ideal_eq_of_span_coordinates hV chart6 Z S ?_
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (S : Set (Fin m))) :=
      c.ideal_eq_span_coords hU Z S hZU
    have h2 := ideal_restrict_eq_span_image Z hU hV hVU (c.coord2 '' (S : Set (Fin m))) h1
    rw [h2, Set.image_image]
    rw [← span_update_unit_combination
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (c.coord2 i)) S
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (a i)) j hjMem hRest]
    congr 1
    refine Set.image_congr ?_
    intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hcj, map_sum]
      exact Finset.sum_congr rfl (fun t _ => (map_mul _ _ _).symm)
    · rw [Function.update_of_ne hij, hChart i hij]
  have hRestrictH : restrictIdeal2 H V = chart6.coordinateIdeal {j} := by
    refine restrict_ideal_eq_of_span_coordinates hV chart6 H {j} ?_
    have h1 : H.ideal ⟨U, hU⟩ =
        Ideal.span (c'.coord2 '' ((({jIndex} : Finset (Fin m')) : Set (Fin m')))) :=
      c'.ideal_eq_span_coords hU H {jIndex} hIdealEq13
    have h2 := ideal_restrict_eq_span_image H hU hV hVU _ h1
    have hCoordRestrict : (P.presheaf.map (homOfLE hVU).op).hom (c'.coord2 jIndex) = chart6.coord2 j := by
      rw [hcoeff, hcj]
    rw [h2]
    simp only [Finset.coe_singleton, Set.image_singleton, hCoordRestrict]
  obtain ⟨W, hW, hxW, hCases⟩ := hH (π.base x₁)
  have hRestrictLe : restrictIdeal2 H W ≤ restrictIdeal2 (penultimateIdeal k p A μ) W := by
    rcases hCases with ⟨hdisj, -⟩ | ⟨hWLeN3, hChartExists2, hDimLeN, hRestrictCoord, hDisjStep⟩
    · exact absurd hxW (Set.disjoint_left.mp hdisj hPiMem)
    · rw [hRestrictCoord]
      exact hDisjStep
  obtain ⟨V', _, hxVPrime, hVPrimeLe, hVAffine, -⟩ :=
    exists_affine_jacobian_chart_inside p (π.base x₁) (V ⊓ W) ⟨hzV, hxW⟩
  have hVPrimeV : V' ≤ V := fun y hy => (hVPrimeLe hy).1
  have hVLeW : V' ≤ W := fun y hy => (hVPrimeLe hy).2
  have hRestrictZ : restrictIdeal2 Z V' = (chart6.restrict2 hVPrimeV).coordinateIdeal S :=
    restrict_coordinate_ideal_of_le hVPrimeV chart6 Z S hRestrictEq11
  have hRestrictSingle : restrictIdeal2 H V' = (chart6.restrict2 hVPrimeV).coordinateIdeal {j} :=
    restrict_coordinate_ideal_of_le hVPrimeV chart6 H {j} hRestrictH
  have hCoordMem6 : (chart6.restrict2 hVPrimeV).coord2 j ∈ (penultimateIdeal k p A μ).ideal ⟨V', hVAffine⟩ := by
    refine (coordinate_ideal_le_iff_coord_mem k p hVAffine (chart6.restrict2 hVPrimeV) j
      (penultimateIdeal k p A μ)).1 ?_
    rw [← hRestrictSingle]
    exact restrict_ideal_le_of_open_le hVLeW hRestrictLe
  exact adapted_transform_at_of_coord_chart k p π Z E hDataZ hπ A A₁ μ hμ hA hFactor40 H
    hVAffine (chart6.restrict2 hVPrimeV) S j hjMem hRestrictZ hRestrictSingle hCoordMem6 x₁ hxVPrime

theorem adapted_transform_at_off_center (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (hFactor40 : exceptionalIdeal π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hH : IsAdaptedHypersurface k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∉ Z.support) :
    IsAdaptedHypersurfaceAt k (π ≫ p) A₁ μ (strictTransformIdeal π Z H) x₁ := by
  classical
  obtain ⟨U, hU, hxU, hCases⟩ := hH (π.base x₁)
  have hxc : π.base x₁ ∈ Z.support.compl := hx₁
  obtain ⟨V, _, hxV, hVU3, hAffineBasic2, -⟩ :=
    exists_affine_jacobian_chart_inside p (π.base x₁) (U ⊓ Z.support.compl) ⟨hxU, hxc⟩
  have hVU : V ≤ U := fun y hy => (hVU3 hy).1
  have hxPreimage : x₁ ∈ π ⁻¹ᵁ V := hxV
  have hComapRestrict : ∀ K : P.IdealSheafData,
      restrictIdeal2 (K.comap π) (π ⁻¹ᵁ V) = (restrictIdeal2 K V).comap (π ∣_ V) := by
    intro K
    rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have hComapTop : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp]
    refine comap_eq_top_of_avoids_support _ (Z.comap π) (fun y => ?_)
    show (y.1 : ↥P₁) ∉ (Z.comap π).support
    have hy : π.base y.1 ∈ V := y.2
    rw [Scheme.IdealSheafData.support_comap]
    exact (hVU3 hy).2
  have hST : restrictIdeal2 (strictTransformIdeal π Z H) (π ⁻¹ᵁ V) =
      restrictIdeal2 (H.comap π) (π ⁻¹ᵁ V) :=
    strict_transform_eq_comap_off_center π Z H V hComapTop
  rcases hCases with ⟨hdisj, hSupport⟩ | ⟨n, c, j₀, hIdealEq13, hPenultEq⟩
  · obtain ⟨V₁, _, hxMemV1, hV1Le, hPreimageAffine, -⟩ :=
      exists_affine_jacobian_chart_inside (π ≫ p) x₁ (π ⁻¹ᵁ V) hxPreimage
    refine ⟨V₁, hPreimageAffine, hxMemV1, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro y hy hyV
      have h1 : π.base y ∈ orderLocus A μ :=
        image_mem_order_locus_of_controlled k p π Z E hDataZ hπ A A₁ μ hμ hA hFactor40 y hy
      have h2 : π.base y ∈ V := hV1Le hyV
      exact (Set.disjoint_left.mp hdisj h1) (hVU h2)
    · have h3 : restrictIdeal2 (H.comap π) (π ⁻¹ᵁ V) = ⊤ :=
        restrict_comap_eq_top π V H (restrict_ideal_top_of_le H hVU hSupport)
      have h4 : restrictIdeal2 (strictTransformIdeal π Z H) (π ⁻¹ᵁ V) = ⊤ := by rw [hST, h3]
      exact restrict_ideal_top_of_le _ hV1Le h4
  · have hRestrictH : restrictIdeal2 H V = (c.restrict2 hVU).coordinateIdeal {j₀} :=
      restrict_coordinate_ideal_of_le hVU c H {j₀} hIdealEq13
    have hRestrictEq11 : Z.comap V.ι = ⊤ := by
      refine comap_eq_top_of_avoids_support V.ι Z (fun y => ?_)
      show (y.1 : ↥P) ∉ Z.support
      exact (hVU3 y.2).2
    have hRestrictIso2 : IsIso (π ∣_ V) := by
      have hb := hπ.restrict2 V
      rw [hRestrictEq11] at hb
      exact hb.isIso_of_top
    have hTransformEqComap : restrictIdeal2 (strictTransformIdeal π Z H) (π ⁻¹ᵁ V) =
        (pullbackChartAlongIso π (c.restrict2 hVU)).coordinateIdeal {j₀} := by
      rw [hST, hComapRestrict H, hRestrictH, pullback_chart_coordinate_ideal]
    have hRestrictLeft : (pullbackChartAlongIso π (c.restrict2 hVU)).coordinateIdeal {j₀} ≤
        restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      have h1 : restrictIdeal2 H V ≤ restrictIdeal2 (penultimateIdeal k p A μ) V := by
        refine restrict_ideal_le_of_open_le hVU ?_
        rw [hIdealEq13]
        exact hPenultEq
      have h2 : (pullbackChartAlongIso π (c.restrict2 hVU)).coordinateIdeal {j₀} ≤
          restrictIdeal2 ((penultimateIdeal k p A μ).comap π) (π ⁻¹ᵁ V) := by
        rw [pullback_chart_coordinate_ideal, hComapRestrict (penultimateIdeal k p A μ), ← hRestrictH]
        exact Scheme.IdealSheafData.comap_mono _ h1
      refine h2.trans ?_
      refine Scheme.IdealSheafData.comap_mono _ ?_
      refine le_trans (penultimate_comap_le_exceptional_mul k p π Z E hDataZ hπ A A₁ μ hμ hA hFactor40) ?_
      exact ideal_sheaf_mul_le_right _ _
    obtain ⟨V₁, _, hxMemV1, hV1Le, hPreimageAffine, -⟩ :=
      exists_affine_jacobian_chart_inside (π ≫ p) x₁ (π ⁻¹ᵁ V) hxPreimage
    have hRestrictV1 : restrictIdeal2 (strictTransformIdeal π Z H) V₁ =
        ((pullbackChartAlongIso π (c.restrict2 hVU)).restrict2 hV1Le).coordinateIdeal {j₀} :=
      restrict_coordinate_ideal_of_le hV1Le (pullbackChartAlongIso π (c.restrict2 hVU))
        (strictTransformIdeal π Z H) {j₀} hTransformEqComap
    refine ⟨V₁, hPreimageAffine, hxMemV1,
      Or.inr ⟨n, (pullbackChartAlongIso π (c.restrict2 hVU)).restrict2 hV1Le, j₀, hRestrictV1, ?_⟩⟩
    show ((pullbackChartAlongIso π (c.restrict2 hVU)).restrict2 hV1Le).coordinateIdeal {j₀} ≤
      restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) V₁
    have h4 : restrictIdeal2 (strictTransformIdeal π Z H) (π ⁻¹ᵁ V) ≤
        restrictIdeal2 (penultimateIdeal k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      rw [hTransformEqComap]
      exact hRestrictLeft
    have h5 := restrict_ideal_le_of_open_le hV1Le h4
    rw [← hRestrictV1]
    exact h5

theorem adapted_strict_transform (k : Type u) [Field k]
    [CharZero k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (A : P.IdealSheafData)
    (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ orderLocus A μ)
    (hFactor40 : exceptionalIdeal π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hH : IsAdaptedHypersurface k p A μ H) :
    IsAdaptedHypersurface k (π ≫ p) A₁ μ (strictTransformIdeal π Z H) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hDataZ hπ
  have hA : A ≤ Z ^ μ := le_center_pow_of_order_locus p Z A E hDataZ μ hsupp
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · exact adapted_transform_at_over_center k p π Z E hDataZ hπ A A₁ μ hμ hsupp hA
      hFactor40 H hH x₁ hx
  · exact adapted_transform_at_off_center k p π Z E hDataZ hπ A A₁ μ hμ hA
      hFactor40 H hH x₁ hx

theorem adapted_transform_of_order_bound (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [LocallyOfFiniteType (π ≫ p)]
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E)
    (hπ : isBlowup π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hOrderLe4 : ∀ x : P, orderAt A x ≤ (μ : ℕ∞))
    (hsupp : (Z.support : Set ↥P) ⊆ orderLocus A μ)
    (hFactor40 : exceptionalIdeal π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData) :
    IsAdaptedHypersurface k p A μ H →
      IsAdaptedHypersurface k (π ≫ p) A₁ μ (strictTransformIdeal π Z H) := by
  intro hH
  exact adapted_strict_transform k p π Z E hDataZ hπ A A₁ μ hμ
    hsupp hFactor40 H hH

end Transport

end SchemeGeometry
