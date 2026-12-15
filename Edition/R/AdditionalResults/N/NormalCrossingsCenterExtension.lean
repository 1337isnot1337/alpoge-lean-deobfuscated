/- Reading edition
Builds compatible étale coordinate charts around center points, replaces a coordinate by a
unit combination via Jacobian determinants, and concludes that a center keeps normal
crossings with the boundary after adding a contained divisor.
-/

import Mathlib
import R.AdditionalResults.L.LocalCoordinatesFromKaehlerDifferentials
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentialsPart2
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem basis_det_update_eq_repr {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K V) (j : ι) (v : V) :
    e.det (Function.update (⇑e) j v) = e.repr v j := by
  have key : ∀ b : ι → K, (Matrix.updateCol (1 : Matrix ι ι K) j b).det = b j := by
    intro b
    have h : (Matrix.cramer (1 : Matrix ι ι K)) b j
        = (Matrix.updateCol (1 : Matrix ι ι K) j b).det := by
      rw [Matrix.cramer_apply]
    rw [← h]
    simp [Matrix.cramer_one]
  have hm : e.toMatrix (Function.update (⇑e) j v)
      = Matrix.updateCol (1 : Matrix ι ι K) j (fun i => e.repr v i) := by
    ext i l
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply, Function.update_apply]
    by_cases hl : l = j
    · simp [hl]
    · rcases eq_or_ne i l with rfl | hIL
      · simp [hl, Module.Basis.repr_self]
      · simp [hl, Module.Basis.repr_self, Matrix.one_apply_ne hIL, Ne.symm hIL]
  rw [Module.Basis.det_apply, hm]
  exact key _

theorem span_update_unit_combination {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (S : Finset ι) (a : ι → R) (j : ι) (hj : j ∈ S) (ha : IsUnit (a j)) :
    Ideal.span (Function.update y j (∑ i ∈ S, a i * y i) '' (S : Set ι)) =
      Ideal.span (y '' (S : Set ι)) := by
  have hUpdateSelf : Function.update y j (∑ t ∈ S, a t * y t) j = ∑ t ∈ S, a t * y t := by
    simp
  have hUpdateOther : ∀ i : ι, i ≠ j →
      Function.update y j (∑ t ∈ S, a t * y t) i = y i := by
    intro i hi
    rw [Function.update_apply, if_neg hi]
  have hsplit : ∑ t ∈ S, a t * y t = a j * y j + ∑ t ∈ S.erase j, a t * y t :=
    (Finset.add_sum_erase S (fun t => a t * y t) hj).symm
  have hMemSpan12 : ∀ i ∈ S, Function.update y j (∑ t ∈ S, a t * y t) i
      ∈ Ideal.span (y '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · rw [h, hUpdateSelf]
      exact Ideal.sum_mem _ fun t ht =>
        Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr ht)))
    · rw [hUpdateOther i h]
      exact Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr hi))
  have hMemSpan : a j * y j ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    have h1 : a j * y j
        = Function.update y j (∑ t ∈ S, a t * y t) j - ∑ t ∈ S.erase j, a t * y t := by
      rw [hUpdateSelf, hsplit]; ring
    rw [h1]
    refine Submodule.sub_mem _
      (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) ?_
    refine Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ ?_
    rw [← hUpdateOther t (Finset.ne_of_mem_erase ht)]
    exact Ideal.subset_span
      (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ht)))
  have hMemSpan11 : ∀ i ∈ S, y i ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · obtain ⟨u, hu⟩ := ha
      have hYjEq : y j = (↑u⁻¹ : R) * (a j * y j) := by
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [h, hYjEq]
      exact Ideal.mul_mem_left _ _ hMemSpan
    · rw [← hUpdateOther i h]
      exact Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hi))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (hMemSpan12 i (Finset.mem_coe.mp hi))
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (hMemSpan11 i (Finset.mem_coe.mp hi))

theorem exists_basis_det_unit_localization {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']
    (M : Submonoid S) [IsLocalization M S'] (v : ι → S)
    (h : IsUnit (algebraMap S S'
      ((CoordinateDerivations2.differentialBasis k ι S).det
        fun i : ι => KaehlerDifferential.D k S (v i)))) :
    ∃ e : Module.Basis ι S' (KaehlerDifferential k S'),
      IsUnit (e.det fun i : ι =>
        KaehlerDifferential.D k S' (algebraMap S S' (v i))) := by
  let polyAlgLocalization : Algebra (MvPolynomial ι k) S' :=
    ((algebraMap S S').comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have hTower2 : IsScalarTower (MvPolynomial ι k) S S' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hTowerK : IsScalarTower k (MvPolynomial ι k) S' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S S' x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have hEtale3 : Algebra.FormallyEtale S S' :=
    Algebra.FormallyEtale.of_isLocalization (M := M)
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial ι k) S' :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S S'
  refine ⟨CoordinateDerivations2.differentialBasis k ι S', ?_⟩
  rw [← CoordinateDerivations2.algebraMap_differential_det k ι S S' v]
  exact h

theorem not_mem_basicOpen_of_mem_prime {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (f : Γ(X, U))
    (hf : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∉ X.basicOpen f := by
  intro hmem
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
    show hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f
    rw [h1]
    exact hmem
  rw [hU.fromSpec_preimage_basicOpen] at h2
  exact (PrimeSpectrum.mem_basicOpen f _).mp h2 hf

private theorem map_primeIdealOf_eq_maximalIdeal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Ideal.map (X.presheaf.germ U x hx).hom (hU.primeIdealOf ⟨x, hx⟩).asIdeal =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let stalkAlg : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have hStalkLocalization : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)
  exact h

theorem mem_support_of_ideal_le_prime {X : Scheme.{u}} (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (h : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ D.support := by
  rw [mem_support_iff_stalk_le_maximal, stalk_ideal_eq_germ_map D x ⟨U, hU⟩ hx]
  refine le_trans (Ideal.map_mono h) ?_
  exact le_of_eq (map_primeIdealOf_eq_maximalIdeal hU hx)

private theorem appLE_top_eq_topIso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.presheaf_map_eq_of_parallel ..

private theorem ideal_eq_of_map_top_iso_inv_eq {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (hIndexJ : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have hCompId : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact V.topIso.inv_hom_id_apply x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, hCompId, Ideal.map_id]
  rw [← key J₁, hIndexJ, key J₂]

theorem ideal_restrict_eq_span_image {X : Scheme.{u}} (D : X.IdealSheafData) {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) (s : Set Γ(X, U))
    (hs : D.ideal ⟨U, hU⟩ = Ideal.span s) :
    D.ideal ⟨U', hU'⟩ = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' s) := by
  have hAffine : IsAffine U'.toScheme := hU'
  have htop : IsAffineOpen (⊤ : (U'.toScheme).Opens) := isAffineOpen_top U'.toScheme
  have e2 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U' := by
    intro x _
    exact x.2
  have e1 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U := by
    intro x _
    exact h x.2
  have hMemSpan12 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U ⊤ e1).hom (D.ideal ⟨U, hU⟩) :=
    D.comap_ideal_eq_map U'.ι ⟨U, hU⟩ ⟨⊤, htop⟩ e1
  have hMemSpan11 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U' ⊤ e2).hom (D.ideal ⟨U', hU'⟩) :=
    D.comap_ideal_eq_map U'.ι ⟨U', hU'⟩ ⟨⊤, htop⟩ e2
  have happ : U'.ι.appLE U ⊤ e1 = X.presheaf.map (homOfLE h).op ≫ U'.ι.appLE U' ⊤ e2 := by
    rw [Scheme.Hom.map_appLE]
  have hIdealMap : D.ideal ⟨U', hU'⟩
      = Ideal.map (X.presheaf.map (homOfLE h).op).hom (D.ideal ⟨U, hU⟩) := by
    refine ideal_eq_of_map_top_iso_inv_eq U' ?_
    rw [← appLE_top_eq_topIso_inv U' e2, ← hMemSpan11, hMemSpan12, happ, CommRingCat.hom_comp,
      ← Ideal.map_map]
  rw [hIdealMap, hs, Ideal.map_span]

def boundaryMatchesChart {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (assignment4 : ℕ → Option (Fin m))
    (N : List X.IdealSheafData) : Prop :=
  ∀ i : ℕ, ∀ hi : i < N.length,
    (assignment4 i = none → restrictIdeal2 (N[i]'hi) U = ⊤) ∧
    (∀ j : Fin m, assignment4 i = some j → restrictIdeal2 (N[i]'hi) U = c.coordinateIdeal {j})

def stepIndicesInjective {m : ℕ} (assignment4 : ℕ → Option (Fin m)) (n : ℕ) : Prop :=
  ∀ i i' : ℕ, i < n → i' < n → ∀ j : Fin m, assignment4 i = some j → assignment4 i' = some j → i = i'

theorem exists_compatible_charts {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (N : List X.IdealSheafData)
    (hN : IsSimpleNormalCrossings p (H :: N)) (hDataZ : CenterHasNormalCrossings p Z N) (hLe48 : H ≤ Z)
    (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m)
      (assignment4 : ℕ → Option (Fin m)) (S : Finset (Fin m)) (m' : ℕ) (c' : EtaleCoordinateChart p U m')
      (pivot5 : Fin m') (assignment5 : ℕ → Option (Fin m')),
      restrictIdeal2 Z U = c.coordinateIdeal S ∧
      restrictIdeal2 H U = c'.coordinateIdeal {pivot5} ∧
      boundaryMatchesChart c assignment4 N ∧
      stepIndicesInjective assignment4 N.length ∧
      boundaryMatchesChart c' (fun i => assignment5 (i + 1)) N ∧
      (∀ i : ℕ, i < N.length → assignment5 (i + 1) ≠ some pivot5) := by
  obtain ⟨U₁, hxU1, m₁, c₁, a₁, S₁, hCoords, hLocalCoords2, hLocalIndices, hLocalProp⟩ := hDataZ.exists_adapted_coordinates hx
  have hLocalModel3 := ((simple_normal_crossings_iff p (H :: N)).mp hN).2 x
  obtain ⟨U₂, hxU2, m₂, c₂, a₂, hIndexSpec, hBoundaryTail, hBoundaryTailCoords⟩ := hLocalModel3.exists_adapted_coordinates
  obtain ⟨V, hAffineBasic2, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨hxU1, hxU2⟩
  have hVLeU1 : V ≤ U₁ := le_trans hVW inf_le_left
  have hVLeU2 : V ≤ U₂ := le_trans hVW inf_le_right
  have hlen0 : 0 < (H :: N).length := by simp
  have hxSupportH : x ∈ H.support := Scheme.IdealSheafData.support_antitone hLe48 hx
  obtain ⟨pivot5, hj0⟩ : ∃ pivot5 : Fin m₂, a₂ 0 = some pivot5 := by
    cases hCases : a₂ 0 with
    | none =>
        exfalso
        have h := hBoundaryTail 0 hlen0 hCases
        simp only [List.getElem_cons_zero] at h
        exact not_mem_support_of_restrict_top2 H U₂ h x hxU2 hxSupportH
    | some j => exact ⟨j, rfl⟩
  refine ⟨V, hAffineBasic2, hxV, m₁, c₁.restrict2 hVLeU1, a₁, S₁, m₂, c₂.restrict2 hVLeU2, pivot5, a₂,
    restrict_coordinate_ideal_of_le hVLeU1 c₁ Z S₁ hLocalProp, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hBoundaryTailCoords 0 hlen0 pivot5 hj0
    simp only [List.getElem_cons_zero] at h
    exact restrict_coordinate_ideal_of_le hVLeU2 c₂ H {pivot5} h
  · intro i hi
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · exact restrict_ideal_top_of_le (N[i]'hi) hVLeU1 (hLocalCoords2 i hi hn)
    · exact restrict_coordinate_ideal_of_le hVLeU1 c₁ (N[i]'hi) {j} (hLocalIndices i hi j hs)
  · intro i i' hi hi' j h h'
    exact hCoords i hi i' hi' j h h'
  · intro i hi
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · have h := hBoundaryTail (i + 1) hi' hn
      simp only [List.getElem_cons_succ] at h
      exact restrict_ideal_top_of_le (N[i]'hi) hVLeU2 h
    · have h := hBoundaryTailCoords (i + 1) hi' j hs
      simp only [List.getElem_cons_succ] at h
      exact restrict_coordinate_ideal_of_le hVLeU2 c₂ (N[i]'hi) {j} h
  · intro i hi hcon
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    have hIndex := hIndexSpec (i + 1) hi' 0 hlen0 pivot5 hcon hj0
    omega

private theorem exists_coeffs_of_mem_span2 {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (y : ι → R) (S : Finset ι) (z : R)
    (hz : z ∈ Ideal.span (y '' (S : Set ι))) :
    ∃ a : ι → R, z = ∑ j ∈ S, a j * y j := by
  classical
  have hle : Ideal.span (y '' (S : Set ι)) ≤
      ({ carrier := {w : R | ∃ a : ι → R, w = ∑ j ∈ S, a j * y j}
         add_mem' := by
           rintro u v ⟨rightCoeffs2, rfl⟩ ⟨exponentV, rfl⟩
           refine ⟨fun i => rightCoeffs2 i + exponentV i, ?_⟩
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ => by ring
         zero_mem' := ⟨0, by simp⟩
         smul_mem' := by
           rintro r u ⟨rightCoeffs2, rfl⟩
           refine ⟨fun i => r * rightCoeffs2 i, ?_⟩
           rw [smul_eq_mul, Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ => by ring } : Ideal R) := by
    rw [Ideal.span_le]
    rintro w ⟨j, hj, rfl⟩
    have hjMem13 : j ∈ S := Finset.mem_coe.mp hj
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j hjMem13]
    · simp
    · intro i _ hij
      simp [hij]
  exact hle hz

private theorem ideal_eq_span_coord {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : EtaleCoordinateChart p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : restrictIdeal2 I U = c.coordinateIdeal {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.coord2 j} : Set Γ(X, U)) := by
  rw [c.ideal_eq_span_coords hU I {j} h, Finset.coe_singleton, Set.image_singleton]

theorem exists_unit_coefficient_combination {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {m : ℕ} (c : EtaleCoordinateChart p U m)
    (assignment4 : ℕ → Option (Fin m)) (S : Finset (Fin m)) {m' : ℕ} (c' : EtaleCoordinateChart p U m')
    (pivot5 : Fin m') (assignment5 : ℕ → Option (Fin m')) (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData)
    (hxSupport3 : x ∈ Z.support)
    (hInjective40 : boundaryMatchesChart c assignment4 N)
    (hZU : restrictIdeal2 Z U = c.coordinateIdeal S)
    (hIdealEq13 : restrictIdeal2 H U = c'.coordinateIdeal {pivot5})
    (hDiag2 : boundaryMatchesChart c' (fun i => assignment5 (i + 1)) N)
    (hj0 : ∀ i : ℕ, i < N.length → assignment5 (i + 1) ≠ some pivot5)
    (hLe48 : H ≤ Z) :
    ∃ a : Fin m → Γ(X, U),
      c'.coord2 pivot5 = ∑ j ∈ S, a j * c.coord2 j ∧
      ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        ∀ i : ℕ, i < N.length → assignment4 i ≠ some j := by
  classical
  let algKSections : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let polyAlgebra2 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have hTower5 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.algebra_formally_etale hU
  obtain ⟨D, hD1, hD0⟩ : ∃ D : Derivation k Γ(X, U) Γ(X, U),
      D (c'.coord2 pivot5) = 1 ∧ ∀ t : Fin m', t ≠ pivot5 → D (c'.coord2 t) = 0 := by
    refine ⟨CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m')) Γ(X, U) (ULift.up pivot5), ?_, ?_⟩
    · rw [← c'.algebra_coord_eq_chart_coord pivot5]
      exact CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up pivot5)
    · intro t ht
      rw [← c'.algebra_coord_eq_chart_coord t]
      exact CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up pivot5) (ULift.up t) (fun hcon => ht (congrArg ULift.down hcon).symm)
  have hZIdealEqSpan : Z.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coords hU Z S hZU
  have hIdealLePrime : Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_prime_of_mem_support Z hU hx hxSupport3
  have hCoordMem15 : ∀ j ∈ S, c.coord2 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    refine hIdealLePrime ?_
    rw [hZIdealEqSpan]
    exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have hIdealPresentation : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.coord2 pivot5} : Set Γ(X, U)) :=
    ideal_eq_span_coord hU c' H pivot5 hIdealEq13
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Γ(X, U), c'.coord2 pivot5 = ∑ j ∈ S, a j * c.coord2 j := by
    refine exists_coeffs_of_mem_span2 c.coord2 S (c'.coord2 pivot5) ?_
    rw [← hZIdealEqSpan]
    refine hLe48 ⟨U, hU⟩ ?_
    rw [hIdealPresentation]
    exact Ideal.subset_span rfl
  refine ⟨a, ha, ?_⟩
  by_cases hex : ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
      ∀ i : ℕ, i < N.length → assignment4 i ≠ some j
  · exact hex
  · exfalso
    have hIndexMap : ∀ j ∈ S, ∀ i : ℕ, i < N.length → assignment4 i = some j →
        D (c.coord2 j) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      intro j hjMem13 i hi hli
      obtain ⟨-, hsome⟩ := hInjective40 i hi
      have hBoundaryIdealEqSpan : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.coord2 j} : Set Γ(X, U)) :=
        ideal_eq_span_coord hU c (N[i]'hi) j (hsome j hli)
      have hNiLePrime : (N[i]'hi).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
        rw [hBoundaryIdealEqSpan, Ideal.span_le, Set.singleton_subset_iff]
        exact hCoordMem15 j hjMem13
      obtain ⟨hNoneCase, hSomeCase⟩ := hDiag2 i hi
      cases hlv : assignment5 (i + 1) with
      | none =>
          exact absurd (mem_support_of_ideal_le_prime (N[i]'hi) hU hx hNiLePrime)
            (not_mem_support_of_restrict_top2 (N[i]'hi) U (hNoneCase hlv) x hx)
      | some t =>
          have hTNe : t ≠ pivot5 := fun hcon =>
            hj0 i hi (hlv.trans (congrArg Option.some hcon))
          have hBoundaryIdealPrime : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c'.coord2 t} : Set Γ(X, U)) :=
            ideal_eq_span_coord hU c' (N[i]'hi) t (hSomeCase t hlv)
          have hct : c'.coord2 t ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            refine hNiLePrime ?_
            rw [hBoundaryIdealPrime]
            exact Ideal.subset_span rfl
          have hmem : c.coord2 j ∈ Ideal.span ({c'.coord2 t} : Set Γ(X, U)) := by
            rw [← hBoundaryIdealPrime, hBoundaryIdealEqSpan]
            exact Ideal.subset_span rfl
          obtain ⟨v, hvEq⟩ := Ideal.mem_span_singleton'.mp hmem
          have hDerivEq : D (c.coord2 j) = c'.coord2 t * D v := by
            rw [← hvEq, Derivation.leibniz, hD0 t hTNe, smul_zero, zero_add, smul_eq_mul]
          rw [hDerivEq]
          exact Ideal.mul_mem_right _ _ hct
    have hOneMem : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      have hsum : (1 : Γ(X, U)) = ∑ j ∈ S, (a j * D (c.coord2 j) + c.coord2 j * D (a j)) := by
        calc (1 : Γ(X, U)) = D (c'.coord2 pivot5) := hD1.symm
          _ = D (∑ j ∈ S, a j * c.coord2 j) := by rw [ha]
          _ = ∑ j ∈ S, D (a j * c.coord2 j) := map_sum D (fun j => a j * c.coord2 j) S
          _ = ∑ j ∈ S, (a j * D (c.coord2 j) + c.coord2 j * D (a j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Derivation.leibniz, smul_eq_mul]
      rw [hsum]
      refine Ideal.sum_mem _ fun j hj => add_mem ?_ ?_
      · by_cases hlj : ∃ i : ℕ, i < N.length ∧ assignment4 i = some j
        · obtain ⟨i, hi, hli⟩ := hlj
          exact Ideal.mul_mem_left _ _ (hIndexMap j hj i hi hli)
        · have haj : a j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            by_contra hIndexCondition
            exact hex ⟨j, hj, hIndexCondition, fun i hi hli => hlj ⟨i, hi, hli⟩⟩
          exact Ideal.mul_mem_right _ _ haj
      · exact Ideal.mul_mem_right _ _ (hCoordMem15 j hj)
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hOneMem)

theorem basis_eq_D_coord {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    [Algebra k Γ(X, U)] [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    (hParam8 : algebraMap k Γ(X, U) = baseRingHom2 k p U)
    (hc : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) = c.polynomialMap)
    (j : Fin m) :
    CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) =
      KaehlerDifferential.D k Γ(X, U) (c.coord2 j) := by
  rw [CoordinateDerivations2.differential_basis_apply, CoordinateDerivations2.coord_def, hc,
    EtaleCoordinateChart.polynomial_map_X]

theorem etale_of_formallyEtale_poly {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {V : X.Opens}
    (hV : IsAffineOpen V) {m : ℕ}
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, V))
    (hC : ∀ a : k, f (MvPolynomial.C a) = baseRingHom2 k p V a)
    (hf : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _
      f.toAlgebra) :
    f.Etale := by
  let polyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := f.toAlgebra
  let kAlgebra : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  have hk : (algebraMap k Γ(X, V)) = baseRingHom2 k p V :=
    algebraMap_sectionAlgebra k p V
  have h1 : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V)) = f := rfl
  have hTower5 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [hk, h1, MvPolynomial.algebraMap_eq, hC]
  have instFT : Algebra.FiniteType k Γ(X, V) := finiteType_sections_of_affine k p ⟨V, hV⟩ hk
  have hPolyFiniteType : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    obtain ⟨t, ht⟩ := instFT.out
    refine ⟨⟨t, ?_⟩⟩
    rw [Algebra.eq_top_iff]
    intro x
    have hx : x ∈ Algebra.adjoin k (↑t : Set Γ(X, V)) := by
      rw [ht]
      exact Algebra.mem_top
    have hle : Algebra.adjoin k (↑t : Set Γ(X, V)) ≤
        Subalgebra.restrictScalars k
          (Algebra.adjoin (MvPolynomial (ULift.{u} (Fin m)) k) (↑t : Set Γ(X, V))) :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hx
  have hFinPres : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    rw [← Algebra.FinitePresentation.of_finiteType]
    exact hPolyFiniteType
  have hEtale : @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _ polyAlgebra :=
    ⟨hf, hFinPres⟩
  exact hEtale

theorem exists_chart_replace_coord {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : EtaleCoordinateChart p U m) {x : X} (hx : x ∈ U)
    (S : Finset (Fin m)) (a : Fin m → Γ(X, U)) (j : Fin m) (hjMem13 : j ∈ S)
    (hS : ∀ i ∈ S, c.coord2 i ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (haj : a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (_ : x ∈ V) (c' : EtaleCoordinateChart p V m),
      (∀ i : Fin m, i ≠ j →
          c'.coord2 i = (X.presheaf.map (homOfLE hVU).op).hom (c.coord2 i)) ∧
      c'.coord2 j = (X.presheaf.map (homOfLE hVU).op).hom (∑ i ∈ S, a i * c.coord2 i) ∧
      IsUnit ((X.presheaf.map (homOfLE hVU).op).hom (a j)) := by
  classical
  let algKU : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let polyAlgebra3 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.is_scalar_tower
  have hFormallyEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.algebra_formally_etale hU
  obtain ⟨v, hvSpec, hvProp⟩ : ∃ v : ULift.{u} (Fin m) → Γ(X, U),
      v (ULift.up j) = ∑ i ∈ S, a i * c.coord2 i ∧
        ∀ i : ULift.{u} (Fin m), i ≠ ULift.up j → v i = c.coord2 i.down := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin m) => c.coord2 i.down) (ULift.up j)
      (∑ i ∈ S, a i * c.coord2 i), ?_, fun i hi => ?_⟩
    · rw [Function.update_apply, if_pos rfl]
    · rw [Function.update_apply, if_neg hi]
  have hMatrixRows : ∀ i : ULift.{u} (Fin m),
      CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U) i =
        KaehlerDifferential.D k Γ(X, U) (c.coord2 i.down) := fun i =>
    basis_eq_D_coord c (algebraMap_sectionAlgebra k p U)
      (EtaleCoordinateChart.algebra_map_eq_polynomial_map c) i.down
  have hDiffEq : (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      Function.update (⇑(CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U)))
        (ULift.up j) (KaehlerDifferential.D k Γ(X, U) (∑ i ∈ S, a i * c.coord2 i)) := by
    funext i
    by_cases hi : i = ULift.up j
    · rw [Function.update_apply, if_pos hi, hi, hvSpec]
    · rw [Function.update_apply, if_neg hi, hvProp i hi, hMatrixRows i]
  have hDet : (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.coord2 i) := by
    rw [hDiffEq, basis_det_update_eq_repr, CoordinateDerivations2.partial_derivation_apply]
  have hPartialSelf : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
      (c.coord2 j) = 1 := by
    rw [← c.algebra_coord_eq_chart_coord j]
    exact CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
  have hPartialOther : ∀ i : Fin m, i ≠ j →
      CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (c.coord2 i) = 0 := by
    intro i hi
    rw [← c.algebra_coord_eq_chart_coord i]
    exact CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin m)) Γ(X, U)
      (ULift.up j) (ULift.up i) (fun h => hi (congrArg ULift.down h).symm)
  have hPartialSelf2 : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.coord2 i) =
      a j + ∑ i ∈ S, c.coord2 i *
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) (a i) := by
    have h3 : ∀ i ∈ S, i ≠ j →
        a i * CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (c.coord2 i) = 0 := by
      intro i _ hij
      rw [hPartialOther i hij, mul_zero]
    have h1 : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.coord2 i) =
        (∑ i ∈ S, a i * CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U)
          (ULift.up j) (c.coord2 i)) +
          ∑ i ∈ S, c.coord2 i * CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul]
    rw [h1, Finset.sum_eq_single_of_mem j hjMem13 h3, hPartialSelf, mul_one]
  have hDet2 : (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U)).det
      (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) ∉
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hDet]
    intro hmem
    refine haj ?_
    have hrw : a j =
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.coord2 i) -
          ∑ i ∈ S, c.coord2 i * CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [hPartialSelf2]; ring
    rw [hrw]
    exact Submodule.sub_mem _ hmem
      (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hS i hi))
  obtain ⟨g, hgDef⟩ : ∃ g : Γ(X, U), g =
      (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) * a j := ⟨_, rfl⟩
  have hgNotMem : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hgDef]
    intro hmem
    rcases (hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_or_mem hmem with h | h
    · exact hDet2 h
    · exact haj h
  have hAffineBasic2 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hxV : x ∈ X.basicOpen g := mem_basic_open_of_not_mem_prime hU hx g hgNotMem
  let kAlgebra2 : Algebra k Γ(X, X.basicOpen g) := sectionsAlgebra4 k p (X.basicOpen g)
  have hLocalization : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have hTowerKBasicOpen : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    is_scalar_tower_basic_open k p U g (algebraMap_sectionAlgebra k p U)
      (algebraMap_sectionAlgebra k p (X.basicOpen g)) rfl
  have hMapGUnit : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen g) g) :=
    IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  have hmul : algebraMap Γ(X, U) Γ(X, X.basicOpen g) g =
      algebraMap Γ(X, U) Γ(X, X.basicOpen g)
        ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U)).det
          (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i))) *
        algebraMap Γ(X, U) Γ(X, X.basicOpen g) (a j) := by
    rw [← map_mul, ← hgDef]
  rw [hmul] at hMapGUnit
  have hLeftUnit := isUnit_of_mul_isUnit_left hMapGUnit
  have hRightUnit := isUnit_of_mul_isUnit_right hMapGUnit
  obtain ⟨e, he⟩ := exists_basis_det_unit_localization (Submonoid.powers g) v hLeftUnit
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin m) → Γ(X, X.basicOpen g),
      ∀ i : ULift.{u} (Fin m), w i = algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i) :=
    ⟨_, fun _ => rfl⟩
  have hDetUnit : IsUnit (e.det fun i : ULift.{u} (Fin m) =>
      KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) := by
    have hDiffEq2 : (fun i : ULift.{u} (Fin m) =>
        KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) =
        fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, X.basicOpen g)
          (algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i)) := by
      funext i
      rw [hw i]
    rw [hDiffEq2]
    exact he
  have hBasicOpenFormallySmooth : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    formally_smooth_affine_sections k p (X.basicOpen g) hAffineBasic2
      (algebraMap_sectionAlgebra k p (X.basicOpen g))
  have hFE := CoordinateDerivations2.formallyEtale_coords_of_det_isUnit e w hDetUnit
  have hC : ∀ b : k,
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.C b) = baseRingHom2 k p (X.basicOpen g) b := by
    intro b
    have h1 : (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)) (MvPolynomial.C b) =
        algebraMap k Γ(X, X.basicOpen g) b := MvPolynomial.aeval_C w b
    exact h1.trans (DFunLike.congr_fun (algebraMap_sectionAlgebra k p (X.basicOpen g)) b)
  have hAevalVar : ∀ i : ULift.{u} (Fin m),
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.X i) = w i := fun i => MvPolynomial.aeval_X w i
  have hAevalEtale : ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom).Etale :=
    etale_of_formallyEtale_poly p hAffineBasic2
      ((MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom) hC hFE
  obtain ⟨c', hc'⟩ := exists_chart_of_etale_polynomial_map p hAffineBasic2 w
    ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
    hC hAevalVar hAevalEtale
  refine ⟨X.basicOpen g, hAffineBasic2, hVU, hxV, c', ?_, ?_, hRightUnit⟩
  · intro i hi
    exact ((hc' i).trans (hw (ULift.up i))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
        (hvProp (ULift.up i) (fun h => hi (congrArg ULift.down h))))
  · exact ((hc' j).trans (hw (ULift.up j))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) hvSpec)

theorem center_normal_crossings_cons2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData) (hN : IsSimpleNormalCrossings p (H :: N)) (hDataZ : CenterHasNormalCrossings p Z N)
    (hLe48 : H ≤ Z) : CenterHasNormalCrossings p Z (H :: N) := by
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hU, hxU, m, c, assignment4, S, m', c', pivot5, assignment5, hZU, hIdealEq13, hInjective40, hChartCompat, hDiag2, hj0⟩ :=
    exists_compatible_charts p Z H N hN hDataZ hLe48 x hx
  obtain ⟨a, ha, j, hjMem13, hIndexCondition, hCoordCondition⟩ :=
    exists_unit_coefficient_combination p hU hxU c assignment4 S c' pivot5 assignment5 Z H N hx hInjective40 hZU hIdealEq13 hDiag2 hj0 hLe48
  have hZIdealEqSpan : Z.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coords hU Z S hZU
  have hIdealPresentation : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.coord2 pivot5} : Set Γ(X, U)) :=
    ideal_eq_span_coord hU c' H pivot5 hIdealEq13
  have hCoordMem15 : ∀ i ∈ S, c.coord2 i ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro i hi
    refine ideal_le_prime_of_mem_support Z hU hxU hx ?_
    rw [hZIdealEqSpan]
    exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨V, hV, hVU, hxV, c2, hNewChart, hNewChartCompat, hNewChartCoords⟩ :=
    exists_chart_replace_coord p hU c hxU S a j hjMem13 hCoordMem15 hIndexCondition
  have hCoordUpdate : c2.coord2 = Function.update
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.coord2 i)) j
      (∑ i ∈ S, (X.presheaf.map (homOfLE hVU).op).hom (a i) *
        (X.presheaf.map (homOfLE hVU).op).hom (c.coord2 i)) := by
    funext i
    by_cases hij : i = j
    · rw [Function.update_apply, if_pos hij, hij, hNewChartCompat, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_mul _ _ _
    · rw [Function.update_apply, if_neg hij]
      exact hNewChart i hij
  have hSpanEq : Ideal.span (c2.coord2 '' (S : Set (Fin m)))
      = Ideal.span ((fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.coord2 i)) ''
        (S : Set (Fin m))) := by
    rw [hCoordUpdate]
    exact span_update_unit_combination
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.coord2 i)) S
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (a i)) j hjMem13 hNewChartCoords
  have hZIdealNewSpan : Z.ideal ⟨V, hV⟩ = Ideal.span (c2.coord2 '' (S : Set (Fin m))) := by
    rw [hSpanEq, ideal_restrict_eq_span_image Z hU hV hVU (c.coord2 '' (S : Set (Fin m))) hZIdealEqSpan,
      Set.image_image]
  have hZNewChartEq : restrictIdeal2 Z V = c2.coordinateIdeal S :=
    restrict_ideal_eq_of_span_coordinates hV c2 Z S hZIdealNewSpan
  have hIdealSpanSingleton : H.ideal ⟨V, hV⟩
      = Ideal.span (c2.coord2 '' ((({j} : Finset (Fin m))) : Set (Fin m))) := by
    rw [Finset.coe_singleton, Set.image_singleton,
      ideal_restrict_eq_span_image H hU hV hVU ({c'.coord2 pivot5} : Set Γ(X, U)) hIdealPresentation,
      Set.image_singleton, ha, ← hNewChartCompat]
  have hCoordIdealSingleton : restrictIdeal2 H V = c2.coordinateIdeal {j} :=
    restrict_ideal_eq_of_span_coordinates hV c2 H {j} hIdealSpanSingleton
  have hShiftedSome : ∀ (i : ℕ) (hi : i < N.length) (t : Fin m), assignment4 i = some t →
      restrictIdeal2 (N[i]'hi) V = c2.coordinateIdeal {t} := by
    intro i hi t hlt
    have htNe6 : t ≠ j := by
      intro hcon
      exact hCoordCondition i hi (by rw [hlt, hcon])
    have hRestrict : restrictIdeal2 (N[i]'hi) U = c.coordinateIdeal {t} := (hInjective40 i hi).2 t hlt
    have hIdealSpan : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.coord2 t} : Set Γ(X, U)) :=
      ideal_eq_span_coord hU c (N[i]'hi) t hRestrict
    have hIdealSpanV : (N[i]'hi).ideal ⟨V, hV⟩
        = Ideal.span (c2.coord2 '' ((({t} : Finset (Fin m))) : Set (Fin m))) := by
      rw [Finset.coe_singleton, Set.image_singleton, hNewChart t htNe6,
        ideal_restrict_eq_span_image (N[i]'hi) hU hV hVU ({c.coord2 t} : Set Γ(X, U)) hIdealSpan,
        Set.image_singleton]
    exact restrict_ideal_eq_of_span_coordinates hV c2 (N[i]'hi) {t} hIdealSpanV
  have hShiftedNone : ∀ (i : ℕ) (hi : i < N.length), assignment4 i = none →
      restrictIdeal2 (N[i]'hi) V = ⊤ := by
    intro i hi hn
    exact restrict_ideal_top_of_le (N[i]'hi) hVU ((hInjective40 i hi).1 hn)
  obtain ⟨coordIndex, hGradZero, hCoordSucc⟩ :
      ∃ seq3 : ℕ → Option (Fin m), seq3 0 = some j ∧ ∀ i : ℕ, seq3 (i + 1) = assignment4 i :=
    ⟨fun i => if i = 0 then some j else assignment4 (i - 1), by simp, fun i => by simp⟩
  refine ⟨V, hxV, m, c2, coordIndex, S, ?_, ?_, ?_, hZNewChartEq⟩
  · intro i hi i' hi' t h1 h2
    rcases i with _ | one_le_I_two
    · rcases i' with _ | hMapAux6
      · rfl
      · exfalso
        rw [hGradZero] at h1
        rw [hCoordSucc hMapAux6] at h2
        have hb : hMapAux6 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        exact hCoordCondition hMapAux6 hb (h2.trans h1.symm)
    · rcases i' with _ | hMapAux6
      · exfalso
        rw [hGradZero] at h2
        rw [hCoordSucc one_le_I_two] at h1
        have hb : one_le_I_two < N.length := by
          simp only [List.length_cons] at hi
          omega
        exact hCoordCondition one_le_I_two hb (h1.trans h2.symm)
      · rw [hCoordSucc one_le_I_two] at h1
        rw [hCoordSucc hMapAux6] at h2
        have hb1 : one_le_I_two < N.length := by
          simp only [List.length_cons] at hi
          omega
        have hb2 : hMapAux6 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        have hee := hChartCompat one_le_I_two hMapAux6 hb1 hb2 t h1 h2
        omega
  · intro i hi hn
    rcases i with _ | one_le_I_two
    · rw [hGradZero] at hn
      exact absurd hn (Option.some_ne_none j)
    · rw [hCoordSucc one_le_I_two] at hn
      have hb : one_le_I_two < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact hShiftedNone one_le_I_two hb hn
  · intro i hi t hs
    rcases i with _ | one_le_I_two
    · rw [hGradZero] at hs
      have htNe6 : t = j := (Option.some.inj hs).symm
      subst htNe6
      exact hCoordIdealSingleton
    · rw [hCoordSucc one_le_I_two] at hs
      have hb : one_le_I_two < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact hShiftedSome one_le_I_two hb t hs

end SchemeGeometry
