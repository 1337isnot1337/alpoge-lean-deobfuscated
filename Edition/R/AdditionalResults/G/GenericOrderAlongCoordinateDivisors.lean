/- Reading edition
Shows that a lower bound on generic order along an irreducible component of a locally
coordinate divisor implies containment in the corresponding divisor ideal power throughout
that component.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatePowerIdeals
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem span_eq_top_of_basic_open_cover {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U))
    (hcov : ∀ x : X, x ∈ U → ∃ t ∈ s, x ∈ X.basicOpen t) :
    Ideal.span s = ⊤ := by
  have hSupEq : (⨆ f : s, X.basicOpen (f : Γ(X, U))) = U := by
    refine le_antisymm (iSup_le fun f => Scheme.basicOpen_le (X := X) (f : Γ(X, U)))
      (SetLike.le_def.mpr ?_)
    intro x hx
    obtain ⟨t, htMem, hxt⟩ := hcov x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, htMem⟩, hxt⟩
  exact (IsAffineOpen.iSup_basicOpen_eq_self_iff hU).mp hSupEq

private theorem exists_mul_mem_of_mem_localized_ideal {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (b : Ideal R) (f : R) (hf : g f ∈ Ideal.map g b) :
    ∃ t ∈ M, t * f ∈ b := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have hf' : algebraMap R S f ∈ Ideal.map (algebraMap R S) b := hf
  obtain ⟨⟨y, m⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)).mp hf'
  rw [← map_mul] at he
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp he
  refine ⟨(c : R) * (m : R), M.mul_mem c.2 m.2, ?_⟩
  have h3 : (c : R) * (m : R) * f = (c : R) * (y : R) := by rw [← hc]; ring
  rw [h3]
  exact b.mul_mem_left _ y.2

private theorem is_unit_of_mem_localizing_submonoid {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (t : R) (ht : t ∈ M) : IsUnit (g t) := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have h1 : IsUnit (algebraMap R S t) := IsLocalization.map_units S (⟨t, ht⟩ : M)
  exact h1

private theorem mem_of_multiplier_span_eq_top {R : Type*} [CommRing R] (b : Ideal R)
    (f : R) (h : Ideal.span {t : R | t * f ∈ b} = ⊤) : f ∈ b := by
  have hC : ∀ g ∈ Ideal.span {t : R | t * f ∈ b}, g * f ∈ b := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y hx hy ihx ihy => simpa [add_mul] using b.add_mem ihx ihy
    | smul a x hx ih => simpa [smul_eq_mul, mul_assoc] using b.mul_mem_left a ih
  have h1 : (1 : R) ∈ Ideal.span {t : R | t * f ∈ b} := by
    rw [h]; exact Submodule.mem_top
  simpa using hC 1 h1

theorem ideal_sheaf_le_iff_stalk_le {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I ≤ J ↔ ∀ x : X, stalkIdeal I x ≤ stalkIdeal J x := by
  refine ⟨fun h x => stalk_ideal_mono h x, fun h => ?_⟩
  rw [Scheme.IdealSheafData.le_def]
  intro U f hf
  have hU : IsAffineOpen U.1 := U.2
  have hlocal : ∀ (x : X) (hx : x ∈ U.1),
      @IsLocalization ↥Γ(X, U.1) _
        (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) _ ((X.presheaf.germ U.1 x hx).hom.toAlgebra) := by
    intro x hx
    exact IsAffineOpen.isLocalization_stalk hU ⟨x, hx⟩
  have hUnitBasicOpen : ∀ (x : X) (hx : x ∈ U.1) (t : Γ(X, U.1)),
      IsUnit ((X.presheaf.germ U.1 x hx).hom t) → x ∈ X.basicOpen t := by
    intro x hx t ht
    exact (Scheme.mem_basicOpen X t x hx).mpr ht
  have key : ∀ (x : X) (hx : x ∈ U.1),
      ∃ t : Γ(X, U.1), t * f ∈ J.ideal U ∧ x ∈ X.basicOpen t := by
    intro x hx
    have hGermMem2 : (X.presheaf.germ U.1 x hx).hom f ∈ stalkIdeal I x := by
      rw [stalk_ideal_eq_germ_map I x U hx]
      exact Ideal.mem_map_of_mem _ hf
    have hmem : (X.presheaf.germ U.1 x hx).hom f ∈
        Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U) := by
      have hh := h x hGermMem2
      rwa [stalk_ideal_eq_germ_map J x U hx] at hh
    obtain ⟨t, htProp, htf⟩ := exists_mul_mem_of_mem_localized_ideal (X.presheaf.germ U.1 x hx).hom
      (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl (hlocal x hx) (J.ideal U) f hmem
    exact ⟨t, htf, hUnitBasicOpen x hx t (is_unit_of_mem_localizing_submonoid
      (X.presheaf.germ U.1 x hx).hom _ (hlocal x hx) t htProp)⟩
  have hSpanTop : Ideal.span {t : Γ(X, U.1) | t * f ∈ J.ideal U} = ⊤ := by
    refine span_eq_top_of_basic_open_cover hU {t : Γ(X, U.1) | t * f ∈ J.ideal U}
      (fun x hx => ?_)
    obtain ⟨t, htf, hxt⟩ := key x hx
    exact ⟨t, htf, hxt⟩
  exact mem_of_multiplier_span_eq_top (J.ideal U) f hSpanTop

theorem not_mem_support_of_restrict_top2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (h : restrictIdeal2 Z U = ⊤) (x : X) (hx : x ∈ U) : x ∉ Z.support := by
  intro hxMem
  obtain ⟨y, hy⟩ : x ∈ Set.range (⇑U.ι) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  have h' : Z.comap U.ι = ⊤ := h
  have h2 := Scheme.IdealSheafData.support_comap Z U.ι
  have h3 : (⇑U.ι) y ∈ Z.support := by
    rw [hy]
    exact hxMem
  have h4 : y ∈ (Z.comap U.ι).support := by
    rw [h2]
    exact h3
  rw [h', Scheme.IdealSheafData.support_top] at h4
  exact h4

def genericOrder3 {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) : ℕ∞ :=
  orderAt I hC.genericPoint

theorem generic_order_eq_order_at {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) :
    genericOrder3 I hC = orderAt I hC.genericPoint := rfl

theorem is_closed_of_maximal_in_support {X : Scheme.{u}} (D : X.IdealSheafData)
    {C : Set X} (hC : IsIrreducible C) (hCSub5 : C ⊆ (D.support : Set X))
    (hMaximal16 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    IsClosed C := by
  have hsupp : IsClosed ((D.support : Set X)) := D.support.2
  have hsub : closure C ⊆ (D.support : Set X) := closure_minimal hCSub5 hsupp
  have heq : closure C = C := hMaximal16 (closure C) hC.closure subset_closure hsub
  rw [← heq]
  exact isClosed_closure

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

theorem stalk_eq_span_coord_germ {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) (y : X) (hy : y ∈ V) :
    stalkIdeal D y =
      Ideal.span ({(X.presheaf.germ V y hy).hom (c.coord2 j)} : Set (X.presheaf.stalk y)) := by
  have h1 : stalkIdeal D y = Ideal.map (X.presheaf.germ V y hy).hom (D.ideal ⟨V, hV⟩) :=
    stalk_ideal_eq_germ_map D y ⟨V, hV⟩ hy
  have h2 : D.ideal ⟨V, hV⟩ = Ideal.span (c.coord2 '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
    EtaleCoordinateChart.ideal_eq_span_coords c hV D {j} hD
  rw [h1, h2, Ideal.map_span]
  simp

theorem coord_mem_prime_of_mem_support {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) (y : X) (hy : y ∈ V) (hySupp : y ∈ D.support) :
    c.coord2 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hcon
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal := hV.isLocalization_stalk ⟨y, hy⟩
  have hunit : IsUnit ((X.presheaf.germ V y hy).hom (c.coord2 j)) :=
    IsLocalization.map_units (S := X.presheaf.stalk y)
      (M := (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨c.coord2 j, hcon⟩
  refine (mem_support_iff_stalk_ne_top D y).mp hySupp ?_
  rw [stalk_eq_span_coord_germ p hV c j D hD y hy]
  exact Ideal.span_singleton_eq_top.mpr hunit

private theorem is_unit_germ_iff_not_mem_prime {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (y : Y) (hy : y ∈ W) (f : Γ(Y, W)) :
    IsUnit ((Y.presheaf.germ W y hy).hom f) ↔ f ∉ (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  let _ : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) := (Y.presheaf.germ W y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) (hW.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hW.isLocalization_stalk ⟨y, hy⟩
  constructor
  · intro hu hmem
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (↥(Y.presheaf.stalk y))
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal f).mp hu hmem
  · intro hmem
    exact IsLocalization.map_units (S := Y.presheaf.stalk y)
      (M := (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨f, hmem⟩

private theorem prime_ideal_le_of_specializes {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (a b : Y) (ha : a ∈ W) (hb : b ∈ W) (h : a ⤳ b) :
    (hW.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hW.primeIdealOf ⟨b, hb⟩).asIdeal := by
  intro f hf
  by_contra hcon
  have hb' : b ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f b hb).mpr ((is_unit_germ_iff_not_mem_prime hW b hb f).mpr hcon)
  have ha' : a ∈ Y.basicOpen f := h.mem_open (Y.basicOpen f).isOpen hb'
  exact ((is_unit_germ_iff_not_mem_prime hW a ha f).mp
    ((Scheme.mem_basicOpen Y f a ha).mp ha')) hf

private theorem is_prime_span_coord_germ {Y : Scheme.{u}} {K : Type u} [Field K]
    {pr : Y ⟶ Spec (CommRingCat.of K)} {W : Y.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (c : EtaleCoordinateChart pr W n) (j : Fin n) (y : Y) (hy : y ∈ W)
    (hCoordEq31 : c.coord2 j ∈ (hW.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (Ideal.span ({(Y.presheaf.germ W y hy).hom (c.coord2 j)} :
      Set (Y.presheaf.stalk y))).IsPrime := by
  let polyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) := c.algebra
  have hEtale : Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) :=
    c.algebra_etale hW
  let stalkAlgebra : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) :=
    (Y.presheaf.germ W y hy).hom.toAlgebra
  have hPointPrime : ((hW.primeIdealOf ⟨y, hy⟩).asIdeal).IsPrime :=
    (hW.primeIdealOf ⟨y, hy⟩).isPrime
  have hLocalization : IsLocalization.AtPrime (Y.presheaf.stalk y)
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal := hW.isLocalization_stalk ⟨y, hy⟩
  have hCoordEq11 : coordinateImage K n (Γ(Y, W)) j = c.coord2 j := by
    rw [coordinate_image_def]
    exact EtaleCoordinateChart.polynomial_map_X c j
  have h := localized_coordinate_span_isPrime K n (Γ(Y, W))
    ((hW.primeIdealOf ⟨y, hy⟩).asIdeal) (Y.presheaf.stalk y) j
    (by rw [hCoordEq11]; exact hCoordEq31)
  rw [hCoordEq11] at h
  exact h

theorem minimal_prime_eq_comap_coord_germ {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (hEtaMem13 : η ∈ D.support)
    (hBoundaryCard : ∀ P : Ideal Γ(X, V), P.IsPrime → c.coord2 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
          Set (X.presheaf.stalk x))) := by
  have hCoordMemPrime : c.coord2 j ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    coord_mem_prime_of_mem_support p hV c j D hD η hη hEtaMem13
  have hFloorLe : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    prime_ideal_le_of_specializes hV η x hη hx hspec
  have hMemSpan10 : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
      Set (X.presheaf.stalk x))).IsPrime :=
    is_prime_span_coord_germ hV c j x hx (hFloorLe hCoordMemPrime)
  have hPprime : (Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
        Set (X.presheaf.stalk x)))).IsPrime := inferInstance
  have htP : c.coord2 j ∈ Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
        Set (X.presheaf.stalk x))) := by
    rw [Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  have hMapSpan : Ideal.map (X.presheaf.germ V x hx).hom
      (Ideal.span ({c.coord2 j} : Set Γ(X, V)))
      = Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
        Set (X.presheaf.stalk x)) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hloc : @IsLocalization ↥Γ(X, V) _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      ↥(X.presheaf.stalk x) _ ((X.presheaf.germ V x hx).hom.toAlgebra) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hTransformLe2 : Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
        Set (X.presheaf.stalk x)))
      ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    rw [Ideal.mem_comap, ← hMapSpan] at ha
    obtain ⟨s, hs, hsa⟩ := exists_mul_mem_of_mem_localized_ideal (X.presheaf.germ V x hx).hom
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl hloc
      (Ideal.span ({c.coord2 j} : Set Γ(X, V))) a ha
    have hs' : s ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hs
    have hsq : s ∉ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := fun hcon => hs' (hFloorLe hcon)
    have hle : Ideal.span ({c.coord2 j} : Set Γ(X, V)) ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr hCoordMemPrime
    exact ((hV.primeIdealOf ⟨η, hη⟩).isPrime.mem_or_mem (hle hsa)).resolve_left hsq
  exact (hBoundaryCard _ hPprime htP hTransformLe2).symm

theorem stalk_eq_maximal_of_minimal_prime {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) (x η : X) (_hx : x ∈ V) (hη : η ∈ V)
    (hRel8 : η ⤳ x) (hEtaMem13 : η ∈ D.support)
    (hBoundaryCard : ∀ P : Ideal Γ(X, V), P.IsPrime → c.coord2 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    stalkIdeal D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) :=
    (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := hV.isLocalization_stalk ⟨η, hη⟩
  have halg : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have hMemSpan10 : stalkIdeal D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.coord2 j)} : Set (X.presheaf.stalk η)) :=
    stalk_eq_span_coord_germ p hV c j D hD η hη
  have hPrimeEq : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V η hη).hom
        (Ideal.span ({(X.presheaf.germ V η hη).hom (c.coord2 j)} :
          Set (X.presheaf.stalk η))) :=
    minimal_prime_eq_comap_coord_germ p hV c j D hD η η hη hη specializes_rfl hEtaMem13 hBoundaryCard
  have hNonzero : stalkIdeal D η ≠ ⊤ := (mem_support_iff_stalk_ne_top D η).mp hEtaMem13
  have hsub : Ideal.comap (X.presheaf.germ V η hη).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk η)) ≤
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V η hη).hom a) :=
      IsLocalization.map_units (S := X.presheaf.stalk η)
        (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) ⟨a, hcon⟩
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    exact ha hunit
  have h1 : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
      (Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η)))
      = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    IsLocalization.map_under (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk η) _
  refine le_antisymm (IsLocalRing.le_maximalIdeal hNonzero) ?_
  rw [hMemSpan10, ← h1, Ideal.map_le_iff_le_comap, halg]
  exact le_trans hsub (le_of_eq hPrimeEq)

private theorem cancel_mul_mem_prime_element_pow {A : Type*} [CommRing A] (τ : A)
    (hprime : (Ideal.span ({τ} : Set A)).IsPrime) (hnzd : τ ∈ nonZeroDivisors A) (a : ℕ) :
    ∀ s f : A, s ∉ Ideal.span ({τ} : Set A) →
      s * f ∈ Ideal.span ({τ ^ a} : Set A) → f ∈ Ideal.span ({τ ^ a} : Set A) := by
  induction a with
  | zero =>
      intro s f _ _
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  | succ b ih =>
      intro s f hs hMemSpan
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hMemSpan
      have hMulSpec : s * f ∈ Ideal.span ({τ} : Set A) := by
        refine Ideal.mem_span_singleton.mpr ⟨τ ^ b * d, ?_⟩
        rw [hd]
        ring
      have hf1 : f ∈ Ideal.span ({τ} : Set A) := (hprime.mem_or_mem hMulSpec).resolve_left hs
      obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton.mp hf1
      have hMulZero : (s * f' - τ ^ b * d) * τ = 0 := by
        have h2 : (s * f' - τ ^ b * d) * τ = s * (τ * f') - τ ^ (b + 1) * d := by ring
        rw [h2, hd, sub_self]
      have hsf' : s * f' = τ ^ b * d :=
        eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp hnzd).2 _ hMulZero)
      have hf' : f' ∈ Ideal.span ({τ ^ b} : Set A) :=
        ih s f' hs (Ideal.mem_span_singleton.mpr ⟨d, hsf'⟩)
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hf'
      refine Ideal.mem_span_singleton.mpr ⟨e, ?_⟩
      rw [he]
      ring

theorem stalk_le_coord_pow_of_order_at_minimal {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (hEtaMem13 : η ∈ D.support)
    (hBoundaryCard : ∀ P : Ideal Γ(X, V), P.IsPrime → c.coord2 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ orderAt I η) :
    stalkIdeal I x ≤ stalkIdeal D x ^ a := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) := (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η) (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    hV.isLocalization_stalk ⟨η, hη⟩
  have hAlgebraMapGerm : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have hPrimeIdealEq2 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} : Set (X.presheaf.stalk x))) :=
    minimal_prime_eq_comap_coord_germ p hV c j D hD x η hx hη hspec hEtaMem13 hBoundaryCard
  have hFloorLe : ∀ z : Γ(X, V), (X.presheaf.germ V x hx).hom z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} : Set (X.presheaf.stalk x)) →
      z ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro z hz
    rw [hPrimeIdealEq2]
    exact hz
  have hGermSpan : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
      Set (X.presheaf.stalk x))) ≠ ⊤ := by
    intro hcon
    have h1 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal = ⊤ := by
      rw [hPrimeIdealEq2, hcon, Ideal.comap_top]
    exact (hV.primeIdealOf ⟨η, hη⟩).isPrime.ne_top h1
  have hqp : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro r hr
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V x hx).hom r) :=
      IsLocalization.map_units (S := X.presheaf.stalk x)
        (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) ⟨r, hcon⟩
    have hGermMemSpan : (X.presheaf.germ V x hx).hom r ∈
        Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} : Set (X.presheaf.stalk x)) := by
      rw [hPrimeIdealEq2] at hr
      exact hr
    exact hGermSpan (Ideal.eq_top_of_isUnit_mem _ hGermMemSpan hunit)
  have hdisj : Disjoint ((hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl : Set (Γ(X, V)))
      ((hV.primeIdealOf ⟨η, hη⟩).asIdeal : Set (Γ(X, V))) := by
    rw [Set.disjoint_left]
    intro r hr hr'
    have hr1 : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hr
    exact hr1 (hqp hr')
  have hGenericPrimeEq : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} : Set (X.presheaf.stalk x))) :=
    hPrimeIdealEq2
  have hMapEq : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} : Set (X.presheaf.stalk x)) := by
    rw [hGenericPrimeEq]
    exact IsLocalization.map_under (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x) _
  have hprime : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} :
      Set (X.presheaf.stalk x))).IsPrime := by
    rw [← hMapEq]
    exact IsLocalization.isPrime_of_isPrime_disjoint
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal (hV.primeIdealOf ⟨η, hη⟩).isPrime hdisj
  have hnzd : (X.presheaf.germ V x hx).hom (c.coord2 j) ∈
      nonZeroDivisors (X.presheaf.stalk x) :=
    IsLocalization.nonZeroDivisors_le_comap (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) (coord_mem_non_zero_divisors hV c j)
  have hStalkIdealX : stalkIdeal D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} : Set (X.presheaf.stalk x)) :=
    stalk_eq_span_coord_germ p hV c j D hD x hx
  have hStalkIdealEta : stalkIdeal D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.coord2 j)} : Set (X.presheaf.stalk η)) :=
    stalk_eq_span_coord_germ p hV c j D hD η hη
  have hStalkEqMaximal : stalkIdeal D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    stalk_eq_maximal_of_minimal_prime p hV c j D hD x η hx hη hspec hEtaMem13 hBoundaryCard
  have hStalkLeMaximalPow : stalkIdeal I η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a :=
    (le_order_at_iff_stalk_le_pow I η a).mp ha
  have hMaxPowEq : IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a =
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.coord2 j ^ a} : Set (Γ(X, V)))) := by
    rw [← hStalkEqMaximal, hStalkIdealEta, Ideal.span_singleton_pow, Ideal.map_span, hAlgebraMapGerm]
    simp [Set.image_singleton, map_pow]
  rw [hStalkIdealX, Ideal.span_singleton_pow, stalk_ideal_eq_germ_map I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap]
  have hGermMem : (X.presheaf.germ V η hη).hom g ∈ stalkIdeal I η :=
    germ_mem_stalk_ideal I η ⟨V, hV⟩ hη hg
  have hGermMemMap : (X.presheaf.germ V η hη).hom g ∈
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.coord2 j ^ a} : Set (Γ(X, V)))) := by
    rw [← hMaxPowEq]
    exact hStalkLeMaximalPow hGermMem
  obtain ⟨w, hw⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) (S := X.presheaf.stalk η)).mp hGermMemMap
  have hw' : algebraMap (Γ(X, V)) (X.presheaf.stalk η) (g * (w.2 : Γ(X, V))) =
      algebraMap (Γ(X, V)) (X.presheaf.stalk η) ((w.1 : Γ(X, V))) := by
    rw [map_mul]
    exact hw
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
    (S := X.presheaf.stalk η)).mp hw'
  have hMemCompl : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∈
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl := Submonoid.mul_mem _ cc.2 w.2.2
  have hMulMemSpan : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g ∈
      Ideal.span ({c.coord2 j ^ a} : Set (Γ(X, V))) := by
    have heq : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g = (cc : Γ(X, V)) * (w.1 : Γ(X, V)) := by
      rw [← hcc]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ w.1.2
  have hGermNotMem : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∉
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j)} : Set (X.presheaf.stalk x)) := by
    intro hcon
    exact hMemCompl (hFloorLe _ hcon)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hMulMemSpan
  have hA : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) *
      (X.presheaf.germ V x hx).hom g ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 j) ^ a} : Set (X.presheaf.stalk x)) := by
    refine Ideal.mem_span_singleton.mpr ⟨(X.presheaf.germ V x hx).hom d, ?_⟩
    rw [← map_mul, hd, map_mul, map_pow]
  exact cancel_mul_mem_prime_element_pow _ hprime hnzd a _ _ hGermNotMem hA

private theorem specializes_of_prime_ideal_le {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) (a b : Y) (ha : a ∈ V) (hb : b ∈ V)
    (h : (hV.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hV.primeIdealOf ⟨b, hb⟩).asIdeal) : a ⤳ b := by
  rw [specializes_iff_mem_closure, mem_closure_iff]
  intro W hWOpen hbW
  have hbMemW : b ∈ (⟨W, hWOpen⟩ : Y.Opens) := hbW
  obtain ⟨f, hfLe, hbf⟩ :=
    hV.exists_basicOpen_le (⟨b, hbMemW⟩ : ↥(⟨W, hWOpen⟩ : Y.Opens)) hb
  have hfb : f ∉ (hV.primeIdealOf ⟨b, hb⟩).asIdeal :=
    (is_unit_germ_iff_not_mem_prime hV b hb f).mp ((Scheme.mem_basicOpen Y f b hb).mp hbf)
  have hfNotMem : f ∉ (hV.primeIdealOf ⟨a, ha⟩).asIdeal := fun hcon => hfb (h hcon)
  have haf : a ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f a ha).mpr ((is_unit_germ_iff_not_mem_prime hV a ha f).mpr hfNotMem)
  exact ⟨a, SetLike.le_def.mp hfLe haf, rfl⟩

private theorem exists_point_of_affine_prime2 {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)
    (P : Ideal Γ(Y, V)) (hP : P.IsPrime) :
    ∃ (ξ : Y) (hξ : ξ ∈ V), (hV.primeIdealOf ⟨ξ, hξ⟩).asIdeal = P := by
  have hsub : Set.range hV.fromSpec.base ⊆ (V : Set Y) := hV.range_fromSpec.subset
  have hmem : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) ∈ V :=
    hsub (Set.mem_range_self _)
  refine ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem, ?_⟩
  have h1 : hV.fromSpec.base (hV.primeIdealOf
      ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩) =
      hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) :=
    hV.fromSpec_primeIdealOf ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩
  exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h1)

theorem exists_chart_with_minimal_generic_prime (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j})
    {C : Set X} (hC : IsIrreducible C) (hCSub5 : C ⊆ (D.support : Set X))
    (hMaximal16 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (hη : hC.genericPoint ∈ V) (n : ℕ)
      (c : EtaleCoordinateChart p V n) (j : Fin n),
      restrictIdeal2 D V = c.coordinateIdeal {j} ∧ hC.genericPoint ⤳ x ∧
        hC.genericPoint ∈ D.support ∧
        ∀ P : Ideal Γ(X, V), P.IsPrime → c.coord2 j ∈ P →
          P ≤ (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal →
          P = (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal := by
  have hClosedC : IsClosed C := is_closed_of_maximal_in_support D hC hCSub5 hMaximal16
  have hClosureEq : closure ({hC.genericPoint} : Set X) = closure C :=
    (QuasiSober.sober hC.closure isClosed_closure).choose_spec
  have hgen : closure ({hC.genericPoint} : Set X) = C := by
    rw [hClosureEq]
    exact hClosedC.closure_eq
  have hGenMem : hC.genericPoint ∈ C := by
    have h1 : hC.genericPoint ∈ closure ({hC.genericPoint} : Set X) := subset_closure rfl
    rwa [hgen] at h1
  have hspec : hC.genericPoint ⤳ x := by
    have h1 : x ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact hx
    exact specializes_iff_mem_closure.mpr h1
  obtain ⟨U, hxU, n, c, hLocalSpec⟩ := hloc x
  have hxSupport : x ∈ D.support := hCSub5 hx
  have hNonzero : ¬ (restrictIdeal2 D U = ⊤) := fun htop =>
    not_mem_support_of_restrict_top2 D U htop x hxU hxSupport
  obtain ⟨j, hjSpec⟩ := hLocalSpec.resolve_left hNonzero
  obtain ⟨W, hxW, hW⟩ := Scheme.exists_affine_open_mem2 x
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le (⟨x, hxU⟩ : ↥U) hxW
  have hBasicAffine : IsAffineOpen (X.basicOpen f) := hW.basicOpen f
  have hVU : X.basicOpen f ≤ U := hfU
  have hxV : x ∈ X.basicOpen f := hxf
  have hGenericBasic : hC.genericPoint ∈ X.basicOpen f := hspec.mem_open (X.basicOpen f).isOpen hxV
  have hRestrictEq : restrictIdeal2 D (X.basicOpen f) = (c.restrict2 hVU).coordinateIdeal {j} :=
    restrict_coordinate_ideal_of_le hVU c D {j} hjSpec
  refine ⟨X.basicOpen f, hBasicAffine, hxV, hGenericBasic, n, c.restrict2 hVU, j, hRestrictEq, hspec, hCSub5 hGenMem, ?_⟩
  intro P hP hCoordEq31 hTransformLe2
  obtain ⟨ξ, hXiDomain, hXiSpec⟩ := exists_point_of_affine_prime2 hBasicAffine P hP
  have hXiMemSupport : ξ ∈ D.support := by
    rw [mem_support_iff_stalk_ne_top,
      stalk_eq_span_coord_germ p hBasicAffine (c.restrict2 hVU) j D hRestrictEq ξ hXiDomain]
    intro htop
    have hu := Ideal.span_singleton_eq_top.mp htop
    have hnot :=
      (is_unit_germ_iff_not_mem_prime hBasicAffine ξ hXiDomain ((c.restrict2 hVU).coord2 j)).mp hu
    rw [hXiSpec] at hnot
    exact hnot hCoordEq31
  have hSpecializes : ξ ⤳ hC.genericPoint :=
    specializes_of_prime_ideal_le hBasicAffine ξ hC.genericPoint hXiDomain hGenericBasic
      (by rw [hXiSpec]; exact hTransformLe2)
  have hXiClosureSubset : closure ({ξ} : Set X) ⊆ (D.support : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr hXiMemSupport) D.support.2
  have hCSubsetXiClosure : C ⊆ closure ({ξ} : Set X) := by
    have h1 : closure ({hC.genericPoint} : Set X) ⊆ closure ({ξ} : Set X) :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hSpecializes))
        isClosed_closure
    rwa [hgen] at h1
  have hClosureXi : closure ({ξ} : Set X) = C :=
    hMaximal16 _ isIrreducible_singleton.closure hCSubsetXiClosure hXiClosureSubset
  have hXiMemC : ξ ∈ C := by
    have h1 : ξ ∈ closure ({ξ} : Set X) := subset_closure rfl
    rwa [hClosureXi] at h1
  have hGenericSpecializesXi : hC.genericPoint ⤳ ξ := by
    have h1 : ξ ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact hXiMemC
    exact specializes_iff_mem_closure.mpr h1
  have hPrimeLe : (hBasicAffine.primeIdealOf ⟨hC.genericPoint, hGenericBasic⟩).asIdeal ≤ P := by
    rw [← hXiSpec]
    exact prime_ideal_le_of_specializes hBasicAffine hC.genericPoint ξ hGenericBasic hXiDomain hGenericSpecializesXi
  exact le_antisymm hTransformLe2 hPrimeLe

theorem stalk_le_divisor_pow_of_generic_order (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j})
    {C : Set X} (hC : IsIrreducible C) (hCSub5 : C ⊆ (D.support : Set X))
    (hMaximal16 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ orderAt I hC.genericPoint)
    (x : X) (hx : x ∈ C) :
    stalkIdeal I x ≤ stalkIdeal D x ^ a := by
  obtain ⟨V, hV, hxV, hGenericBasic, n, c, j, hD, hspec, hEtaMem13, hBoundaryCard⟩ :=
    exists_chart_with_minimal_generic_prime p D hloc hC hCSub5 hMaximal16 x hx
  exact stalk_le_coord_pow_of_order_at_minimal p hV c j D hD x hC.genericPoint hxV hGenericBasic hspec
    hEtaMem13 hBoundaryCard I a ha

theorem generic_stalk_eq_maximal_ideal (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j})
    {C : Set X} (hC : IsIrreducible C) (hCSub5 : C ⊆ (D.support : Set X))
    (hMaximal16 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    stalkIdeal D hC.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.genericPoint) := by
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨V, hV, hxV, hGenericBasic, n, c, j, hD, hspec, hEtaMem13, hBoundaryCard⟩ :=
    exists_chart_with_minimal_generic_prime p D hloc hC hCSub5 hMaximal16 x hx
  exact stalk_eq_maximal_of_minimal_prime p hV c j D hD x hC.genericPoint hxV hGenericBasic hspec
    hEtaMem13 hBoundaryCard

theorem generic_stalk_not_le_succ_pow (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j})
    {C : Set X} (hC : IsIrreducible C) (hCSub5 : C ⊆ (D.support : Set X))
    (hMaximal16 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : orderAt I hC.genericPoint = (a : ℕ∞)) :
    ¬ stalkIdeal I hC.genericPoint ≤ stalkIdeal D hC.genericPoint ^ (a + 1) := by
  intro hcon
  rw [generic_stalk_eq_maximal_ideal p D hloc hC hCSub5 hMaximal16] at hcon
  have h : ((a + 1 : ℕ) : ℕ∞) ≤ orderAt I hC.genericPoint :=
    (le_order_at_iff_stalk_le_pow I hC.genericPoint (a + 1)).mpr hcon
  rw [ha] at h
  have h2 : (a : ℕ∞) < ((a + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self a
  exact absurd h (not_le.mpr h2)

end SchemeGeometry
