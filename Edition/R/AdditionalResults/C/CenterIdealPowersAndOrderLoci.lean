/- Reading edition
Uses affine coordinate charts to show that containment in a power of a normal crossings
center ideal is equivalent to the corresponding order bound along its support in smooth
characteristic zero settings.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.EulerDerivationAndIdealOrder
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

theorem support_subset_order_locus_of_le_pow {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (h : I ≤ Z ^ m) : (Z.support : Set X) ⊆ orderLocus I m := by
  intro x hx
  rw [mem_order_locus_iff_stalk_le_pow]
  have h1 : stalkIdeal I x ≤ stalkIdeal (Z ^ m) x := stalk_ideal_mono h x
  rw [stalk_ideal_pow] at h1
  refine h1.trans (Ideal.pow_right_mono ?_ m)
  exact (mem_support_iff_stalk_le_maximal Z x).mp hx

private theorem mem_support_iff_le_prime_ideal {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  rw [mem_support_iff_stalk_le_maximal, stalk_ideal_eq_germ_map I (x : X) ⟨U, hU⟩ x.2]
  constructor
  · intro hle y hy
    have h2 : (X.presheaf.germ U (x : X) x.2).hom y ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (x : X)) := hle (Ideal.mem_map_of_mem _ hy)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mp h2
  · intro hle
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mpr (hle hy)

private theorem prime_ideal_of_surjective {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : ∃ x : U, hU.primeIdealOf x = q := by
  have hmem : hU.fromSpec.base q ∈ U := by
    have h1 : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  refine ⟨⟨hU.fromSpec.base q, hmem⟩, ?_⟩
  have hinj : Function.Injective hU.fromSpec.base := hU.fromSpec.isOpenEmbedding.injective
  apply hinj
  exact hU.fromSpec_primeIdealOf ⟨hU.fromSpec.base q, hmem⟩

private theorem not_mem_prime_of_mem_basic_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (g : Γ(X, U)) (x : U) (hxg : (x : X) ∈ X.basicOpen g) :
    g ∉ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  have hunit : IsUnit ((X.presheaf.germ U (x : X) x.2).hom g) :=
    (X.mem_basicOpen g (x : X) x.2).mp hxg
  intro hmem
  have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal g).mpr hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 hunit

private theorem ideal_le_radical_of_support_subset {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (Z J : X.IdealSheafData) (hRadical8 : (Z.ideal ⟨U, hU⟩).IsRadical)
    (hsupp : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ J.support) :
    J.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
  have hRadical : (Z.ideal ⟨U, hU⟩).radical = Z.ideal ⟨U, hU⟩ := hRadical8.radical
  rw [← hRadical, Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro q ⟨hqMem, hqU⟩
  obtain ⟨x, hxq⟩ := prime_ideal_of_surjective hU ⟨q, hqU⟩
  have hxqAux : (hU.primeIdealOf x).asIdeal = q := congrArg PrimeSpectrum.asIdeal hxq
  have hxZ : (x : X) ∈ Z.support := by
    refine (mem_support_iff_le_prime_ideal Z hU x).mpr ?_
    rw [hxqAux]
    exact hqMem
  have hxJ := hsupp (x : X) hxZ x.2
  have hfin := (mem_support_iff_le_prime_ideal J hU x).mp hxJ
  rw [hxqAux] at hfin
  exact hfin

private theorem ideal_eq_top_of_disjoint_support {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : X.affineOpens) (hW : ∀ y : X, y ∈ W.1 → y ∉ Z.support) : Z.ideal W = ⊤ := by
  by_contra hNonzero
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hNonzero
  have : P.IsPrime := hP.isPrime
  obtain ⟨x, hxq⟩ := prime_ideal_of_surjective W.2 ⟨P, hP.isPrime⟩
  have hxqAux : (W.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
  refine hW (x : X) x.2 ?_
  refine (mem_support_iff_le_prime_ideal Z W.2 x).mpr ?_
  rw [hxqAux]
  exact hle

private theorem le_pow_of_basic_open_cover {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (hloc : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 →
      ∃ g : Γ(X, V.1), x ∈ X.basicOpen g ∧
        I.ideal (X.affineBasicOpen g) ≤ Z.ideal (X.affineBasicOpen g) ^ m) :
    I ≤ Z ^ m := by
  have key : ∀ V : X.affineOpens, I.ideal V ≤ (Z ^ m).ideal V := by
    intro V
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    intro a ha
    by_contra hcon
    have hcol : ((Z.ideal V) ^ m).colon (Ideal.span {a}) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Γ(X, V.1)) ∈ ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
        rw [htop]; exact Submodule.mem_top
      have h2 := Submodule.mem_colon.mp h1 a (Ideal.mem_span_singleton_self a)
      rw [smul_eq_mul, one_mul] at h2
      exact hcon h2
    obtain ⟨P, hP, hKLe⟩ := Ideal.exists_le_maximal _ hcol
    have : P.IsPrime := hP.isPrime
    obtain ⟨x, hxq⟩ := prime_ideal_of_surjective V.2 ⟨P, hP.isPrime⟩
    have hxqAux : (V.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
    obtain ⟨g, hxg, hgSpec⟩ := hloc V (x : X) x.2
    have hgNotMem : g ∉ P := by
      have hg := not_mem_prime_of_mem_basic_open V.2 g x hxg
      rw [hxqAux] at hg
      exact hg
    let _ : Algebra Γ(X, V.1) Γ(X, X.basicOpen g) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := V.2.isLocalization_basicOpen g
    have hI : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (I.ideal V) =
        I.ideal (X.affineBasicOpen g) := I.map_ideal_basicOpen V g
    have hDataZ : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (Z.ideal V) =
        Z.ideal (X.affineBasicOpen g) := Z.map_ideal_basicOpen V g
    have hmem : (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) a ∈
        Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) ((Z.ideal V) ^ m) := by
      rw [Ideal.map_pow, hDataZ]
      exact hgSpec (hI ▸ Ideal.mem_map_of_mem _ ha)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)] at hmem
    obtain ⟨⟨numer, scaleChain⟩, heq⟩ := hmem
    rw [← map_mul] at heq
    obtain ⟨tm, hct⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
      Γ(X, X.basicOpen g)).mp heq
    have hScaledMem : ((tm : Γ(X, V.1)) * (scaleChain : Γ(X, V.1))) * a ∈ (Z.ideal V) ^ m := by
      have h3 : ((tm : Γ(X, V.1)) * (scaleChain : Γ(X, V.1))) * a
          = (tm : Γ(X, V.1)) * (a * (scaleChain : Γ(X, V.1))) := by ring
      rw [h3, hct]
      exact Ideal.mul_mem_left _ _ numer.2
    have hProdMem5 : ((tm : Γ(X, V.1)) * (scaleChain : Γ(X, V.1))) ∈
        ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
      refine Submodule.mem_colon.mpr ?_
      intro q hq
      obtain ⟨cc, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      have h4 : ((tm : Γ(X, V.1)) * (scaleChain : Γ(X, V.1))) • (cc * a)
          = cc * (((tm : Γ(X, V.1)) * (scaleChain : Γ(X, V.1))) * a) := by
        rw [smul_eq_mul]; ring
      rw [h4]
      exact Ideal.mul_mem_left _ _ hScaledMem
    obtain ⟨i, hi⟩ := tm.2
    obtain ⟨j, hj⟩ := scaleChain.2
    have hProdPow : (tm : Γ(X, V.1)) * (scaleChain : Γ(X, V.1)) = g ^ (i + j) := by
      rw [← hi, ← hj, pow_add]
    have hPowMem : g ^ (i + j) ∈ P := hProdPow ▸ hKLe hProdMem5
    exact hgNotMem (hP.isPrime.mem_of_pow_mem _ hPowMem)
  exact key

private theorem is_unit_nat_cast_of_pos_char_zero (k : Type*) [Field k] [CharZero k]
    (R : Type*) [CommRing R] [Algebra k R] {r : ℕ} (hr : 1 ≤ r) : IsUnit ((r : ℕ) : R) := by
  have h0 : ((r : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((r : ℕ) : R) = algebraMap k R ((r : ℕ) : k) := (map_natCast (algebraMap k R) r).symm
  rw [h1]
  exact IsUnit.map (algebraMap k R) (IsUnit.mk0 ((r : ℕ) : k) h0)

theorem coordinate_ideal_is_radical {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (Z : X.IdealSheafData) (S : Finset (Fin n))
    (h : restrictIdeal2 Z U = c.coordinateIdeal S) :
    (Z.ideal ⟨U, hU⟩).IsRadical := by
  classical
  have hMapIdeal : Ideal.map c.polynomialMap (polynomialCoordinateIdeal k n S) = Z.ideal ⟨U, hU⟩ :=
    c.map_polynomial_coordinate_ideal hU Z S h
  have hg := etale_remaining_variables_quotient k n S c.polynomialMap (c.polynomial_map_etale hU)
    (Z.ideal ⟨U, hU⟩) hMapIdeal.symm
  let _ : Algebra (affineCoordinateRing k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
    RingHom.toAlgebra
      (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.polynomialMap).comp (includeRemainingVariables k n S).toRingHom)
  have : Algebra.Etale (affineCoordinateRing k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := hg
  have hReduced : IsReduced (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := by
    refine isReduced_ofLocalizationMaximal _ ?_
    intro q hq
    have : q.IsPrime := hq.isPrime
    have := regular_local_etale_at_prime k (n - S.card)
      (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) q
    have : IsDomain (Localization.AtPrime q) := inferInstance
    exact ⟨fun x hx => hx.eq_zero⟩
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr hReduced

theorem le_coord_pow_of_order_on_affine {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (Z : X.IdealSheafData)
    (S : Finset (Fin n)) (h : restrictIdeal2 Z U = c.coordinateIdeal S) (m : ℕ)
    (I : X.IdealSheafData)
    (hSplit23 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ orderLocus I m) :
    I.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  let baseAlgebra : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have hTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.is_scalar_tower
  have hEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.algebra_formally_etale hU
  let xs : {i : Fin n // i ∈ S} → Γ(X, U) := fun i => c.coord2 i.1
  let partialDeriv : {i : Fin n // i ∈ S} → Derivation k Γ(X, U) Γ(X, U) :=
    fun i => CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1)
  have hD : ∀ i j : {i : Fin n // i ∈ S}, partialDeriv i (xs j) = if i = j then 1 else 0 := by
    intro i j
    show (CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1))
        (c.coord2 j.1) = if i = j then 1 else 0
    rw [← c.algebra_coord_eq_chart_coord j.1, CoordinateDerivations2.partial_derivation_coord]
    have hiff : (ULift.up.{u} i.1 = ULift.up.{u} j.1) ↔ i = j := by
      constructor
      · intro hh
        exact Subtype.ext (congrArg ULift.down hh)
      · intro hh
        rw [hh]
    by_cases hij : i = j
    · rw [if_pos (hiff.mpr hij), if_pos hij]
    · rw [if_neg (fun hh => hij (hiff.mp hh)), if_neg hij]
  have hrange : Set.range xs = c.coord2 '' (S : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hSpanEq : Ideal.span (Set.range xs) = Z.ideal ⟨U, hU⟩ := by
    rw [hrange, c.ideal_eq_span_coords hU Z S h]
  have hunit : ∀ r : ℕ, 1 ≤ r → IsUnit ((r : ℕ) : Γ(X, U)) := by
    intro r hr
    exact is_unit_nat_cast_of_pos_char_zero k Γ(X, U) hr
  have hbase : iteratedDerivIdeal k (m - 1) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ := by
    have h1 : (iteratedDerivIdealSheaf k p (m - 1) I).ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
      refine ideal_le_radical_of_support_subset hU Z (iteratedDerivIdealSheaf k p (m - 1) I)
        (coordinate_ideal_is_radical p hU c Z S h) ?_
      intro y hy hyU
      have h2 : ((iteratedDerivIdealSheaf k p (m - 1) I).support : Set X) = orderLocus I m :=
        support_iterated_deriv_eq_order_locus k p I hm
      have h3 : y ∈ orderLocus I m := hSplit23 y hy hyU
      rw [← h2] at h3
      exact h3
    calc iteratedDerivIdeal k (m - 1) (I.ideal ⟨U, hU⟩)
        = (iteratedDerivIdealSheaf k p (m - 1) I).ideal ⟨U, hU⟩ :=
          (iteratedDerivIdealSheaf_ideal k p (m - 1) I ⟨U, hU⟩).symm
      _ ≤ Z.ideal ⟨U, hU⟩ := h1
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      iteratedDerivIdeal k (m - j) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ ^ j := by
    intro j
    induction j with
    | zero => intro hj; exact absurd hj (by omega)
    | succ j ih =>
      intro _ hjm
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simpa using hbase
      · intro f hf
        have hfMem : f ∈ iteratedDerivIdeal k (m - j) (I.ideal ⟨U, hU⟩) :=
          iteratedDerivIdeal_mono_order k (show m - (j + 1) ≤ m - j by omega) _ hf
        have hfPow : f ∈ Z.ideal ⟨U, hU⟩ ^ j := ih hj0 (by omega) hfMem
        have hDerivMem : ∀ i : {i : Fin n // i ∈ S}, (partialDeriv i) f ∈ Z.ideal ⟨U, hU⟩ ^ j := by
          intro i
          refine ih hj0 (by omega) ?_
          have h4 : (partialDeriv i) f ∈ derivIdeal k (iteratedDerivIdeal k (m - (j + 1)) (I.ideal ⟨U, hU⟩)) :=
            deriv_mem_derivIdeal k _ (partialDeriv i) hf
          rw [← iteratedDerivIdeal_succ] at h4
          exact iteratedDerivIdeal_mono_order k (show m - (j + 1) + 1 ≤ m - j by omega) _ h4
        have hf' : f ∈ Ideal.span (Set.range xs) ^ j := by rw [hSpanEq]; exact hfPow
        have hDerivSpan : ∀ i : {i : Fin n // i ∈ S}, (partialDeriv i) f ∈ Ideal.span (Set.range xs) ^ j := by
          intro i
          rw [hSpanEq]
          exact hDerivMem i
        have hres := mem_pow_succ_of_derivs_mem_pow k xs partialDeriv hD (hunit j hj0) hf' hDerivSpan
        rw [hSpanEq] at hres
        exact hres
  have hfin := key m hm le_rfl
  rw [Nat.sub_self, iteratedDerivIdeal_zero] at hfin
  exact hfin

theorem le_pow_of_local_coords_and_order {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (m : ℕ)
    (hLocalChart : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n) (S : Finset (Fin n)),
        restrictIdeal2 Z U = c.coordinateIdeal S)
    (hSplit23 : (Z.support : Set X) ⊆ orderLocus I m) :
    I ≤ Z ^ m := by
  refine le_pow_of_basic_open_cover Z I m ?_
  intro V x hx
  by_cases hxZ : x ∈ Z.support
  · obtain ⟨U, hxU, n, c, S, hS⟩ := hLocalChart x hxZ
    obtain ⟨g, hgU, hxg⟩ := V.2.exists_basicOpen_le (⟨x, hxU⟩ : U) hx
    refine ⟨g, hxg, ?_⟩
    have hBasicAffine : IsAffineOpen (X.basicOpen g) := V.2.basicOpen g
    have hBasicOpenEq2 : restrictIdeal2 Z (X.basicOpen g) = (c.restrict2 hgU).coordinateIdeal S :=
      restrict_coordinate_ideal_of_le hgU c Z S hS
    exact le_coord_pow_of_order_on_affine p hBasicAffine (c.restrict2 hgU) Z S hBasicOpenEq2 m I
      (fun y hy _ => hSplit23 hy)
  · have hOpenCompl : IsOpen ((Z.support : Set X)ᶜ) := Z.support.2.isOpen_compl
    have hxCompl : x ∈ (⟨(Z.support : Set X)ᶜ, hOpenCompl⟩ : X.Opens) := hxZ
    obtain ⟨g, hgLe, hxg⟩ :=
      V.2.exists_basicOpen_le (⟨x, hxCompl⟩ : (⟨(Z.support : Set X)ᶜ, hOpenCompl⟩ : X.Opens)) hx
    refine ⟨g, hxg, ?_⟩
    have htop : Z.ideal (X.affineBasicOpen g) = ⊤ := by
      refine ideal_eq_top_of_disjoint_support Z (X.affineBasicOpen g) ?_
      intro y hy
      have hy' : y ∈ X.basicOpen g := hy
      exact hgLe hy'
    rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
    exact le_top

theorem le_center_pow_of_order_locus {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : CenterHasNormalCrossings p Z E) (m : ℕ)
    (hSplit23 : (Z.support : Set X) ⊆ orderLocus I m) :
    I ≤ Z ^ m := by
  refine le_pow_of_local_coords_and_order p Z I m ?_ hSplit23
  unfold CenterHasNormalCrossings at hE
  intro x hx
  obtain ⟨U, hxU, n, c, _, S, _, _, _, hDataZ⟩ := hE x hx
  exact ⟨U, hxU, n, c, S, hDataZ⟩

theorem le_center_pow_iff_support_in_locus {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : CenterHasNormalCrossings p Z E) (m : ℕ) :
    I ≤ Z ^ m ↔ (Z.support : Set X) ⊆ orderLocus I m :=
  ⟨fun h => support_subset_order_locus_of_le_pow Z I m h,
   fun h => le_center_pow_of_order_locus p Z I E hE m h⟩

end SchemeGeometry
