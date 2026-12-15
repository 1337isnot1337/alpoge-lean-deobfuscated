/- Reading edition
Uses coordinate derivations to exclude two distinct coordinates in a proper principal
ideal and obtains local coordinate equations and simple normal crossings for a smooth
effective Cartier divisor.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem one_mem_of_common_factor_dual_derivs {k : Type u} [Field k] {B : Type u} [CommRing B]
    [Algebra k B] (I : Ideal B) (y₁ y₂ f a b : B) (δ₁ δ₂ : Derivation k B B)
    (hf : f ∈ I) (hy₁ : y₁ = a * f) (hy₂ : y₂ = b * f)
    (hDeltaFirstOne : δ₁ y₁ = 1) (hDeltaFirstZero : δ₁ y₂ = 0) (hDeltaSecondZero : δ₂ y₁ = 0) (hIdentity8 : δ₂ y₂ = 1) :
    (1 : B) ∈ I := by
  have hfQuotZero : (Ideal.Quotient.mk I) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have key : ∀ (δ : Derivation k B B) (c : B),
      (Ideal.Quotient.mk I) (δ (c * f)) =
        (Ideal.Quotient.mk I) c * (Ideal.Quotient.mk I) (δ f) := by
    intro δ c
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hfQuotZero,
      zero_mul, add_zero]
  have hFirstDerivInv : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f) = 1 := by
    rw [← key δ₁ a, ← hy₁, hDeltaFirstOne, map_one]
  have haMulZero : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f) = 0 := by
    rw [← key δ₂ a, ← hy₁, hDeltaSecondZero, map_zero]
  have hbMulZero : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f) = 0 := by
    rw [← key δ₁ b, ← hy₂, hDeltaFirstZero, map_zero]
  have hSecondDerivInv : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f) = 1 := by
    rw [← key δ₂ b, ← hy₂, hIdentity8, map_one]
  have hOneMem13 : (1 : B ⧸ I) = 0 := by
    calc (1 : B ⧸ I)
        = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f)) := by
          rw [hFirstDerivInv, hSecondDerivInv, one_mul]
      _ = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f)) := by ring
      _ = 0 := by rw [haMulZero, hbMulZero, mul_zero]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  rw [map_one]
  exact hOneMem13

private theorem one_mem_of_two_coords_in_principal {k : Type u} [Field k] {m : ℕ} {B : Type u} [CommRing B]
    [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) B] [Algebra k B]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) B]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) B]
    (I : Ideal B) (h : B) (hI : I = Ideal.span ({h} : Set B))
    (j₁ j₂ : Fin m) (hNonzero : j₁ ≠ j₂)
    (hm1 : CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) B (ULift.up j₁) ∈ I)
    (hCoordMem16 : CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) B (ULift.up j₂) ∈ I) :
    (1 : B) ∈ I := by
  have hh : h ∈ I := by
    rw [hI]; exact Ideal.mem_span_singleton_self h
  rw [hI] at hm1 hCoordMem16
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hCoordMem16
  have hne' : (ULift.up j₁ : ULift.{u} (Fin m)) ≠ ULift.up j₂ := fun hc =>
    hNonzero (congrArg ULift.down hc)
  exact one_mem_of_common_factor_dual_derivs I _ _ h a b
    (CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) B (ULift.up j₂))
    hh ha.symm hb.symm
    (CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin m)) B _ _ hne')
    (CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin m)) B _ _ hne'.symm)
    (CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin m)) B (ULift.up j₂))

private theorem ideal_eq_bot_of_affine_open_eq {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : D.ideal W₁ = ⊥) : D.ideal W₂ = ⊥ := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

private theorem principal_of_affine_open_eq2 {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : ∃ f, D.ideal W₂ = Ideal.span ({f} : Set Γ(X, (W₂ : X.Opens)))) :
    ∃ f, D.ideal W₁ = Ideal.span ({f} : Set Γ(X, (W₁ : X.Opens))) := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

theorem exists_chart_smooth_cartier_divisor {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : IsSmoothEffectiveCartierDivisor p D) (x : X) (hx : x ∈ D.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : EtaleCoordinateChart p U m) (j : Fin m),
      x ∈ U ∧ restrictIdeal2 D U = c.coordinateIdeal ({j} : Finset (Fin m)) := by
  rw [smooth_effective_cartier_divisor_iff] at hD
  obtain ⟨hDLocal, hDSmooth⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := hDSmooth
  obtain ⟨U, m, c, S, hxU, hU, hLocalEq7⟩ := exists_chart_for_smooth_center p D x hx
  have hIdealSpan : D.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coords hU D S hLocalEq7
  obtain ⟨V, f, hxV, hfProp, hIdealSpanF⟩ := hDLocal x
  obtain ⟨g, g', hgg', hxg⟩ := exists_basicOpen_le_affine_inter hU V.2 x ⟨hxU, hxV⟩
  have hBasicAffine : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hIdealMapBasicOpen : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (D.ideal ⟨U, hU⟩) = D.ideal ⟨X.basicOpen g, hBasicAffine⟩ :=
    D.map_ideal_basicOpen ⟨U, hU⟩ g
  have hIdealBasic : D.ideal ⟨X.basicOpen g, hBasicAffine⟩ =
      Ideal.span ((fun j : Fin m =>
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.coord2 j)) ''
          (S : Set (Fin m))) := by
    rw [← hIdealMapBasicOpen, hIdealSpan, Ideal.map_span, ← Set.image_comp]
    rfl
  have hxBasic : x ∈ X.basicOpen g' := hgg' ▸ hxg
  have hMapBasic := D.map_ideal_basicOpen V g'
  rw [hIdealSpanF, Ideal.map_span, Set.image_singleton] at hMapBasic
  have hSNonempty : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | hNonzero
    · exfalso
      have h0 : D.ideal ⟨X.basicOpen g, hBasicAffine⟩ = ⊥ := by
        rw [hIdealBasic]; simp
      have hIdealBot : D.ideal (X.affineBasicOpen g') = ⊥ :=
        ideal_eq_bot_of_affine_open_eq D ⟨X.basicOpen g, hBasicAffine⟩ (X.affineBasicOpen g') hgg' h0
      have hfzero := Ideal.span_singleton_eq_bot.mp (hMapBasic.trans hIdealBot)
      have hLocalizationAway : IsLocalization.Away g' Γ(X, X.basicOpen g') :=
        V.2.isLocalization_basicOpen g'
      have hfZero : algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f = 0 := hfzero
      obtain ⟨cc, hcc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers g')
          Γ(X, X.basicOpen g')).mp (show
            algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f =
              algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') 0 by
            rw [hfZero, map_zero])
      have hz : (cc : Γ(X, (V : X.Opens))) = 0 :=
        (mem_nonZeroDivisors_iff.mp hfProp).2 _ (by rw [hcc, mul_zero])
      have hunit : IsUnit (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g')
          (cc : Γ(X, (V : X.Opens)))) :=
        IsLocalization.map_units Γ(X, X.basicOpen g') cc
      rw [hz, map_zero] at hunit
      have hZeroEqOne : (0 : Γ(X, X.basicOpen g')) = 1 := isUnit_zero_iff.mp hunit
      have hStalkTriv : (0 : X.presheaf.stalk x) = 1 := by
        have hq := congrArg (X.presheaf.germ (X.basicOpen g') x hxBasic).hom hZeroEqOne
        rwa [map_zero, map_one] at hq
      exact zero_ne_one hStalkTriv
    · exact hNonzero
  have hSSubsingleton : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂
    by_contra hNonzero
    obtain ⟨h, hI⟩ : ∃ h, D.ideal ⟨X.basicOpen g, hBasicAffine⟩ =
        Ideal.span ({h} : Set Γ(X, X.basicOpen g)) :=
      principal_of_affine_open_eq2 D ⟨X.basicOpen g, hBasicAffine⟩ (X.affineBasicOpen g') hgg'
        ⟨_, hMapBasic.symm⟩
    let polyAlgebra3 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
      (((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.polynomialMap).toAlgebra
    let basicOpenAlgebra2 : Algebra k Γ(X, X.basicOpen g) :=
      ((((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.polynomialMap).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)).toAlgebra
    have hScalarTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => by
        rw [MvPolynomial.algebraMap_eq]
        rfl
    let polyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
    have hFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
      c.algebra_formally_etale hU
    have hRestrictionTower : IsScalarTower (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hLocalization : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    have hFormallyEtale2 : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    have hPolyFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g)
    have hCoordEq : ∀ j : Fin m,
        CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.coord2 j) := by
      intro j
      rw [CoordinateDerivations2.coord_def]
      show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
          (c.polynomialMap (MvPolynomial.X (ULift.up j))) = _
      rw [c.polynomial_map_X]
    have hm1 : CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₁) ∈
        D.ideal ⟨X.basicOpen g, hBasicAffine⟩ := by
      rw [hCoordEq, hIdealBasic]
      exact Ideal.subset_span ⟨j₁, hj₁, rfl⟩
    have hCoordMem16 : CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₂) ∈
        D.ideal ⟨X.basicOpen g, hBasicAffine⟩ := by
      rw [hCoordEq, hIdealBasic]
      exact Ideal.subset_span ⟨j₂, hj₂, rfl⟩
    have hOneMem13 : (1 : Γ(X, X.basicOpen g)) ∈ D.ideal ⟨X.basicOpen g, hBasicAffine⟩ :=
      one_mem_of_two_coords_in_principal (D.ideal ⟨X.basicOpen g, hBasicAffine⟩) h hI j₁ j₂ hNonzero hm1 hCoordMem16
    have htop : D.ideal ⟨X.basicOpen g, hBasicAffine⟩ = ⊤ := (Ideal.eq_top_iff_one _).mpr hOneMem13
    have hle := ideal_le_prime_of_mem_support D hBasicAffine hxg hx
    rw [htop] at hle
    exact (hBasicAffine.primeIdealOf ⟨x, hxg⟩).isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨j, hj⟩ :=
    Finset.card_eq_one.mp
      (le_antisymm (Finset.card_le_one.mpr hSSubsingleton) (Finset.card_pos.mpr hSNonempty))
  exact ⟨U, m, c, j, hxU, by rw [hLocalEq7, hj]⟩

theorem snc_singleton_smooth_cartier_divisor {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : IsSmoothEffectiveCartierDivisor p D) :
    IsSimpleNormalCrossings p [D] := by
  rw [simple_normal_crossings_iff]
  refine ⟨?_, fun x => ?_⟩
  · intro D' hD'
    simp only [List.mem_singleton] at hD'
    subst hD'
    exact hD
  · by_cases hx : x ∈ D.support
    · obtain ⟨U, m, c, j, hxU, hLocalEq7⟩ :=
        exists_chart_smooth_cartier_divisor p D hD x hx
      refine ⟨U, hxU, m, c, fun _ => some j, ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        simp only [List.length_singleton] at hi hi'
        omega
      · intro i hi hnone
        simp at hnone
      · intro i hi t ht
        have htEqJ : t = j := (Option.some.inj ht).symm
        subst htEqJ
        have hIndexZero2 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst hIndexZero2
        simpa using hLocalEq7
    · obtain ⟨U, m, hxU, hUW, hLocalData, hc⟩ :=
        exists_affine_jacobian_chart_inside p x
          (⟨((D.support : Set X))ᶜ, D.support.2.isOpen_compl⟩ : X.Opens) hx
      obtain ⟨c⟩ := hc
      have hbot : (D.comap U.ι).support = ⊥ := by
        rw [Scheme.IdealSheafData.support_comap]
        refine le_antisymm ?_ bot_le
        intro y hy
        have h1 : U.ι.base y ∈ D.support := hy
        have h2 : U.ι.base y ∈ (U : Set ↥X) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact absurd h1 (hUW h2)
      have htop : restrictIdeal2 D U = ⊤ := by
        rw [restrict_ideal_eq_comap]
        exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hbot
      refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
      · intro i hi i' hi' t ht _
        simp at ht
      · intro i hi _
        have hIndexZero2 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst hIndexZero2
        simpa using htop
      · intro i hi t ht
        simp at ht

end SchemeGeometry
