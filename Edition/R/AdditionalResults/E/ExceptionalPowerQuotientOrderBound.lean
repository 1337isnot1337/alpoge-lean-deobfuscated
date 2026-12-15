/- Reading edition
Relates order bounds to iterated derivative ideals and shows that dividing the pullback by
the prescribed exceptional power preserves the bound over a normal crossings center.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem enat_le_iff_not_succ_le (a : ℕ∞) (m : ℕ) :
    a ≤ (m : ℕ∞) ↔ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
      refine iff_of_false ?_ ?_
      · intro h
        have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans le_top h
        have h2 : m + 1 ≤ m := by exact_mod_cast h1
        omega
      · exact fun h => h le_top
  | coe n =>
      constructor
      · intro h h'
        have h1 : n ≤ m := by exact_mod_cast h
        have h2 : m + 1 ≤ n := by exact_mod_cast h'
        omega
      · intro h
        have h2 : n ≤ m := by
          by_contra hc
          exact h (by exact_mod_cast (by omega : m + 1 ≤ n))
        exact_mod_cast h2

theorem order_le_iff_not_mem_succ_locus {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    orderAt I x ≤ (m : ℕ∞) ↔ x ∉ orderLocus I (m + 1) := by
  rw [mem_order_locus_iff]
  exact enat_le_iff_not_succ_le (orderAt I x) m

theorem not_mem_deriv_support_iff_order_le (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∉ (iteratedDerivIdealSheaf k p m I).support ↔ orderAt I x ≤ (m : ℕ∞) := by
  have h0 := support_iterated_deriv_eq_order_locus k p I (m := m + 1) (hm := by omega)
  rw [Nat.add_sub_cancel] at h0
  have hiff : x ∈ (iteratedDerivIdealSheaf k p m I).support ↔ x ∈ orderLocus I (m + 1) := by
    rw [← SetLike.mem_coe, h0]
  rw [order_le_iff_not_mem_succ_locus, hiff]

theorem deriv_stalk_eq_top_iff_order_le (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    stalkIdeal (iteratedDerivIdealSheaf k p m I) x = ⊤ ↔ orderAt I x ≤ (m : ℕ∞) := by
  rw [← not_mem_deriv_support_iff_order_le k p I m x,
    mem_support_iff_stalk_ne_top]
  simp

theorem quotient_order_le_over_point (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : orderAt I z ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    orderAt (exceptionalPowerQuotient π Z I m hπ hI) x₁ ≤ (m : ℕ∞) := by
  subst hx₁
  have hSmoothComp : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hDataZ hπ
  have h1 : stalkIdeal (iteratedDerivIdealSheaf k p m I) (π.base x₁) = ⊤ :=
    (deriv_stalk_eq_top_iff_order_le k p I m (π.base x₁)).2 hz
  have h2 : (iteratedDerivIdealSheaf k p m I).comap π ≤
      exceptionalIdeal π Z ^ (m - m) *
        iteratedDerivIdealSheaf k (π ≫ p) m (exceptionalPowerQuotient π Z I m hπ hI) :=
    iterated_deriv_blowup_bound k p π Z E hDataZ hπ I m hI m le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  have h3 : stalkIdeal ((iteratedDerivIdealSheaf k p m I).comap π) x₁ = ⊤ := by
    rw [stalk_ideal_comap, h1, Ideal.map_top]
  have h4 := stalk_ideal_mono h2 x₁
  rw [h3, top_le_iff] at h4
  exact (deriv_stalk_eq_top_iff_order_le k (π ≫ p)
    (exceptionalPowerQuotient π Z I m hπ hI) m x₁).1 h4

theorem quotient_order_le_of_image (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (x₁ : X₁) (hx₁ : orderAt I (π.base x₁) ≤ (m : ℕ∞)) :
    orderAt (exceptionalPowerQuotient π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  quotient_order_le_over_point k p π Z E hDataZ hπ I m hI (π.base x₁) hx₁ x₁ rfl

theorem quotient_order_le_of_not_succ_le (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ¬ (((m + 1 : ℕ) : ℕ∞) ≤ orderAt I z)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    orderAt (exceptionalPowerQuotient π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  quotient_order_le_over_point k p π Z E hDataZ hπ I m hI z
    ((order_le_iff_not_mem_succ_locus I m z).2 hz) x₁ hx₁

theorem quotient_order_le_of_eventually (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ∀ᶠ y in nhds z, orderAt I y ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    orderAt (exceptionalPowerQuotient π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  quotient_order_le_over_point k p π Z E hDataZ hπ I m hI z hz.self_of_nhds x₁ hx₁

theorem quotient_order_le_of_global_bound (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : ∀ x : X, orderAt I x ≤ (m : ℕ∞)) (x₁ : X₁) :
    orderAt (exceptionalPowerQuotient π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  quotient_order_le_over_point k p π Z E hDataZ hπ I m hI (π.base x₁) (h (π.base x₁)) x₁ rfl

theorem quotient_succ_locus_subset_preimage (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) :
    orderLocus (exceptionalPowerQuotient π Z I m hπ hI) (m + 1) ⊆
      ⇑π.base ⁻¹' orderLocus I (m + 1) := by
  intro x₁ hx₁
  by_contra hz
  rw [Set.mem_preimage, mem_order_locus_iff] at hz
  have h := quotient_order_le_of_not_succ_le k p π Z E hDataZ hπ I m hI
    (π.base x₁) hz x₁ rfl
  rw [mem_order_locus_iff] at hx₁
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hx₁ h
  have hcontra : m + 1 ≤ m := by exact_mod_cast hle
  omega

theorem quotient_succ_locus_empty (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : orderLocus I (m + 1) = (∅ : Set X)) :
    orderLocus (exceptionalPowerQuotient π Z I m hπ hI) (m + 1) = (∅ : Set X₁) := by
  apply Set.eq_empty_of_subset_empty
  intro x₁ hx₁
  have hx' := quotient_succ_locus_subset_preimage k p π Z E hDataZ hπ I m hI hx₁
  rw [h, Set.preimage_empty] at hx'
  exact hx'

end SchemeGeometry
