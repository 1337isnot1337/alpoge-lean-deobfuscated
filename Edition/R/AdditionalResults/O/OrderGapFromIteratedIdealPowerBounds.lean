/- Reading edition
Shows that iterated differential ideal power bounds force every nonzero order to be at
least m, identifying the order locus with the support for positive m.
-/

import Mathlib
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
  (I : X.IdealSheafData) (m : ℕ)

theorem order_eq_zero_or_mult_le
    (h : IteratedIdealPowerBound k p I m) (x : X) :
    orderAt I x = 0 ∨ (m : ℕ∞) ≤ orderAt I x := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · right
    simp
  have hm1 : 1 ≤ m := hpos
  by_cases h0 : orderAt I x = 0
  · exact Or.inl h0
  right
  have hlt : m - 1 < m := by omega
  have hle : iteratedDerivIdealSheaf k p (m - 1) I ^ m ≤ I ^ (m - (m - 1)) :=
    IteratedIdealPowerBound.iterated_deriv_ideal_sheaf_pow_le k p h hlt
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one] at hle
  have hOrderLe : orderAt I x ≤ orderAt (iteratedDerivIdealSheaf k p (m - 1) I ^ m) x :=
    order_at_antitone hle x
  rw [order_at_pow k p (iteratedDerivIdealSheaf k p (m - 1) I) m x] at hOrderLe
  have hNonzero : orderAt (iteratedDerivIdealSheaf k p (m - 1) I) x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hOrderLe
    exact h0 (le_antisymm hOrderLe (by exact zero_le))
  have hmem : x ∈ (iteratedDerivIdealSheaf k p (m - 1) I).support := by
    by_contra hc
    exact hNonzero ((order_at_eq_zero_iff _ x).mpr hc)
  have heq := support_iterated_deriv_eq_order_locus k p I hm1
  have hx : x ∈ orderLocus I m := by
    rw [← heq]
    exact hmem
  exact (mem_order_locus_iff I m x).mp hx

theorem order_locus_eq_order_locus_one
    (h : IteratedIdealPowerBound k p I m) (hm : 1 ≤ m) :
    orderLocus I m = orderLocus I 1 := by
  apply Set.Subset.antisymm
  · exact order_locus_antitone_threshold I hm
  · intro x hx
    rw [mem_order_locus_iff] at hx ⊢
    rcases order_eq_zero_or_mult_le k p I m h x with h0 | h0
    · rw [h0] at hx
      simp at hx
    · exact h0

theorem order_locus_eq_support
    (h : IteratedIdealPowerBound k p I m) (hm : 1 ≤ m) :
    orderLocus I m = (I.support : Set X) := by
  ext x
  rw [mem_order_locus_iff]
  constructor
  · intro hx
    have h1 : (1 : ℕ∞) ≤ orderAt I x := le_trans (by exact_mod_cast hm) hx
    exact (one_le_order_at_iff_mem_support I x).mp h1
  · intro hx
    have hx' : x ∈ I.support := hx
    have hNonzero : orderAt I x ≠ 0 := fun h0 =>
      (order_at_eq_zero_iff I x).mp h0 hx'
    rcases order_eq_zero_or_mult_le k p I m h x with h0 | h0
    · exact absurd h0 hNonzero
    · exact h0

theorem mult_le_order_of_mem_support
    (h : IteratedIdealPowerBound k p I m) {x : X} (hx : x ∈ I.support) :
    (m : ℕ∞) ≤ orderAt I x := by
  rcases order_eq_zero_or_mult_le k p I m h x with h0 | h0
  · exact absurd ((order_at_eq_zero_iff I x).mp h0) (by exact fun hc => hc hx)
  · exact h0

theorem mem_order_locus_of_mem_support
    (h : IteratedIdealPowerBound k p I m) {x : X} (hx : x ∈ I.support) :
    x ∈ orderLocus I m :=
  (mem_order_locus_iff I m x).mpr (mult_le_order_of_mem_support k p I m h hx)

theorem support_subset_order_locus
    (h : IteratedIdealPowerBound k p I m) :
    (I.support : Set X) ⊆ orderLocus I m :=
  fun _ hx => mem_order_locus_of_mem_support k p I m h hx

end SchemeGeometry
