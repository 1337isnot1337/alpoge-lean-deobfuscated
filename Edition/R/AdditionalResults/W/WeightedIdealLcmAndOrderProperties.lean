/- Reading edition
Establishes divisibility and positivity of the weight least common multiple, weighted
ideal product and power identities, a derivative power bound, and equality of order loci.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedCoefficientIdealPowers
import R.AdditionalResults.W.WeightedDerivativeIdealSheaf

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry

private theorem dvd_foldr_lcm_of_mem : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ∣ l.foldr Nat.lcm 1
  | [], w, h => absurd h (by simp)
  | (a :: l), w, h => by
      show w ∣ Nat.lcm a (l.foldr Nat.lcm 1)
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (dvd_foldr_lcm_of_mem l w h) (Nat.dvd_lcm_right _ _)

theorem dvd_weight_lcm (m w : ℕ) (hw : 1 ≤ w) (hwLe5 : w ≤ m) : w ∣ weightLcm m :=
  dvd_foldr_lcm_of_mem _ w (List.mem_range'_1.mpr ⟨hw, by omega⟩)

private theorem foldr_lcm_range_pos :
    ∀ (n s : ℕ), 0 < s → 0 < (List.range' s n).foldr Nat.lcm 1
  | 0, s, _ => Nat.one_pos
  | (n + 1), s, hs => by
      have h := foldr_lcm_range_pos n (s + 1) (by omega)
      show 0 < Nat.lcm s ((List.range' (s + 1) n).foldr Nat.lcm 1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem weight_lcm_pos (m : ℕ) : 0 < weightLcm m :=
  foldr_lcm_range_pos m 1 Nat.one_pos

private theorem enat_le_of_not_succ_le {a : ℕ∞} {s : ℕ}
    (h : ¬ (((s + 1 : ℕ)) : ℕ∞) ≤ a) : a ≤ (s : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | hNonzero
  · exact absurd le_top h
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hNonzero
    have hn : ¬ (s + 1 ≤ n) := fun hh => h (by exact_mod_cast hh)
    have hns : n ≤ s := by omega
    exact_mod_cast hns

theorem weighted_ideal_lcm_product_equality : WeightedIdealLcmProductEquality.{u} := by
  intro k hk hchar hNoetherian X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, weightedDerivativeIdeal_ideal, weightedDerivativeIdeal_ideal,
    weightedDerivativeIdeal_ideal]
  exact @coefficientIdeal_mul_eq_of_large k _ _ _ (sectionsAlgebra4 k p U.1) (I.ideal U) m (weightLcm m)
    (weight_lcm_pos m) (fun w hw1 hwLe4 => dvd_weight_lcm m w hw1 hwLe4) r t ht

theorem weighted_ideal_lcm_power_equality : WeightedIdealLcmPowerEquality.{u} := by
  intro k hk hchar hNoetherian X p hsmooth hft I m hm hmax r hr j hj
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, weightedDerivativeIdeal_ideal, weightedDerivativeIdeal_ideal]
  exact @coefficientIdeal_pow_eq_of_large k _ _ _ (sectionsAlgebra4 k p U.1) (I.ideal U) m (weightLcm m)
    (weight_lcm_pos m) (fun w hw1 hwLe4 => dvd_weight_lcm m w hw1 hwLe4) r hr j hj

theorem weighted_ideal_derivative_power_bound : WeightedIdealDerivativePowerBound.{u} := by
  intro k hk hchar hNoetherian X p hsmooth hft I m hm hmax r hr i hi
  refine Scheme.IdealSheafData.le_def.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Pi.pow_apply, iteratedDerivIdealSheaf_ideal, weightedDerivativeIdeal_ideal]
  exact @coefficientIdeal_deriv_pow_le k _ _ _ (sectionsAlgebra4 k p U.1) (I.ideal U) m
    (weightLcm m) (weight_lcm_pos m) (fun w hw1 hwLe4 => dvd_weight_lcm m w hw1 hwLe4) r hr i hi

theorem weighted_ideal_order_properties : WeightedIdealOrderProperties.{u} := by
  intro k hk hchar hNoetherian X p hsmooth hft I m hm hmax s hs
  have hC := weighted_ideal_top_derivative k X p I m hm hmax s hs
  refine ⟨?_, ?_⟩
  · have hA := support_iterated_deriv_eq_order_locus k p (weightedDerivativeIdeal k p I m s) hs
    have hB := support_iterated_deriv_eq_order_locus k p I hm
    rw [← hA, hC]
    exact hB
  · intro x
    have hOrderLeM : orderAt I x ≤ (m : ℕ∞) := hmax.order_bound x
    have hx2 : x ∉ orderLocus I (m + 1) := by
      rw [mem_order_locus_iff]
      intro hcon
      have hle := le_trans hcon hOrderLeM
      have hmm : m + 1 ≤ m := by exact_mod_cast hle
      omega
    have hcs : orderLocus (iteratedDerivIdealSheaf k p (m - 1) I) ((m + 1) - (m - 1))
        = orderLocus I (m + 1) := order_locus_iterated_deriv_eq k p I (by omega)
    have ha : ¬ (((2 : ℕ) : ℕ∞) ≤ orderAt (iteratedDerivIdealSheaf k p (m - 1) I) x) := by
      rw [← mem_order_locus_iff]
      have h2 : (2 : ℕ) = (m + 1) - (m - 1) := by omega
      rw [h2, hcs]
      exact hx2
    refine enat_le_of_not_succ_le ?_
    intro hcon
    have he : 2 + (s - 1) = s + 1 := by omega
    have h1 : (((2 + (s - 1) : ℕ)) : ℕ∞) ≤ orderAt (weightedDerivativeIdeal k p I m s) x := by
      rw [he]
      exact hcon
    have h2 := le_order_at_iterated_deriv_of_add_le k p (weightedDerivativeIdeal k p I m s) x 2 (s - 1) h1
    rw [hC] at h2
    exact ha h2

end SchemeGeometry
