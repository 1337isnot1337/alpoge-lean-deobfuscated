/- Reading edition
Bounds the Wronskian degree by twice the pair degree minus two. Shows each target
vanishing order is at most the Wronskian order plus one, sums these over a point set, and
forces g = f·X in degree one.
-/

module
public import P.PrimeCoordinates.P.ProjectiveVanishingOrderBounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Congruence3

variable {k : Type} [Field k]

theorem wronskian_sub_const_mul (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

theorem natDegree_wronskian_add_two_le {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * pairDegree f g := by
  have hf := nat_degree_left_le_pair_degree2 f g
  have hg := nat_degree_right_le_pair_degree2 f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hW (wronskian_zero_left g)
  have hlc : f.coeff (pairDegree f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hfNe
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (pairDegree f g) = g.coeff (pairDegree f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ pairDegree f g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    obtain rfl | hn' : n = pairDegree f g ∨ pairDegree f g < n := by omega
    · rw [coeff_sub, coeff_C_mul, hc, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hW' : wronskian f (g - C c * f) ≠ 0 := by rwa [wronskian_sub_const_mul]
  have := natDegree_wronskian_lt_add hW'
  rw [wronskian_sub_const_mul] at this
  omega

theorem target_order_le_wronskian_order_add_one {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) ≤ projectiveVanishingOrder v (2 * pairDegree f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    rw [targetPolynomial_infty, projectiveVanishingOrder_infty, projectiveVanishingOrder_infty]
    have h1 := natDegree_wronskian_add_two_le hW
    have h2 := natDegree_wronskian_lt_add hW
    have h3 := nat_degree_right_le_pair_degree2 f g
    omega
  | coe c =>
    rw [targetPolynomial_coe, projectiveVanishingOrder_coe, projectiveVanishingOrder_coe]
    have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
    have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
      rw [← wronskian_sub_const_mul f g c, wronskian]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
    have := (le_rootMultiplicity_iff hW).mpr hd
    omega

theorem sum_target_order_add_two_le {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) + 2 ≤ 2 * pairDegree f g + N.card := by
  have hWBound := natDegree_wronskian_add_two_le hW
  have hsum := sum_projectiveVanishingOrder_le hW (show (wronskian f g).natDegree ≤ 2 * pairDegree f g - 2 by omega) N
  have hle : ∑ v ∈ N, projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) ≤
      ∑ v ∈ N, (projectiveVanishingOrder v (2 * pairDegree f g - 2) (wronskian f g) + 1) :=
    Finset.sum_le_sum fun v _ => target_order_le_wronskian_order_add_one hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

theorem eq_mul_X_of_three_fixed_targets {f g : k[X]} (hD : pairDegree f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, projectiveVanishingOrder v 1 (targetPolynomial v f g) ≠ 0) : g = f * X := by
  have hf := nat_degree_left_le_pair_degree2 f g
  have hg := nat_degree_right_le_pair_degree2 f g
  rw [hD] at hf hg
  by_contra hNonzero
  have hP : g - f * X ≠ 0 := sub_ne_zero.mpr hNonzero
  have hfX : (f * X).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  have hDegSubMulX : ∀ n, g.natDegree ≤ n → f.natDegree + 1 ≤ n → (g - f * X).natDegree ≤ n :=
    fun n h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 (hfX.trans h2))
  have key : ∀ v ∈ N, 1 ≤ projectiveVanishingOrder v 2 (g - f * X) := by
    intro v hv2
    have hv' := hfix v hv2
    induction v using OnePoint.rec with
    | infty =>
      rw [targetPolynomial_infty, projectiveVanishingOrder_infty] at hv'
      rw [projectiveVanishingOrder_infty]
      have := hDegSubMulX 1 (by omega) (by omega)
      omega
    | coe c =>
      rw [targetPolynomial_coe, projectiveVanishingOrder_coe] at hv'
      rw [projectiveVanishingOrder_coe]
      have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
      apply (rootMultiplicity_pos hP).mpr
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
      linear_combination hr
  have hsum := sum_projectiveVanishingOrder_le hP (hDegSubMulX 2 (by omega) (by omega)) N
  have hcard := Finset.card_nsmul_le_sum N _ 1 key
  rw [smul_eq_mul, mul_one] at hcard
  omega

end AuxiliaryTheory.PrimeCoordinates.Congruence3
