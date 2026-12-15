/- Reading edition
Pairs opposite lattice cosets to cancel derivative terms and expresses the superlattice
Weierstrass function as a rational function of the original one.
-/

module
public import P.Consequences.W.WeierstrassPSubtractionExpansion

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma exists_neg_coset_representative (hs : NonzeroLatticeCosetRepresentatives L L' s) {t : ℂ} (ht : t ∈ s) :
    ∃ u ∈ s, -t - u ∈ L.lattice := by
  rcases hs.2.2.2 (-t) (neg_mem (hs.2.1 t ht).1) with h | h
  · exact absurd (by simpa using neg_mem h) (hs.2.1 t ht).2
  · exact h

private lemma wp_and_deriv_of_neg_coset {t u : ℂ} (h : -t - u ∈ L.lattice) :
    L.weierstrassP u = L.weierstrassP t ∧ L.derivWeierstrassP u = -L.derivWeierstrassP t := by
  have e : u = -t - (-t - u) := by ring
  constructor
  · calc L.weierstrassP u = L.weierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.weierstrassP (-t) := L.weierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = L.weierstrassP t := L.weierstrassP_neg t
  · calc L.derivWeierstrassP u = L.derivWeierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.derivWeierstrassP (-t) := L.derivWeierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = -L.derivWeierstrassP t := L.derivWeierstrassP_neg t

private lemma sum_wp_deriv_over_sq_eq_zero (hs : NonzeroLatticeCosetRepresentatives L L' s) (x : ℂ) :
    ∑ t ∈ s, L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2) = 0 := by
  have hodd : ∀ t u : ℂ, -t - u ∈ L.lattice →
      L.derivWeierstrassP u / (2 * (x - L.weierstrassP u) ^ 2) =
        -(L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2)) := by
    intro t u h
    obtain ⟨h₁, h₂⟩ := wp_and_deriv_of_neg_coset h
    rw [h₁, h₂, neg_div]
  refine Finset.sum_involution (fun t ht ↦ (exists_neg_coset_representative hs ht).choose) ?_ ?_ ?_ ?_
  · intro t ht
    rw [hodd t _ (exists_neg_coset_representative hs ht).choose_spec.2, add_neg_cancel]
  · intro t ht hNonzero heq
    have h := hodd t _ (exists_neg_coset_representative hs ht).choose_spec.2
    rw [heq] at h
    exact hNonzero (by linear_combination h / 2)
  · intro t ht
    exact (exists_neg_coset_representative hs ht).choose_spec.1
  · intro t ht
    have hu := (exists_neg_coset_representative hs ht).choose_spec
    have hChooseSpec := (exists_neg_coset_representative hs hu.1).choose_spec
    refine hs.2.2.1 _ hChooseSpec.1 t ht ?_
    have e : (exists_neg_coset_representative hs hu.1).choose - t =
        (-(exists_neg_coset_representative hs ht).choose - t) -
          (-(exists_neg_coset_representative hs ht).choose - (exists_neg_coset_representative hs hu.1).choose) := by
      ring
    rw [e]
    refine L.lattice.sub_mem ?_ hChooseSpec.2
    convert hu.2 using 1
    ring

theorem superlattice_wp_eq_partial_fraction (hs : NonzeroLatticeCosetRepresentatives L L' s)
    {z : ℂ} (hz : z ∉ L.lattice) (hNonzero : ∀ t ∈ s, L.weierstrassP z ≠ L.weierstrassP t) :
    L'.weierstrassP z = partialFractionMap L.weierstrassP
      (fun t ↦ (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2)
      (fun t ↦ (12 * L.weierstrassP t ^ 2 - L.g₂) / 4) s (L.weierstrassP z) := by
  have hWeierDiff : ∀ t ∈ s, L.weierstrassP (z - t) - L.weierstrassP t =
      ((4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2 /
          (L.weierstrassP z - L.weierstrassP t) ^ 2 +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / 4 / (L.weierstrassP z - L.weierstrassP t)) +
      L.derivWeierstrassP z *
        (L.derivWeierstrassP t / (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2)) := by
    intro t ht
    have h := sub_ne_zero.mpr (hNonzero t ht)
    rw [weierstrass_p_sub_difference_formula L hz (hs.2.1 t ht).2 (hNonzero t ht)]
    field_simp
  rw [wp_eq_add_sum_coset_translates hs, partialFractionMap, Finset.sum_congr rfl hWeierDiff, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_wp_deriv_over_sq_eq_zero hs, mul_zero, add_zero]

end ArithmeticResults.DegreeTheory
