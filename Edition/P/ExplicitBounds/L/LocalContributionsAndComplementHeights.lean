/- Reading edition
Rewrites the local contribution, shows normalized order vanishes on valuation units, and
bounds the height of x by the height of 1 − x plus log 2.
-/

import P.ExplicitBounds.L.LocalDeterminantFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open NumberField IsDedekindDomain

namespace HeightAverageAssembly

theorem local_term_eq_add_max {L : Type} [Field L] (v : L → ℝ) (y : L) :
    Construction6.localValuationContribution v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold Construction6.localValuationContribution
  linarith

theorem normalized_ord_eq_zero_of_unit {L : Type} [Field L] [NumberField L] (w :
    Construction6.FinitePlace3 L)
    (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : Construction6.normalizedOrder w q y = 0 := by
  simp [Construction6.normalizedOrder, Construction6.negLogValuation, h]

theorem height_le_height_complement_add_log_two {F : Type} [Field F] [NumberField F] (x : F) :
    StatementData.ht x ≤ StatementData.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold StatementData.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end HeightAverageAssembly

open HeightAverageAssembly in
theorem local_height_estimate_of_components : HeightAverageAssembly := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have hSigmaXNe : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw hSigmaXNe
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold Construction6.averagedPlaceSum at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [local_term_eq_add_max, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (Construction6.normalizedOrder (w q) q (g (σ x))) *
      Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, Construction6.normalizedOrder (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hq2
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [normalized_ord_eq_zero_of_unit _ _ (hS q hq2 g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L,
      max (Construction6.normalizedOrder (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) = ∑ q ∈ S, ∑ g : L
          ≃ₐ[ℚ] L,
          max (Construction6.normalizedOrder (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hq2
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [normalized_ord_eq_zero_of_unit _ _ (hS q hq2 g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L,
      (Construction6.normalizedOrder (w q) q (g (σ x)) + max (Construction6.normalizedOrder (w q) q (1 - g
          (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L,
        (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, Construction6.normalizedOrder (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (Construction6.normalizedOrder (w q) q (1 - g (σ x))) 0 *
            Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, Construction6.normalizedOrder (w q) q (g (σ x)) * Real.log (q :
      ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [height_le_height_complement_add_log_two x]

end ArithBounds.ProjectiveEstimates.LevelPolynomials
