/- Reading edition
Uses a polynomial substitution that converts weighted degrees into ordinary degrees to
prove that monic factors inherit the corresponding weighted degree bounds.
-/

import P.ExplicitBounds.W.WeightedCurveTowerApproximationData

noncomputable section

namespace ArithBounds.Curves2

open Polynomial

section
variable {K : Type} [Field K]

def weightSubstitution (a : ℕ) : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X ^ a)

private theorem coeff_weightSubstitution (a : ℕ) (u : K[X][X]) (m i : ℕ) :
    ((weightSubstitution a u).coeff m).coeff i =
      if a * i ≤ m then (u.coeff i).coeff (m - a * i) else 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i' c =>
    have h : weightSubstitution a (monomial i' c) = (c.map C * C (X ^ i')) * X ^ (a * i') := by
      rw [weightSubstitution, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, mul_pow, ← C_pow,
        ← pow_mul]
      ring
    rw [h, coeff_mul_X_pow', coeff_monomial]
    by_cases hi : i = i'
    · subst hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all
    · have hi' : i' ≠ i := Ne.symm hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all

private theorem natDegree_weightSubstitution_le {a n : ℕ} {u : K[X][X]} (hu : HasWeightedDegreeBound a (n : ℤ) u) :
    (weightSubstitution a u).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  ext i
  rw [coeff_weightSubstitution, coeff_zero]
  split_ifs with h
  · by_cases hc : u.coeff i = 0
    · simp [hc]
    · have h' : (u.coeff i).natDegree + a * i ≤ n := by exact_mod_cast hu i hc
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

private theorem natDegree_le_weightSubstitution {a i : ℕ} {u : K[X][X]} (hc : u.coeff i ≠ 0) :
    (u.coeff i).natDegree + a * i ≤ (weightSubstitution a u).natDegree ∧ weightSubstitution a u ≠ 0 := by
  have h : (weightSubstitution a u).coeff ((u.coeff i).natDegree + a * i) ≠ 0 := fun h => by
    have := congrArg (coeff · i) h
    simp only [coeff_weightSubstitution, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
      coeff_zero] at this
    exact leadingCoeff_ne_zero.mpr hc this
  exact ⟨le_natDegree_of_ne_zero h, fun h0 => h (by rw [h0, coeff_zero])⟩

private theorem weight_bound_of_subst_degree_le {a : ℕ} {u : K[X][X]}
    (h : (weightSubstitution a u).natDegree ≤ a * u.natDegree) : HasWeightedDegreeBound a (a * u.natDegree : ℕ) u :=
  fun i hi => by exact_mod_cast (natDegree_le_weightSubstitution hi).1.trans h

theorem weighted_factors_holds : Curves2.WeightedFactorsStatement := by
  intro K _ a N G G₁ G₂ hG h₁ h₂ hN hw
  have hWProperty := natDegree_weightSubstitution_le hw
  have l₁ := natDegree_le_weightSubstitution (a := a) (h₁.coeff_natDegree ▸ one_ne_zero)
  have l₂ := natDegree_le_weightSubstitution (a := a) (h₂.coeff_natDegree ▸ one_ne_zero)
  rw [h₁.coeff_natDegree, natDegree_one, zero_add] at l₁
  rw [h₂.coeff_natDegree, natDegree_one, zero_add] at l₂
  rw [← hN, hG, h₁.natDegree_mul h₂, map_mul, natDegree_mul l₁.2 l₂.2, mul_add] at hWProperty
  exact ⟨weight_bound_of_subst_degree_le (by omega), weight_bound_of_subst_degree_le (by omega)⟩

end

end ArithBounds.Curves2
