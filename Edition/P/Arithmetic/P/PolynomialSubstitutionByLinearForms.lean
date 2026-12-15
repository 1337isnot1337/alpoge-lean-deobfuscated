/- Reading edition
Proves divisibility of a polynomial substitution difference by the corresponding linear
factor and applies the result to a linear form.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

namespace PolynomialSubstitution

open MvPolynomial

theorem substitution_factor_dvd_difference {M ι : Type} [CommRing M] (y : MvPolynomial ι M) (p : MvPolynomial (Option ι) M) :
    X none - rename some y ∣ p - rename some (aeval (fun o : Option ι => o.elim y X) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa [add_sub_add_comm] using dvd_add hp hq
  | mul_X p o hp =>
    have ho : X none - rename some y ∣ X o - rename some (o.elim y X : MvPolynomial ι M) := by cases o <;> simp
    rw [map_mul, map_mul, aeval_X]
    convert dvd_add (hp.mul_right (X o)) (ho.mul_left (rename some (aeval (fun o : Option ι => o.elim y X) p))) using 1
    ring

end PolynomialSubstitution

open PolynomialSubstitution MvPolynomial in
theorem linear_substitution_of_weights : DivisionStep := by
  intro hW F M E _ _ _ _ _ _ _ ι a s w hw φ r f c hf h0
  classical
  set y : MvPolynomial ι M := ∑ i ∈ s, X i * C (a i) with hy
  set P : MvPolynomial (Option ι) M := ∑ l, map (algebraMap F M) (c l) * C (f l) with hP
  have hz : aeval (fun o : Option ι => o.elim y X) P = 0 := by
    refine algebraicIndependent_iff.1 hw _ ?_
    rw [← AlgHom.comp_apply, comp_aeval, ← h0, hP, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, aeval_map_algebraMap, aeval_C]
    congr 3
    funext o
    cases o <;> simp [hy]
  obtain ⟨Q, hQ⟩ := substitution_factor_dvd_difference y P
  have hr : rename some y = ∑ i ∈ s, X (some i) * C (a i) := by simp [hy]
  rw [hz, map_zero, sub_zero, hr] at hQ
  refine ⟨Q, fun α v hvSpec => ?_, hQ⟩
  obtain ⟨u, hu⟩ := hW M (Option ι) v 1 fun _ => one_ne_zero
  simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one] at hu
  have hle : ∀ (p : MvPolynomial (Option ι) M) β, v (p.coeff β) ≤ u p := fun p β => by
    by_cases h : β ∈ p.support
    · rw [hu]; exact Finset.le_sup (f := fun β => v (p.coeff β)) h
    · simp [notMem_support_iff.1 h]
  have huLe : ∀ (p : MvPolynomial (Option ι) M) t, (∀ β, v (p.coeff β) ≤ t) → u p ≤ t := fun p t h => by
    rw [hu]; exact Finset.sup_le fun β _ => h β
  have h1 : u P ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
    refine u.map_sum_le fun l _ => huLe _ _ fun β => ?_
    rw [mul_comm, coeff_C_mul, coeff_map, map_mul]
    exact (mul_le_of_le_one_right' (hvSpec.valuation_algebra_map_le_one3 _)).trans (hf l v hvSpec)
  have h2 : size (fun i => v (a i)) s ≤ u (X none - ∑ i ∈ s, X (some i) * C (a i)) := by
    have hc : ∀ o : Option ι, (X none - ∑ i ∈ s, X (some i) * C (a i)).coeff (Finsupp.single o 1) =
        (if none = o then 1 else 0) - ∑ i ∈ s, if some i = o then a i else 0 := fun o => by
      rw [coeff_sub, coeff_sum]
      simp only [mul_comm (X _), coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
    refine size_le_iff.2 ⟨le_trans ?_ (hle _ (Finsupp.single none 1)), fun i hi =>
      le_trans ?_ (hle _ (Finsupp.single (some i) 1))⟩
    · rw [hc]; simp
    · rw [hc]; simp [hi]
  rw [Pi.sub_apply, Real.exp_sub, exp_logSize_eq_size, le_div_iff₀ (coe_size_pos _ _)]
  rw [hQ, map_mul, mul_comm] at h1
  exact_mod_cast (mul_le_mul' (hle Q α) h2).trans h1

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
