/- Reading edition
Computes coefficients of bidegree projections of polynomials in theta variables, shows
additivity and monomial behavior, and proves that signed permutations of variables
preserve both partial degrees and commute with these projections.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private theorem coeff_bidegreePart (d e : ℕ)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
    (n : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) :
    (bihomogeneousPart d e P).coeff n =
      if constantDegree n = d ∧ functionDegree2 n = e then P.coeff n else 0 := by
  classical
  unfold bihomogeneousPart
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem bidegreePart_add (d e : ℕ)
    (P Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    bihomogeneousPart d e (P + Q) = bihomogeneousPart d e P + bihomogeneousPart d e Q := by
  ext n
  by_cases hc : constantDegree n = d ∧ functionDegree2 n = e <;>
    simp [coeff_bidegreePart, hc]

private theorem bidegreePart_monomial (d e : ℕ)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (a : ℂ) :
    bihomogeneousPart d e (monomial m a) =
      if constantDegree m = d ∧ functionDegree2 m = e then monomial m a else 0 := by
  ext n
  rw [coeff_bidegreePart, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : constantDegree m = d ∧ functionDegree2 m = e <;> simp [hc]
  · by_cases hc : constantDegree m = d ∧ functionDegree2 m = e <;> simp [hc, coeff_monomial, hmn]

private theorem signedPermute_monomial (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (a : ℂ) :
    twistedThetaSubstitution σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [twistedThetaSubstitution, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem firstDegree_mapDomain (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) :
    constantDegree (m.mapDomain (Sum.map σ σ)) = constantDegree m := by
  unfold constantDegree
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem secondDegree_mapDomain (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) :
    functionDegree2 (m.mapDomain (Sum.map σ σ)) = functionDegree2 m := by
  unfold functionDegree2
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem bidegree_signed_permute (g M : ℕ) : bihomogeneous_twist_comm g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, signedPermute_monomial, bidegreePart_monomial, bidegreePart_monomial,
      firstDegree_mapDomain, secondDegree_mapDomain]
    split_ifs
    · rw [map_monomial, signedPermute_monomial]
    · simp
  | add p q hp hq =>
    simp only [map_add, bidegreePart_add, hp, hq]

end ArithmeticCore.AbelianHeights2
