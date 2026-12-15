/- Reading edition
Applies the polynomial chain rule to a simple root equation to express the derivative of
an evaluated polynomial through the induced parameter direction.
-/

module
public import P.Arithmetic.D.DerivationAndIntegralRelationStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses

namespace DerivationEvalFormula

variable {γ ι S : Type} [CommRing S] [Fintype γ] [Fintype ι]

theorem apply_eval_params_vars (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    D (evaluationHom2 c x P) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k * evaluationHom2 c x (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [evaluationHom2]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    have hX : ∀ j, evaluationHom2 c x (pderiv j (p * X k)) = evaluationHom2 c x (pderiv j p) * Sum.elim c x k +
        if j = k then evaluationHom2 c x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hj : j = k
      · subst hj; simp [evaluationHom2, add_comm, mul_comm]
      · simp [evaluationHom2, Ne.symm hj, hj, add_comm, mul_comm]
    simp only [hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, D.leibniz, h]
    have hk : D (evaluationHom2 c x (X k)) = Sum.elim (D ∘ c) (D ∘ x) k := by
      cases k <;> simp [evaluationHom2]
    have hk' : evaluationHom2 c x (X k) = Sum.elim c x k := by cases k <;> simp [evaluationHom2]
    rw [hk, hk', smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem apply_eval_coeff_poly (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    D (evalCoeffPoly c x Θ a) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k *
      evalCoeffPoly c x Θ (a.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalCoeffPoly c x Θ (Polynomial.derivative a) * D Θ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : ∀ k, (p + q).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        p.sum (fun n b => Polynomial.monomial n (pderiv k b)) + q.sum (fun n b => Polynomial.monomial n (pderiv k b)) :=
      fun k => Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n b b' => by simp)
    simp only [evalCoeffPoly, Polynomial.eval₂_add, map_add, hs] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n b =>
    have hs : ∀ k, (Polynomial.monomial n b).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        Polynomial.monomial n (pderiv k b) := fun k => Polynomial.sum_monomial_index _ _ (by simp)
    simp only [evalCoeffPoly, hs, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      D.leibniz, D.leibniz_pow, apply_eval_params_vars, smul_eq_mul, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · ring


end DerivationEvalFormula

theorem derivation_eval_eq_residue_ratio : DerivationEvalFormula := by
  intro γ σ S _ _ _ _ s r 𝒮 D c t ϑ f hW hW'
  have key := DerivationEvalFormula.apply_eval_coeff_poly D c t ϑ 𝒮.W
  rw [hW, D.map_zero] at key
  have hθ : D ϑ = -(∑ k, Sum.elim (D ∘ c) (D ∘ t) k *
      evalCoeffPoly c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
      evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W) := by
    field_simp
    linear_combination -key
  rw [DerivationEvalFormula.apply_eval_coeff_poly, hθ]
  simp only [ScaledEmbedding.residueRatio]
  field_simp
  ring

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
