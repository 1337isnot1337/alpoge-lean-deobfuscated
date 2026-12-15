/- Reading edition
Combines integrality and weighted vanishing of translated bivariate coefficients with
divisibility after specialization to bound normalized root valuations by r^(M/w − e).
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.V.ValuationBoundForShiftedSpecialization

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial
open scoped NNReal

theorem normalized_root_le_of_weighted_order {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (hQ : Q.Monic) (x₀ a x₁ : K) (w e M : ℕ) (hw : 0 < w)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) (ha : v (a - x₀) ≤ r) (hx : v (x₁ - x₀) ≤ r)
    (hint : ∀ i m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m) ≤ 1)
    (hCoeff29 : ∀ i m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m ≠ 0 → (Q.natDegree - i) * M ≤ w * m 0 + w * m 1)
    (hDividesPower : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specializeFirstVariable (RingHom.id K) Q a).coeff i)
    (y : K) (hy : (normalizedSpecialization2 (specializeFirstVariable (RingHom.id K) Q a) x₁ e).IsRoot y) :
    v y ≤ r ^ ((M : ℝ) / w - e) := by
  have hS : (specializeFirstVariable (RingHom.id K) Q a).Monic := hQ.map _
  have hDegEq : (specializeFirstVariable (RingHom.id K) Q a).natDegree = Q.natDegree := hQ.natDegree_map _
  refine normalized_root_valuation_le v _ hS x₀ x₁ e ((M : ℝ) / w) r hr hr1 hx
    (fun i => hDegEq ▸ hDividesPower i) (fun i m => ?_) y hy
  have h := valuation_shifted_coeff_mul_pow_le v (Q.coeff i) x₀ a w ((Q.natDegree - i) * M) hw r hr1
    (hint i) (hCoeff29 i) ha m
  have hDivEq : (((Q.natDegree - i) * M : ℕ) : ℝ) / w = ((Q.natDegree - i : ℕ) : ℝ) * ((M : ℝ) / w) := by
    push_cast; ring
  rw [hDegEq, ← hDivEq]
  simpa only [specializeFirstVariable, coeff_map] using h

end ArithmeticResults.DegreeTheory
