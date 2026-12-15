/- Reading edition
Proves the normalized section goal using monotonicity of Riemann–Roch spaces and
multiplicativity of projective vanishing orders from the standard filtration span
hypothesis, with a doubled divisor.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem normalized_section_goal_holds : NormalizedSectionGoal := by
  intro hC L K _ _ _ _ X E hE hED P hP
  have hI := hC.spaceMono
  have hM := hC.existence3
  set D : Divisor2 L K := (2 : ℤ) • X.K + (E + Finsupp.single P 1) with hD
  have hs1 : Divisor2.indexWeight (Finsupp.single P (1 : ℤ) : Divisor2 L K) = 1 := by
    simp [Divisor2.indexWeight]
  have hTwoGenusLe : (2 : ℤ) * genus2 L K ≤ D.indexWeight := by
    rw [hD, Divisor2.degree_add3, Divisor2.degree_add3, Divisor2.degree_zsmul, hC.degreeAdd L K X, hs1]
    rw [Divisor2.degree_add3, hC.degreeAdd L K X] at hED
    linarith
  have hnb := hC.weightSpec2 L K D P hTwoGenusLe
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : riemannRochSpace2 L (D - Finsupp.single P 1) < riemannRochSpace2 L D := by
    refine lt_of_le_of_ne (riemann_roch_space_mono hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra hNonzero
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hNonzero), sub_zero]
  rw [hQP] at hQ
  have hqNe : q ≠ 0 := fun h => hQ (Or.inl h)
  have hOrderLtNegSub : P.order3 q < -((D - Finsupp.single P 1 : Divisor2 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have hOrderBound := (P.upperTail_iff_of_ne_zero hqNe).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hOrderLtNegSub
  have hDAtP : D P = 2 * X.K P + 2 := by
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hP]
    ring
  have hz := P.order_uniformizer hC.valNeZero
  have hDiffNe := P.uniformizer_ne_zero4 hC.valNeZero
  obtain ⟨hDz, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
  have hw0 : (P.uniformizer5 / X.D P.uniformizer5) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hDiffNe hDz)
  have hParamOrderZero : P.order3 (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) = 0 := by
    rw [hM L K P _ _ hqNe hw0, P.order_pow18 hM (div_ne_zero hDiffNe hDz), P.order_div9 hM hDiffNe hDz, hz]
    push_cast
    omega
  have hValNe : P.val (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) ≠ 0 :=
    (P.val_ne_zero_iff2 hC (mul_ne_zero hqNe hw0) (Or.inr hParamOrderZero.ge)).2 hParamOrderZero
  refine ⟨(P.val (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2))⁻¹ • q, Submodule.smul_mem _ _ hqm, ?_⟩
  rw [smul_mul_assoc, P.val_smul2 hC _ (Or.inr hParamOrderZero.ge), inv_mul_cancel₀ hValNe]

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
