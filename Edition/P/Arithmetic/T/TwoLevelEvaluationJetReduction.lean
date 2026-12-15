/- Reading edition
Proves the jet approximation reduction using the standing context, projective vanishing
orders, and the negative logarithmic additive valuation at each place of the function
field.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem combination_system_of_inputs : CombinationSystemOfInputs := by
  intro cl hK k F _ _ _ _ X E T M u t hu ht
  have hM := cl.existence3
  have hA := cl.dualSpan
  have hP1 : ∀ P : Place5 k F, P.order3 P.uniformizer5 = 1 := fun P => P.order_uniformizer cl.valNeZero
  have hP0 : ∀ P : Place5 k F, P.uniformizer5 ≠ 0 := fun P => P.uniformizer_ne_zero4 cl.valNeZero
  set pointDivisor : Divisor2 k F := ∑ Q ∈ T, Finsupp.single Q (M Q : ℤ) with hMAux4
  have hMultiplicity : ∀ Q, pointDivisor Q = if Q ∈ T then (M Q : ℤ) else 0 := by
    intro Q
    rw [hMAux4, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have hDegSum : pointDivisor.indexWeight = ∑ Q ∈ T, (M Q : ℤ) := by
    show indexWeightHom (k := k) (F := F) pointDivisor = _
    rw [hMAux4, map_sum]
    exact Finset.sum_congr rfl fun Q _ => degree_single7 Q _
  have hDegLarge : 2 * (genus2 k F : ℤ) - 2 < (E - pointDivisor).indexWeight := by
    rw [degree_sub, hDegSum]
    exact_mod_cast ht
  have hRR := ((hK k F X).2 (E - pointDivisor)).2.2.2.2.2.2 hDegLarge
  let c : Place5 k F → ℤ → k := fun P i => t P i.toNat
  let poly : Place5 k F → F := fun P =>
    ∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.uniformizer5 ^ i
  choose tailPoly hPointSpec9 hPairwise3 using fun P => hRR P (poly P / u P)
  have hTailOne : ∀ P : Place5 k F, P.OrderAtLeast3 1 (poly P) := by
    intro P
    show P.OrderAtLeast3 1 (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.uniformizer5 ^ i)
    refine P.bounded_sum27 hA _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hz : P.OrderAtLeast3 i (P.uniformizer5 ^ i) := Or.inr (by rw [P.order_zpow2 hM (hP0 P), hP1 P, mul_one])
    have h2 := P.bounded_mul67 hM (P.ordGe_zero_algebraMap cl.valZero (c P i)) hz
    rw [zero_add] at h2
    exact P.bounded_mono232 hi1 h2
  have hFiberMem : ∀ P ∈ T, tailPoly P ∈ riemannRochSpace2 k E := by
    intro P hP
    rw [cl.spaceMono]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have hh : Q.OrderAtLeast3 (-E Q) (poly Q / u Q) := by
        rw [div_eq_mul_inv]
        have hinv : Q.OrderAtLeast3 (-(E Q + 1)) (u Q)⁻¹ := Or.inr (by rw [Q.valuation_order_inv hM (hu Q hP).1, (hu Q hP).2])
        have := Q.bounded_mul67 hM (hTailOne Q) hinv
        exact Q.bounded_mono232 (by omega) this
      have h1 : Q.OrderAtLeast3 (-E Q) (tailPoly Q - poly Q / u Q) :=
        Q.bounded_mono232 (by rw [Finsupp.sub_apply, hMultiplicity]; split_ifs <;> omega) (hPointSpec9 Q)
      have := hA k F Q (-E Q) _ _ h1 hh
      simpa using this
    · exact Q.bounded_mono232 (by rw [Finsupp.sub_apply, hMultiplicity]; split_ifs <;> omega) (hPairwise3 P Q hQ)
  refine ⟨∑ P ∈ T, tailPoly P, Submodule.sum_mem _ hFiberMem, fun P hP N hN => ?_⟩
  obtain ⟨hu0, huo⟩ := hu P hP
  have hSubApply : (E - pointDivisor) P = E P - M P := by rw [Finsupp.sub_apply, hMultiplicity, if_pos hP]
  have hu' : P.OrderAtLeast3 (E P + 1) (u P) := Or.inr huo.ge
  have hTailApprox : P.OrderAtLeast3 (M P + 1) ((∑ Q ∈ T, tailPoly Q) * u P - poly P) := by
    have hsplit : (∑ Q ∈ T, tailPoly Q) * u P - poly P =
        (tailPoly P - poly P / u P) * u P + (∑ Q ∈ T.erase P, tailPoly Q) * u P := by
      rw [← Finset.add_sum_erase T tailPoly hP, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [hsplit]
    refine hA k F P _ _ _ ?_ ?_
    · have := P.bounded_mul67 hM (hPointSpec9 P) hu'
      rw [hSubApply] at this
      exact P.bounded_mono232 (by omega) this
    · have hs : P.OrderAtLeast3 (-(E - pointDivisor) P) (∑ Q ∈ T.erase P, tailPoly Q) :=
        P.bounded_sum27 hA _ _ _ fun Q hQ => hPairwise3 Q P (Finset.ne_of_mem_erase hQ).symm
      have := P.bounded_mul67 hM hs hu'
      rw [hSubApply] at this
      exact P.bounded_mono232 (by omega) this
  have hg : P.OrderAtLeast3 0 (((∑ Q ∈ T, tailPoly Q) * u P - poly P) * P.uniformizer5 ^ (-((M P : ℤ) + 1))) := by
    have hz : P.OrderAtLeast3 (-((M P : ℤ) + 1)) (P.uniformizer5 ^ (-((M P : ℤ) + 1))) :=
      Or.inr (by rw [P.order_zpow2 hM (hP0 P), hP1 P, mul_one])
    have := P.bounded_mul67 hM hTailApprox hz
    simpa using this
  have heq : (∑ Q ∈ T, tailPoly Q) * u P =
      (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.uniformizer5 ^ i) +
      P.uniformizer5 ^ ((M P : ℤ) + 1) * (((∑ Q ∈ T, tailPoly Q) * u P - poly P) * P.uniformizer5 ^ (-((M P : ℤ) + 1))) := by
    rw [mul_left_comm, ← zpow_add₀ (hP0 P), add_neg_cancel, zpow_zero, mul_one]
    show _ = poly P + _
    ring
  obtain ⟨-, hc⟩ := cl.latticeSpec k F P P.uniformizer5 _ _ 1 ((M P : ℤ) + 1) (c P) (hP1 P) hg (by omega) heq
  have hN' := Finset.mem_Icc.1 hN
  rw [hc N (Finset.mem_Ico.2 ⟨by exact_mod_cast hN'.1, by omega⟩)]
  simp [c]

end ArithmeticCore.ValuedFunctionFields.riemannRoch
