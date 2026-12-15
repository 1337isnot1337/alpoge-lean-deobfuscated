/- Reading edition
Proves a bound by forming the divisor supported at two places with prescribed
multiplicities and analysing sections associated with it under the standing hypotheses.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem two_point_divisor_bound_holds : LevelRaisingStep := by
  intro hC hD k F _ _ _ _ X hg Q o y d a a' A hS hB m m' s hs
  set E : Divisor2 k F := .single o m + .single y m' with hEDef22
  set E' : Divisor2 k F := .single o (m + 1) + .single y (m' + 2) with hEDef8
  have hEPrimeEq : ∀ P, E' P = E P + (if o = P then 1 else 0) + (if y = P then 2 else 0) := by
    intro P
    simp only [hEDef22, hEDef8, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hif : ∀ P, (0 : ℤ) ≤ if o = P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have hIndicatorNonneg : ∀ P, (0 : ℤ) ≤ if y = P then 2 else 0 := fun P => by split_ifs <;> norm_num
  have hmono : riemannRochSpace2 k E ≤ riemannRochSpace2 k E' := riemann_roch_space_mono hC.spaceMono (Finsupp.le_def.2 fun P => by
    have := hEPrimeEq P; have := hif P; have := hIndicatorNonneg P; omega)
  have hMapsInto : ∀ u ∈ riemannRochSpace2 k E, a u ∈ riemannRochSpace2 k E' := by
    intro u hu
    rw [hC.spaceMono] at hu ⊢
    intro P
    have hz := P.order_uniformizer hC.valNeZero
    obtain ⟨h1, h2, -⟩ := (hD k F X P P.uniformizer5 hz).1 d a hS.1
    have hAtP := hEPrimeEq P
    by_cases hPEqY : P = y
    · have hay : P.OrderAtLeast3 (-1) (a P.uniformizer5) := by
        rw [hPEqY]; exact Or.inr (by rw [hS.2.1])
      have hg1 := h1 (-1) (by norm_num) hay _ u (hu P)
      rw [if_pos hPEqY.symm] at hAtP
      have := hif P
      exact P.bounded_mono232 (by omega) hg1
    · have hyNeP : y ≠ P := fun h => hPEqY h.symm
      have ha0 : P.OrderAtLeast3 0 (a P.uniformizer5) := hS.2.2 P hPEqY
      rw [if_neg hyNeP] at hAtP
      by_cases hoEqP : o = P
      · have := h1 0 (by norm_num) ha0 _ u (hu P)
        rw [if_pos hoEqP] at hAtP
        exact P.bounded_mono232 (by omega) this
      · have hEPZero : E P = 0 := by simp [hEDef22, hoEqP, hyNeP]
        rw [if_neg hoEqP, hEPZero] at hAtP
        have hu0 := hu P
        rw [hEPZero, neg_zero] at hu0
        rw [hAtP, add_zero, add_zero, neg_zero]
        exact h2 ha0 u hu0
  refine box_induction_on (p := fun s => ∃ s' ∈ box (riemannRochSpace2 k E') (riemannRochSpace2 k E'), Q.ι s' = A (Q.ι s)) ?_ ?_ hs
  · intro u hu q hq
    refine ⟨a u ⊗ₜ[k] q + u ⊗ₜ[k] a q,
      Submodule.add_mem _ (tmul_mem_box (hMapsInto u hu) (hmono hq)) (tmul_mem_box (hmono hu) (hMapsInto q hq)), ?_⟩
    rw [map_add, BaseChangeData.iota_tmul, BaseChangeData.iota_tmul, BaseChangeData.iota_tmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hB.1, hB.2.1, hB.2.2]
    ring
  · rintro s t ⟨s', hs', e1⟩ ⟨t', ht', e2⟩
    exact ⟨s' + t', Submodule.add_mem _ hs' ht', by rw [map_add, map_add, map_add, e1, e2]⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
