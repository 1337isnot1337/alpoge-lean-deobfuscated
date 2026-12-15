/- Reading edition
Combines a parent-tree regrouping of indices with residue sum relations and norm bounds to
decompose the pairing into edge terms with bounded coefficients.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal Classical

theorem pairing_edge_proof : PairingEdgeStep := by
  intro hRS hHeightAux hH hPointAux hP k K _ _ _ _ X s b hb β η hη
  obtain ⟨p, hp, -⟩ := hP k β s b hb.inj
  have hsum : ∑ i, fiberResidueSum X (b i) η = 0 := (hRS k K X s b hb η hη).1
  have hValueNonneg : 0 ≤ maxPairwiseEqualityExponent (valuationReal β) X b 2 η :=
    (hH k K X s b hb (valuationReal β) (fun a => (β a).2) (by simp [valuationReal]) (fun a a' => by simp [valuationReal]) 2 η hη 1).2.1
  refine ⟨fun π => if π.2 = p π.1 then
    (b π.1 - b π.2) * (∑ l with β (b l - b π.1) < β (b π.1 - b π.2), fiberResidueSum X (b l) η) else 0, ?_, ?_⟩
  · intro π
    dsimp only
    split_ifs with h
    · by_cases hNonzero : π.1 = π.2
      · simpa [hNonzero] using hValueNonneg
      have hpos : (0 : ℝ) < β (b π.1 - b π.2) := by
        have : b π.1 - b π.2 ≠ 0 := sub_ne_zero.2 (fun e => hNonzero (hb.inj e))
        exact_mod_cast (Valuation.pos_iff β).2 this
      have hd := (hPointAux k K X s b hb β η hη (b π.1) _ hpos).1
      have hle : auxiliaryImage (valuationReal β) X b 2 η (b π.1) (β (b π.1 - b π.2)) ≤ maxPairwiseEqualityExponent (valuationReal β) X b 2 η :=
        le_ciSup (f := fun π : Fin s × Fin s => auxiliaryImage (valuationReal β) X b 2 η (b π.1) (valuationReal β (b π.1 - b π.2)))
          (Set.finite_range _).bddAbove π
      simp only [NNReal.coe_lt_coe] at hd
      rw [map_mul, NNReal.coe_mul, mul_comm]
      exact hd.trans hle
    · simpa using hValueNonneg
  · intro u
    rw [(hHeightAux k K X s b hb η hη).2.2.2 u, hp u _ hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : b i - b (p i) = 0
    · have : i = p i := hb.inj (sub_eq_zero.1 hi)
      rw [← this]
      simp
    · simp only [dividedDifference4]
      rw [← mul_assoc, div_mul_cancel₀ _ hi]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
