/- Reading edition
Shows that a double box sum of cone elements over coordinates, zeroed outside a selector
set, equals the full box sum whenever profiles vanish off that selector set.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.B.BoxSumMomentsAndScaleRatio
public import P.AuxiliaryBounds.P.ProfileDifferencesAndFlatConeSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.Foundations
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

open Classical in
theorem selector_cone_sum_eq_full {ν : Type} [Fintype ν] [DecidableEq ν] (P : Nat.Primes) (n : ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i))
    (E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o)
    (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0) :
    (coneSum Finset.univ fun γ => coneSum Finset.univ fun τ' =>
        if (γ, τ') ∈ stepSet2 then w.toBase5.cone2 P n (a (γ, τ')) (E (γ, τ')) else 0) =
      coneSum Finset.univ fun i => w.toBase5.cone2 P n (a i) (E i) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hFieldProp := ZeroEstimates.nondegenerate_apply_of_nondegenerate2 hE
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (ZeroEstimates.mutually_indep_of_nondegenerate3 hE)
      (x := fun i => layeredDigitSum (w.toBase5.sys P h7) n (a i) (E i))
      fun i => ⟨(ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.toBase5.sys P h7) (ha i)).outputNode _ (hFieldProp i),
        (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.toBase5.sys P h7) (ha i)).eqv.perm_apply_eq_of_fixes_torsion (hFieldProp i)⟩
    have hCoreAtZero : (w.toBase5.core P).shiftIncrement 0 = 0 := by
      have h := ZeroEstimates.Core.shift_increment_finset_box_sum (w.toBase5.core P) (∅ : Finset Unit) (fun _ => 0)
      simpa [coneSum] using h
    have hif : ∀ i, (if i ∈ stepSet2 then w.toBase5.cone2 P n (a i) (E i) else 0) =
        (w.toBase5.core P).shiftIncrement (layeredDigitSum (w.toBase5.sys P h7) n (a i) (E i)) := by
      intro i
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
      split_ifs with hi
      · rfl
      · rw [ha0 i hi, ZeroEstimates.Cone.layered_digit_sum_zero (w.toBase5.sys P h7) (hFieldProp i), hCoreAtZero]
    have hConeSumEq : (fun γ => coneSum Finset.univ fun τ' =>
        if (γ, τ') ∈ stepSet2 then w.toBase5.cone2 P n (a (γ, τ')) (E (γ, τ')) else 0) =
        fun γ => (w.toBase5.core P).shiftIncrement (coneSum Finset.univ fun τ' => layeredDigitSum (w.toBase5.sys P h7) n (a (γ, τ')) (E (γ, τ'))) := by
      funext γ
      rw [ZeroEstimates.Core.shift_increment_finset_box_sum (w.toBase5.core P)]
      exact finsetBoxSum_congr fun τ' _ => hif (γ, τ')
    rw [hConeSumEq, ← ZeroEstimates.Core.shift_increment_finset_box_sum (w.toBase5.core P)]
    have hr : (fun i => w.toBase5.cone2 P n (a i) (E i)) =
        fun i => (w.toBase5.core P).shiftIncrement (layeredDigitSum (w.toBase5.sys P h7) n (a i) (E i)) := by
      funext i
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
    rw [hr, ← ZeroEstimates.Core.shift_increment_finset_box_sum (w.toBase5.core P)]
    congr 1
    rw [← ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_product hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  · have hz : ∀ i, w.toBase5.cone2 P n (a i) (E i) = 0 := fun i => by
      simp only [ZeroEstimates.Setup2.cone2, dif_neg h7]
    simp only [hz, ite_self, ZeroEstimates.finset_box_sum_zero3]

end ZeroEstimates.Field.Quantitative2.Foundations
