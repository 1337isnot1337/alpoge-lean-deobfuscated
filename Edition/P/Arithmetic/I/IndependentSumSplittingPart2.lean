/- Reading edition
Proves that for independent fixed-polar summands each invariant under its coordinate
stabilizer, the combined sum over a finite set splits off any chosen member, via a flat
subcone decomposition.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciplesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

theorem split_independent_sum : IndependentSumSplit := by
  intro p _ _ W _ σ Γ _ _ Z x s i hZ hx hi
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep hZ hx
  rw [← finset_box_sum_insert_of_flat hFamilySpec (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end ArithmeticCore.E.PreliminaryApproximation
