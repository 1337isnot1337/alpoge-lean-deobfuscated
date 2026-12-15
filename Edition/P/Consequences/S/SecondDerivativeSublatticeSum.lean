/- Reading edition
Combines the inverse fourth power series for 6℘² − g2/2 with the coset decomposition of
sublattice sums to express the superlattice value as a sum of shifted values.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

theorem second_deriv_sublattice_sum_holds : SublatticeSumFromComponents := by
  intro hS hC Λ Λ' p t z hmem hdist hz
  rw [← (hS Λ' z hz).tsum_eq, tsum_mul_left, hC Λ Λ' p t z hmem hdist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hzNotMem : z - k * t ∉ Λ.lattice := fun h => hz ((hmem z).2 ⟨k, Finset.mem_range.1 hk, h⟩)
  rw [← (hS Λ (z - k * t) hzNotMem).tsum_eq, tsum_mul_left]

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
