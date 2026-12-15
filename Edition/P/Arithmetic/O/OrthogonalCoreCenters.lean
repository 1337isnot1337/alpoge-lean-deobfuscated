/- Reading edition
Picks a coordinate of maximal valuation to show every valuation ring containing the base
field dominates a maximal ideal of some chart of the model.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

theorem exists_closed_point_local_ring_subset : ExistsClosedPointLocalRingSubset := by
  intro L K _ _ _ X O hL
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => O.valuation (X.x b))
    Finset.univ_nonempty
  have hCoeffMem : ∀ a ∈ X.chart2 b, a ∈ O := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (X.x_ne b)))]
      exact hb i (Finset.mem_univ _)
    | algebraMap r => exact hL r
    | add y w _ _ hy hw => exact add_mem hy hw
    | mul y w _ _ hy hw => exact mul_mem hy hw
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (centerPrime O hCoeffMem).isPrime.ne_top
  refine ⟨b, ⟨M, hM.isPrime⟩, hM, fun y hy => ?_⟩
  exact localRing_center_subset O hCoeffMem
    (local_ring_antitone (show centerPrime O hCoeffMem ≤ ⟨M, hM.isPrime⟩ from hle) hy)

end ArithmeticCore.PluriformRegularity
