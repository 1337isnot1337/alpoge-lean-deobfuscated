/- Reading edition
Combines the available index selection, gap exclusion and auxiliary bound hypotheses to
establish the empty index and bounds reduction.
-/

import P.Arithmetic.D.DyadicResidueGapAndFourthPowerReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Equiv

theorem empty_index_and_bounds_reduction : EmptyIndexAndBoundsReduction := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, hPSpec⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra hNonzero
    obtain ⟨σ, x, hm, hlt, hLSpec⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 hNonzero) hI
    rcases hLSpec with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases hPSpec with hd | hq
  · have hConstSeven : AdmissibleOddExponents (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ HasSubmaximalPairing D (C.S x).projectedUnitValuation u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ hConstSeven)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ hConstSeven)
  · exact hq

end ArithmeticCore.DiophantineExamples
