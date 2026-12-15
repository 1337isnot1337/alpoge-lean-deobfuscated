/- Reading edition
Proves that near a degenerate fiber value, distinct points of a normal curve lie on
different local branches of the plane curve, and relates discriminant root multiplicity to
fiber size.
-/

import P.GeometricBounds.L.LocalBranchCountsFromCurveCharts
import P.GeometricBounds.L.LocalBranchChartsAndFiberCardinality
import P.GeometricBounds.L.LocalBranchRootMultiplicity
import P.GeometricBounds.D.DistinctPointsInDistinctLocalBranches

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem local_branch_separation_holds : LocalBranchStep := by
  intro hL hP hE hF hD hG B γ k d φ f u D β hB hk hφ hf he hN hdis
  obtain ⟨b, hb⟩ := (hF B γ k φ f hB hk hφ hf).1
  obtain ⟨Δ, x, H⟩ := exists_regular_cover_chart hL hF hG hB hk hφ hf he hN hb
  obtain ⟨c, hc, hg⟩ := (hD B γ k φ f hB hk hφ hf).2.2.1 D b hdis hb
  refine and_assoc.1 ⟨?_, fun p hp p' hp' hPairRel h ε hε => H.toFiberBasisData.exists_approx_in_distinct_components hp hp' hPairRel h hε⟩
  by_cases hβ : (u.F β).Separable
  · have hn := H.toFiberBasisData.fiber_ncard_of_separable hβ
    have hD0 : ¬ D.IsRoot β := fun h0 => hb.fiber_gram_ne_zero hk hn (by rw [hg β hn, h0.eq_zero, mul_zero])
    rw [hn, rootMultiplicity_eq_zero hD0, zero_add]
    exact ⟨H.local_branch_count_of_separable2 hL hE hβ, rfl⟩
  · obtain ⟨ι, _, e, σ, r, hloc, hSigmaSpec⟩ := H.exists_branch_charts_of_inseparable hL hE hβ
    rw [hloc.fiber_ncard_of_separable H hL.hData27]
    exact ⟨hSigmaSpec, hloc.root_multiplicity_add_card_branches_eq H hL.hData27 hP.finiteness5 hc hg⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
