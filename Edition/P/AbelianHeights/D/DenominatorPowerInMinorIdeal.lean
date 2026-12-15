/- Reading edition
Shows some power of each open set denominator lies in the ideal spanned by minors, using
localization properties of principal opens.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

theorem denominatorPowerReduction_holds : denominatorPowerReduction := by
  intro hloc R K _ _ _ g F i
  have := (hloc R K F.injective (F.den i) (F.den_ne_zero i)).1
  have htop : (1 : adjoinInverse K (F.den i)) ∈
      Ideal.map (algebraMap R (adjoinInverse K (F.den i))) (Ideal.span (Set.range F.minor)) := by
    have hMinorMap : algebraMap R (adjoinInverse K (F.den i)) ∘ F.minor = (F.polynomial2 i).minor :=
      funext fun E ↦ (F.polynomialMinorEq i E).symm
    rw [Ideal.map_span, ← Set.range_comp, hMinorMap, (F.polynomial2 i).minorsSpanTop]
    exact Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (F.den i)) _).mp htop
  rw [one_mul] at hm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (F.den i)) hm
  refine ⟨n + m, ?_⟩
  rw [pow_add, hn]
  exact Ideal.mul_mem_left _ _ ha

end ArithmeticCore.AbelianHeights2.LogChartPatching
