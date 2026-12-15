/- Reading edition
Constructs each filtration stage as the span of all earlier generators and verifies the
stage criterion from the generator conditions and final membership of one.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

namespace ArithmeticCore.FixedDegree2

theorem span_filtration_exists : StageCriterionFromGenerators := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have hySpan : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left hySpan : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end ArithmeticCore.FixedDegree2
