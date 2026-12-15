/- Reading edition
Proves that big divisors admit bounded section families by splitting on whether the
function field is algebraic over the section subfield, using dimension bounds and centers.
-/

module
public import P.Arithmetic.T.TranscendentalElementObstructsBigness
public import P.Arithmetic.I.IndependentRatiosFromAlgebraicity
public import P.Arithmetic.B.BignessWitnessFromSectionRatios

@[expose] public section

namespace ArithmeticCore.Complete2
open Variety2

theorem big_by_reduction : BigByReduction := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (BigByReduction.sectionRatioField A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := BigByReduction.exists_indep_ratios_of_algebraic hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := BigByReduction.exists_nonzero_section_of_big A hA
    exact BigByReduction.exists_big_by_of_indep_ratios A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (BigByReduction.not_big_of_transcendental_over_ratios hP hE hD hC A hy)

end ArithmeticCore.Complete2
