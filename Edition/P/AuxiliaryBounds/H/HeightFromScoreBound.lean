/- Reading edition
Shows that a finite basic filtered element bounded by R, whose negative step scores never
exceed c, has height at most 2Rc, given nonnegative R and c.
-/

module
public import P.AuxiliaryBounds.F.FixedSubspaceAtomicDecomposition
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace HeightScoreBound
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem height_le_of_bounded_score (y : h.W.M.F) (hy : h.isFiniteBasic y) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hyR : IsBoundedBy y R) (hIndexWeightEq : ∀ a, -h.normalizedDegreeScore (y.step a) ≤ c) : h.negativeDegreeIntegral y ≤ 2 * R * c := by
  have hf : MeasureTheory.Integrable fun a => h.normalizedDegreeScore (y.step a) := h.integrable_score_step hy
  have key : ∀ a, -h.normalizedDegreeScore (y.step a) ≤ (Set.Icc (-R) R).indicator (fun _ => c) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha]
      exact hIndexWeightEq a
    · rw [Set.indicator_of_notMem ha]
      rcases not_and_or.mp ha with h1 | h1
      · push_neg at h1
        have htop : y.step a = ⊤ := top_unique (by rw [← hyR.1]; exact y.anti h1.le)
        rw [htop, h.score_top]
        simp
      · push_neg at h1
        rw [hyR.2 a h1, h.score_bot]
        simp
  have hint : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => c)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  unfold negativeDegreeIntegral
  rw [← MeasureTheory.integral_neg]
  calc ∫ a, -h.normalizedDegreeScore (y.step a) ≤ ∫ a, (Set.Icc (-R) R).indicator (fun _ => c) a :=
        MeasureTheory.integral_mono hf.neg hint key
    _ = 2 * R * c := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc]
        simp only [Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
        ring

end HeightScoreBound

end ZeroEstimates.Field
