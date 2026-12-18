/- Reading edition
Bounds the score gap after doubling truncation level from below by the previous gap minus
C·b times dyadic tail dimension sums and minus C·b·log(4b).
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.G.GapStabilityUnderProfileChange
public import P.Zeta.G.GapDoublingForIntegerSteps
public import P.Zeta.T.TruncationPreservesFiniteness
public import P.Zeta.T.TruncationSymmetricDifferenceBound
public import P.ZeroEstimates.S.SigmaTensorScoreAdditivity

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem gap_doubling_lower_bound (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ExpansionData k), E.H ≤ H → E.IsAdapted (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.isFiniteBasic (z v)) → (∀ v, ∃ R : ℕ, LocalModels.IsIntegerStep (z v) R) → ∀ b : ℕ, 1 ≤ b →
      normalizedDegreeScoreDiff h E (truncateAll h z b) b - C * b * ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
          (FiniteRankModel.size2 ((z v).step (a : ℝ)) + 1 - FiniteRankModel.size2 ((z v).step (1 - (a : ℝ)))) - C * b * Real.log (4 * b) ≤
        normalizedDegreeScoreDiff h E (truncateAll h z (2 * b)) (2 * b) := by
  obtain ⟨C, hCPos, hC⟩ := gap_stable_under_profile_change h k H
  refine ⟨2 * C, by positivity, ?_⟩
  intro E hEValid hoff z hf hint b hb
  have hfu : ∀ v, h.isFiniteBasic (truncateAll h z b v) := fun v => FiniteBasic2.isFiniteBasic_truncate2 h (z v) (hf v) _
  have hfz : ∀ v, h.isFiniteBasic (truncateAll h z (2 * b) v) := fun v => FiniteBasic2.isFiniteBasic_truncate2 h (z v) (hf v) _
  have hwu : h.W.Generated (stepTensor2 h (truncateAll h z b) (2 * b)) :=
    BasicFormula.generated_sigmaTensor h.toExt _ fun p => (hfu p.1).2 _
  have hwz : h.W.Generated (stepTensor2 h (truncateAll h z (2 * b)) (2 * b)) :=
    BasicFormula.generated_sigmaTensor h.toExt _ fun p => (hfz p.1).2 _
  have hBound := hC E hEValid hoff (2 * b) (by omega) (truncateAll h z (2 * b)) (truncateAll h z b) hwz hwu
  have hrange := gap_double_eq_of_integer_step h E hoff (truncateAll h z b) b
    (fun v => by obtain ⟨R, hR⟩ := hint v; exact FiniteBasic2.is_integer_step_truncate h (z v) hR b) hfu
  have hlen := FiniteBasic2.truncation_symmDiff_le_tail_sum h z b
  rw [hrange] at hBound
  push_cast at hBound
  have hLogEq : Real.log (2 * (2 * (b : ℝ))) = Real.log (4 * b) := by ring_nf
  rw [hLogEq] at hBound
  have hBNonneg : (0 : ℝ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ C * (2 * b))
  linarith

end ZetaTheory.GridApproximation.Scatter
