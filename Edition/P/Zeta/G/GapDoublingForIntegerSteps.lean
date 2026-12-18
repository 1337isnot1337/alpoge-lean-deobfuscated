/- Reading edition
Shows signed digit and rounded subspaces are generated for finite basic data, and the
score gap is unchanged when doubling the level for integer step profiles.
-/

module

public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.S.SignedDigitDoublingSplit
public import P.Zeta.R.RoundedSubspaceDoublingSplit
public import P.ZeroEstimates.S.SigmaTensorScoreAdditivity

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem generated_signedDigit_of_finite {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.isFiniteBasic (z v)) (b : ℕ) : h.W.Generated (stepTensor2 h z b) :=
  BasicFormula.generated_sigmaTensor h.toExt _ fun p => (hf p.1).2 _

theorem generated_expansion_comap {k : ℕ} (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (hf : ∀ v, h.isFiniteBasic (z v)) (b : ℕ) :
    h.W.Generated (expansionComap h E z b) :=
  SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.comap _ (generated_signedDigit_of_finite h z hf b))

theorem gap_double_eq_of_integer_step {k : ℕ} (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, LocalModels.IsIntegerStep (u v) b) (hf : ∀ v, h.isFiniteBasic (u v)) :
    normalizedDegreeScoreDiff h E u (2 * b) = normalizedDegreeScoreDiff h E u b := by
  obtain ⟨cV, hV⟩ := DoublingDecomposition.signedDigit_double_eq_blockSum h u b hu
  obtain ⟨auxiliaryG, hG⟩ := DoublingDecomposition.roundedGamma_double_eq_blockSum h E h₀ u b hu
  have hUBound := generated_signedDigit_of_finite h u hf b
  have hEUBound := generated_expansion_comap h E u hf b
  unfold normalizedDegreeScoreDiff
  rw [hV, hG, h.score_map_equiv cV _ (SubmoduleModel.Generated.blockSum (SubmoduleModel.Generated.bot _) (SubmoduleModel.Generated.blockSum hUBound (SubmoduleModel.Generated.top _))),
    h.score_map_equiv auxiliaryG _ (SubmoduleModel.Generated.blockSum (SubmoduleModel.Generated.top _) (SubmoduleModel.Generated.blockSum hEUBound (SubmoduleModel.Generated.bot _))),
    h.score_blockSum _ _ (SubmoduleModel.Generated.bot _) (SubmoduleModel.Generated.blockSum hUBound (SubmoduleModel.Generated.top _)), h.score_blockSum _ _ hUBound (SubmoduleModel.Generated.top _),
    h.score_blockSum _ _ (SubmoduleModel.Generated.top _) (SubmoduleModel.Generated.blockSum hEUBound (SubmoduleModel.Generated.bot _)), h.score_blockSum _ _ hEUBound (SubmoduleModel.Generated.bot _)]
  simp only [h.score_top, h.score_bot]
  ring

end ZetaTheory.GridApproximation.Scatter
