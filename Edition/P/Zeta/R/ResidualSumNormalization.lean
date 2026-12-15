/- Reading edition
Defines the unscaled gathered X′ sum and normalized residual partition sum, proves A is
nonzero, and recovers the original box sum by scaling both terms together.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

def u₀ (F : E.DescentStepData) : E.w.W.M.F :=
  E.combinedOutput (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def normalizedDifferencePartitionSum (F : E.DescentStepData) : E.w.W.M.F := (E.A)⁻¹ • differencePartitionSum F

theorem u_def (F : E.DescentStepData) : F.u = E.A • u₀ F := rfl

theorem scale_ne_zero4 (E : ZeroDensityData2 L) : E.A ≠ 0 := by
  have hb : 0 < E.g.β := E.g.betaPos
  have hEZPos : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  intro h
  have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [ZeroDensityData2.A, NNReal.coe_zero, Real.coe_toNNReal _ (mul_pos hb hEZPos).le] at h'
  exact (mul_pos hb hEZPos).ne' h'

theorem scale_box_normalized_residual (F : E.DescentStepData) : E.A • (u₀ F ⊞₂ normalizedDifferencePartitionSum F) = F.u ⊞₂ differencePartitionSum F := by
  rw [MetricCone.smul_box, normalizedDifferencePartitionSum, smul_smul, mul_inv_cancel₀ (scale_ne_zero4 E), one_smul, u_def]

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds

end
