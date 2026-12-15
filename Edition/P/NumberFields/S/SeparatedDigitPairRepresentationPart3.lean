/- Reading edition
Proves separation of the two copies of each signed digit and derives a representation
result for ordered digit weights.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E.InfiniteDepthScaling (SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem paired_rows_separated {ι : Type} {dep : ι → ℕ} :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem paired_weight_comparison_of_le {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : SignedDigitExpansion dep → ℝ≥0)
    (ξ : ℝ≥0) (β : SignedDigitExpansion dep) (hst : s β ≤ t β) (l : ℕ) :
    level2 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      level2 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold level2
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem paired_weight_shear_reduction : PairedWeightShearReduction := by
  intro hHyp _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : shearedCoordinateRows K dep z' = addRowsWithCoefficients (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.SignedDigitExpansion.slot β)) - K.val (z (G.SignedDigitExpansion.slot β)))
      (shearedCoordinateRows K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [shearedCoordinateRows, G.survives, addRowsWithCoefficients]
      simp
      ring
    · simp [shearedCoordinateRows, G.survives, addRowsWithCoefficients]
  rw [hfr]
  refine ((hHyp K hK F (shearedCoordinateRows K dep z)).shearMatrix (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep))
    (fun β => (β, true)) _ _ y e i m paired_rows_separated fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (paired_weight_comparison_of_le s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
