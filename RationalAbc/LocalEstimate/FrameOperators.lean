import RationalAbc.LocalEstimate.FrameOpposition
import RationalAbc.LocalEstimate.ResolutionFiltrations

/-!
# How a frame acts on a pair of filtrations

The frame at ∞ is a product of three elementary shears. An invertible
operator fixes the indicator filtration of a stable subspace. Since
it preserves cone inner products, the two pairings with the indicator
still sum to zero when both directions move by this operator.

The remaining statements of P.M59765 are `first_column` in
WeightAction and `frame_for_pair` in FrameOpposition.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M59765 · lines 13–20
theorem infinity_frame :
    (targetFrame (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem finite_frame (a : K) :
    (targetFrame (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem three_shears :
    targetFrame (K := K) OnePoint.infty = lower 1 * upper (-(1 : K)⁻¹) * lower 1 := by
  refine Subtype.ext ?_
  simp only [infinity_frame, Matrix.SpecialLinearGroup.coe_mul]
  simp [lower, upper]

-- Project 11 · P.M59765 · lines 44–47
theorem act_zero (u : M.toSubmoduleModel.endomorphismAlgebraˣ) :
    actOnFiltration u (0 : M.UnitFiltration) = 0 := by
  apply actOnFiltration_eq_of_stable
  intro a
  rw [LatticeFiltration.step_zero]
  split_ifs
  · exact le_top
  exact (Sub.mapEnd_bot _).le

-- Project 11 · P.M59765 · lines 49–53
theorem act_indicator {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {T : M.Sub Unit}
    (stable : Stabilizes u.1 T) :
    actOnFiltration u (indicatorFiltration T) = indicatorFiltration T := by
  apply actOnFiltration_eq_of_stable
  intro a
  rw [step_indicator]
  split_ifs
  · exact le_top
  · exact stable
  exact (Sub.mapEnd_bot _).le

-- Project 11 · P.M59765 · lines 55–56
theorem act_opposite (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {x y : M.UnitFiltration}
    (opp : IsOpposite x y) : IsOpposite (actOnFiltration u x) (actOnFiltration u y) := by
  rw [IsOpposite, ← actOnFiltration_box, opp, act_zero]

-- Project 11 · P.M59765 · lines 58–60
theorem act_cancel {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {x y : M.UnitFiltration}
    {T : M.Sub Unit} (stable : Stabilizes u.1 T) (h : CancelsOnIndicator x y T) :
    CancelsOnIndicator (actOnFiltration u x) (actOnFiltration u y) T := by
  rw [CancelsOnIndicator, ← act_indicator stable, coneInner_actOnFiltration, coneInner_actOnFiltration]
  exact h

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
