import RationalAbc.LocalEstimate.FrameOperators

/-!
# Centering and cancellation for the weight directions

A frame preserves the distribution of weights, hence the first moment.
At infinity the direction is opposite to the upper filtration. Their
equal first moments sum to zero, so every direction has mean zero.
Two distinct directions admit one frame with those column lines.
An admissible subspace is stable under the whole action. Transporting the
two weight filtrations then preserves cancellation on its indicator.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

-- Project 11 · P.M33961 · lines 38–39
def weightDirection (P : IntegerResolution M)
    (ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ)
    (v : OnePoint K) : M.UnitFiltration :=
  actOnFiltration (ρ (targetFrame v)) P.upperFiltration

theorem weightDirection_step (v : OnePoint K) (a : ℝ) :
    (weightDirection P ρ v).step a =
      (P.atLeast ⌈a - 1 / 2⌉).mapEnd (ρ (targetFrame v)).1 :=
  step_actOnFiltration _ _ _

-- Project 11 · P.M83111 · lines 134–135
theorem firstMoment_act (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.UnitFiltration) :
    (actOnFiltration u x).firstMoment = x.firstMoment := by
  unfold actOnFiltration firstMoment
  rw [distribution_mapUnitFiltration]

variable [Infinite K]
include A

-- Alternative to P.M83922 lines 43–49 via Weyl reversal over infinite K.
theorem infinity_direction :
    weightDirection P ρ OnePoint.infty = P.lowerFiltration := by
  apply LatticeFiltration.ext
  funext a
  rw [weightDirection_step, P.step_lowerFiltration, A.swap_cut]

-- Project 11 · P.M83111 · lines 136–140
theorem direction_centered (v : OnePoint K) : (weightDirection P ρ v).firstMoment = 0 := by
  have h := P.opposite_filtrations.firstMoment
  rw [← A.infinity_direction, weightDirection, firstMoment_act] at h
  rw [weightDirection, firstMoment_act]
  linarith

-- Project 11 · P.M83922 · lines 59–65
theorem pair_of_directions {s t : OnePoint K} (ne : s ≠ t) :
    ∃ g : SpecialLinearGroup (Fin 2) K,
      weightDirection P ρ s = actOnFiltration (ρ g) P.upperFiltration ∧
      weightDirection P ρ t = actOnFiltration (ρ g) P.lowerFiltration := by
  obtain ⟨g, hs, ht⟩ := A.paired_cuts (weightDirection P ρ) weightDirection_step ne
  refine ⟨g, LatticeFiltration.ext (funext fun a => ?_), LatticeFiltration.ext (funext fun a => ?_)⟩
  · rw [hs, step_actOnFiltration, P.step_upperFiltration]
  rw [ht, step_actOnFiltration, P.step_lowerFiltration]

-- Project 11 · P.M83922 · lines 66–69
theorem opposite_directions {s t : OnePoint K} (ne : s ≠ t) :
    IsOpposite (weightDirection P ρ s) (weightDirection P ρ t) := by
  obtain ⟨g, hs, ht⟩ := A.pair_of_directions ne
  rw [hs, ht]
  exact act_opposite (ρ g) P.opposite_filtrations

-- Project 11 · P.M83922 · lines 70–74
theorem cancel_indicator {T : M.Sub Unit} (h : A.Admissible T)
    {s t : OnePoint K} (ne : s ≠ t) :
    CancelsOnIndicator (weightDirection P ρ s) (weightDirection P ρ t) T := by
  obtain ⟨g, hs, ht⟩ := A.pair_of_directions ne
  rw [hs, ht]
  exact act_cancel (A.stable T h g) ((P.cancelsOnIndicator_iff_stabilizes T).2 h.1)

theorem direction_orthogonal (y : M.UnitFiltration) (hy : ∀ a, A.Admissible (y.step a))
    {s t : OnePoint K} (ne : s ≠ t) :
    IsConeOrthogonal (weightDirection P ρ s) (weightDirection P ρ t) y :=
  (A.opposite_directions ne).cancelsOnSteps_iff_orthogonal.1 fun a => A.cancel_indicator (hy a) ne

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
