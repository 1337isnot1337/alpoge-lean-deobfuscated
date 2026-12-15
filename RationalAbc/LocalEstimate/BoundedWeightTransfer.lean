import RationalAbc.LocalEstimate.OppositeDirections
import RationalAbc.LocalEstimate.DoubledDirections
import RationalAbc.LocalEstimate.JetCovariance

/-!
# Transfer for a bounded weight action

Compare each direction to infinity by opposition or by equality.
Frame invariance and Weyl reversal give zero first moments. Given
jet limits, the integral formula and the four-point probe, prime-power
scaling extends the bounded even-weight calculation to real weights.

Here P.M35418 lines 25–27 are treated over an algebraically closed
perfect field of characteristic p, on its p + 1 prime-field nodes.
Weights have bounded support and all test steps must be admissible.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

private theorem admissible_top : A.Admissible ⊤ :=
  ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩

private theorem admissible_bot : A.Admissible ⊥ :=
  ⟨fun _ => (Sub.mapEnd_bot _).le, fun _ => ⟨(Sub.mapEnd_bot _).le, (Sub.mapEnd_bot _).le⟩⟩

-- Project 11 · P.M35418 · lines 25–27, restricted to bounded weights.
include A in
theorem bounded_weight_transfer [IsAlgClosed K] [DecidableEq K] [DecidableEq (OnePoint K)]
    {m p : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] [PerfectRing K p]
    {Y : Type} [MetricSpace Y] [MetricCone Y]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    (bound : P.SupportedIn m)
    (integral : J.IntegralJetSteps)
    (four : J.FourPointProbe) (limits : J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p)) :
    J.TransferLaw (primeNodes K p) (weightDirection P ρ) {y | ∀ a, A.Admissible (y.step a)} := by
  let e := primeNodes K p
  let L := weightDirection P ρ
  have norm (v : OnePoint (ZMod p)) : coneNorm (L (e v)) = coneNorm (L OnePoint.infty) := by
    rcases eq_or_ne OnePoint.infty (e v) with eq | ne
    · rw [eq]
    exact (opposite_formulas (A.opposite_directions ne)).1
  have even : J.EvenFibre e L A.Admissible :=
    A.bounded_even_fibre L integral limits.projectiveCovariance A.direction_centered bound weightDirection_step
  exact J.transfer_of_even e norm A.admissible_top A.admissible_bot four
    (limits.primeScale integral four e (inverseFrobenius_fixed K p)) even
    (fun y hy _ _ ne => A.direction_orthogonal y hy (e.injective.ne ne))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
