import RationalAbc.LocalEstimate.FibreLimit
import RationalAbc.LocalEstimate.AxisCompatibility
import RationalAbc.LocalEstimate.NodeShifts

/-!
# From a weighted frame and interpolation data to block motion

Given an interpolation structure J and a weighted frame X whose
operations come from J, motionOfJets constructs the block motion.
It takes three further inputs. These are the jet limits for ⊥, id,
p and inverse Frobenius, the integral jet formula and the four-point
probe. The construction supplies the shift, fibre and equivariance
laws needed by motionOfWindows. It leaves J and X as inputs.
-/

noncomputable section
open RationalAbcReading.Lifts RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {Y : Type} [MetricSpace Y] [MetricCone Y]
    [DecidableEq (PrimeFieldClosure p)] [DecidableEq (OnePoint (PrimeFieldClosure p))]

def WeightedFrame.motionOfJets
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (Ω.Sub Unit)) Y)
    (X : WeightedFrame m Ω κ (interpolationOperations J))
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe) :
    SlotTransport.BlockMotion (spectralCharacters Ω) m :=
  let laws := AxisWindows.tripleCompatibility J four
  let shift : (interpolationOperations J).TripleSteps := AxisWindows.tripleSteps J limits laws
  let fibre := Fibre.integralFibre J four integral
  X.motionOfWindows J limits integral four laws (X.tripleEquivariance_of_limits J limits)
    (AxisWindows.twistedEstimate J limits integral four shift fibre)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
