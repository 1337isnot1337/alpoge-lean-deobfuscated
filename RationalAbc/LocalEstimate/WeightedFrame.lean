import RationalAbc.LocalEstimate.BlockFrameRegularity
import RationalAbc.LocalEstimate.FrameSystem

/-!
# The full frame assumptions

Archive P.M30832:81–89, using FrameLaws for lines 62–79. The two interpolation
operations are parameters, exactly as for BlockFrameRegularity. The last field
retains the extension of submodule models and its quantified cancellation
property even though the integer-weight calculation below only uses equivariance
and the preceding laws.
-/

noncomputable section
open RationalAbcReading.Lifts
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule

variable {p : ℕ} [Fact p.Prime]

structure WeightedFrame (m : ℕ) (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (ops : FrameOperations Ω) where
  act : ValuedSpace.LengthAction (BlockFrame p m) Ω
  assign : BlockSubmodule p m → Ω.UnitFiltration
  laws : FrameLaws m κ assign ops
  equivariant : ∀ g N, Admissible N → act.act g (assign N) = assign (BlockFrame.image g N)
  extension : ∀ g l j, j ≤ m + 1 → ∃ (M : ValuedSpace.{0} (PrimeFieldClosure p))
    (φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : ValuedSpace.PreservesLength φ)
    (o : M.UnitFiltration),
      LatticeFiltration.IsOpposite
        (ValuedSpace.mapUnitFiltration φ (h Unit) (assign (levelSpan (frameVector g l) j))) o ∧
      ∀ N, (∃ j' ≤ j, N = levelSpan (frameVector g l) j') ∨ AvoidsOrContains g l N →
        LatticeFiltration.CancelsOnSteps
          (ValuedSpace.mapUnitFiltration φ (h Unit) (assign (levelSpan (frameVector g l) j))) o
          (ValuedSpace.mapUnitFiltration φ (h Unit) (assign N))

variable {m : ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω}

def WeightedFrame.project (X : WeightedFrame m Ω κ ops) : FrameSystem m Ω κ :=
  ⟨X.assign, X.laws.toBlockLaws, ⟨X.act, X.equivariant⟩⟩

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
