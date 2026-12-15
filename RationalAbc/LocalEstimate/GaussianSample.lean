import RationalAbc.LocalEstimate.BlockGaussian
import RationalAbc.LocalEstimate.GaussianCouplings
import RationalAbc.LocalEstimate.GaussianRegression

/-!
# Input data for constructing the Gaussian model

This replaces the sample record of archive P.M73559:30–34 by the
consequences used in P.M16955. The embedded block data include the
cutoff, the uniform tuple, the residue linear laws and the images of both
lines. The pairing laws supply incidence and the negative halves.

The full residue action is absent. Its conclusion in P.M73559:317–318
remains the explicit `move` input. The joint lattice is constructed
from the pairing laws, so neither its Gaussian law nor the bound on
its intersection with a shifted step is part of the record.
-/

noncomputable section
open MeasureTheory
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open Sampling ValuedSpace

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)}

structure SampledBlocks (ζ : ResidueGeometry.ResidueFamily W n) (κ : ℝ) (j : σ → ℕ)
    (E : σ × Bool → Sample → ZMod (p ^ n)) where
  b : BlockImages ζ κ j E
  laws : b.PairingLaws
  pos : 0 < κ
  normal : ∀ f, CenteredGaussian (ζ E f)
  move : ∀ z, ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, subspaceLength (g S) = subspaceLength S) ∧
    ∀ s t c, g ((twistedFiltration ζ j E 0 s t).step c) = (twistedFiltration ζ j E z s t).step c

namespace SampledBlocks
variable (d : SampledBlocks ζ κ j E)

def C : MeasureLattice (PairSample σ) (W.M.Sub Unit) := d.laws.jointCells

theorem cells : d.b.SignedCells d.C := d.laws.signedCells_joint

include d in
theorem mass : W.M.totalValue = 1 := (d.normal 0).totalValue

end SampledBlocks
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
