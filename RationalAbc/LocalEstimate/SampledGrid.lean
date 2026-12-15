import RationalAbc.LocalEstimate.SampledBlocks

/-!
# From sampled blocks and compatible motions to the grid hypotheses

`distributionInputs` groups the product law, the assumed transport
`move` and the exponential intersection bound `meet`. The grid uses
`gaussianModel` directly. The `rfl` identifies its Y with a twisted step.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.SampledBlocks
open Sampling SlotTransport

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} (d : SampledBlocks ζ κ j E)

theorem distributionInputs : d.b.DistributionInputs d.C :=
  ⟨d.law, d.move, d.meet⟩

def toGridInputs
    (motions : ∀ β, ∃ T : BlockMotion (spectralCharacters (d.b.Ω β)) (j β),
      (fun z => pair (d.b.length β) (T.line z)) = d.b.first β) : GridInputs ζ κ j E :=
  d.laws.gridInputsOfSignedCells d.pos d.normal d.gaussianModel d.cells (fun _ _ _ _ => rfl) motions

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.SampledBlocks
