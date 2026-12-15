import RationalAbc.LocalEstimate.AlignSamples
import RationalAbc.LocalEstimate.SampledGrid
import RationalAbc.LocalEstimate.GridSampling

/-!
# Simultaneous transport of twisted steps

Archive P.M73559:316–324. The shear in `BlockImages.uniform_twist`
preserves uniformity. A finite renaming aligns the two tuples.
For each renaming we assume some length-preserving order isomorphism
as in `RespectsRenamings`. The model omits the prime action and the
residue law of P.M46990:46–47 that provide it in the archive.

The final theorem also assumes κ > 0, centered Gaussianity for every
uniform tuple, and block images with their pairings and motions.
`SampledBlocks.toGridInputs` uses the constructed joint cells, law and
tail estimate. Then `sampling_of_grid_inputs` supplies the approximation.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems
namespace LinearSystems.Coordinates.GaussianGrid
open Sampling ValuedSpace SlotTransport
open scoped NNReal
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}

/-- Length is the real value of the relative measure against ⊥, external
to the order. We require preservation without imposing a group law. -/
def RespectsRenamings (ζ : ResidueGeometry.ResidueFamily W n) : Prop :=
  ∀ (g : Equiv.Perm Sample) (I : Finset SampleSlot),
    Preliminary.ResidueSampling.Coordinates.Renaming g I →
    ∃ T : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, subspaceLength (T S) = subspaceLength S) ∧
      ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (F : τ → Sample → ZMod (p ^ n)),
        UniformSample (fun ω α => F α ω) → ∀ (a : τ × Fin n → ℝ≥0) (c : ℝ),
          T ((ζ F a).step c) = (ζ (fun α => F α ∘ g.symm) a).step c

variable {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)}

theorem move_of_renaming (action : RespectsRenamings ζ)
    (b : BlockImages ζ κ j E) (z : σ → ℤ) :
    ∃ T : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, subspaceLength (T S) = subspaceLength S) ∧
      ∀ s t c, T ((twistedFiltration ζ j E 0 s t).step c) = (twistedFiltration ζ j E z s t).step c := by
  obtain ⟨g, I, hg, eq⟩ := Preliminary.ResidueSampling.Coordinates.align_uniform
    (Z := fun ω α => twistResidues 0 E α ω) (Z' := fun ω α => twistResidues z E α ω)
    (b.uniform_twist 0) (b.uniform_twist z)
  have frame : (fun α => twistResidues 0 E α ∘ g.symm) = twistResidues z E :=
    funext fun α => funext fun ω => congrFun (congrFun eq ω) α
  obtain ⟨T, len, transform⟩ := action g I hg
  refine ⟨T, len, fun s t c => ?_⟩
  refine (transform (twistResidues 0 E) (b.uniform_twist 0) (pairedWeights n j s t) c).trans ?_
  exact congrArg (fun F : σ × Bool → Sample → ZMod (p ^ n) => (ζ F (pairedWeights n j s t)).step c) frame

/-- Inputs from the richer block record for a single tuple. -/
structure MovingBlocks (ζ : ResidueGeometry.ResidueFamily W n) (κ : ℝ) (j : σ → ℕ)
    (E : σ × Bool → Sample → ZMod (p ^ n)) where
  b : BlockImages ζ κ j E
  laws : b.PairingLaws
  motions : ∀ β, ∃ T : BlockMotion (spectralCharacters (b.Ω β)) (j β),
    (fun z => pair (b.length β) (T.line z)) = b.first β

def MovingBlocks.grid (d : MovingBlocks ζ κ j E) (action : RespectsRenamings ζ)
    (pos : 0 < κ) (normal : ∀ a, CenteredGaussian (ζ E a)) : GridInputs ζ κ j E :=
  let sample : SampledBlocks ζ κ j E := ⟨d.b, d.laws, pos, normal, move_of_renaming action d.b⟩
  sample.toGridInputs d.motions

end LinearSystems.Coordinates.GaussianGrid
namespace PrimeGeometry.Estimates
open LinearSystems.Coordinates LinearSystems.Coordinates.GaussianGrid

theorem sampling_of_moving_blocks {p : ℕ} [Fact p.Prime] [NeZero p] {W : Sampling.PrimeModel p}
    {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    (action : RespectsRenamings ζ) (pos : 0 < κ)
    (normal : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (F : τ → Sampling.Sample → ZMod (p ^ n)) a,
      Sampling.UniformSample (fun ω α => F α ω) → CenteredGaussian (ζ F a))
    (blocks : ∀ {B : Type} [Fintype B] [DecidableEq B] (j : B → ℕ)
      (E : B × Bool → Sampling.Sample → ZMod (p ^ n)), (∀ β, j β < n) →
      Sampling.UniformSample (fun ω α => E α ω) → Nonempty (MovingBlocks ζ κ j E)) :
    SamplingHypothesis ζ κ := by
  apply sampling_of_grid_inputs
  intro B _ _ j E hj hE
  obtain ⟨d⟩ := blocks j E hj hE
  exact ⟨d.grid action pos fun a => normal E a hE⟩

end PrimeGeometry.Estimates
end RationalAbcReading.LocalGeometry
