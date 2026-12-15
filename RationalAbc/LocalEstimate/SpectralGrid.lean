import RationalAbc.LocalEstimate.GaussianProjectors
import RationalAbc.LocalEstimate.BlockMotion

/-!
# Grid data from the spectral action and block motions

An adapter for the grid assembly in archive P.M83425. The Gaussian
model and its zero-twist identity give the positive steps of the first
coordinate. We retain the negative steps from archive P.M73559:59.
Together these imply the exact single-bin identity used by GridInputs.

Take the canonical spectral calculus on the ambient space and on
each block. The motion bounds and their matching lines still come
from the caller, as do the three cancellation laws. The transport,
expansion and one-slot approximation are consequences.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open Sampling SlotTransport

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
    {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → Sample → ZMod (p ^ n)}
    {b : BlockImages ζ κ j E} (a : b.ModelInputs)

def BlockImages.ModelInputs.toGridInputs
    (down : ∀ β r, a.model.C.cell {ω | r ≤ -(ω β).1} = (b.first β 0).down.step r)
    (off : ∀ β w z {s t : σ → ℝ≥0}, s β = 0 →
      cancelsAlong (b.first β w) (twistedFiltration ζ j E z s t))
    (distinct : ∀ {β β' : σ}, β ≠ β' → ∀ w w',
      cancelsAlong (b.first β w) (b.first β' w').up ∧
      cancelsAlong (b.first β w) (b.first β' w').down)
    (sum : ∀ β w {F : Set (σ → ℝ)}, MeasurableSet F →
      cancelsAt (b.first β w) (a.model.C.cell (pairSum ⁻¹' F)))
    (motions : ∀ β, ∃ X : BlockMotion (spectralCharacters (b.Ω β)) (j β),
      (fun z => pair (b.length β) (X.line z)) = b.first β) :
    GridInputs ζ κ j E where
  blocks := b
  modelInputs := a
  spectral := spectralCalculus W.M
  cut_eq β D i := a.model.floorProjector_first (n := b.first β 0) β (a.first_cell β) (down β) D i
  cancels_off := off
  distinct := distinct
  cancels_sum := sum
  eventual := b.eventual_of_motion (spectralCharacters W.M) (spectralExpansions W.M) fun β => by
    obtain ⟨X, h⟩ := motions β
    exact ⟨spectralCalculus (b.Ω β), spectralCharacters (b.Ω β), X, spectralCompatible (b.length β), h⟩

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
