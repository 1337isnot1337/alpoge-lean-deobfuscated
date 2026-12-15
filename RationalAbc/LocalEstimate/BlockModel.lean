import RationalAbc.LocalEstimate.BlockCells
import RationalAbc.LocalEstimate.BlockShift

/-!
# Supplying the two shifted-coordinate conditions

Archive P.M16955:104–124 transports a calculation from a single block.
Here we first transport its pairing laws to the ambient valued space.
The Gaussian law ensures that space has total value one. The sum
identity follows from the join and meet of the two cyclic submodules.
The shift steps split against all cells, since the shift cancels against
both coordinates of its own block and against every other block.

The final adapter needs the block pairings, positivity and normality,
a Gaussian model on signed cells with the given twisted
filtration, and matching block motions. In particular, it does not
construct the distribution or the tail estimate of that model.
-/

noncomputable section
open MeasureTheory RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
open Sampling BlockSubmodule BlockShift SlotTransport

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} {b : BlockImages ζ κ j E}

theorem mass_of_model (X : GaussianModel p W.M j κ) : W.M.totalValue = 1 := by
  have prob : IsProbabilityMeasure (gaussianPairs j κ) := by unfold gaussianPairs; infer_instance
  have val := X.C.valCell _ .univ
  rw [X.C.cellUniv, X.law, Measure.real, measure_univ, ENNReal.toReal_one] at val
  exact val

namespace PairingLaws
variable (h : b.PairingLaws)
include h

theorem ambient_laws (mass : W.M.totalValue = 1) (pos : 0 < κ) (β : σ) :
    BlockLaws (j β) κ (b.ambient β) where
  mass := mass
  pos := pos
  bot := by rw [ambient, b.bot, b.intoAmbient_zero]
  top := by rw [ambient, h.top, b.intoAmbient_zero]
  modular A B ha hb := by
    unfold ambient
    rw [← b.intoAmbient_box, ← b.intoAmbient_box, h.modular β _ _ ha hb]
  finite A B ha hb := (b.ambient_inner β A B).trans (h.finite β A B ha hb)
  mixed A B ha hb := (b.ambient_inner β A B).trans (h.mixed β A B ha hb)
  tails A B ha hb := (b.ambient_inner β A B).trans (h.tails β A B ha hb)

section
variable (mass : W.M.totalValue = 1) (pos : 0 < κ)
include mass pos

theorem shift_eq (β : σ) : b.blockShift β = b.ambient β (shiftSpace p (j β)) := by
  rw [blockShift, b.intoAmbient_box]
  simpa only [ambient] using sum_eq_shift (M := W.M) (ζ := b.ambient β) (h.ambient_laws mass pos β)

theorem shift_sum (β : σ) :
    (b.first β 0).up ⊞₂ (b.first β (p ^ j β)).up = b.blockShift β ⊞₂ (b.first β 0).up := by
  rw [b.first_at_zero, b.translated_first, h.shift_eq mass pos]
  simpa only [ambient] using twist_sum (M := W.M) (ζ := b.ambient β) (h.ambient_laws mass pos β)

theorem shift_split {C : MeasureLattice (PairSample σ) (W.M.Sub Unit)} (cells : b.SignedCells C)
    (β : σ) (a : ℝ) : C.RespectsCells ((b.blockShift β).step a) := by
  rw [h.shift_eq mass pos]
  refine cells.split _ fun γ => ?_
  rcases eq_or_ne β γ with rfl | ne
  · unfold cancelsAt
    rw [b.first_at_zero, h.first_down, b.second_span, h.second_down]
    exact ⟨shift_cancels (h.ambient_laws mass pos β) (.inl rfl) a,
      shift_cancels (h.ambient_laws mass pos β) (.inr rfl) a⟩
  · exact ⟨h.other ne.symm 0 (.inl shiftSpace_fg) a, h.second_other ne.symm (.inl shiftSpace_fg) a⟩

end

def modelInputs (positive : 0 < κ) (normal : ∀ f, CenteredGaussian (ζ E f))
    (X : GaussianModel p W.M j κ) (cells : b.SignedCells X.C)
    (Y : ∀ z s t c, X.Y z s t c = (twistedFiltration ζ j E z s t).step c) : b.ModelInputs :=
  b.modelInputsOfImages positive normal X Y (h.shift_sum (mass_of_model (W := W) X) positive)
    (h.shift_split (mass_of_model (W := W) X) positive cells)

def gridInputsOfSignedCells (positive : 0 < κ) (normal : ∀ f, CenteredGaussian (ζ E f))
    (X : GaussianModel p W.M j κ) (cells : b.SignedCells X.C)
    (Y : ∀ z s t c, X.Y z s t c = (twistedFiltration ζ j E z s t).step c)
    (motions : ∀ β, ∃ T : BlockMotion (spectralCharacters (b.Ω β)) (j β),
      (fun z => pair (b.length β) (T.line z)) = b.first β) :
    GridInputs ζ κ j E :=
  (h.cancellation_of_signed_cells (h.modelInputs positive normal X cells Y) cells).gridInputs motions

end PairingLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
