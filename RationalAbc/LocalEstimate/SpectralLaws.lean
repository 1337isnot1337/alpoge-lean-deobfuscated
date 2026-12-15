import RationalAbc.LocalEstimate.SpectralEvaluation

/-!
# Discharging the spectral inputs for slots

The canonical choice uses the cell model attached to each opposite
pair. It supplies all the spectral laws used by SlotMotion and
SlotExpansion. The motion estimates for a family of blocks still
require the geometric data in BlockMotion.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid

variable {K : Type} [Field K] {M N : ValuedSpace.{0} K}

def spectralCalculus (M : ValuedSpace.{0} K) : SlotCalculus M where
  eval := OppositePair.spectralEval
  commute := fun h h' f => OppositePair.commutesWith_spectralEval h h' f

theorem spectralCharacters (M : ValuedSpace.{0} K) : CharacterLaws (spectralCalculus M) where
  one := OppositePair.spectralEval_character_one
  mul := OppositePair.spectralEval_character_mul

theorem spectralResolutions (M : ValuedSpace.{0} K) : ResolutionLaws (spectralCalculus M) where
  stable := fun h f => OppositePair.spectralEval_stable h f
  resolve := by
    intro x p hp D
    obtain ⟨G, cuts, diagonal, _, below⟩ := x.exists_floor_resolution hp D
    exact ⟨G, cuts, diagonal, below⟩

theorem spectralCompatible {Φ : M.toSubmoduleModel.Hom N.toSubmoduleModel}
    (h : ValuedSpace.PreservesLength Φ) :
    SlotTransport.Compatible (spectralCalculus M) (spectralCalculus N) h :=
  fun x f => x.map_spectralEval h f

theorem spectralExpansions {p : ℕ} [Fact p.Prime] (M : ValuedSpace.{0} (PrimeFieldClosure p)) :
    SlotTransport.HasSlotExpansions (spectralCharacters M) :=
  (spectralResolutions M).hasSlotExpansions (spectralCharacters M)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
