import Statements.ShafarevichVarieties
import P.M27131

/-!
The argument checks that the smooth hypersurface and good reduction definitions agree
with the imported formulation. It then transfers the imported counting and Szpiro
theorems through the definitional equality of their conjunction with the public
hypersurface assertion.

Source · project-01 · Statements.ShafarevichVarietiesProvedA · lines 1–17
-/

namespace ReadingEdition.ShafarevichVarietiesAAdapter

open w341306 renaming
  w209013 → importedIsSmoothForm,
  subst → importedSubstitution
open w341306.v690086 renaming
  w060234 → importedGoodReduction
open w341306.w063834 renaming
  v966035 → importedConductor,
  w321121 → ImportedSzpiro,
  v028199 → ImportedCount
open w099622 renaming
  v655071 → importedHypersurfaceCountProof,
  w408426 → importedHypersurfaceSzpiroProof

-- Definitional equality verifies that both formulations use the same smoothness,
-- reduction and effective bound predicates.
theorem ShafarevichHypersurfacesTransfer.hypersurfaceDefinitionsAgree :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @importedIsSmoothForm ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @importedSubstitution ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @importedGoodReduction ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @importedConductor ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @ImportedSzpiro ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @ImportedCount :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The public hypersurface assertion unfolds to the conjunction of the imported counting
-- and Szpiro theorem types.
theorem ShafarevichHypersurfacesTransfer.hypersurfacesEqImportedBounds : ShafarevichVarieties.Hypersurfaces = ((type_of% @importedHypersurfaceCountProof) ∧ (type_of% @importedHypersurfaceSzpiroProof)) :=
  rfl

-- Transporting the paired proofs along this equality establishes the hypersurface
-- component.
theorem ShafarevichHypersurfacesTransfer.shafarevichHypersurfacesProved : ShafarevichVarieties.Hypersurfaces :=
  ShafarevichHypersurfacesTransfer.hypersurfacesEqImportedBounds.mpr ⟨importedHypersurfaceCountProof, importedHypersurfaceSzpiroProof⟩

end ReadingEdition.ShafarevichVarietiesAAdapter
