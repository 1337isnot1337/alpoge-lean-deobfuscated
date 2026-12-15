import Statements.ShafarevichVarieties
import P.AdditionalResults.E.EffectiveHeightResultExports

/-!
The argument checks that the smooth hypersurface and good reduction definitions agree
with the imported formulation. It then transfers the imported counting and Szpiro
theorems through the definitional equality of their conjunction with the public
hypersurface assertion.

Source · project-01 · Statements.ShafarevichVarietiesProvedA · lines 1–17
-/

namespace ReadingEdition.ShafarevichVarietiesAAdapter

open SmoothHypersurfaces2 renaming
  IsSmoothForm2 → importedIsSmoothForm,
  subst → importedSubstitution
open SmoothHypersurfaces2.Quantitative2 renaming
  GoodReduction2 → importedGoodReduction
open SmoothHypersurfaces2.EffectiveCase2 renaming
  discriminantBound5 → importedConductor,
  Szpiro2 → ImportedSzpiro,
  Count2 → ImportedCount
open EffectiveHeightResults (importedHypersurfaceSzpiroProof)
open EffectiveHeightResults renaming
  count2 → importedHypersurfaceCountProof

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
