/- Reading edition
The argument checks that the smooth hypersurface and good reduction definitions agree with
the imported formulation. It then transfers the imported counting and Szpiro theorems
through the definitional equality of their conjunction with the public hypersurface
assertion.
-/

import Statements.ShafarevichVarieties
import P.AdditionalResults.E.EffectiveHeightResultExports

theorem ShafarevichHypersurfacesTransfer.definitions_eq :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @_root_.SmoothHypersurfaces2.IsSmoothForm2 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces2.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @_root_.SmoothHypersurfaces2.Quantitative2.GoodReduction2 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces2.EffectiveCase2.discriminantBound5 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @_root_.SmoothHypersurfaces2.EffectiveCase2.Szpiro2 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @_root_.SmoothHypersurfaces2.EffectiveCase2.Count2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ShafarevichHypersurfacesTransfer.target_matches : ShafarevichVarieties.Hypersurfaces = ((type_of% @EffectiveHeightResults.count2) ∧ (type_of% @EffectiveHeightResults.importedHypersurfaceSzpiroProof)) :=
  rfl

theorem ShafarevichHypersurfacesTransfer.published_result : ShafarevichVarieties.Hypersurfaces :=
  ShafarevichHypersurfacesTransfer.target_matches.mpr ⟨EffectiveHeightResults.count2, EffectiveHeightResults.importedHypersurfaceSzpiroProof⟩
