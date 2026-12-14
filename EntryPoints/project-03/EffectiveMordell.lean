import Statements.EffectiveMordellDefinitions
import P.M87023
import P.M01366

/-!
The proof transfers the characterization of plane polynomials of large height by
translating the smooth curve model of genus at least two and preserving irreducibility.
It combines this characterization with the imported plane height bound and derives the
joint coordinate height estimate.

Source · project-03 · Statements.EffectiveMordellProved · lines 1–27
-/

namespace ReadingEdition.EffectiveMordellAdapter

open w439130.w285463 renaming
  w878431 → importedPlaneGenus,
  w924706 → importedPlaneGenusTheorem
open w822756 renaming
  model → smoothCurveModelIff,
  w685450 → planeHeightDefinitionsAgree,
  row → jointStatementOfEffectiveMordell
open w439130.w180618 renaming
  w284285 → importedPlaneHeightTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveMordellProof

-- For each polynomial only the existential curve model requires translation because the
-- large height and irreducibility predicates already agree.
theorem planeGenusIff : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ importedPlaneGenus :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (smoothCurveModelIff G))

-- The plane height equality and genus equivalence identify the two conjuncts of the
-- public statement.
theorem effectiveMordellStatementIff : EffectiveMordell.Statement ↔
    ((type_of% @importedPlaneHeightTheorem) ∧ (type_of% @importedPlaneGenusTheorem)) :=
  and_congr (Iff.of_eq planeHeightDefinitionsAgree.2.2.2.2.2.1) planeGenusIff

-- The two imported theorems supply the height estimate and its geometric
-- characterization.
theorem proveEffectiveMordell : EffectiveMordell.Statement :=
  effectiveMordellStatementIff.mpr ⟨importedPlaneHeightTheorem, importedPlaneGenusTheorem⟩

-- Applying the characterization to the model hypothesis yields the joint coordinate
-- height bound.
theorem row : EffectiveMordell.JointStatement := jointStatementOfEffectiveMordell proveEffectiveMordell

end EffectiveMordellProof

end

end ReadingEdition.EffectiveMordellAdapter
