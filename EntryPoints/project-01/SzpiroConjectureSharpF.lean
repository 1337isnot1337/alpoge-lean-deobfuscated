import Statements.SzpiroConjectureSharp
import P.M62298

/-!
The proof identifies the public sharp Szpiro, j-invariant height and generalized Szpiro
predicates with their imported counterparts by definitional equality. Rewriting these
three predicates transfers the imported number field theorem with its common explicit
constant.

Source · project-01 · Statements.SzpiroConjectureSharpProvedF · lines 1–34
-/

namespace ReadingEdition.SzpiroConjectureSharpFAdapter

open w351061 renaming
  ht → importedAbsoluteLogHeight
open w387988 renaming
  w601363 → importedDivAt,
  w737083 → importedIntegralAt,
  w116968 → importedIsModelAt,
  w029572 → importedMinDiscOrd,
  v405730 → importedCondExp,
  w072606 → importedLogMinDisc,
  w372971 → importedLogTameCond,
  w420111 → importedJInv,
  w021869 → importedNaiveCurveHeight,
  w482761 → importedSzpiroFieldSharpWith,
  w547942 → importedJInvariantHeightFieldSharpWith,
  w405191 → importedGeneralisedSzpiroFieldSharpWith
open w439130.w658736 renaming
  w408426 → importedSharpSzpiroFieldBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

-- The local model conditions, conductor quantities and heights underlying the three
-- inequalities agree definitionally.
theorem SharpSzpiroFieldProof.heightAndConductorDefinitions_eq_imported :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @importedAbsoluteLogHeight ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @importedDivAt ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @importedIntegralAt ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @importedIsModelAt ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @importedMinDiscOrd ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @importedCondExp ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @importedLogMinDisc ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @importedLogTameCond ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @importedJInv ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @importedNaiveCurveHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Identify each inequality as a predicate of the constant function so that the same
-- constant can be retained throughout.
theorem SharpSzpiroFieldProof.szpiroFieldSharpWith_eq_imported : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @importedSzpiroFieldSharpWith := rfl

theorem SharpSzpiroFieldProof.jInvariantHeightFieldSharpWith_eq_imported : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @importedJInvariantHeightFieldSharpWith := rfl

theorem SharpSzpiroFieldProof.generalisedSzpiroFieldSharpWith_eq_imported : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @importedGeneralisedSzpiroFieldSharpWith := rfl

theorem SharpSzpiroFieldProof.overField_eq_importedSharpBounds : SzpiroConjectureSharp.OverField = (type_of% @importedSharpSzpiroFieldBounds) := by
  -- Unfold the field statement to expose the three predicates under the quantifier over
  -- the explicit constant.
  unfold SzpiroConjectureSharp.OverField
  -- Rewriting all three predicates identifies the entire conjunction with the type of the
  -- imported theorem.
  first
    | (rw [SharpSzpiroFieldProof.szpiroFieldSharpWith_eq_imported, SharpSzpiroFieldProof.jInvariantHeightFieldSharpWith_eq_imported, SharpSzpiroFieldProof.generalisedSzpiroFieldSharpWith_eq_imported]; done)
    | (rw [SharpSzpiroFieldProof.szpiroFieldSharpWith_eq_imported, SharpSzpiroFieldProof.jInvariantHeightFieldSharpWith_eq_imported, SharpSzpiroFieldProof.generalisedSzpiroFieldSharpWith_eq_imported]; rfl)

-- Transport the imported proof across the equality of propositions to obtain all three
-- number field bounds.
theorem SharpSzpiroFieldProof.sharpSzpiroBoundsOverNumberFields : SzpiroConjectureSharp.OverField :=
  SharpSzpiroFieldProof.overField_eq_importedSharpBounds.mpr @importedSharpSzpiroFieldBounds

end ReadingEdition.SzpiroConjectureSharpFAdapter
