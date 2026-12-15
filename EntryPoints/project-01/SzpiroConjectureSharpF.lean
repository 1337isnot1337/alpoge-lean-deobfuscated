import Statements.SzpiroConjectureSharp
import P.Arithmetic.E.ExplicitDoubleExponentialSzpiroBounds

/-!
The proof identifies the public sharp Szpiro, j-invariant height and generalized Szpiro
predicates with their imported counterparts by definitional equality. Rewriting these
three predicates transfers the imported number field theorem with its common explicit
constant.

Source · project-01 · Statements.SzpiroConjectureSharpProvedF · lines 1–34
-/

namespace ReadingEdition.SzpiroConjectureSharpFAdapter

open StatementData renaming
  ht → importedAbsoluteLogHeight
open ArithmeticResults (importedJInvariantHeightFieldSharpWith importedGeneralisedSzpiroFieldSharpWith)
open ArithmeticResults renaming
  DivAt2 → importedDivAt,
  IntegralAt2 → importedIntegralAt,
  IsModelAt2 → importedIsModelAt,
  minDiscOrd2 → importedMinDiscOrd,
  condExp2 → importedCondExp,
  logMinDisc2 → importedLogMinDisc,
  logTameCond2 → importedLogTameCond,
  jInv2 → importedJInv,
  naiveCurveHeight2 → importedNaiveCurveHeight,
  ImportedSzpiroFieldSharpWith → importedSzpiroFieldSharpWith
open ArithmeticCore.DoubleExponentialSzpiro renaming
  sharp_field_bounds_of_double_exp_formula → importedSharpSzpiroFieldBounds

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
