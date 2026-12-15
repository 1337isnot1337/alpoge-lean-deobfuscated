/- Reading edition
The proof identifies the public sharp Szpiro, j-invariant height and generalized Szpiro
predicates with their imported counterparts by definitional equality. Rewriting these
three predicates transfers the imported number field theorem with its common explicit
constant.
-/

import Statements.SzpiroConjectureSharp
import P.Arithmetic.E.ExplicitDoubleExponentialSzpiroBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SharpSzpiroFieldProof.definitions_eq :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @_root_.ArithmeticResults.DivAt2 ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @_root_.ArithmeticResults.IntegralAt2 ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @_root_.ArithmeticResults.IsModelAt2 ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @_root_.ArithmeticResults.minDiscOrd2 ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @_root_.ArithmeticResults.condExp2 ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @_root_.ArithmeticResults.logMinDisc2 ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @_root_.ArithmeticResults.logTameCond2 ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @_root_.ArithmeticResults.jInv2 ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @_root_.ArithmeticResults.naiveCurveHeight2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SharpSzpiroFieldProof.szpiro_field_sharp_with_eq : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @_root_.ArithmeticResults.ImportedSzpiroFieldSharpWith := rfl

theorem SharpSzpiroFieldProof.j_invariant_height_sharp_with_eq : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @_root_.ArithmeticResults.importedJInvariantHeightFieldSharpWith := rfl

theorem SharpSzpiroFieldProof.generalised_szpiro_sharp_with_eq : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @_root_.ArithmeticResults.importedGeneralisedSzpiroFieldSharpWith := rfl

theorem SharpSzpiroFieldProof.target_matches : SzpiroConjectureSharp.OverField = (type_of% @ArithmeticCore.DoubleExponentialSzpiro.sharp_field_bounds_of_double_exp_formula) := by
  unfold SzpiroConjectureSharp.OverField
  first
    | (rw [SharpSzpiroFieldProof.szpiro_field_sharp_with_eq, SharpSzpiroFieldProof.j_invariant_height_sharp_with_eq, SharpSzpiroFieldProof.generalised_szpiro_sharp_with_eq]; done)
    | (rw [SharpSzpiroFieldProof.szpiro_field_sharp_with_eq, SharpSzpiroFieldProof.j_invariant_height_sharp_with_eq, SharpSzpiroFieldProof.generalised_szpiro_sharp_with_eq]; rfl)

theorem SharpSzpiroFieldProof.published_result : SzpiroConjectureSharp.OverField :=
  SharpSzpiroFieldProof.target_matches.mpr @ArithmeticCore.DoubleExponentialSzpiro.sharp_field_bounds_of_double_exp_formula
