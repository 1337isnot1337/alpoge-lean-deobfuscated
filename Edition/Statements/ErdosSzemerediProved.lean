/- Reading edition
The argument checks that the public iterated sumsets, product sets and explicit tower
constants agree definitionally with the imported constructions. The three-set sum- product
estimate and the many-term growth estimate then combine directly into the public
statement.
-/

import Statements.ErdosSzemeredi
import P.Consequences.E.ExplicitSumProductCorollaries

set_option smartUnfolding false in
theorem ErdosSzemerediProof.definitions_eq :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @_root_.ArithmeticResults.SumProduct2.sums2 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @_root_.ArithmeticResults.SumProduct2.productSet ∧
    @ErdosSzemeredi.AbcStatement.tower = @_root_.StatementData.expTower ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @_root_.ArithmeticResults.SumProduct2.ExplicitConstantsForm2.SumProductWith2 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @_root_.ArithmeticResults.SumProduct2.ExplicitConstantsForm2.ThreeSets2 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @_root_.ArithmeticResults.SumProduct2.ExplicitConstantsForm2.ManyFoldWith2 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @_root_.ArithmeticResults.SumProduct2.ExplicitConstantsForm2.ManyTerms2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ErdosSzemerediProof.target_matches : ErdosSzemeredi.Statement =
    ((type_of% @ArithmeticResults.SumProduct2.ExplicitConstantsForm2.importedThreeSetsBound) ∧ (type_of% @ArithmeticResults.SumProduct2.ExplicitConstantsForm2.importedManyTermsBound)) :=
  rfl

theorem ErdosSzemerediProof.published_result : ErdosSzemeredi.Statement :=
  ErdosSzemerediProof.target_matches.mpr ⟨ArithmeticResults.SumProduct2.ExplicitConstantsForm2.importedThreeSetsBound, ArithmeticResults.SumProduct2.ExplicitConstantsForm2.importedManyTermsBound⟩
