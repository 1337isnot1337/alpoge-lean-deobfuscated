import Statements.ErdosSzemeredi
import P.Consequences.E.ExplicitSumProductCorollaries

/-!
The argument checks that the public iterated sumsets, product sets and explicit tower
constants agree definitionally with the imported constructions. The three-set sum-
product estimate and the many-term growth estimate then combine directly into the public
statement.

Source · project-03 · Statements.ErdosSzemerediProved · lines 1–21
-/

namespace ReadingEdition.ErdosSzemerediAdapter

open ArithmeticResults.SumProduct2 renaming
  sums2 → importedSums,
  productSet → importedProds
open StatementData renaming
  expTower → importedTower
open ArithmeticResults.SumProduct2.ExplicitConstantsForm2 (importedThreeSetsBound importedManyTermsBound)
open ArithmeticResults.SumProduct2.ExplicitConstantsForm2 renaming
  SumProductWith2 → ImportedSumProductWith,
  ThreeSets2 → ImportedThreeSets,
  ManyFoldWith2 → ImportedManyFoldWith,
  ManyTerms2 → ImportedManyTerms

set_option smartUnfolding false in
-- Checking the underlying constructions and their explicit specialisations ensures that
-- both estimates use the stated sets and constants.
theorem ErdosSzemerediProof.sumProductDefinitions_eq :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @importedSums ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @importedProds ∧
    @ErdosSzemeredi.AbcStatement.tower = @importedTower ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @ImportedSumProductWith ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @ImportedThreeSets ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @ImportedManyFoldWith ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @ImportedManyTerms :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
-- The public conjunction is definitionally equal to the conjunction of the two imported
-- theorem types.
theorem ErdosSzemerediProof.statement_eq_importedConjunction : ErdosSzemeredi.Statement =
    ((type_of% @importedThreeSetsBound) ∧ (type_of% @importedManyTermsBound)) :=
  rfl

theorem ErdosSzemerediProof.erdosSzemerediSumProduct : ErdosSzemeredi.Statement :=
  -- Pair the three-set estimate with the many-term estimate and transport the conjunction
  -- to the public statement.
  ErdosSzemerediProof.statement_eq_importedConjunction.mpr ⟨importedThreeSetsBound, importedManyTermsBound⟩

end ReadingEdition.ErdosSzemerediAdapter
