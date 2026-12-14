import Statements.ErdosSzemeredi
import P.M05309

/-!
The argument checks that the public iterated sumsets, product sets and explicit tower
constants agree definitionally with the imported constructions. The three-set sum-
product estimate and the many-term growth estimate then combine directly into the public
statement.

Source · project-03 · Statements.ErdosSzemerediProved · lines 1–21
-/

namespace ReadingEdition.ErdosSzemerediAdapter

open w387988.w898504 renaming
  w903181 → importedSums,
  v347419 → importedProds
open w351061 renaming
  w719260 → importedTower
open w387988.w898504.w363232 renaming
  w227842 → ImportedSumProductWith,
  w159041 → ImportedThreeSets,
  w496674 → ImportedManyFoldWith,
  w906684 → ImportedManyTerms,
  w097985 → importedThreeSetsBound,
  w165977 → importedManyTermsBound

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
