import Statements.ClassGroupsAndFields
import P.ExplicitBounds.F.FiveExponentialsCountingConclusions

/-!
The two counting estimates use different internal namespaces. After identifying the definitions, the proof pairs the five-exponential and six-exponential bounds.

Source · project-11 · Statements.ClassGroupsAndFieldsProved · lines 1–33
-/

namespace ReadingEdition.ClassGroupsAndFieldsAdapter

open ArithBounds.CountingFieldsBounds2.TowerConstants2 renaming
  field_counts_five_exponentials → fiveExponentials,
  field_counts_six_exponentials → sixExponentials,
  fiveLevelFieldCountConstant → sourceFiveExponentialsConstant,
  FiveLevelFieldAndTorsionBounds → sourceCountsFiveExponentials,
  sixfoldTowerBound → sourceTowerConst
open StatementData renaming
  expTower → sourceTower
open CountingFields2 renaming
  EmbeddedNumberField → sourceSubfields,
  FiniteWithCardAtMost → sourceAtMost,
  index → sourceIndex,
  FieldsUnramifiedOutsideBound → sourceUnramifiedOutsideWith,
  DiscriminantMultiplicityBound → sourceDiscriminantMultiplicityWith,
  NearlyLinearFieldCountBound → sourceNearlyLinearWith,
  MalleFieldCountBound → sourceMalleUpperWith,
  ClassGroupTorsionBound → sourceClassGroupTorsionWith
open ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 renaming
  FieldsUnramifiedOutsideBound → sourceUnramifiedOutsideWithTorsion,
  DiscriminantMultiplicityBound → sourceDiscriminantMultiplicityWithTorsion,
  NearlyLinearFieldCountBound → sourceNearlyLinearWithTorsion,
  MalleFieldCountBound → sourceMalleUpperWithTorsion,
  ClassGroupTorsionBound → sourceClassGroupTorsionWithTorsion
open ArithBounds.CountingFieldsBounds2 renaming
  UniformFieldAndTorsionBounds → sourceAllCountsWith

set_option smartUnfolding false in
theorem definitions_eq :
    @ClassGroupsAndFields.AbcStatement.tower = @sourceTower ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @sourceSubfields ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @sourceAtMost ∧
    @ClassGroupsAndFields.CountingFields.index = @sourceIndex ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @sourceUnramifiedOutsideWith ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @sourceDiscriminantMultiplicityWith ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @sourceNearlyLinearWith ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @sourceMalleUpperWith ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @sourceClassGroupTorsionWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @sourceUnramifiedOutsideWithTorsion ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @sourceDiscriminantMultiplicityWithTorsion ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @sourceNearlyLinearWithTorsion ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @sourceMalleUpperWithTorsion ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @sourceClassGroupTorsionWithTorsion ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @sourceFiveExponentialsConstant ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @sourceCountsFiveExponentials ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @sourceAllCountsWith ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @sourceTowerConst :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem target_eq :
    ClassGroupsAndFields.Statement = ((type_of% @fiveExponentials) ∧ (type_of% @sixExponentials)) :=
  rfl

set_option smartUnfolding false in
theorem classGroupsAndFields : ClassGroupsAndFields.Statement :=
  target_eq.mpr ⟨fiveExponentials, sixExponentials⟩

end ReadingEdition.ClassGroupsAndFieldsAdapter
