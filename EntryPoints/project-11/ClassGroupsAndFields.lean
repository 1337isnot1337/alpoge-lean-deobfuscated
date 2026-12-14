import Statements.ClassGroupsAndFields
import P.M24334

/-!
Separate the five-exponential and six-exponential estimates. The two families of counting definitions refer to different internal namespaces.

Source · project-11 · Statements.ClassGroupsAndFieldsProved · lines 1–33
-/

namespace ReadingEdition.ClassGroupsAndFieldsAdapter

open w403962.w179356.v298554 renaming
  w915776 → fiveExponentials,
  w379400 → sixExponentials,
  w792482 → sourceFiveExponentialsConstant,
  w756217 → sourceCountsFiveExponentials,
  w352827 → sourceTowerConst
open w351061 renaming
  w719260 → sourceTower
open w702762 renaming
  w061165 → sourceSubfields,
  w468562 → sourceAtMost,
  index → sourceIndex,
  w848634 → sourceUnramifiedOutsideWith,
  w687192 → sourceDiscriminantMultiplicityWith,
  w156827 → sourceNearlyLinearWith,
  w921125 → sourceMalleUpperWith,
  w547393 → sourceClassGroupTorsionWith
open w439130.v262029.w451509.v502029 renaming
  w848634 → sourceUnramifiedOutsideWithTorsion,
  w687192 → sourceDiscriminantMultiplicityWithTorsion,
  w156827 → sourceNearlyLinearWithTorsion,
  w921125 → sourceMalleUpperWithTorsion,
  w547393 → sourceClassGroupTorsionWithTorsion
open w403962.w179356 renaming
  w932337 → sourceAllCountsWith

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
