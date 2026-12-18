/- Reading edition
The proof matches each set of counting definitions with its imported version,
then combines the five- and six-exponential bounds in a conjunction.
-/

import Statements.ClassGroupsAndFields
import P.ExplicitBounds.F.FiveExponentialsCountingConclusions

set_option smartUnfolding false in
theorem ClassGroupsProof.definitions_eq :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.StatementData.expTower ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.CountingFields2.EmbeddedNumberField ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.CountingFields2.FiniteWithCardAtMost ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.CountingFields2.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.CountingFields2.FieldsUnramifiedOutsideBound ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.CountingFields2.DiscriminantMultiplicityBound ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.CountingFields2.NearlyLinearFieldCountBound ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.CountingFields2.MalleFieldCountBound ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.CountingFields2.ClassGroupTorsionBound ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.FieldsUnramifiedOutsideBound ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.DiscriminantMultiplicityBound ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.NearlyLinearFieldCountBound ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.MalleFieldCountBound ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.ClassGroupTorsionBound ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.ArithBounds.CountingFieldsBounds2.TowerConstants2.fiveLevelFieldCountConstant ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.ArithBounds.CountingFieldsBounds2.TowerConstants2.FiveLevelFieldAndTorsionBounds ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.ArithBounds.CountingFieldsBounds2.UniformFieldAndTorsionBounds ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.ArithBounds.CountingFieldsBounds2.TowerConstants2.sixfoldTowerBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ClassGroupsProof.target_matches :
    ClassGroupsAndFields.Statement = ((type_of% @ArithBounds.CountingFieldsBounds2.TowerConstants2.field_counts_five_exponentials) ∧ (type_of% @ArithBounds.CountingFieldsBounds2.TowerConstants2.field_counts_six_exponentials)) :=
  rfl

set_option smartUnfolding false in
theorem ClassGroupsProof.published_result : ClassGroupsAndFields.Statement :=
  ClassGroupsProof.target_matches.mpr ⟨ArithBounds.CountingFieldsBounds2.TowerConstants2.field_counts_five_exponentials, ArithBounds.CountingFieldsBounds2.TowerConstants2.field_counts_six_exponentials⟩
