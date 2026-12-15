/- Reading edition
Separate the five-exponential and six-exponential estimates. The two families of counting
definitions refer to different internal namespaces.
-/

import Statements.ClassGroupsAndFields
import P.ExplicitBounds.F.FiveExponentialsCountingConclusions

set_option smartUnfolding false in
theorem ClassGroupsProof.definitions_eq :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.StatementData.expTower ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.CountingFields2.Subfields2 ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.CountingFields2.AtMost2 ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.CountingFields2.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.CountingFields2.UnramifiedOutsideWith2 ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.CountingFields2.DiscriminantMultiplicityWith2 ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.CountingFields2.NearlyLinearWith2 ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.CountingFields2.MalleUpperWith2 ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.CountingFields2.ClassGroupTorsionWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.UnramifiedOutsideWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.DiscriminantMultiplicityWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.NearlyLinearWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.MalleUpperWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.ArithmeticCore.Variants2.ExplicitConstants2.Torsion2.ClassGroupTorsionWith2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.ArithBounds.CountingFieldsBounds2.TowerConstants2.fiveExponentialsConstant2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.ArithBounds.CountingFieldsBounds2.TowerConstants2.CountsFiveExponentials2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.ArithBounds.CountingFieldsBounds2.AllCountsWith2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.ArithBounds.CountingFieldsBounds2.TowerConstants2.sixfoldTowerBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ClassGroupsProof.target_matches :
    ClassGroupsAndFields.Statement = ((type_of% @ArithBounds.CountingFieldsBounds2.TowerConstants2.fiveExponentials2) ∧ (type_of% @ArithBounds.CountingFieldsBounds2.TowerConstants2.sixExponentials)) :=
  rfl

set_option smartUnfolding false in
theorem ClassGroupsProof.published_result : ClassGroupsAndFields.Statement :=
  ClassGroupsProof.target_matches.mpr ⟨ArithBounds.CountingFieldsBounds2.TowerConstants2.fiveExponentials2, ArithBounds.CountingFieldsBounds2.TowerConstants2.sixExponentials⟩
