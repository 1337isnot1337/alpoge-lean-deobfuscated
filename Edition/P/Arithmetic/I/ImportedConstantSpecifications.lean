/- Reading edition
Instantiates imported specification lemmas for each explicit constant function, deriving
Szpiro, j-invariant height, generalised Szpiro and abelian-side bounds from the
corresponding constant facts.
-/

import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive
import P.Consequences.D.DirectCorollaryAssembly
import P.AdditionalResults.C.ComputableBoundsFromReciprocalInputs

namespace ArithmeticCore.Effective.ImportedConstantSpecs

open ArithmeticResults

theorem imported_bound_spec : HallConjecture (hallConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_initial_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_companion : PrimitiveCubeSquareAbc (szpiroConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_independent_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_main : CurveSizeRadicalBound (sizeConstant2 ImportedConstants.importedIntegerConstant) :=
  corollary_of_shared_input _ ImportedConstants.natural_inequality_holds

theorem discriminantSzpiro_bound : DiscriminantSzpiroBound (sizeConstant2 ImportedConstants.importedIntegerConstant) :=
  joint_corollary_of_shared_inputs _ ImportedConstants.natural_inequality_holds

theorem imported_bound_aux : BoundedCoefficientsByRadical (coefficientBound ImportedConstants.importedIntegerConstant) :=
  companion_corollary_of_shared_inputs _ ImportedConstants.natural_inequality_holds

theorem imported_bound_extra : FaltingsHeightBound (faltingsConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_auxiliary_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_variant : PeriodLowerBound (periodConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_separate_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_closing : DivisorCountBound (divisorCountConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_augmented_shared_input _ ImportedConstants.natural_inequality_holds

theorem integer_constant_pair :
    FieldSzpiroBound (jHeightConstant ImportedConstants.abcVariantConstant) ∧ FieldJHeightBound (jHeightConstant ImportedConstants.abcVariantConstant) :=
  corollary_of_reused_input _ ImportedConstants.abc_variant_holds

theorem integer_constant_secondary :
    FieldNaiveHeightBound (jHeightConstant ImportedConstants.abcVariantConstant) ∧ FieldFaltingsHeightBound (faltingsFieldConstant ImportedConstants.abcVariantConstant) :=
  corollary_of_specialized_input _ ImportedConstants.abc_variant_holds

theorem integer_constant_tail : GoodReductionJHeightBound (goodReductionConstant ImportedConstants.abcVariantConstant) :=
  joint_corollary_of_reused_input _ ImportedConstants.abc_variant_holds

theorem importedFieldBounds :
    ImportedSzpiroFieldSharpWith (szpiroFieldSharpConst2 ImportedConstants.importedSharpConstant) ∧
      importedJInvariantHeightFieldSharpWith (szpiroFieldSharpConst2 ImportedConstants.importedSharpConstant) :=
  corollary_of_standalone_input _ ImportedConstants.sharp_inequality_holds

theorem generalised_and_secondary_sharp :
    importedGeneralisedSzpiroFieldSharpWith (szpiroFieldSharpConst2 ImportedConstants.importedSharpConstant) ∧
      FieldFaltingsHeightDiscrTermBound (faltingsFieldDiscrConstant ImportedConstants.importedSharpConstant) :=
  corollary_of_supporting_input _ ImportedConstants.sharp_inequality_holds

theorem abelian_degree_spec :
    ReciprocalBoundConsequences.unitEquationFamily (ReciprocalBoundConsequences.unitBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.unit_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_height_spec :
    ReciprocalBoundConsequences.twoRootSuperellipticFamily (ReciprocalBoundConsequences.quarterBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.quarter_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_base_spec :
    ReciprocalBoundConsequences.generalizedFermatFamily (ReciprocalBoundConsequences.fiftiethBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.fiftieth_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_count_spec :
    ReciprocalBoundConsequences.hyperellipticFamily (ReciprocalBoundConsequences.iteratedUnitBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.iterated_unit_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_cover_spec :
    ReciprocalBoundConsequences.superellipticFamily (ReciprocalBoundConsequences.derivedQuarterBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.derived_quarter_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_step_spec :
    ReciprocalBoundConsequences.ellipticIntegralPointConst (ReciprocalBoundConsequences.specializedUnitBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.specialized_unit_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_iterate_spec :
    ReciprocalBoundConsequences.thueMahlerFamily (ReciprocalBoundConsequences.thueMahlerConst ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.thueMahler_family_of_heightConductor ImportedConstants.abc_variant_holds

theorem abelian_bound_spec :
    ReciprocalBoundConsequences.thueIntFamily (ReciprocalBoundConsequences.primarySequenceBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.primary_sequence_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_jump_spec :
    ReciprocalBoundConsequences.thueMahlerIntFamily (ReciprocalBoundConsequences.companionSequenceBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.companion_sequence_bound_valid ImportedConstants.abc_variant_holds

theorem abelian_final_spec :
    ReciprocalBoundConsequences.perfectPowerFamily (ReciprocalBoundConsequences.heightBound2 ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.height_bound_valid ImportedConstants.abc_variant_holds

end ArithmeticCore.Effective.ImportedConstantSpecs
