/- Reading edition
Combines the core parametrisation, birationality, irreducibility, pivot and off-lines
inputs to prove the primary, secondary, assembled and closing conditions of the plane
octic development.
-/

import P.Arithmetic.B.BranchConfigurationInputs
import P.Arithmetic.O.OcticVanishingLocusParametrised
import P.Arithmetic.E.EllipticCurveBirationalWitness
import P.Arithmetic.P.PlaneOcticIrreducibility
import P.Arithmetic.Q.QuarticFormPermutationSymmetry
import P.Arithmetic.Q.QuarticRelationRootAdjustment
import P.Arithmetic.A.AlgebraicClosureTransfer
import P.Arithmetic.P.PivotFromDichotomy
import P.Arithmetic.E.EllipticCurveSolutionCorrespondence
import P.Arithmetic.E.EighthPowerHeightReduction
import P.Arithmetic.A.AckermannHeightBoundThreeTerms
import P.Arithmetic.H.HyperellipticFunctionFieldExists
import P.Arithmetic.V.ValuationBranchBound
import P.Arithmetic.G.GenusAtMostOneTransfer
import P.Arithmetic.R.RegularLogDifferentialOnCurve
import P.Arithmetic.T.TranscendentalRatioCriteria
import P.Arithmetic.Q.QuadricNormalizationByRoots
import P.Arithmetic.L.LineCaseTranscendence
import P.Arithmetic.Q.QuadricConeParametrization
import P.Arithmetic.S.SpecialFamilyParametrisation
import P.Arithmetic.S.SpecialFamilyCountsAndDisjointness
import P.Arithmetic.P.PowerSumConeClassification

namespace ArithmeticCore.PlaneOctic2

theorem core_birational_derived : IsRightInvertible ∧ Birational2 ∧ OcticIrreducibleAndPermutesDistinct :=
  ⟨core_property_holds, birational_witness, plane_octic_irreducible core_property_holds hyperelliptic_function_field_exists⟩

theorem pivot_condition_holds : FullTupleHeightBound := pivot_of_dichotomy pairing_radical_bound trivial_from_quadric

theorem primary_consequence_holds : FullTupleInfinitudeEquivalence := curve_correspondence pivot_condition_holds (algebraic_closure_transfer core_property_holds birational_witness)

theorem secondary_consequence_holds : EighthPowerSumFiniteness := dyadic_reduction_holds pivot_condition_holds (algebraic_closure_transfer core_property_holds birational_witness)

theorem offLinesProof : sourceOffLines := effective_height_bound off_lines_criterion

theorem assembled_and_closing_hold : LowGenusFermatClassification ∧ CountingAndHeightBounds :=
  ⟨cone_classification (genus_le_one_case low curve_regime_input hyperelliptic_function_field_exists (branch_valuation_bound FourPointHypotheses.function_field_main_theorem trivial_from_quadric))
    (transcendental_case_input core_property_holds birational_witness (twisted_differential_regular transcendental_parameter_input)) (fermat_factor_relation core_property_holds)
    quadric_normalization line_case_transcendental quadric_cone_closed (special_family_parametrised curve_regime_input hyperelliptic_function_field_exists), closing_condition_holds⟩

end ArithmeticCore.PlaneOctic2
