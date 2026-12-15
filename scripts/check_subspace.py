"""Build and audit EffectiveSubspace, optionally comparing original project 11 declarations."""
import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory
from check_abc import check_reference, declarations

ROOT = Path(__file__).resolve().parents[1]

THEOREMS = [
    "geom_sum_witt_helper",
    "sub_teichmuller_coeff_zero",
    "neg_coeff_zero",
    "exists_verschiebung_of_coeff_zero",
    "pow_eq_iterate_verschiebung",
    "pow_coeff_eq_zero_of_lt",
    "sub_coeff_eq_of_lt",
    "witt_pseudo_inv_spec",
    "partition_series_bound",
    "counting_margin_of_partition_series",
    "auxiliary_of_counting_margin",
    "power_series_of_witt_truncation",
    "add_pow_truncate_identity",
    "witt_power_truncation_spec",
    "relativeLogHeight_pos",
    "subspace_core_of_specs",
    "effective_subspace_of_core",
    "auxUnitPower_le_auxTotalShiftBound",
    "volumeFilteredExcessReduction",
    "volumeFilteredNormalized_of_unitForm_specs",
    "volumeFilteredNormalizedReduction",
    "minorAdjugateSystemSpec",
    "idealMembershipTransferSpec",
    "twoSlotWeightBoundSpec",
    "complementCoeffExtractionSpec",
    "minorEliminationIdeal_of_specs",
    "twoVarEliminationSpec",
    "minorEliminationIdealSpec",
    "multivariateSpecializationSpec",
    "monomialShiftDerivativeSpec",
    "frameDerivativeSpec",
    "frameAuxiliaryPolySpec",
    "overhead_nonneg_spec",
    "general_position_proximity_reduction",
    "unit_sum_reduction",
    "unit_sum_tail_height",
    "general_position_proximity_of_subspace_log",
    "unit_sum_height_of_unit_sum_log",
    "truncated_proximity_nonneg",
    "unit_sum_overhead",
    "general_position_nonzero",
    "subspace_explicit_bound_of_specs",
    "archimedean_explicit_bound_of_specs",
    "subspace_decoupled_bound_of_specs",
    "integral_approximation_bound",
    "successive_minima_product_bound",
    "exceptional_gap_criterion",
    "perturbed_basis_bound",
    "galois_closure_bound",
    "unitFormFinalExponent_le",
    "integralOverheadLowerBound",
    "unitForm_archimedeanExistence",
    "unitForm_finitePlaceExistence_of_bezout",
    "multiUnit_finitePlaceExistence_of_bezout",
    "unitFormWitnessAssemblySpec",
    "multiUnitWitnessAssemblySpec",
    "normalizedToExcessReduction",
    "excessToIntegralOrthogonalReduction",
    "uniformNFPrimeSelectionReduction",
    "nfPrimeDegreeRelaxation",
    "bounded_normal_of_scaled_forms",
    "exceptional_subspace_of_minima_gap",
    "subspace_height_le_list_height_bound",
    "wedge_height_bound_assembly",
    "exists_complementary_wedge_system",
    "integer_relation_descent_bound",
    "exists_annihilator_height_le",
    "exists_perm_mulVec_norm_bound",
    "integer_relation_height_bound",
    "multiUnit_binaryFormCertAssembly",
    "unitForm_productClosureAssembly",
    "multiUnit_productClosureAssembly",
    "unitForm_weightedEvalReduction",
    "unitForm_evalDivisibilityReduction",
    "unitForm_binaryFormReductionAssembly",
    "multiUnit_exactWeightEvalReduction",
    "multiUnit_weightedEvalReduction",
    "unitFormMinorExistence_of_specs",
    "twoTermGcdReductionSpec",
    "integerRoundingSpec",
    "multiUnitExplicitCutoffComputable",
    "unit_sum_not_exceptional",
    "unit_sum_log_reduction",
    "log_gap_height_reduction",
    "subspace_log_decoupled_reduction",
    "primeDegreeShiftBound_holds",
    "subspace_explicit_bound_of_inputs",
    "archimedean_explicit_bound_of_inputs",
    "subspace_decoupled_bound_of_inputs",
    "subspace_log_explicit_bound_of_inputs",
    "unit_sum_height_explicit_bound_of_inputs",
    "general_position_proximity_explicit_bound_of_inputs",
    "composedSubspaceBound_le_singleBound",
    "subspaceCoreBound_of_specs",
    "effective_subspace_of_elimination_and_uniform_selection",
    "effective_subspace_of_uniform_selection",
]

AUDIT = (
    "section\n"
    "open EffectiveSubspaceReading\n\n"
    "run_cmd do\n"
    "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]\n"
    "  for decl in ["
    + ", ".join(f"``EffectiveSubspaceReading.{name}" for name in THEOREMS)
    + "] do\n"
    "    let axioms ← Lean.collectAxioms decl\n"
    "    let unexpected := axioms.filter fun ax => !allowed.contains ax\n"
    "    unless unexpected.isEmpty do\n"
    '      throwError "{decl} depends on unexpected axioms {unexpected}"\n'
    '    Lean.logInfo m!"{decl} uses {axioms}"\n'
    "end\n"
)

DEFINITION_RFL_CHECKS = """
section
open EffectiveSubspaceReading

-- Statements.EffectiveSubspace and P.M47247 / P.M55144 definitions
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @infiniteNorm := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @finiteNorm := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @relativeLogHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @affineHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @formHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @listHeight := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @leftHandSide := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @Frames := rfl
example : @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @singleBound := rfl
example : EffectiveSubspace.ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound =
    EffectiveSubspaceStatement := rfl
example : EffectiveSubspace.Statement = EffectiveSubspaceStatement := rfl

example (uniform : RationalAbcReading.UniformFiniteBound
    (RationalAbcReading.PrimeSelection RationalAbcReading.WeightedPoint.terminalVanishing)
    (RationalAbcReading.heightEnvelope RationalAbcReading.explicitGrowth)) :
    EffectiveSubspace.Statement :=
  effective_subspace_of_uniform_selection uniform

example : @w439130.v447140.v804606.w467041 = @infiniteNorm := rfl
example : @w439130.v447140.v804606.w369295 = @finiteNorm := rfl
example : @w439130.v447140.v804606.w126728 = @relativeLogHeight := rfl
example : @w439130.v447140.v804606.v818239 = @affineHeight := rfl
example : @w439130.v447140.v804606.w819823 = @formHeight := rfl
example : @w439130.v447140.v804606.w224273 = @listHeight := rfl
example : @w439130.v447140.v804606.w285502 = @placeNormProduct := rfl
example : @w439130.v447140.v804606.v674267 = @subspaceOverhead := rfl
example : @w439130.v447140.v804606.lhs = @leftHandSide := rfl
example : @w439130.v447140.v804606.v249888 = @Frames := rfl
example : @w439130.v447140.v804606.w311950 = @singleBound := rfl
example : w439130.v447140.v804606.w937552 = SubspaceCoreBound := rfl

-- Top-level reductions target exact original specs and Statements.EffectiveSubspace.Statement
example : w403962.w560503.m50883Statement = EffectiveSubspace.Statement := rfl

example (hCore : w403962.w560503.w338905.w722405 →
    w403962.w560503.w338905.w185718 → w439130.v447140.v804606.w937552) :
    w439130.v447140.v804606.w937552 :=
  subspace_core_of_specs hCore

example (hCore : w403962.w560503.w338905.w722405 →
    w403962.w560503.w338905.w185718 → w439130.v447140.v804606.w937552) :
    EffectiveSubspace.Statement :=
  effective_subspace_of_core hCore

-- All 6 proved component theorems match original project 11 specifications
example : w403962.w560503.w944449 := witt_pseudo_inv_spec
example : w403962.w560503.w551268 := witt_power_truncation_spec
example : w403962.w560503.w338905.w340040 := partition_series_bound
example : w403962.w560503.w338905.w889990 := counting_margin_of_partition_series
example : w403962.w560503.w338905.w898942 := auxiliary_of_counting_margin
example : w403962.w560503.w338905.w044932 := power_series_of_witt_truncation

end
"""

PAIRS = [
    # Statements.EffectiveSubspace
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm", "EffectiveSubspaceReading.infiniteNorm"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm", "EffectiveSubspaceReading.finiteNorm"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight", "EffectiveSubspaceReading.relativeLogHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight", "EffectiveSubspaceReading.affineHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight", "EffectiveSubspaceReading.formHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight", "EffectiveSubspaceReading.listHeight"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide", "EffectiveSubspaceReading.leftHandSide"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.Frames", "EffectiveSubspaceReading.Frames"),
    ("EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound", "EffectiveSubspaceReading.singleBound"),
    ("EffectiveSubspace.ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound",
     "EffectiveSubspaceReading.EffectiveSubspaceStatement"),
    ("EffectiveSubspace.Statement", "EffectiveSubspaceReading.EffectiveSubspaceStatement"),
    # P.M47247 & P.M55144
    ("w439130.v447140.v804606.w467041", "EffectiveSubspaceReading.infiniteNorm"),
    ("w439130.v447140.v804606.w369295", "EffectiveSubspaceReading.finiteNorm"),
    ("w439130.v447140.v804606.w126728", "EffectiveSubspaceReading.relativeLogHeight"),
    ("w439130.v447140.v804606.v818239", "EffectiveSubspaceReading.affineHeight"),
    ("w439130.v447140.v804606.w819823", "EffectiveSubspaceReading.formHeight"),
    ("w439130.v447140.v804606.w224273", "EffectiveSubspaceReading.listHeight"),
    ("w439130.v447140.v804606.w285502", "EffectiveSubspaceReading.placeNormProduct"),
    ("w439130.v447140.v804606.v674267", "EffectiveSubspaceReading.subspaceOverhead"),
    ("w439130.v447140.v804606.lhs", "EffectiveSubspaceReading.leftHandSide"),
    ("w439130.v447140.v804606.v249888", "EffectiveSubspaceReading.Frames"),
    ("w439130.v447140.v804606.w465868", "EffectiveSubspaceReading.SubspaceBoundAt"),
    ("w439130.v447140.v804606.w981469", "EffectiveSubspaceReading.SubspaceExistentialBound"),
    ("w439130.v447140.v804606.w609771", "EffectiveSubspaceReading.SubspaceExplicitBound"),
    ("w439130.v447140.v804606.w244157", "EffectiveSubspaceReading.SubspaceComputableBound"),
    ("w439130.v447140.v804606.w487686", "EffectiveSubspaceReading.SubspaceDecoupledBoundAt"),
    ("w439130.v447140.v804606.w546890", "EffectiveSubspaceReading.SubspaceDecoupledExistentialBound"),
    ("w439130.v447140.v804606.w824932", "EffectiveSubspaceReading.SubspaceDecoupledBound"),
    ("w439130.v447140.v804606.w405231", "EffectiveSubspaceReading.SubspaceDecoupledComputableBound"),
    ("w439130.v447140.v804606.w311950", "EffectiveSubspaceReading.singleBound"),
    ("w439130.v447140.v804606.w937552", "EffectiveSubspaceReading.SubspaceCoreBound"),
    ("w439130.v447140.v804606.w646365", "EffectiveSubspaceReading.intSupNorm"),
    ("w439130.v447140.v804606.w682728", "EffectiveSubspaceReading.archimedeanOverhead"),
    ("w439130.v447140.v804606.w028134", "EffectiveSubspaceReading.ArchimedeanSubspaceBoundAt"),
    ("w439130.v447140.v804606.w835405", "EffectiveSubspaceReading.ArchimedeanExistentialBound"),
    ("w439130.v447140.v804606.w243343", "EffectiveSubspaceReading.ArchimedeanExplicitBound"),
    ("w439130.v447140.v804606.w780551", "EffectiveSubspaceReading.ArchimedeanComputableBound"),
    # P.M51821
    ("w439130.v447140.v804606.w715702", "EffectiveSubspaceReading.matrixEntryHouse"),
    ("w439130.v447140.v804606.w577833", "EffectiveSubspaceReading.evalIntegralForm"),
    ("w439130.v447140.v804606.w386711", "EffectiveSubspaceReading.integralFrameOverhead"),
    ("w439130.v447140.v804606.w155753", "EffectiveSubspaceReading.IntegralOrthogonalVectorBound"),
    ("w439130.v447140.v804606.w908331", "EffectiveSubspaceReading.singleMatrixOverhead"),
    ("w439130.v447140.v804606.w382396", "EffectiveSubspaceReading.RationalOrthogonalVectorBound"),
    # P.M45749
    ("w403962.w560503.w295913", "EffectiveSubspaceReading.ElimVar"),
    ("w403962.w560503.w295913.y", "EffectiveSubspaceReading.ElimVar.y"),
    ("w403962.w560503.w295913.f670928", "EffectiveSubspaceReading.ElimVar.scale"),
    ("w403962.w560503.w295913.n", "EffectiveSubspaceReading.ElimVar.scaledCoord"),
    ("w403962.w560503.w295913.n'", "EffectiveSubspaceReading.ElimVar.scaledScalar"),
    ("w403962.w560503.w295913.u", "EffectiveSubspaceReading.ElimVar.unitDenom"),
    ("w403962.w560503.w295913.y'", "EffectiveSubspaceReading.ElimVar.unitCoord"),
    ("w403962.w560503.w295913.A", "EffectiveSubspaceReading.ElimVar.coprimeCoeff"),
    ("w403962.w560503.w295913.v122109", "EffectiveSubspaceReading.ElimVar.aux"),
    ("w403962.w560503.w295913.w456816", "EffectiveSubspaceReading.ElimVar.baseScale"),
    ("w403962.w560503.w295913.v034202", "EffectiveSubspaceReading.ElimVar.powScale"),
    ("w403962.w560503.w295913.v054334", "EffectiveSubspaceReading.ElimVar.prodScale"),
    ("w403962.w560503.w295913.a", "EffectiveSubspaceReading.ElimVar.detOne"),
    ("w403962.w560503.w295913.v337716", "EffectiveSubspaceReading.ElimVar.detTwo"),
    ("w403962.w560503.w295913.g", "EffectiveSubspaceReading.ElimVar.gcdVal"),
    ("w403962.w560503.w295913.v356608", "EffectiveSubspaceReading.ElimVar.bezoutOne"),
    ("w403962.w560503.w295913.v356603", "EffectiveSubspaceReading.ElimVar.bezoutTwo"),
    ("w403962.w560503.w291855", "EffectiveSubspaceReading.ElimEqIdx"),
    ("w403962.w560503.w539149", "EffectiveSubspaceReading.skipIndex"),
    ("w403962.w560503.w327987", "EffectiveSubspaceReading.linearFormPoly"),
    ("w403962.w560503.w947365", "EffectiveSubspaceReading.minorDetPoly"),
    ("w403962.w560503.w745381", "EffectiveSubspaceReading.otherUnitProdPoly"),
    ("w403962.w560503.w071081", "EffectiveSubspaceReading.elimEquations"),
    ("w403962.w560503.w359502", "EffectiveSubspaceReading.elimTargetVar"),
    # P.M86354
    ("w403962.w560503.w229949", "EffectiveSubspaceReading.wittPseudoInv"),
    ("w403962.w560503.w988884", "EffectiveSubspaceReading.wittBinomialTaylor"),
    ("w403962.w560503.w944449", "EffectiveSubspaceReading.WittPseudoInvSpec"),
    ("w403962.w560503.w223327", "EffectiveSubspaceReading.frameWittFamily"),
    ("w403962.w560503.w700534", "EffectiveSubspaceReading.minorDetVarPoly"),
    ("w403962.w560503.w244155", "EffectiveSubspaceReading.minorHeightExpBound"),
    ("w403962.w560503.w189719", "EffectiveSubspaceReading.minorIdealWeightBound"),
    ("w403962.w560503.w891440", "EffectiveSubspaceReading.MinorEliminationIdealSpec"),
    # P.M78864
    ("w403962.w560503.w258180", "EffectiveSubspaceReading.wittMatrixFamily"),
    ("w403962.w560503.w486480", "EffectiveSubspaceReading.monomialShiftFamily"),
    ("w403962.w560503.w610794", "EffectiveSubspaceReading.headExponentAtLeast"),
    ("w403962.w560503.w951290", "EffectiveSubspaceReading.FrameAuxiliaryPolySpec"),
    ("w403962.w560503.w909731", "EffectiveSubspaceReading.MonomialShiftDerivativeSpec"),
    ("w403962.w560503.w484407", "EffectiveSubspaceReading.FrameDerivativeSpec"),
    # P.M42929
    ("w403962.w560503.w338905.w355209", "EffectiveSubspaceReading.digitWeightedDegree"),
    ("w403962.w560503.w338905.w424600", "EffectiveSubspaceReading.partitionSeries"),
    ("w403962.w560503.w338905.w340040", "EffectiveSubspaceReading.PartitionSeriesBoundSpec"),
    ("w403962.w560503.w338905.w849243", "EffectiveSubspaceReading.CountingMarginSpec"),
    ("w403962.w560503.w338905.w722405", "EffectiveSubspaceReading.AuxiliarySpec"),
    ("w403962.w560503.w338905.w185718", "EffectiveSubspaceReading.PowerSeriesSpec"),
    ("w403962.w560503.w551268", "EffectiveSubspaceReading.WittPowerTruncationSpec"),
    ("w403962.w560503.w338905.w044932", "EffectiveSubspaceReading.PowerSeriesReduction"),
    ("w403962.w560503.w338905.w889990", "EffectiveSubspaceReading.CountingReduction"),
    ("w403962.w560503.w338905.w898942", "EffectiveSubspaceReading.AuxiliaryReduction"),
    # P.M76977 & P.M50883 theorem types
    ("w403962.w560503.w721877", "EffectiveSubspaceReading.witt_pseudo_inv_spec"),
    # P.M76977
    ("w403962.w560503.w295736", "EffectiveSubspaceReading.geom_sum_witt_helper"),
    ("w403962.w560503.w837863", "EffectiveSubspaceReading.sub_teichmuller_coeff_zero"),
    ("w403962.w560503.w907072", "EffectiveSubspaceReading.neg_coeff_zero"),
    ("w403962.w560503.w140900", "EffectiveSubspaceReading.exists_verschiebung_of_coeff_zero"),
    ("w403962.w560503.w593379", "EffectiveSubspaceReading.pow_eq_iterate_verschiebung"),
    ("w403962.w560503.w906008", "EffectiveSubspaceReading.pow_coeff_eq_zero_of_lt"),
    ("w403962.w560503.w321950", "EffectiveSubspaceReading.sub_coeff_eq_of_lt"),
    # P.M17711
    ("PartitionSource.w403962.w560503.w338905.w560068", "EffectiveSubspaceReading.tsum_prod_fin"),
    ("PartitionSource.w403962.w560503.w338905.w745657", "EffectiveSubspaceReading.inv_one_sub_exp_mul_le"),
    ("PartitionSource.w403962.w560503.w338905.w654219", "EffectiveSubspaceReading.geom_sum_le_two_mul"),
    ("PartitionSource.w403962.w560503.w338905.w518264", "EffectiveSubspaceReading.partition_series_bound"),
    # P.M56745
    ("w403962.w560503.w338905.w629505", "EffectiveSubspaceReading.slotTermWeight"),
    ("w403962.w560503.w338905.w033361", "EffectiveSubspaceReading.totalDegreeWeight"),
    ("w403962.w560503.w338905.w560068", "EffectiveSubspaceReading.tsum_prod_fin"),
    ("w403962.w560503.w338905.w524765", "EffectiveSubspaceReading.ncard_eq_tsum_ite"),
    ("w403962.w560503.w338905.w060050", "EffectiveSubspaceReading.coord_le_digitWeightedDegree"),
    ("w403962.w560503.w338905.w178913", "EffectiveSubspaceReading.finite_tuple_sum_eq"),
    ("w403962.w560503.w338905.w818129", "EffectiveSubspaceReading.prod_slotTermWeight_eq"),
    ("w403962.w560503.w338905.w801075", "EffectiveSubspaceReading.prod_slotTermWeight_one_eq"),
    ("w403962.w560503.w338905.w850073", "EffectiveSubspaceReading.sum_range_weight_mul_ncard"),
    ("w403962.w560503.w338905.w880825", "EffectiveSubspaceReading.exp_chernoff_lower_tilt"),
    ("w403962.w560503.w338905.w183359", "EffectiveSubspaceReading.exp_chernoff_upper_tilt"),
    ("w403962.w560503.w338905.w745615", "EffectiveSubspaceReading.chernoff_lower_factor_le"),
    ("w403962.w560503.w338905.w788938", "EffectiveSubspaceReading.chernoff_upper_factor_le"),
    ("w403962.w560503.w338905.w663235", "EffectiveSubspaceReading.sum_mul_const_sum_comm"),
    ("w403962.w560503.w338905.w381810", "EffectiveSubspaceReading.tsum_slot_lt_le"),
    ("w403962.w560503.w338905.w976352", "EffectiveSubspaceReading.tsum_tail_gt_le"),
    ("w403962.w560503.w338905.w848579", "EffectiveSubspaceReading.sum_range_slot_lt_le"),
    ("w403962.w560503.w338905.w158559", "EffectiveSubspaceReading.sum_range_all_le_of_bad_cover"),
    ("w403962.w560503.w338905.w148056", "EffectiveSubspaceReading.counting_margin_of_partition_series"),
    # P.M23324
    ("w403962.w560503.w583903", "EffectiveSubspaceReading.add_pow_truncate_identity"),
    ("w403962.w560503.w900008", "EffectiveSubspaceReading.witt_power_truncation_spec"),
    # P.M55077
    ("w403962.w560503.w571129", "EffectiveSubspaceReading.infiniteNorm_le"),
    ("w403962.w560503.w602516", "EffectiveSubspaceReading.finiteNorm_le"),
    ("w403962.w560503.w673785", "EffectiveSubspaceReading.infiniteNorm_pos"),
    ("w403962.w560503.w795287", "EffectiveSubspaceReading.finiteNorm_pos"),
    ("w403962.w560503.w547570", "EffectiveSubspaceReading.relativeLogHeight_pos"),
    ("w403962.w560503.m50883Statement", "EffectiveSubspaceReading.EffectiveSubspaceStatement"),
]

CHECK_PAIRS = """
open Lean Meta in
set_option smartUnfolding false in
set_option maxHeartbeats 8000000 in
run_meta do
  let names : Array (Name × Name) := #[PAIRS]
  let env ← getEnv
  let resolveDecl (n : Name) (modules : List Name) : MetaM Name := do
    let candidates := n :: modules.map (fun m => mkPrivateNameCore m n)
    match candidates.filter (fun c => env.contains c) with
    | [c] => return c
    | [] => throwError "Missing declaration {n}"
    | _ => throwError "Ambiguous declaration {n}"
  let mut definitions : Nat := 0
  for (a, b) in names do
    let a ← resolveDecl a [env.mainModule]
    let b ← resolveDecl b [`EffectiveSubspace.SeriesBounds, `EffectiveSubspace.Reduction,
      `EffectiveSubspace.SubspaceBranchB, `EffectiveSubspace.SubspaceFiltrationCore,
      `EffectiveSubspace.SubspaceSeparation]
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    -- The private P.M17711 sum is the natural-index case of the polymorphic
    -- P.M56745 sum. The reading uses the same theorem for both.
    let special := a == mkPrivateNameCore env.mainModule `PartitionSource.w403962.w560503.w338905.w560068
    let ty ← if special then
      inferType (mkApp (mkConst b [Level.zero]) (mkConst ``Nat))
    else do
      unless source.levelParams.length == reading.levelParams.length do
        throwError "Different universe arities for {a} and {b}"
      pure (reading.type.instantiateLevelParams reading.levelParams params)
    unless ← isDefEq source.type ty do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {names.size} declaration types and {definitions} definitions"
"""


@cache
def project_sources(directory):
    """Load project 11 once, with one sequential pass over the archives."""
    rows = (row for row in inventory.indexed_rows() if row["project"] == "project-11")
    return {row["module"]: source for row, source in inventory.verified_sources(directory, rows)}


@cache
def read_source(directory, module):
    try:
        return project_sources(directory)[module].decode("utf-8")
    except KeyError:
        raise SystemExit(f"Unknown module project-11 {module}") from None


def original(directory, module, *ranges):
    """Select inclusive source lines."""
    source = read_source(directory, module)
    if not ranges:
        return source
    lines = source.splitlines(keepends=True)
    return "".join("".join(lines[start - 1:end]) for start, end in ranges)


def strip_imports(text):
    return re.sub(r"^(?:import [\w.]+\n)+", "", text, flags=re.M)


def comparisons(directory):
    """Replay original project-11 Effective Subspace declarations and compare."""
    witt_sources = "\n".join([
        "noncomputable section",
        original(directory, "P.M36453", (8, 36), (38, 38), (40, 43), (45, 45), (47, 47), (55, 78),
                 (88, 89), (93, 93), (95, 95), (106, 106)),
        original(directory, "P.M28689", (8, 14), (66, 66)),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101), (121, 121)),
        "end",
    ])
    m47247 = strip_imports(original(directory, "P.M47247")) + "\nend\nend\n"
    m55144 = strip_imports(original(directory, "P.M55144"))
    m51821 = strip_imports(original(directory, "P.M51821")) + "\nend\nend\n"
    m45749 = strip_imports(original(directory, "P.M45749")) + "\nend\nend\n"
    m86354 = strip_imports(original(directory, "P.M86354")) + "\nend\nend\n"
    m78864 = strip_imports(original(directory, "P.M78864")) + "\nend\nend\n"
    m42929 = strip_imports(original(directory, "P.M42929")) + "\nend\n"
    m76977 = strip_imports(original(directory, "P.M76977")) + "\nend\nend\n"

    # Extract P.M50883 theorem header (lines 16-23) as m50883Statement
    m50883_lines = original(directory, "P.M50883", (16, 23)).strip()
    if not m50883_lines.startswith("theorem w268253 ") or not m50883_lines.endswith(":= by"):
        raise SystemExit("Unexpected theorem header in P.M50883:16–23")
    m50883_body = m50883_lines.removeprefix("theorem w268253 ").removesuffix(":= by").strip()
    idx = m50883_body.rfind(") :")
    if idx == -1:
        raise SystemExit("Missing final binder in P.M50883:16–23")
    m50883_prop = m50883_body[:idx + 1] + "," + m50883_body[idx + 3:]
    m50883_stmt = "\n".join([
        "section",
        "set_option linter.unusedVariables false",
        "namespace w403962.w560503",
        "open w439130 w439130.v447140 w439130.v447140.v804606",
        "open w338905 _root_.NumberField Module",
        f"def m50883Statement : Prop := ∀ {m50883_prop}",
        "end w403962.w560503",
        "end",
    ])

    stmt = strip_imports(original(directory, "Statements.EffectiveSubspace"))
    pair_literals = ",\n    ".join(f"(`{a}, `{b})" for a, b in PAIRS)
    return "\n".join([
        witt_sources,
        m47247,
        m55144,
        m51821,
        m45749,
        m86354,
        m78864,
        m42929,
        m76977,
        # P.M17711 and P.M56745 both use the private name w560068.
        "namespace PartitionSource",
        "open w403962.w560503.w338905",
        strip_imports(original(directory, "P.M17711")),
        "end\nend PartitionSource",
        strip_imports(original(directory, "P.M56745")),
        "end",
        strip_imports(original(directory, "P.M23324")),
        "end",
        original(directory, "P.M55077", (2, 10), (18, 25), (39, 48), (67, 71)),
        "end w403962.w560503\nend\nend",
        m50883_stmt,
        stmt,
        DEFINITION_RFL_CHECKS,
        CHECK_PAIRS.replace("PAIRS", pair_literals),
    ])


# Modules already replayed by comparisons(), followed by complete imports
# required by the other 25 modules. Values are unclosed anonymous sections.
CORE = {
    "P.M42929", "P.M45749", "P.M47247", "P.M51821", "P.M55144", "P.M76977",
    "P.M78864", "P.M86354", "P.M17711", "P.M56745", "P.M23324",
}
BRANCHES = {
    "P.M17137": 2, "P.M39043": 1, "P.M50334": 2, "P.M79881": 2,
    "P.M09344": 1, "P.M65151": 1, "P.M21713": 1, "P.M96138": 2,
    "P.M29253": 1, "P.M82554": 1,
    "P.M41196": 2, "P.M96122": 2, "P.M93886": 2, "P.M03347": 2,
    "P.M08104": 2, "P.M24328": 2, "P.M30612": 2, "P.M56208": 2,
    "P.M43398": 2, "P.M53338": 2, "P.M10590": 2, "P.M41242": 1,
    "P.M84579": 2, "P.M19065": 2, "P.M64674": 2,
}

# Isolate private declarations with the same raw names as other modules.
ISOLATE = {"P.M17711": "PartitionSource", "P.M08104": "TailSource",
           "P.M10590": "NormSource"}

# The first two signatures change argument order. The other five readings
# prove stronger statements, omitting an unused number field assumption.
# Compare explicitly typed applications at the original signatures.
REORDER = {
    ("P.M41196", "11"): ("archimedeanOverhead", "SubspaceAudit.archimedeanOverhead"),
    ("P.M10590", "11"): ("finiteNorm_nonneg", "SubspaceAudit.finiteNorm_nonneg"),
    ("P.M30612", "15"): ("infiniteNorm_nonneg", "SubspaceAudit.infiniteNorm_nonneg"),
    ("P.M30612", "21"): ("infiniteNorm_le_cons_one", "SubspaceAudit.infiniteNorm_le_cons_one"),
    ("P.M19065", "12"): ("infinitePlace_sum_le", "SubspaceAudit.infinitePlace_sum_le"),
    ("P.M19065", "95"): ("one_le_sup_cons_one", "SubspaceAudit.one_le_sup_cons_one"),
    ("P.M19065", "100"): ("sup_le_sup_cons_one", "SubspaceAudit.sup_le_sup_cons_one"),
}
REINDEX = """
namespace SubspaceAudit
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

noncomputable def archimedeanOverhead {R : ℕ} (L : Fin R → Fin n → K) : ℝ :=
  EffectiveSubspaceReading.archimedeanOverhead L

theorem finiteNorm_nonneg (v : FinitePlace K) (x : Fin n → K) :
    0 ≤ EffectiveSubspaceReading.finiteNorm v x :=
  EffectiveSubspaceReading.finiteNorm_nonneg v x

theorem infiniteNorm_nonneg (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ EffectiveSubspaceReading.infiniteNorm w x :=
  EffectiveSubspaceReading.infiniteNorm_nonneg w x

theorem infiniteNorm_le_cons_one (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    EffectiveSubspaceReading.infiniteNorm w x ≤ EffectiveSubspaceReading.infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) :=
  EffectiveSubspaceReading.infiniteNorm_le_cons_one w x

theorem infinitePlace_sum_le (w : InfinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (_hB : 0 ≤ B) (h : ∀ i ∈ t, w.1 (f i) ≤ B) : w.1 (∑ i ∈ t, f i) ≤ (t.card : ℝ) * B :=
  EffectiveSubspaceReading.infinitePlace_sum_le w t f B _hB h

theorem one_le_sup_cons_one (abv : AbsoluteValue K ℝ) {n : ℕ} (l : Fin n → K) :
    1 ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
  EffectiveSubspaceReading.one_le_sup_cons_one abv l

theorem sup_le_sup_cons_one (abv : AbsoluteValue K ℝ) {n : ℕ} (hn : 1 ≤ n) (l : Fin n → K) :
    (⨆ i, abv (l i)) ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
  EffectiveSubspaceReading.sup_le_sup_cons_one abv hn l

end SubspaceAudit
"""


def whole_modules(directory, table):
    """Replay the whole source files in dependency order and compare each row."""
    if set(table) != CORE | BRANCHES.keys():
        raise SystemExit("Incomplete Effective Subspace module set")
    chunks = ["import EffectiveSubspace", "import Lean", comparisons(directory), REINDEX]
    readings = {}
    extra = []
    for module in [*sorted(CORE), *BRANCHES]:
        text = original(directory, module)
        src = declarations(module, text)
        # P.M42929 defines a root name inside another namespace.
        index = {i: (k, n.split("._root_.")[-1]) for i, (k, n) in src.items()}
        seen = set()
        for row in table[module]:
            line, kind, a = row["source_line"], row["kind"], row["source_name"]
            if row["project"] != "project-11" or row["source_module"] != module or line in seen:
                raise SystemExit(f"Unexpected or repeated row in {module}:{line}")
            seen.add(line)
            check_reference(index, module, line, kind, a)
            file, b = row["reading_file"], row["reading_name"]
            if not re.fullmatch(r"EffectiveSubspace/\w+\.lean", file):
                raise SystemExit(f"Unknown reading file {file}")
            if file not in readings:
                readings[file] = declarations(file, (ROOT / file).read_text(encoding="utf-8"))
            target_kind = "lemma" if (module, line) == ("P.M17711", "9") else kind
            check_reference(readings[file], file, row["reading_line"], target_kind, b)
            if module in ISOLATE:
                a = ISOLATE[module] + "." + a
            if module in CORE:
                if (a, b) not in PAIRS:
                    raise SystemExit(f"Uncompared core pair {a} and {b}")
            else:
                if (module, line) in REORDER:
                    name, ordered = REORDER[module, line]
                    if b != "EffectiveSubspaceReading." + name:
                        raise SystemExit(f"Unexpected reindexed target {b}")
                    b = ordered
                extra.append(f"(`{a}, `{b})")
        if seen != index.keys():
            raise SystemExit(f"Missing declarations for {module}: {sorted(index.keys() - seen)}")
        if module in BRANCHES:
            if module in ISOLATE:
                chunks.append("namespace " + ISOLATE[module])
            chunks.append(strip_imports(text))
            chunks.extend(["end"] * BRANCHES[module])
            if module in ISOLATE:
                chunks.append("end " + ISOLATE[module])
    chunks.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(extra)))
    return "\n".join(chunks) + "\n"


def module_audit():
    """Include private helpers and generated constants from every direct implementation import."""
    text = (ROOT / "EffectiveSubspace.lean").read_text(encoding="utf-8")
    modules = re.findall(r"^import (EffectiveSubspace\.[\w.]+)$", text, re.M)
    if not modules:
        raise SystemExit("No subspace modules to audit")
    return """
/- Audit each constant from the imported implementation modules. Source
   comparisons are separate. Inspecting module data includes private names,
   generated declarations and instances outside the reading namespace. -/
open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let expected : Array Name := #[SUBSPACE_MODULES]
  let importedNames := env.header.moduleNames
  let mut modules := 0
  let mut total := 0
  for i in [:env.header.moduleData.size] do
    let modName := importedNames[i]!
    if expected.contains modName then
      let names := env.header.moduleData[i]!.constNames
      if names.isEmpty then
        throwError "No constants found in {modName}"
      for decl in names do
        let _ ← getConstInfo decl
        let axioms ← collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{modName} declaration {decl} depends on unexpected axioms {unexpected}"
      modules := modules + 1
      total := total + names.size
      logInfo m!"{modName} passed the axiom audit for {names.size} constants"
  unless modules == expected.size do
    throwError "Found only {modules} of {expected.size} implementation modules"
  logInfo m!"Audited {total} constants from {modules} EffectiveSubspace modules"
""".replace("SUBSPACE_MODULES", ", ".join("`" + mod for mod in modules))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    imports = "import EffectiveSubspace\nimport Lean\n"
    if args.directory:
        imports += "import Mathlib.RingTheory.WittVector.Identities\n"
    code = imports + AUDIT + module_audit()
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "EffectiveSubspace"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.directory:
        print("Compared selected project 11 definitions, theorem types, and the conditional "
              "reduction to the public statement. The final theorem assumes uniform prime selection.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
