/- Reading edition
Combines definable field element data, scalar multiplication, refinement and height
estimates with frame tools to prove the definable arithmetic statement.
Warning: `inverse4` and `exists_dualising_nodal_derivation2` are structure field names.
Their suffixes carry no meaning. The binder `hIndexJ` is the finite index data for the
sum, product, independence and span fields, not a single index.
-/

import P.Vojta.D.DefinableFrameAndLinearAlgebraTools
namespace ArithmeticCore.Vojta

theorem definable_arithmetic_statement_holds : DefinableArithmeticStatement := fun hCMul hD hT hNatDegEq hRefinement hPD hExtRel hK =>
  { toDefinableFieldElements := hK
    inverse4 := fun hC => DefinableFrameTools.exists_bounded_genus hPD hC
    zero := fun hC => DefinableFrameTools.definableFunction_zero hT hK hC
    one := fun hC => DefinableFrameTools.definable_one4 hT hK hC
    nat := fun hC hShift27 => DefinableFrameTools.definableFunction_natCast hT hK hC hShift27
    sub := fun hC hφ hψ => DefinableFrameTools.definableFunction_sub hT hK hC hφ hψ
    div := fun hC hφ hψ => DefinableFrameTools.definableFunction_div hT hK hC hφ hψ
    smul := fun hC ha hφ => DefinableFrameTools.definableFunction_smul hT hK hC ha hφ
    pow := fun hC hφ hShift27 => DefinableFrameTools.definableFunction_pow hD hT hK hNatDegEq hC hφ hShift27
    zpow := fun hC hφ hShift27 => DefinableFrameTools.definableFunction_zpow hD hT hK hNatDegEq hC hφ hShift27
    sum := fun hC hIndexJ hφ => DefinableFrameTools.definableFunction_sum hD hT hK hNatDegEq hC hIndexJ hφ
    prod := fun hC hIndexJ hφ => DefinableFrameTools.definableFunction_prod hD hT hK hNatDegEq hC hIndexJ hφ
    coordinateForm := fun hC hCond hφ hψ hy => DefinableFrameTools.definableFunction_aeval_gridPoly hD hT hK hNatDegEq hC hCond hφ hψ hy
    forallScalar := fun e hC hShift28 hb h => DefinableFrameTools.definable_exists_bounded_degree hK e hC hShift28 hb h
    existsScalar := fun e hC hShift28 hb h => DefinableFrameTools.definable_forall_bounded_degree hD hK e hC hShift28 hb h
    exists_dualising_nodal_derivation2 := fun hC hX hφ => DefinableFrameTools.definable_derivative hD hT hK hNatDegEq hRefinement hPD hExtRel hC hX hφ
    shiftChain := fun e hC hShift28 hb h => DefinableFrameTools.exists_frame_definable hD hK hCMul hRefinement e hC hShift28 hb h
    indep := fun hC hIndexJ hφ => DefinableFrameTools.definable_linearIndependent2 hD hT hK hNatDegEq hC hIndexJ hφ
    span := fun hC hIndexJ hφ hψ => DefinableFrameTools.definable_mem_span hD hT hK hNatDegEq hC hIndexJ hφ hψ }

end ArithmeticCore.Vojta
