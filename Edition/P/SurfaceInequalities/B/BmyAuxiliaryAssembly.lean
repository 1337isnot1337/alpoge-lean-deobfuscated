/- Reading edition
Assembles imported local and field-change inputs to obtain the slope inequality 4(g − 1)·λ
≤ g·δ and an auxiliary weighted bound for tangent frames.
-/

import P.SurfaceInequalities.B.BoxEstimatesAndFrameHeightBounds
import P.SurfaceInequalities.S.SzpiroAndShafarevichAssembly
import P.SurfaceInequalities.U.UltraproductUniformHeightBound
import P.SurfaceInequalities.U.UniformHeightConstants
import P.SurfaceInequalities.A.ActiveKeysPlaceSelection
import P.SurfaceInequalities.I.IndexFromValuationBounds
import P.SurfaceInequalities.L.LocalReductionBoundProof
import P.SurfaceInequalities.S.SlopeStabilityAndDegreeGrowth

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open TangentFrame Inputs

theorem bmy_slope_inequality : ActiveKeysBounded.FrameSlopeInequality := ActiveKeysBounded.bmy_inequality_of_norm_comparable point_bound_inputs (ValuedFunctionFields.Assembly6.done ValuedFunctionFields.block_data).2.2.1

theorem auxiliary_frame_bound : ActiveKeysBounded.Auxiliary5 :=
  have v := mainInputs_holds.additionLawsExistIff point_bound_inputs
  have t := Loc.jump_iterate_property point_bound_inputs (ExistsParameterWitness.done point_bound_inputs) v
  ActiveKeysBounded.movedEdges point_bound_inputs (ValuedFunctionFields.Assembly6.done ValuedFunctionFields.block_data).2.2.1 v place_properties boxEstimates_holds bounded_fibers_box_estimates (Loc.done t).2.1
    bmy_slope_inequality (ActiveKeysBounded.wronskian_criterion_of_curve_laws point_bound_inputs.saturated_of_lift_base) (ActiveKeysBounded.index t)

theorem slopeInequality_of_inputs (k : Scheme.SchemeInputs) (w : SmoothCurveData.CurveBaseChangeProperties2) (p : ∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g)
    (s : EquivariantFiltrationPair.DualisingSmoothnessCriterion) : VolumeUpperBound ∧ SlopeInequality :=
  have g := second_effective_companion k w
  ActiveKeysBounded.paired_degree_difference_bounds g.place (HodgeIndexProperty.base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower)
    (HodgeIndexProperty.curve_field_embedding_after_base_change g.scheme_inputs_hold g.place) (baseChange_property k w) p auxiliary_frame_bound (ActiveKeysBounded.uniform_bound_of_prerequisites g) (ActiveKeysBounded.local_reduction_bound_proof k g.saturated_of_lift_base s)
    (ActiveKeysBounded.wronskian_height_compatibility_proof g bounded_fibers_box_estimates)

end ArithmeticCore.BogomolovMiyaokaYauTheory
