/- Reading edition
Instantiates coefficient ring and eventual theta inputs to obtain level structures at
large levels divisible by four, eventual level properties, and lattice theta cones for
genus at least two.
-/

module
public import P.AbelianHeights.L.LatticeThetaConeExistencePart2
public import P.AbelianHeights.E.EventualFrameHeightLowerBoundPart2
public import P.AbelianHeights.L.LevelModelExistence
public import P.AbelianHeights.H.HomogeneousScalingFrameRealization
public import P.AbelianHeights.M.MainFlatnessTheoremAssembly
public import P.AbelianHeights.C.CoefficientRingAlgebraAssembly
public import P.AbelianHeights.M.MainFlatnessAssembly
public import P.AbelianHeights.D.DetControlledMainAssembly
public import P.AbelianHeights.L.LatticeThetaConeExistence

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem nonempty_theta_structure_large_level : EventualThetaConeRealization :=
  level_model_assembly Growth4.exists_weighted_normalization Growth4.exists_regular_in_span_of_height_two Growth4.height_two_of_integral_extension
    Growth4.generic_regular_pair_base_change siegel_reduction_constant eventual_theta_level_inputs

theorem eventual_level_structure : eventualFrameRealizability := eventual_frame_realizability eventual_theta_level_inputs

theorem exists_lattice_theta_cone2 : thetaConeExistenceStatement :=
  exists_lattice_theta_cone_with_centers Cone.hasSeparableRootPresentations
    (exists_lattice_theta_cone nonempty_theta_structure_large_level eventual_theta_level_inputs LogChartPatching.main_flatness_holds AlgebraicTools.main_flatness_theorem)
    SlotRelation.cone_conclusion_of_positive_dim

end ArithmeticCore.AbelianHeights2
