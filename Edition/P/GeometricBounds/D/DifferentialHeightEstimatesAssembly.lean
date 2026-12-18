/- Reading edition
Combines denominator clearing, local analytic estimates and scalar extension results to
derive pointed differential height bounds and remove the empty marking.
-/

import P.GeometricBounds.P.PlaneModelFromCellDecomposition
import P.GeometricBounds.N.NonarchimedeanBoundedSeriesRing
import P.GeometricBounds.C.ConvergentLaurentAlgebraWitness
import P.GeometricBounds.S.SmallDiskPlaneModelInjectivity
import P.GeometricBounds.D.DiskMeanValueAndAreaFormula
import P.GeometricBounds.P.PlaceExtensionDegreeFormulas
import P.GeometricBounds.F.FiltrationTheoremAssembly
import P.GeometricBounds.M.MonicPoleInverseCoefficientSupport
import P.GeometricBounds.P.PolarFormCommonDenominator
import P.GeometricBounds.N.NonarchimedeanPolarFormCoefficientBound
import P.GeometricBounds.A.ArchimedeanPolarFormCoefficientBound
import P.GeometricBounds.M.MarkedHeightUnderFieldExtension
import P.GeometricBounds.G.GlobalPolarFormHeightBound
import P.GeometricBounds.P.PointedDifferentialHeightFromPolarForms
import P.GeometricBounds.U.UniformHeightFromEmptyMarking

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData

theorem pointed_differential_steps : PointedDifferentialSteps where
  denominator2 := monic_pole_inverse_support
  clear := pointed_form_disk_of_compatible_data
  pullEstimate := finite_polar_bound_from_plane_model
  convergenceEstimate := infinite_polar_bound_from_plane_model
  cellBound := marked_height_base_change_from_cells
  combinedEstimate := polar_form_bound_from_local_estimates
  parameterBound3 := pointed_differential_of_polar_bounds
  remainingBound := uniform_differential_of_empty_marking

theorem grid_extension_and_elimination : PointedDifferentialOfMarkedHeight ∧ UniformDifferentialOfEmptyMarking :=
  pointed_differential_steps.top Genus2.LaurentFiltrations.gradedFamily (Approximation3.plane_model_from_cells Genus2.LaurentFiltrations.gradedFamily) Approximation3.nonarch_bounded_series_ring Approximation3.convergent_laurent_algebra
    Approximation3.plane_model_injective_near_zero Approximation3.area_mean_value_inequalities Approximation3.place_comap_properties

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
