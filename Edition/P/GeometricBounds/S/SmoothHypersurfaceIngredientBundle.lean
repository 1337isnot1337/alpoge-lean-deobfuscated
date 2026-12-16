/- Reading edition
Assemble the ingredients for point height transfer, including bounded nonarchimedean series,
convergent Laurent expansions, local injectivity of the plane model and area mean value estimates.
-/

import P.GeometricBounds.B.BaseChangeOfGenusAlgebras
import P.GeometricBounds.C.ConvergentLaurentAlgebraWitness
import P.GeometricBounds.N.NonarchimedeanLeadingCoefficientBound
import P.GeometricBounds.P.PointHeightFromPairHeight
import P.GeometricBounds.P.PairHeightFromLocalBounds
import P.GeometricBounds.N.NonarchimedeanBoundedSeriesRing
import P.GeometricBounds.A.ArchimedeanLeadingCoefficientBound
import P.GeometricBounds.D.DiskMeanValueAndAreaFormula
import P.GeometricBounds.P.PlaceExtensionDegreeFormulas
import P.GeometricBounds.P.PlaneModelFromCellDecomposition
import P.GeometricBounds.S.SmallDiskPlaneModelInjectivity

namespace ArithmeticCore.MilnorWood2.Approximation3

theorem point_height_transfer_steps : PointHeightTransferSteps where
  approximation3 := nonarch_bounded_series_ring
  convergent := convergent_laurent_algebra
  momentData := plane_model_injective_near_zero
  area_mean_value_inequalities2 := area_mean_value_inequalities
  slot_optional_label_card_le := place_comap_properties
  pull := plane_model_from_cells
  pullbackProperty := nonarch_bound_from_model
  momentTransfer := arch_bound_from_model
  baseChange := base_change_from_cells
  positive_genus_divisor_reduction := pair_height_from_local_bounds
  baseChangeResult := point_height_from_pair_height

end ArithmeticCore.MilnorWood2.Approximation3
