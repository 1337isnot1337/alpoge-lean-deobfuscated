/- Reading edition
Combines Laurent-series parameter bounds, box estimates, filtration decompositions, core
field inputs, and discriminant compatibility assumptions to assemble the bundled field
arithmetic inputs structure.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs
import P.GeometricBounds.T.TowerVolumeArgumentCore
import P.GeometricBounds.F.FiltrationTheoremDependencies

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

theorem assemble_field_arithmetic_inputs (s : LaurentBasics.PlaneModelPresentationSteps) (l : BoxEstimates) (e : LaurentBasics.FieldArithmeticInputs) (b : BranchCountFromCuspCharts) (c : Genus2.LaurentFiltrations.CellDecomposition)
    (v : Core.FieldArithmeticInputs) (a : DiscAndPullbackCompatibility) : FieldArithmeticInputs := by
  have hStep := s.coordinates3 s.coordinateData3
  have discr := s.equations2 hStep s.equationData
  have lattice := s.lattice s.coordinateData3
  have leading := s.leading s.equationData discr
  have family := s.family s.coordinateData3
  have latticeData2 := s.latticeData2 l s.equationData
  exact ⟨s.coordinateData3, hStep, s.equationData, discr, lattice, s.leadingCoefficients s.coordinateData3 hStep s.equationData discr lattice leading,
    family, s.familySpan s.coordinateData3 hStep s.equationData discr
      (s.leadingTerms s.coordinateData3 hStep s.equationData discr lattice leading) family, latticeData2,
    s.coordinateEquations l e b s.equationData discr latticeData2, c.order_zero_constant_coeff.base2, c.order_zero_constant_coeff.root, c.order_zero_constant_coeff.hReduce,
    c.normalForm, c.hNormalFormData, e.separationBound2, v.levelGeometry, v.closing_estimate, v.dual, a⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
