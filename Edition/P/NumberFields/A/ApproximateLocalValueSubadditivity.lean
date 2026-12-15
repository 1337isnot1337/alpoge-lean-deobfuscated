/- Reading edition
Derives approximate subadditivity of local filtration values at zero volume from the box
defect estimate and a lower bound for the Busemann value of a box sum.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem local_value_box_sum_le_of_bounds (box : BoxDefectLowerBound) (line_family_not_injective : LiftedConvolution.ZeroVolumeConvolutionBound) : LocalValueBoxSumUpperBound := by
  intro A q n y z R hn hR hFixE hFixedPair hy hz
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : GridBounded y 1 R := grid_bounded_one_iff_integer_step.2 hy
  have hz' : GridBounded z 1 R := grid_bounded_one_iff_integer_step.2 hz
  have col := mul_le_mul_of_nonneg_left (line_family_not_injective A one_pos hFixE hFixedPair hy' hz' q n hn) hlog
  have part := (box A y z R hR hFixE hFixedPair hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [LocalExpansionData.localFiltrationValue]
  nlinarith [part, col]

end ArithmeticCore.NumberFields.BoxEstimates
