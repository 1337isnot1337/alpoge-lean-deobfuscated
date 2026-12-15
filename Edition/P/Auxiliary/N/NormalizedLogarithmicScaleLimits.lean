/- Reading edition
Shows that log J divided by J tends to zero and computes the normalized limit of a linear
term with a logarithmic correction.
-/

module

public import P.Auxiliary.L.LinearCombinationScaleAndModuliBounds
public import P.Auxiliary.H.HeightModelAndLocalPointAxioms
public import P.Auxiliary.S.SignTensorApproximationHardness

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.RankDistanceEstimates
open GrowthScale
variable {R : GrowthScale}

theorem tendsto_log_J_div_J2 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_scale_atTop

theorem tendsto_linear_log_div_J (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendsto_log_J_div_J2 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [ModularEquidistribution.eventually_J_pos] with i hIndexJ
  field_simp

variable {A B : IntegerProcess} {x y : ℕ → ℝ}

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.RankDistanceEstimates
