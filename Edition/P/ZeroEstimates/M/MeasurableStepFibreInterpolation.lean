/- Reading edition
Computes fibre interpolation of adjacent indicator steps on a measurable window subset as
the cardinality times the corresponding reciprocal cardinality split profile.
-/

module
public import P.ZeroEstimates.F.FibreInterpolationSquaredNormBound
public import P.ZeroEstimates.O.OpenApproximationForStepInterpolation
public import P.CoordinateModels.C.CATZeroMidpointLimitBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem cone_sum_window_eq_scaled (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleWindow p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have hInvCardLeOne : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  apply TensorConstruction.eq_of_norm_sq_le_gram
  · rw [normSq_smul_shiftedStep_split S hW hU hUI hm hε hE]
    refine (norm_fibreInterp_layer_le S hW hU hUI hm hk hE s).trans (le_of_eq ?_)
    rw [NNReal.coe_sub hInvCardLeOne]
    push_cast
    field_simp
    ring
  · exact projective_indicator_estimate S hW hU hUI hm hk hE s

end ZeroEstimates.Cone
