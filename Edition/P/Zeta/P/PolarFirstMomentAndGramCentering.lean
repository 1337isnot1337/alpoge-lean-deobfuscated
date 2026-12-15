/- Reading edition
Proves that elements in the fixed polar cone have vanishing first moment and that
centering both inputs preserves the Gram pairing whenever the first input has zero first
moment.
-/

module

public import P.Zeta.H.HybridGatherDefinitionAndEndpoint
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
public import P.ZeroEstimates.C.CenteredGramScoreIdentities

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem firstMoment_eq_zero_of_inFixedPolar {x : h.W.M.F} (hx : InFixedPolar x) : x.mean2 = 0 := by
  have hc : GloballyFixed ((0 : h.W.M.F).translate2 1) := fun g => by
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_shift, ← EquivariantModel.smul_eq_actOn, action_zero]
  have e := Filtration2.inner_translate_right x 0 1
  have e0 := (h.fixed_polar_iff_fixed_proj_eq_zero _).1 hx _ hc
  rw [inner_zero_right2] at e
  linarith

theorem gram_centered_eq_of_firstMoment_zero {x : h.W.M.F} (hx : x.mean2 = 0) (y : h.W.M.F) : pairing2 x.center2 y.center2 = pairing2 x y := by
  have hm := ZeroEstimates.Field.Discretization.mass_eq_one h
  rw [ZeroEstimates.Field.HeightScores.LocalCorrection.gram_centered_both hm, ZeroEstimates.Field.HeightScores.LocalCorrection.gram_centered_right hm, hx, zero_mul, sub_zero]

end ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering

end
