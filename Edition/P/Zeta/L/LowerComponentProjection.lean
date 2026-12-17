/- Reading edition
Under joint uniformity of the lower and upper sample maps, projecting the box sum of the
lower family, the θ-scaled partition term, and the upper family onto the
stabilizer-fixed vectors for Z recovers exactly the lower family at Z.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.I.IndependentFixedBoxAssociativity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}


theorem proj_lower_box_sum_eq_lower (hLower7 : CellStableFamily w sc q (fun m μ => min (a m μ) θ)) (upperFamily : CellStableFamily w sc q' (fun m μ => a m μ - θ))
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    stabilizerProj Z (hLower7.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X' ⊞₂ upperFamily.Y X') = hLower7.Y Z := by
  have hZUniform : Uniform2 Z := Uniform2.toPaired hIndep
  have hX' : Uniform2 X' := Uniform2.snd hIndep
  have hI : Indep Z X' := Uniform2.linear_independent_of_cover hIndep
  have hx : Invariant2 Z (hLower7.Y Z) := hLower7.fix Z hZUniform
  have hYZInPolar : InFixedPolar (hLower7.Y Z) := polar_of_firstMoment_eq_zero (hLower7.mean Z hZUniform)
  have hy : Invariant2 X' (θ • partitionValue w.A.toEquivariantModel X') := (stabilizer_fixed_closed_subcone X').1.smul θ _ (partitionElement_fixedByStabilizer hX'.1)
  have hz : Invariant2 X' (upperFamily.Y X') := upperFamily.fix X' hX'
  have hSumInPolar : InFixedPolar (θ • partitionValue w.A.toEquivariantModel X' ⊞₂ upperFamily.Y X') :=
    polar_of_firstMoment_eq_zero (by rw [box_comm]; exact reweight_mean θ id upperFamily.toStructuralData X' hX')
  rw [box_assoc_of_indep_fixed hI hYZInPolar hx hy hz, box_comm,
    proj_box_eq_of_indep hI.symm (fun _ _ e => e) hSumInPolar ((stabilizer_fixed_closed_subcone X').1.box _ hy _ hz) hx]
  exact CompleteCATZeroSpace.proj_eq_self ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) hx

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
