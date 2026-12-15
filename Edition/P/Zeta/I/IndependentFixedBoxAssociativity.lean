/- Reading edition
Shows that box addition is associative on a triple when the first vector lies in the fixed
polar cone and is fixed by one variable, while the other two are fixed by an independent
variable.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.PrimeCoordinates.U.UniqueFiltrationFramesByLineExtension
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}

theorem gram_eq_zero_of_indep_of_in_fixed_polar (h : Indep Z Z') {x u : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hu : Invariant2 Z' u) :
    pairing2 x u = 0 := by
  have := DigitPartitions.gram_box_indep h hN hx ((stabilizer_fixed_closed_subcone Z').1.zero) hu
  rwa [box_zero, gram_zero_left4] at this

theorem box_assoc_of_indep_fixed (h : Indep Z Z') {x y z : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y)
    (hz : Invariant2 Z' z) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxz := gram_eq_zero_of_indep_of_in_fixed_polar h hN hx hz
  have hxy := gram_eq_zero_of_indep_of_in_fixed_polar h hN hx hy
  have hBoxEstimate2 := gram_eq_zero_of_indep_of_in_fixed_polar h hN hx ((stabilizer_fixed_closed_subcone Z').1.box _ hz _ hy)
  have hzxy : pairing2 z (x ⊞₂ y) = pairing2 z y := by
    rw [inner_comm, DigitPartitions.gram_box_indep h hN hx hy hz, inner_comm]
  rw [box_comm (x ⊞₂ y) z, Top.box_left_comm_of_gram_le (by rw [hzxy, inner_comm z x, hxz, zero_add])
    (by rw [hBoxEstimate2, hxz, hxy, add_zero]), box_comm z y]

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
