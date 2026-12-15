/- Reading edition
Shows that the energy discrepancy between a and min(a, θ) equals the self cross energy of
the residual weight (a−θ)⁺.
-/

module
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.C.CrossEnergyAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.CutResidualEnergy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem energy_min_eq_residual_energy {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) (θ : ℝ≥0) :
    energyDistanceSq2 sc.n a (fun m μ => min (a m μ) θ) =
      crossEnergy sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) := by
  have hm : ∀ m, Measurable (a m) := J.toBoundedStep.1
  have h1 := J.le_one
  have hs := J.supp
  have hmb : ∀ m, Measurable fun μ => min (a m μ) θ := fun m => (hm m).min measurable_const
  have hb1 : ∀ m μ, min (a m μ) θ ≤ 1 := fun m μ => (min_le_left _ _).trans (h1 m μ)
  have hbs : ∀ m μ, min (a m μ) θ ≠ 0 → 1 < μ ∧ μ < sc.lo := fun m μ h =>
    hs m μ fun h0 => h (by simp [h0])
  unfold energyDistanceSq2 crossEnergy
  beta_reduce
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hSelfProductA := CrossEnergyAlgebra.integrable_weight_product_div hm hm h1 h1 hs m
  have hSelfProductMin := CrossEnergyAlgebra.integrable_weight_product_div hmb hmb hb1 hb1 hbs m
  have hMixedProduct := CrossEnergyAlgebra.integrable_weight_product_div hm hmb h1 hb1 hs m
  have hIntegrableSquareSum : Integrable (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + ((min (a m μ) θ : ℝ≥0) : ℝ) * (min (a m μ) θ : ℝ≥0) / μ)
      (volume.restrict (Set.Ioi 0)) := hSelfProductA.add hSelfProductMin
  have hIntegrableCrossTerm : Integrable (fun μ : ℝ => 2 * ((a m μ : ℝ) * (min (a m μ) θ : ℝ≥0) / μ))
      (volume.restrict (Set.Ioi 0)) := hMixedProduct.const_mul 2
  rw [← integral_add hSelfProductA hSelfProductMin, ← integral_const_mul, ← integral_sub hIntegrableSquareSum hIntegrableCrossTerm]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases le_total (a m μ) θ with h | h
  · simp only [min_eq_left h, tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring
  · simp only [min_eq_right h, NNReal.coe_sub h]
    ring

end ZetaTheory.PrimePowerApproximation.CutResidualEnergy
