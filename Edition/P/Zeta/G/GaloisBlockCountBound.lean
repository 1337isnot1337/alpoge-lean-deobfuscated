/- Reading edition
Bounds the product of the number of Galois automorphisms with the number of blocks by the
square of the scale parameter.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.G.GatheredPointEnergyComparisons

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SingleSpike
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_galois_mul_blocks_le_sq (E : ZeroDensityData2 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7 ≤ E.Z ^ 2 := by
  have hD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    rw [ZetaTheory.RealizationSystem.GatheredEnergyEstimates.card_aut_eq_card_index2 E.w]
    have h5 := E.primeBound
    have h1 : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) < ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast h1
    linarith [E.pow_le]
  have hK : (E.index7 : ℝ) ≤ E.Z := by
    have h2 := E.hFiberCondition
    have : E.index7 ≤ E.g.K := by
      rw [E.primeField]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by exact_mod_cast this) E.hKLe12
  have hZNonneg : 0 ≤ E.Z := by linarith [E.hundred_le]
  calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7 ≤ E.Z * E.Z := mul_le_mul hD hK (Nat.cast_nonneg _) hZNonneg
    _ = E.Z ^ 2 := by ring

end ZetaTheory.ZeroDensityData2.SingleSpike

end
