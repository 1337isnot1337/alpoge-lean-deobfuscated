/- Reading edition
Deduces that removing the auxiliary partition summand from the augmented descent-step
element decreases the Busemann value by at most an inverse-power error under
band-approximant and stability hypotheses.
-/

module

public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.A.AugmentedDescentBusemannEquality

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem upperRay (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 (augmentedDescentSum F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 F.digitPartitionSum) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have hZPos : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.betaPos.le (inv_nonneg.2 (pow_pos hZPos k).le)
  rw [pairing_nu_eq_pairing_nu_node_poly_except E F]
  linarith

end ZetaTheory.ZeroDensityData2.DescentStepComparison

end
