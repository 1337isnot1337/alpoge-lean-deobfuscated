/- Reading edition
Lower-bounds the Gram inner product between a box sum of reduced gathered elements and a
third reduced gathered element whose integer lift nearly equals their sum by the profile
quadratic form minus an inverse-power error.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.A.AdditiveCouplingGramLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem auxiliary_structure_of_components : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a s : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → GaloisWeightFamily.On2 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.liftStable m r (E.Z ^ k')⁻¹ s → E.AdmissibleModulus m r E.top →
      ∀ (D D' A : SampleDomain → ResidueVector E.w.D E.top) (W : SampleDomain → ResidueVector E.w.D (E.complementModulus E.υ)),
        Uniform2 D → Uniform2 (pair2 W D') → Uniform2 A → prob (fun ω => E.upper_companion r D ω ≠ E.upper_companion r D' ω) ≤ E.sc.τ / 8 →
        prob (fun ω => E.w.galoisIntegerLift 1 A ω ≠ E.w.galoisIntegerLift 1 W ω + 1 * E.w.galoisIntegerLift 1 D' ω) ≤ E.sc.τ / 8 →
        totalCrossEnergy m a a - (E.Z ^ k)⁻¹ ≤ pairing2 (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D) (E.restrictedGather a E.top A) := by
  exact gram_add_coupling_lower

end ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds

end
