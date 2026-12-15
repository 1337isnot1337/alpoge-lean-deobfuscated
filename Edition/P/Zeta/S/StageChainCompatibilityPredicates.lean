/- Reading edition
Defines compatibility predicates for pairs of stage chains with disjoint endpoints and for
indexed stage pairs and moduli satisfying height approximation and admissibility
conditions.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ProductCompatibility (E : ZeroDensityData2 L) (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ m ≤ E.sc.n ∧ ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ E.IsBoundedIncrementSequence m r₁ F ∧ E.IsBoundedIncrementSequence m r₂ F' ∧
    E.disjointSupports (F r₁) (F' r₂)

def AdmissibleStageParameters (E : ZeroDensityData2 L) (m r₁ r₂ : ℕ) {ι : Type} (t : ι → ℕ × ℕ) (q : ι → ℕ) : Prop :=
  (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) ∧ (∀ z, E.AdmissibleModulus m (r₁ + r₂) (q z)) ∧ ∀ z, IsAdmissibleExtension E.w E.sc m (q z)

end ZetaTheory.ZeroDensityData2.StageChainGram

end
