/- Reading edition
Defines a good configuration of copy families with injective positions, joint
nondegeneracy, divisibility and side bounds, and a predicate saying an element is a
nonnegative combination of partitions.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure GoodConfiguration {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {tolerance2 : ℝ}
    (Λ : w.StructuralData sc ν AlgNumbers a tolerance2) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → SampleDomain → ResidueVector w.D ω) : Prop where
  hInvPowBound : tolerance2 ≤ (sc.T ^ 5)⁻¹
  contextCondition : K.IsAdmissibleProfileFamily AlgNumbers a
  card : (Fintype.card ν : ℝ) ≤ cardBound ^ 4
  hNondegenerate : Uniform2 (fun o γ => X γ o)
  hNormSqLeCardPow : norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6
  inj : Function.Injective pos
  nondegeneratePair : Uniform2 (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : underlyingPrime p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgNumbers (pos α) / 4

def IsPartitionMixture (w : Setup2 L) (p : Place2 L) {κ : Type} {ω : ℕ} (W : κ → SampleDomain → ResidueVector w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → ResidueVector w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = coneSum Finset.univ fun i => s i • partitionValue (w.A.res p.1.P) (fun o => f i fun α => W α o)

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
