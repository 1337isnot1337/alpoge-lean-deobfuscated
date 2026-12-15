/- Reading edition
Shows that the scaled height and value data at the base index of a swap-moments
configuration coincides with the model point of the graded family, using vanishing of the
base unit.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SwapMoments

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem scaledHeight_base_eq_modelPoint : construction3.shiftedModelPoint construction3.D.c₀ = construction3.graded2.point2 X := by
  have hX : construction3.D.shiftedX construction3.D.c₀ = X x := by
    funext o
    have h0 : construction3.D.ul construction3.D.c₀ = 0 := construction3.D.ul_base_zero
    show shiftByElement _ (construction3.D.frame4.X o) (construction3.D.ul construction3.D.c₀ * _) = X x o
    rw [h0, zero_mul, construction3.hD.2.2.1]
    funext j
    simp [shiftByElement, coordReduce]
  show construction3.graded2.point2 (Function.update X x (construction3.D.shiftedX construction3.D.c₀)) = construction3.graded2.point2 X
  rw [hX, Function.update_eq_self]

end SwapMoments

end ZeroEstimates.Field.Quantitative2.LowerBound
