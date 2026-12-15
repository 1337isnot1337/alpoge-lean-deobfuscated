/- Reading edition
Relates the degeneration of a family of plane curve data along punctured discs to log
growth of two potentials, and asserts that this yields a monodromy tower with matching
translation behaviour.
-/

import P.GeometricBounds.P.PlaneCurveBranchCountsAndDegeneration

noncomputable section

namespace ArithmeticCore.MilnorWood2

def BranchedDomain.GrowthMatchesDegeneration {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : BranchedDomain X n) (y : X → WeightedPlaneAndMonicCoefficients k d)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.IsMeromorphicPuncturedDisk σ →
  (∃ N e u, WeightedPlaneAndMonicCoefficients.importedIsModel (y ∘ σ) N e u ∧ ¬WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u ∧ HasLogGrowth σ ψ (e / N) ∧
    (e = 0 → (u 0).MatchedGenerated → HasLogGrowth σ θ 0)) ∧
  (HasLogGrowth σ θ 0 → ∃ N u, WeightedPlaneAndMonicCoefficients.importedIsModel (y ∘ σ) N 0 u ∧ ¬WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u ∧ (u 0).MatchedGenerated)

def MonodromyTowerExists : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n)
  (y : X → WeightedPlaneAndMonicCoefficients k (d + 2)) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).Good) →
    U.GrowthMatchesDegeneration y ψ θ → ∃ A : TowerConstants2 X, A.MonodromyTranslatesByGrowth U ψ ∧ A.TrivialMonodromyIffZeroSlope U θ

end ArithmeticCore.MilnorWood2
