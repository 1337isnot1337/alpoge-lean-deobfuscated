/- Reading edition
Shows that over an empty index type the comparison relation between two graded families
under shifted addition holds with zero error, since all boxes are trivial.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.EmptyIndexComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem le_zero_of_is_empty2 {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] (ξ : StructuralData w (Box Q)) (y : StructuralData w (Box q)) : Le liftAdd ξ y 0 := by
  have hs : ∀ a b : Box Q, a = b := fun a b => funext fun α => isEmptyElim α
  refine ⟨fun d => ⟨fun a b _ => hs a b, fun a => ⟨a, hs _ _⟩⟩, fun A X _ => ?_⟩
  have hA : (fun o => liftAdd (A o) (X o)) = A := funext fun o => hs _ _
  rw [hA, dist_self]

end ZetaTheory.WeightedStepFiberCompatibility.EmptyIndexComparison
