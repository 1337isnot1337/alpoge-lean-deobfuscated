/- Reading edition
Defines the equivalence swapping left and right components of a box indexed by a sum type,
and uses it to transport graded families to the swapped box.
-/

module

public import P.Zeta.R.RepeatedExpansionFamily
public import P.Zeta.S.SplitIndexTranslationTransfer

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.SumSwap

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ]

def boxSumSwapEquiv (A B : σ → ℕ) : Box (Sum.elim A B) ≃ Box (Sum.elim B A) where
  toFun X := fun
    | .inl i => X (.inr i)
    | .inr i => X (.inl i)
  invFun Y := fun
    | .inl i => Y (.inr i)
    | .inr i => Y (.inl i)
  left_inv X := by funext s; cases s <;> rfl
  right_inv Y := by funext s; cases s <;> rfl

def swapSumFamily (A B : σ → ℕ) [∀ s, NeZero (Sum.elim A B s)] [∀ s, NeZero (Sum.elim B A s)]
    (y : StructuralData w (Box (Sum.elim A B))) : StructuralData w (Box (Sum.elim B A)) :=
  comap2 (boxSumSwapEquiv B A) (TransferCertificate.uniform_fibers_equiv (boxSumSwapEquiv B A)) y

end ZetaTheory.SieveParams.Sieve.SumSwap
