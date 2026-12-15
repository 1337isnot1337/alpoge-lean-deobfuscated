/- Reading edition
Defines block homogeneous polynomial systems and generic models with normalized leading
coordinates, an invertible Jacobian, and derivations dual to the remaining free
coordinates.
-/

import P.AdditionalResults.W.WeightedBlockHeights
import P.Vojta.D.DerivationTransferStatements

section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations
open WeightedHeightBounds StatementData NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [instFintypeSigma : Fintype σ]
  [instDecEqSigma : DecidableEq σ]
  [instFintypeNu : Fintype ν]
  [instDecEqNu : DecidableEq ν]
  [instFintypeB : Fintype B]
  [instDecEqB : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.instFintypeSigma System.instDecEqSigma System.instFintypeNu System.instDecEqNu System.instFintypeB
    System.instDecEqB

namespace System
variable (S : System)

abbrev GridBoundary (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

structure ImportedModel (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  hLeadOne2 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  hLeads : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.GridBoundary lead
  dual : ∀ j s, P.shiftDerivation j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ImportedModel.gen {S : System} {lead : S.B → S.σ} (M : S.ImportedModel lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

end System

open System

end ArithmeticCore.V.CenteredGaussianCombinations
