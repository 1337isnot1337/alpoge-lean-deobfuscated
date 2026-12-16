/- Reading edition
States a proposition that for towers with no small valuations, separated layers admit
nonzero elements of bounded degree whose iterates are dominated along all suitably growing
valuations.
-/

import P.AdditionalResults.O.OrbitDerivationFieldData
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

def SeparatedPointsGiveVanishingSection : Prop := ∀ (S : Scheme2 Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (T : OrbitDerivationData S Ω) (c : ℕ),
  T.noSmallValuation c → ∀ e₀ θ J₀, ∃ J ≥ J₀, ∃ β u₀, ∀ u ≥ u₀, T.SeparatedByPoints u β → ∃ (n : ℕ) (g : T.fullField u), 0 < n ∧ g ≠ 0 ∧
    (g : Ω) ∈ T.A u n ∧ ∀ v, T.Good u J e₀ θ v → v.OrderGE g (θ * n : ℕ)
