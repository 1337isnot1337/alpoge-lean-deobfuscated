/- Reading edition
States the existential uniform prime-selection property ExistsSelectionBound:
for finite types of cardinality at most k and 0 < n <= k, s <= k, there exist
J_0 and Q satisfying PrimeSelectionVanishing.
-/

import P.Arithmetic.N.NumberFieldVanishingTransferBounds

section

noncomputable section
namespace ArithmeticCore.UniformSelection.Core
open ArithmeticCore

def ExistsSelectionBound : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, PrimeSelectionVanishing ι κ φ n s k J₀ Q

end ArithmeticCore.UniformSelection.Core
