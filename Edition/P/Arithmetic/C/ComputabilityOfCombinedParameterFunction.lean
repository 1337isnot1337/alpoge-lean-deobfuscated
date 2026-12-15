/- Reading edition
Defines the assertion that a derived three-variable natural number function is computable
whenever its two unary inputs and ternary input are computable.
-/

import P.Arithmetic.P.PrimeSelectionAndGramBoundAssembly

namespace ArithmeticCore.D

def combinedParameterComputability : Prop :=
  ∀ (B importedBlockSize : ℕ → ℕ) (hCompatR2 : ℕ → ℕ → ℕ → ℕ), Computable B → Computable importedBlockSize →
    Computable (fun q : ℕ × ℕ × ℕ => hCompatR2 q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => gramBoundConstant B importedBlockSize hCompatR2 q.1 q.2.1 q.2.2)

end ArithmeticCore.D
