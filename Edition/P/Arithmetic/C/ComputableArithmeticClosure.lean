/- Reading edition
Defines primitive recursiveness of natural number exponentiation and closure of computable
functions under addition, multiplication, exponentiation, maximum, and truncated
subtraction.
-/

import P.Arithmetic.I.IteratedBinaryExponentialTowerPart2

namespace ArithmeticCore.E.AdmissibleBounds

def NatPowPrimrec : Prop := Primrec₂ fun a b : ℕ => a ^ b

def ComputableNatArithmetic : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end ArithmeticCore.E.AdmissibleBounds
