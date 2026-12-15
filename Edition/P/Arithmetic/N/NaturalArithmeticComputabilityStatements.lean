/- Reading edition
Defines primitive recursiveness of binary natural exponentiation and a joint closure
property for five arithmetic operations on computable natural valued functions.
-/

import P.Arithmetic.I.IteratedBinaryExponentialTower

namespace ArithmeticCore.E.AdmissibleBounds

def NatPowPrimrec : Prop := Primrec₂ fun a b : ℕ => a ^ b

def ComputableNatArithmetic : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end ArithmeticCore.E.AdmissibleBounds
