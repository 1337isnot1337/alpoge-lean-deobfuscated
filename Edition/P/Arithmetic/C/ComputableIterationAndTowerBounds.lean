/- Reading edition
Defines computability of variable iteration and binary exponentiation towers, together
with tower monotonicity, composition, and arithmetic bounds using three additional levels.
-/

import P.Arithmetic.I.IteratedBinaryExponentialTower

namespace ArithmeticCore.E.AdmissibleBounds

def NatPowPrimrec : Prop := Primrec₂ fun a b : ℕ => a ^ b

def ComputableNatArithmetic : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def iterationComputability : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def towerComputability : Prop := Computable₂ expTower

def towerArithmeticLaws : Prop :=
  ∀ m m' n n' : ℕ, n ≤ expTower m n ∧ (m ≤ m' → n ≤ n' → expTower m n ≤ expTower m' n') ∧
    expTower m (expTower m' n) = expTower (m + m') n ∧
    ∀ a b : ℕ, a ≤ expTower m n → b ≤ expTower m n →
      a + b ≤ expTower (m + 3) n ∧ a * b ≤ expTower (m + 3) n ∧ a ^ b ≤ expTower (m + 3) n

end ArithmeticCore.E.AdmissibleBounds
