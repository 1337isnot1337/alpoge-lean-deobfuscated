/- Reading edition
Defines an explicit count 3^J d (2^(d+1) 9^(dJ) + 1)^(d+1) bounding elements of
logarithmic height at most J in degree d fields, and states its validity and
computability.
-/

module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Computability.Partrec

@[expose] public section

namespace ArithmeticResults

open Height Module

def BoundedHeightCountBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d J : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def boundedHeightCount (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

def BoundedHeightCountHolds : Prop := BoundedHeightCountBound boundedHeightCount

def BoundedHeightCountComputable : Prop := Computable₂ boundedHeightCount

end ArithmeticResults
