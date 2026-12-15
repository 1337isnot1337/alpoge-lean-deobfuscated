/- Reading edition
Defines two lifted modular translation actions on sum-indexed residue products, one
shifting a base tuple by the right half and another shifting only the right half of a sum
tuple.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.WeightThresholdSplit

variable {σ : Type}

def rightComponentShift {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def shiftRightHalf {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

end ZetaTheory.SieveParams.WeightThresholdSplit
