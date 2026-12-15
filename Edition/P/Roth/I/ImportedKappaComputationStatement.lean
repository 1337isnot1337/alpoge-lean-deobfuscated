/- Reading edition
Defines the five-argument constant κ28 from three auxiliary inputs and formulates its
computability on tuples of natural numbers.
-/

module
public import P.Roth.I.InfinitePlaceAuxiliaryConstruction
public import P.Roth.F.FinitePlaceGroupingAndIdealBounds
public import P.Roth.S.SignedMinorHouseBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

def compositeKappa : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23_2 kappa25_2 kappa26_2 kappa27_2

def ComputableKappa : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => compositeKappa p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end ArithmeticCore.Roth2.Subspace2
