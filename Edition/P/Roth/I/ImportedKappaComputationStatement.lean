/- Reading edition
Defines compositeKappa, a five-argument natural-number function formed by applying kappa23_2 to kappa25_2, kappa26_2 and kappa27_2. ComputableKappa defines the proposition that compositeKappa is computable on tuples of natural numbers. Computability is formulated, not proved. Warning: ComputableKappa names the proposition, not a proved result.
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
