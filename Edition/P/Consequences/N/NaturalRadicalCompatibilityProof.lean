/- Reading edition
Proves that the product of distinct prime factors of a natural number agrees with the
general unique factorization radical, by unfolding both definitions.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem natural_radical_eq_radical : NaturalRadicalCompatibility := fun m => by
  simp only [abcRadical, UniqueFactorizationMonoid.radical, UniqueFactorizationMonoid.primeFactors,
    Nat.factors_eq, Nat.primeFactors]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

end ArithmeticResults
