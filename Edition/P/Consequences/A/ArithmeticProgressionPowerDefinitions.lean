/- Reading edition
Defines the product of k terms of an arithmetic progression, its last term, the condition
that this product of coprime data equals a perfect l-th power, and the product of small
prime factors.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

namespace ArithmeticResults

def progressionProduct (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def progressionLastTerm (n d k : ℕ) : ℕ := n + (k - 1) * d

def IsPerfectPowerProgression (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ progressionProduct n d k = y ^ l

def smallPrimeRadical (K m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < K), p

end ArithmeticResults
