/- Reading edition
Defines consecutive squarefree gaps and their normalized power sums, prime power products
selected by multiplicity or membership, and a residue dependent adjustment modulo five.
-/

module
public import P.Consequences.A.AbcConjectureArithmeticConsequences

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

noncomputable def nthSquarefree (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def squarefreeGap (n : ℕ) : ℕ := nthSquarefree (n + 1) - nthSquarefree n

noncomputable def squarefreeGapMoment (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (squarefreeGap n : ℝ) ^ A) / N

def squarefullPart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def primePartOn (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def fibPrimeIndex (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

end ArithmeticCore.ExplicitTowerInstances
