/- Reading edition
P.M63589 · The two formulations of abc carry the same constants

The two formulations of abc for natural numbers use different radicals. In
ExplicitEstimateStatements it is abcRadical, the product of the primes dividing m. In
AbcWithArbitraryConstant it is Mathlib's radical in a unique factorization monoid. The
hypothesis NaturalRadicalCompatibility says that the two agree on every natural number. It
is proved in P.M60808.

Both formulations say: for every ε > 0 there is a K with c ≤ K · rad(abc)^(1 + ε) for all
positive coprime a, b with a + b = c. Given ε, each direction keeps the K it receives and
rewrites the radical (source lines 15 and 19). The conditions a + b = c and "a, b coprime"
come in the opposite order in the two statements, so the last two arguments are exchanged
(lines 16 and 20).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

theorem uniform_bounds_equiv_of_radical : AbcEquivalenceOfRadicalCompatibility := by
  intro hAssume
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← hAssume]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [hAssume]
    exact hK a b c ha hb hc hab

end ArithmeticResults
