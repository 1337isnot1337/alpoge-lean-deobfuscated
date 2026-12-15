/- Reading edition
P.M34341 · From n + 1 ≤ K⁴ to finitely many powerful triples

The hypothesis is the bound of P.M86338 for some K: n + 1 ≤ K⁴ whenever n, n + 1 and n + 2 are
all powerful. The same K serves for every such n, so all of them lie between 0 and K⁴ rounded
down (source lines 10–12), and there are only finitely many.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

theorem powerful_triple_finite_of_bound : PowerfulTripleFiniteOfBound := by
  rintro ⟨K, hK⟩
  refine (Set.finite_Iic ⌊K ^ 4⌋₊).subset fun n ⟨h₀, h₁, h₂⟩ => ?_
  refine Nat.le_floor (le_trans ?_ (hK n h₀ h₁ h₂))
  exact_mod_cast Nat.le_succ n

end ArithmeticResults
