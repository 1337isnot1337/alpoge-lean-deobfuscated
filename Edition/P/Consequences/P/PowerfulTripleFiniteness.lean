/- Reading edition
Proves that a constant bound hypothesis makes the set of n with the relevant consecutive
powerful triple property finite, bounding n by K⁴.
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
