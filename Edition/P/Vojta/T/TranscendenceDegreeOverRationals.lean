/- Reading edition
Shows that a field extension of a number field has the same finite transcendence degree
over ℚ as over the number field.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

theorem trdeg_over_rational : TrdegOverRational := by
  intro k K _ _ _ _ _ n ⟨s, hs⟩
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hs⟩

end ArithmeticCore.V.SchemeSetting2
