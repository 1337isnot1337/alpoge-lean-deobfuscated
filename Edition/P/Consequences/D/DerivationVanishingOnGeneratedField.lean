/- Reading edition
Proves by induction on intermediate field generation that a derivation vanishing on a set
vanishes throughout the field it generates over ℚ.
-/

module
public import P.Consequences.P.PairHeightToNTermAbcReductions

@[expose] public section

namespace ArithmeticResults.PairHeightReductions

theorem derivation_vanishes_on_adjoin : DerivationVanishesOnAdjoin := by
  intro K _ _ D s hs z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap q => exact D.map_algebraMap q
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

end ArithmeticResults.PairHeightReductions
