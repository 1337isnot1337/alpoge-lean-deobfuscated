import RationalAbc.Transfers.Relation

/-!
# Restricting the full-grid transfer proofs

The full grid already tests every point in the chosen grid. In the lattice
of tests a join becomes an intersection of polynomial spaces. Dropping
points therefore enlarges the space in which we need to prove membership.

The three restriction lemmas in `Product.GridTransfers` take the full-grid
statements as arguments. Here we supply their proofs. Congruence monotonicity
remains a premise inside each transfer statement, as in the original.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

namespace RationalAbcReading.Preliminary

variable [Parameters]

-- Project 11 · P.M18003 · lines 40–46
theorem chosen_relation_transfer : RelationTransfer chosenTests :=
  restrict_relations relation_transfer

-- Project 11 · P.M18003 · lines 48–54
theorem chosen_factor_transfer : FactorTransfer chosenTests :=
  restrict_factors factor_transfer

-- Project 11 · P.M18003 · lines 56–63
theorem chosen_copy_transfer : CopyTransfer chosenTests :=
  restrict_copies copy_transfer

end RationalAbcReading.Preliminary
