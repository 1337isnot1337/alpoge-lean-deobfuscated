/- Reading edition
Discharges the local j-invariant relation statement by applying the Möbius
residual-vanishing lemma, which shows that a local analytic relation for j forces the
associated differential expression to vanish near zero.
-/

module
public import P.Consequences.M.MobiusLiftDifferentialEquation

@[expose] public section

namespace ArithmeticResults

theorem local_j_relation_gives_differential_eq_proof : localJRelationGivesDifferentialEq :=
  fun _ _ _ _ _ _ _ hImPos17 hDetPos10 hj hψ hrel hnc ↦ lift_residual_vanishes_of_mobius hImPos17 hDetPos10 hj hψ hrel hnc

end ArithmeticResults
