/- Reading edition
Uses a prime between m and 2m to show that a run of nonsquarefree integers immediately
following positive m has length less than m.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

theorem nonsquarefree_run_length_lt_start2 : SquarefreeGapLengthBound := by
  intro m t hm hApplication
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  by_contra hle
  have hsq := hApplication (p - m) (by omega) (by omega)
  rw [show m + (p - m) = p by omega] at hsq
  exact hsq hp.squarefree

end ArithmeticCore.ExplicitTowerInstances
