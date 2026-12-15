/- Reading edition
Uses the existence of arbitrarily large primes to show that the least positive squarefree
shift exists and characterizes it by excluding earlier shifts.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

namespace NextSquarefreeGapCharacterization

theorem positive_squarefree_shifts_nonempty (m : ℕ) : {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}.Nonempty := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - m, by omega, ?_⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact hp.squarefree

theorem next_squarefree_gap_spec (m : ℕ) : 1 ≤ nextSquarefreeGap m ∧ Squarefree (m + nextSquarefreeGap m) :=
  Nat.sInf_mem (positive_squarefree_shifts_nonempty m)

end NextSquarefreeGapCharacterization

open NextSquarefreeGapCharacterization in
theorem next_squarefree_gap_eq_iff : NextSquarefreeGapCharacterization := by
  intro m g hg
  constructor
  · rintro rfl
    refine ⟨(next_squarefree_gap_spec m).2, fun i hi hig hsq => ?_⟩
    have hle : nextSquarefreeGap m ≤ i := Nat.sInf_le ⟨hi, hsq⟩
    omega
  · rintro ⟨hsq, hnot⟩
    apply le_antisymm
    · exact Nat.sInf_le (⟨hg, hsq⟩ : g ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)})
    · by_contra hlt
      rw [not_le] at hlt
      exact hnot _ (next_squarefree_gap_spec m).1 hlt (next_squarefree_gap_spec m).2

end ArithmeticCore.ExplicitTowerInstances
