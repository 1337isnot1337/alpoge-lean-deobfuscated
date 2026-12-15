/- Reading edition
Uses the bound on intervals without squarefree integers to show that the first positive
squarefree shift of m lies between 1 and m for positive m.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentStatements

public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem gap_bounds_of_squarefree_free_length : GapBoundsFromShortRuns := by
  intro hApplication m hm
  obtain ⟨i, hi, hMapAux4, hsq⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ Squarefree (m + i) := by
    by_contra h
    push Not at h
    exact lt_irrefl m (hApplication m m hm h)
  have hmem : i ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)} := ⟨hi, hsq⟩
  unfold nextSquarefreeGap
  exact ⟨(Nat.sInf_mem ⟨i, hmem⟩).1, (Nat.sInf_le hmem).trans hMapAux4⟩

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
