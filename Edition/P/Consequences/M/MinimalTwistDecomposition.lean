/- Reading edition
Writes any pair (A,B) with nonzero discriminant as (d⁴A′, d⁶B′) with (A′,B′) minimal, by
strong induction on |A|+|B|.
-/

module
public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private lemma exists_minimal_twist_aux (n : ℕ) :
    ∀ A B : ℤ, A.natAbs + B.natAbs = n → (A ≠ 0 ∨ B ≠ 0) → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧
      A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧ IsMinimalPair A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hAB
  by_cases hReductionBound : IsMinimalPair A B
  · exact ⟨1, A, B, le_rfl, by simp, by simp, hReductionBound⟩
  simp only [IsMinimalPair, not_forall, not_not] at hReductionBound
  obtain ⟨p, hp, ⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩ := hReductionBound
  have hNonzero : A₁ ≠ 0 ∨ B₁ ≠ 0 := hAB.imp right_ne_zero_of_mul right_ne_zero_of_mul
  have h4 : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have h6 : 1 < p ^ 6 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have hlt : A₁.natAbs + B₁.natAbs < n := by
    subst hn
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rcases hNonzero with hA | hB
    · have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hA) h4
      have := Nat.le_mul_of_pos_left B₁.natAbs (by omega : 0 < p ^ 6)
      omega
    · have := Nat.le_mul_of_pos_left A₁.natAbs (by omega : 0 < p ^ 4)
      have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hB) h6
      omega
  obtain ⟨d, A', B', hd, rfl, rfl, hr⟩ := ih _ hlt A₁ B₁ rfl hNonzero
  exact ⟨p * d, A', B', Nat.mul_pos hp.pos hd, by push_cast; ring, by push_cast; ring, hr⟩

theorem exists_minimal_twist : PrimitiveScalingDecomposition := by
  intro A B hD
  refine exists_minimal_twist_aux _ A B rfl ?_
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [discriminantForm] at hD

end ArithmeticResults.ConductorCount2
