/- Reading edition
Proves the sieve approximation by showing squarefreeness agrees with small-prime sieving
outside an exceptional set, then bounds the count difference by the exceptional count.
-/

module
public import P.Arithmetic.S.SquarefreeGapDensityCauchyEstimates

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace SieveApproxFromHyps

theorem squarefree_iff_no_prime_sq_dvd (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem squarefree_iff_small_sieve {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ avoidsSmallPrimeSquares z (m + i) := by
  rw [squarefree_iff_no_prime_sq_dvd]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem squarefree_gap_iff_sieved_of_no_large_sq (hCount11 : NextSquarefreeGapCharacterization) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ nextSquarefreeGap m = g) ↔ isSievedGap z g m := by
  have e := squarefree_iff_small_sieve H
  have e0 : Squarefree m ↔ avoidsSmallPrimeSquares z m := by simpa using e 0 (Nat.zero_le g)
  rw [hCount11 m g hg, isSievedGap, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem ncard_le_add_exceptional (P Q B : ℕ → Prop) (N : ℕ) (h : ∀ m, ¬ B m → P m → Q m) :
    {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard + {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m} ⊆
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m} := by
    rintro m ⟨h1, h2, hP⟩
    by_cases hB : B m
    · exact Or.inr ⟨h1, h2, hB⟩
    · exact Or.inl ⟨h1, h2, h m hB hP⟩
  have hfin : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}).Finite :=
    (Set.finite_Iic N).subset fun m hm => hm.elim (fun h => h.2.1) fun h => h.2.1
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)

end SieveApproxFromHyps

open SieveApproxFromHyps in
theorem sieve_approx_proof : SieveApproxFromHyps := by
  intro hCount11 hPrimeSquareBound z g N hz hg
  set B : ℕ → Prop := fun m => ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i
  have h1 := ncard_le_add_exceptional (fun m => Squarefree m ∧ nextSquarefreeGap m = g) (isSievedGap z g) B N
    fun m hB hP => (squarefree_gap_iff_sieved_of_no_large_sq hCount11 hg hB).1 hP
  have h2 := ncard_le_add_exceptional (isSievedGap z g) (fun m => Squarefree m ∧ nextSquarefreeGap m = g) B N
    fun m hB hP => (squarefree_gap_iff_sieved_of_no_large_sq hCount11 hg hB).2 hP
  have hB := hPrimeSquareBound z g N hz
  have c1 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ isSievedGap z g m}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h1
  have c2 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ isSievedGap z g m}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
