/- Reading edition
Proves the moment average of squarefree gaps splits into a sum over gaps at most G
weighted by counts plus a tail over larger gaps, by regrouping a filtered finite sum.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace GapMomentSplitFromHyps

theorem ncard_squarefree_gap_eq_card_filter (N g : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard) =
      ((Finset.Icc 1 N).filter (fun m => Squarefree m ∧ nextSquarefreeGap m = g)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [and_assoc]

theorem sum_gap_powers_eq_sum_mul_ncard (hB : SquarefreeGapBounds) (A : ℝ) (G N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ nextSquarefreeGap m ≤ G, (nextSquarefreeGap m : ℝ) ^ A =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) := by
  set s := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ nextSquarefreeGap m ≤ G)
  have hmaps : ∀ m ∈ s, nextSquarefreeGap m ∈ Finset.Icc 1 G := by
    intro m hm
    obtain ⟨hm1, -, hCubeLe⟩ : m ∈ Finset.Icc 1 N ∧ Squarefree m ∧ nextSquarefreeGap m ≤ G := by
      simpa [s] using hm
    exact Finset.mem_Icc.2 ⟨(hB m (Finset.mem_Icc.1 hm1).1).1, hCubeLe⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgLe : g ≤ G := (Finset.mem_Icc.1 hg).2
  rw [Finset.sum_congr rfl (g := fun _ => (g : ℝ) ^ A) (fun m hm => by
    rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul, mul_comm, ncard_squarefree_gap_eq_card_filter]
  congr 3
  ext m
  simp only [s, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ hgLe⟩, h4⟩

end GapMomentSplitFromHyps

open GapMomentSplitFromHyps in
theorem gap_moment_split_proof : GapMomentSplitFromHyps := by
  intro hExpandEq hB A G N
  rw [hExpandEq, ← sum_gap_powers_eq_sum_mul_ncard hB, ← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun m => Squarefree m)) (fun m => nextSquarefreeGap m ≤ G)]
  simp only [Finset.filter_filter, not_le]

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
