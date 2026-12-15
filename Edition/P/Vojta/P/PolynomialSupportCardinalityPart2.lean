/- Reading edition
Bounds the number of monomials in a multivariate polynomial of total degree at most n by
(n + 1) raised to the number of variables.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open Module NumberField StatementData

namespace PolynomialSupportBounds

theorem card_support_le_of_total_degree_le10 {ι R : Type} [Fintype ι] [CommSemiring R] {n : ℕ} (q : MvPolynomial ι R)
    (hq : q.totalDegree ≤ n) : q.support.card ≤ (n + 1) ^ Fintype.card ι := by
  classical
  have hsub : q.support ⊆ (Fintype.piFinset fun _ : ι => Finset.range (n + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding := by
    intro m hm
    refine Finset.mem_map.2 ⟨m, Fintype.mem_piFinset.2 fun i => ?_, by simp⟩
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hq)
    show m i ≤ ∑ j ∈ m.support, m j
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.1 hi]
      exact Nat.zero_le _
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  simp

end PolynomialSupportBounds

end ArithmeticCore.V.FourPointHypotheses
