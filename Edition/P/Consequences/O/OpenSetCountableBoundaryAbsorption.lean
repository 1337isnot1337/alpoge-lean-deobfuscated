/- Reading edition
Shows that a nonempty open subset of ℂ whose closure lies in its union with a countable
set B must contain the whole complement of B.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem compl_subset_of_closure_subset_countable_union {U B : Set ℂ} (hU : IsOpen U)
    (hNonzero : U.Nonempty) (hB : B.Countable) (hClosureSub4 : closure U ⊆ B ∪ U) : Bᶜ ⊆ U := by
  have hconn : IsPreconnected Bᶜ :=
    (hB.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have hComplNonempty : (Bᶜ ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hU hNonzero
    exact ⟨x, hx.2, hx.1⟩
  refine hconn.subset_of_closure_inter_subset hU hComplNonempty ?_
  rintro x ⟨hxU, hxB⟩
  rcases hClosureSub4 hxU with h | h
  · exact absurd h hxB
  · exact h

end ArithmeticResults
