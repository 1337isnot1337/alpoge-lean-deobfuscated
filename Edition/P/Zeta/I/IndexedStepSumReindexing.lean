/- Reading edition
Proves that the group-indexed finite sum of shifted step profiles is invariant under
reindexing the finite index type by any equivalence.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem indexedStepSum_reindex_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (η : ℝ)
    (φ : G → ℕ → ℕ → ℕ → ℝ) (component2 : ι → G) (num start : ι → ℕ) :
    stepSum η φ (fun k => component2 (e k)) (fun k => num (e k)) (fun k => start (e k)) =
      stepSum η φ component2 num start := by
  classical
  funext τ u
  unfold stepSum
  rw [Finset.sum_filter, Finset.sum_filter]
  convert Equiv.sum_comp e (fun i => if component2 i = τ then
    shiftedStepFunction η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0) using 1

end ZetaTheory.TargetApprox
