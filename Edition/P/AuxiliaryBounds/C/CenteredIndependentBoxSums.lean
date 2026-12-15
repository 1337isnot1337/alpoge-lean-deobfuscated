/- Reading edition
For independent stabilizer-fixed elements with zero first moment, box sums commute with
box addition of scaled terms, and squared distances between box sums equal sums of
coordinatewise squared distances.
-/

module
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
import P.AuxiliaryBounds.C.CenteredFixedTangentSets

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (A : ArithmeticModel) {κ : Type} [Fintype κ] {Γ : κ → Type} {projection4 : ∀ k, SampleDomain → Γ k}

theorem box_sum_box_add_smul_pair (hX : mutuallyIndep projection4) (a b f : κ → A.M.F)
    (ha : ∀ k, Invariant2 (projection4 k) (a k) ∧ (a k).mean2 = 0) (hb : ∀ k, Invariant2 (projection4 k) (b k) ∧ (b k).mean2 = 0)
    (hf : ∀ k, Invariant2 (projection4 k) (f k) ∧ (f k).mean2 = 0) (r : ℝ≥0) :
    (coneSum Finset.univ a ⊞₂ r • coneSum Finset.univ f) ⊞₂ (coneSum Finset.univ b ⊞₂ r • coneSum Finset.univ f) =
      coneSum Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ centeredFixedSet A (projection4 k) := fun k => (tangentRealization_centeredFixed A (projection4 k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ centeredFixedSet A (projection4 k) :=
    fun k => (tangentRealization_centeredFixed A (projection4 k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ centeredFixedSet A (projection4 k) :=
    fun k => (tangentRealization_centeredFixed A (projection4 k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [smul_box_sum, (dist_boxSum_of_indep A hX (fun k => ha k) hrf).2, (dist_boxSum_of_indep A hX (fun k => hb k) hrf).2,
    (dist_boxSum_of_indep A hX haf hbf).2]

theorem box_sum_box_add_two_smul (hX : mutuallyIndep projection4) (s f : κ → A.M.F) (hs : ∀ k, Invariant2 (projection4 k) (s k) ∧ (s k).mean2 = 0)
    (hf : ∀ k, Invariant2 (projection4 k) (f k) ∧ (f k).mean2 = 0) (r : ℝ≥0) :
    coneSum Finset.univ s ⊞₂ (2 * r) • coneSum Finset.univ f = coneSum Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ centeredFixedSet A (projection4 k) :=
    fun k => (tangentRealization_centeredFixed A (projection4 k)).smul (2 * r) (f k) (hf k)
  rw [smul_box_sum, (dist_boxSum_of_indep A hX (fun k => hs k) h2f).2]

theorem dist_finset_box_sum_sq_eq_sum_of_indep (hX : mutuallyIndep projection4) (x x' : κ → A.M.F) (hx : ∀ k, Invariant2 (projection4 k) (x k) ∧ (x k).mean2 = 0)
    (hx' : ∀ k, Invariant2 (projection4 k) (x' k) ∧ (x' k).mean2 = 0) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (dist_boxSum_of_indep A hX (fun k => hx k) (fun k => hx' k)).1

theorem box_sum_partition_element_eq_joint {Δ : κ → Type} {V : ∀ k, SampleDomain → Δ k} (hV : mutuallyIndep V) (hL : ∀ k, Loc (V k)) :
    coneSum Finset.univ (fun k => partitionValue A.toEquivariantModel (V k)) = partitionValue A.toEquivariantModel (fun ω k => V k ω) := by
  rw [← mix_rows_one_eq_partition_element A.toEquivariantModel hV hL]
  simp [mixRows]

end ZeroEstimates
