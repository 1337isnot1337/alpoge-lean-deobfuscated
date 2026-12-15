/- Reading edition
Shows that independent coordinates permit regrouping centered box sums, adding squared
distances coordinatewise and identifying the sum of partition elements with the joint
partition element.
-/

module
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.ZeroEstimates.S.SupportedDegreeZeroSplitting

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (A : ArithmeticModel) {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k}

theorem box_sum_box_add_smul_pair (hX : mutuallyIndep inputFamily) (a b f : κ → A.M.F)
    (ha : ∀ k, Invariant2 (inputFamily k) (a k) ∧ (a k).mean2 = 0) (hb : ∀ k, Invariant2 (inputFamily k) (b k) ∧ (b k).mean2 = 0)
    (hf : ∀ k, Invariant2 (inputFamily k) (f k) ∧ (f k).mean2 = 0) (r : ℝ≥0) :
    (coneSum Finset.univ a ⊞₂ r • coneSum Finset.univ f) ⊞₂ (coneSum Finset.univ b ⊞₂ r • coneSum Finset.univ f) =
      coneSum Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ stabilizerSlice A (inputFamily k) := fun k => (tangent_realization_stabilizer_slice A (inputFamily k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ stabilizerSlice A (inputFamily k) :=
    fun k => (tangent_realization_stabilizer_slice A (inputFamily k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ stabilizerSlice A (inputFamily k) :=
    fun k => (tangent_realization_stabilizer_slice A (inputFamily k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [smul_box_sum, (dist_sq_and_box_sum_of_mutually_indep A hX (fun k => ha k) hrf).2, (dist_sq_and_box_sum_of_mutually_indep A hX (fun k => hb k) hrf).2,
    (dist_sq_and_box_sum_of_mutually_indep A hX haf hbf).2]

theorem box_sum_box_add_two_smul (hX : mutuallyIndep inputFamily) (s f : κ → A.M.F) (hs : ∀ k, Invariant2 (inputFamily k) (s k) ∧ (s k).mean2 = 0)
    (hf : ∀ k, Invariant2 (inputFamily k) (f k) ∧ (f k).mean2 = 0) (r : ℝ≥0) :
    coneSum Finset.univ s ⊞₂ (2 * r) • coneSum Finset.univ f = coneSum Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ stabilizerSlice A (inputFamily k) :=
    fun k => (tangent_realization_stabilizer_slice A (inputFamily k)).smul (2 * r) (f k) (hf k)
  rw [smul_box_sum, (dist_sq_and_box_sum_of_mutually_indep A hX (fun k => hs k) h2f).2]

theorem dist_finset_box_sum_sq_eq_sum_of_indep (hX : mutuallyIndep inputFamily) (x x' : κ → A.M.F) (hx : ∀ k, Invariant2 (inputFamily k) (x k) ∧ (x k).mean2 = 0)
    (hx' : ∀ k, Invariant2 (inputFamily k) (x' k) ∧ (x' k).mean2 = 0) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (dist_sq_and_box_sum_of_mutually_indep A hX (fun k => hx k) (fun k => hx' k)).1

theorem finset_box_sum_partition_eq_joint {Δ : κ → Type} {V : ∀ k, SampleDomain → Δ k} (hV : mutuallyIndep V) (hL : ∀ k, Loc (V k)) :
    coneSum Finset.univ (fun k => partitionValue A.toEquivariantModel (V k)) = partitionValue A.toEquivariantModel (fun ω k => V k ω) := by
  rw [← mix_rows_one_eq_partition_element A.toEquivariantModel hV hL]
  simp [mixRows]

end ZeroEstimates
