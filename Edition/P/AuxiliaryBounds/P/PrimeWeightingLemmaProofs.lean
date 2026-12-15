/- Reading edition
Proves the basic facts about prime weightings, namely total mass one over supersets, the
trivial exception bound, conjunction rules, and weighted averages bounded by a pointwise
bound.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace PrimeWeightingLemmas
variable (ω : PrimeWeights2)

theorem sum_weights_eq_one_of_subset {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  rw [← Finset.sum_subset h (fun P _ hP => ω.supp P hP)]
  exact ω.weightSum3

theorem ForMostGoodPrimes.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.ForMostGoodPrimes ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.ForMostGoodPrimes ε' Q' := by
  unfold PrimeWeights2.ForMostGoodPrimes at h ⊢
  rw [Finset.sum_filter] at h ⊢
  refine le_trans (Finset.sum_le_sum fun P hP => ?_) (h.trans hε)
  have h0 := ω.nonneg P
  have h1 := hQ P hP
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem forMostGoodPrimes_zero_of_forall {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.ForMostGoodPrimes 0 Q := by
  unfold PrimeWeights2.ForMostGoodPrimes
  rw [Finset.sum_filter]
  refine (Finset.sum_eq_zero fun P hP => ?_).le
  simp [h P hP]

theorem ForMostGoodPrimes.conj2 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.ForMostGoodPrimes ε Q) (h' : ω.ForMostGoodPrimes ε' Q') :
    ω.ForMostGoodPrimes (ε + ε') fun P => Q P ∧ Q' P := by
  unfold PrimeWeights2.ForMostGoodPrimes at h h' ⊢
  rw [Finset.sum_filter] at h h' ⊢
  have hs := add_le_add h h'
  rw [← Finset.sum_add_distrib] at hs
  refine le_trans (Finset.sum_le_sum fun P _ => ?_) hs
  have h0 := ω.nonneg P
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem forMostGoodPrimes_finset_conj {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.ForMostGoodPrimes (ε i) (Q i)) : ω.ForMostGoodPrimes (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact forMostGoodPrimes_zero_of_forall ω fun P _ i hi => by simp at hi
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    refine ForMostGoodPrimes.mono ω (ForMostGoodPrimes.conj2 ω (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl fun P _ hP i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hP.1
    · exact hP.2 i hi'

theorem weighted_sum_le_of_bound {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  calc ∑ P ∈ ω.S, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * B :=
        Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h P hP) (ω.nonneg P)
    _ = B := by rw [← Finset.sum_mul, ω.weightSum3, one_mul]

end PrimeWeightingLemmas
end ZeroEstimates
