/- Reading edition
Shows that a combination with zero tail equals the sum of its first two entries and bounds
the effect of a uniformly bounded tail.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex)

namespace twoNodeEstimate

section Field
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem combination_eq_box_of_tail_zero {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    fiberInterpInt p c z s = z 0 ⊞₂ z 1 := by
  classical
  have hChooseValueEq : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold fiberInterpInt
  rw [supportFiberLimit_subset_zero (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (hChooseValueEq 0) (hChooseValueEq 1))
    convert supportFiberLimit_pair p _ _ ne
  · intro v hWitness
    rcases Finset.mem_insert.1 hWitness with rfl | hWitness
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 hWitness]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v hWitness hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hWitness
    rw [hChooseValueEq]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end twoNodeEstimate

open twoNodeEstimate in
theorem tail_distance : twoNodeEstimate := by
  intro p _ _ V k z r σ hk hz
  have hc := LevelStepLifting.nodeIndex_cast_injective (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : fiberInterpInt p (negatedNodeIndex _) z' σ = z 0 ⊞₂ z 1 := by
    rw [combination_eq_box_of_tail_zero p hc z' (fun v hWitness => ite_eq_left_iff.2 fun h => absurd hWitness h) σ]
    simp [z']
  rw [← two]
  refine (dist_eval_int_le_sum p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hTailDistLe : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hTailDistLe i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self, zero_add]
  exact sum

end ArithmeticCore.E.PrimeLifting
