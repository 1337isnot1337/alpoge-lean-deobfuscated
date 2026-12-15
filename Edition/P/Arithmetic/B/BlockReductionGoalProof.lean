/- Reading edition
Proves the block reduction goal from a structural hypothesis, using its identity and
structure data and checking that every Boolean vertex of the configuration lies in the
relevant set.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem block_reduction_goal_holds : BlockReductionGoal := by
  intro hS L _ S hSMem conn
  obtain ⟨hd, -, -, hClosedLocus, hInclusion, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.positiveDegreeBranches, β ∈ S.nodeSupport2 := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.positiveDegreeBranches, 0 < S.d β.1 := fun β h => (mem_filter.1 h).2
  have hfe := fun β h => ((hInclusion hSMem β (hn β h)).2 h).2
  have one : ∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) →
      ∃ β ∈ S.positiveDegreeBranches, β.1 ∉ s ∧ (S.proximity2 β).1 ∈ s := by
    rintro s ⟨i, hOneLeI, hAlphaBound⟩ ⟨j, hAevalAlg, hJSurj⟩
    by_contra h
    push Not at h
    have := conn {k | k ∉ s ∧ 0 < S.d k ∨ ∃ β ∈ S.positiveDegreeBranches, β.1 ∉ s ∧ (S.other4 β).1 = k} ⟨j, .inl ⟨hAevalAlg, hJSurj⟩⟩ fun γ hγ => by
      by_cases n : γ ∈ S.nodeSupport2
      · rcases hγ with ⟨a, b⟩ | ⟨β, a, b, c⟩
        · exact .inr ⟨γ, mem_filter.2 ⟨n, b⟩, a, rfl⟩
        · rcases ((hClosedLocus β (hn β a) ((hInclusion hSMem β (hn β a)).2 a).1).2.2.2 γ n).1 c.symm with rfl | rfl <;>
            rw [S.mapEq]
          · exact .inl ⟨b, hp β a⟩
          · exact .inl ⟨h β a b, hp _ (hfe β a)⟩
      · rwa [S.not_mem_branches_iff.1 n]
    rcases this.ge (Set.mem_univ i) with ⟨a, -⟩ | ⟨β, a, -, rfl⟩
    · exact a hOneLeI
    · exact (hp β a).ne' ((hSMem.2 β (hn β a)).2 hAlphaBound)
  have alt : ∀ i, 0 < S.d i → S.d i = ∑ j, S.d j ∨ ∃ β ∈ S.positiveDegreeBranches, β.1 ≠ i ∧ (S.proximity2 β).1 = i := fun i hi =>
    or_iff_not_imp_left.2 fun h => one {i} ⟨i, rfl, hi⟩ (by_contra fun h' => h (sum_eq_single i
      (fun j _ hj => (hSMem.1 j).1.eq_or_lt.elim .symm fun k => (h' ⟨j, hj, k⟩).elim) (by simp)).symm)
  refine ⟨one, fun h i => (hSMem.1 i).1.lt_of_ne fun e => ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have := hd i
    rw [← e, (hSMem.1 i).2 e.symm, NodalConfiguration.val, h] at this
    simp at this
  · obtain ⟨γ, hγ⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨β, hβ⟩ : ∃ β, β ∈ S.positiveDegreeBranches := by_contra fun k => k ⟨_, (hInclusion hSMem γ hγ).1.2 fun e => k ⟨_, e⟩⟩
    exact (alt _ (hp β hβ)).elim (fun e => ⟨β, hβ, .inr e⟩) fun ⟨δ, a, b, c⟩ => ⟨δ, a, .inl (c ▸ b.symm)⟩
  · rw [← sum_subset (subset_univ (S.positiveDegreeBranches.image (·.1))) fun i _ hi => (hSMem.1 i).1.eq_or_lt.elim .symm fun k =>
      (alt i k).elim (fun e => ((h1 i).not_ge (e ▸ h2)).elim) fun ⟨β, a, _, c⟩ =>
        (hi (mem_image.2 ⟨_, hfe β a, c⟩)).elim]
    refine (sum_le_card_nsmul _ _ c fun i _ => (h1 i).le).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) ((hSMem.1 S.pos.some).1.trans (h1 _).le)

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
