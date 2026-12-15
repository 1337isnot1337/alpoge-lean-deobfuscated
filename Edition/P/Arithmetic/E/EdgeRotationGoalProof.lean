/- Reading edition
Proves the edge rotation goal by extracting the identity and structure components from a
structural hypothesis and combining them with the remaining assumed rotation inputs.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem edge_rotation_goal_holds : EdgeRotationGoal := by
  intro hS hA hB hK L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, hIdentity, hStructure, -, -⟩ := hS L S
  obtain ⟨-, -, hAdjointPairs, hKAddTwo, hProjAnnihilate, hWeightedMulLe, hDiffMemSpan, -⟩ := hK L S G e ζ lam D
  have hn := (mem_filter.1 hβ).1
  obtain ⟨hv, hfe⟩ := (hStructure D.validity β hn).2 hβ
  obtain ⟨hKeyEq, hPairingNe, hff, hγ⟩ := hIdentity β hn hv
  have hw := (hγ _ (S.swap_mem_branches_iff.2 hKeyEq)).2 (.inr rfl)
  have hd : S.d (S.other4 β).1 = 0 := (D.validity.2 _ (S.swap_mem_branches_iff.2 hn)).2 (by
    rw [S.mapEq]; exact (mem_filter.1 hβ).2)
  have hPQ : S.other4 β ≠ S.other4 (S.proximity2 β) := fun h => hPairingNe (S.swap_injective2 h).symm
  have e1 := D.edge β hn
  have e2 := D.edge _ hKeyEq
  have hAdjBeta := fun k => hAdjointPairs k β
  have hAdjShift := fun k => hAdjointPairs k (S.proximity2 β)
  have hAdjOfEquiv := fun k => (hAdjointPairs k (S.other4 β)).1
  have kf : ∀ (k : ℕ), ∀ β ∈ S.positiveDegreeBranches, (G.π ^ k) β ∈ S.positiveDegreeBranches ∧ S.proximity2 ((G.π ^ k) β) = (G.π ^ k) (S.proximity2 β) := by
    intro k
    induction k with
    | zero => exact fun β h => ⟨h, rfl⟩
    | succ k ih =>
      intro β h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← (ih β h).2]
      exact ⟨(hKAddTwo _).2.2 (ih β h).1, hProjAnnihilate _ (ih β h).1⟩
  rcases hP : S.other4 β with ⟨w, P⟩
  rcases hQ : S.other4 (S.proximity2 β) with ⟨w', Q⟩
  rw [hP] at e1 hd
  rw [hQ] at e2
  rw [hP, hQ] at hw hPQ
  obtain rfl : w' = w := hw
  have hg := (D.validity.1 w').2 hd
  have hB' := (hB L (S.K w') (S.X w') P Q hg fun h => hPQ (h ▸ rfl)).1
  have inj : ∀ {A B : Place5 L (S.K w')}, (⟨w', A⟩ : S.ComponentPlace) = ⟨w', B⟩ → A = B := fun h => by simpa using h
  refine ⟨fun k φ φ' h h1 h2 => ?_, fun φ h h1 => ?_⟩
  · have h' : (G.π ^ k) (S.proximity2 β) = S.proximity2 β := by rw [← (kf k β hβ).2, h]
    have p1 := (hAdjBeta k).2
    have p2 := (hAdjShift k).2
    have hOneLeCo := hAdjOfEquiv k
    rw [h] at p1
    rw [h'] at p2
    rw [p1, hP] at hOneLeCo
    obtain ⟨ψ, hψ⟩ := hWeightedMulLe k w' hOneLeCo.symm
    rw [hP, hψ.2.2] at p1
    rw [hQ, hψ.2.2] at p2
    have hInjPair := (hB' ψ).1 (inj p1) (inj p2)
    have a1 := e1 k φ ψ h h1 hψ
    have a2 := e2 k φ' ψ h' h2 hψ
    rw [mul_add, pow_add, ← a1, ← a2]
    linear_combination (-(localMultiplier φ β.2 * localMultiplier φ' (S.proximity2 β).2)) * hInjPair
  · have h' : G.π (S.proximity2 β) = β := by rw [← hProjAnnihilate β hβ, h, hff]
    have p1 := (hAdjBeta 1).2
    have p2 := (hAdjShift 1).2
    have hOneLeCo := hAdjOfEquiv 1
    rw [show (G.π ^ 1) β = S.proximity2 β from h] at p1
    rw [show (G.π ^ 1) (S.proximity2 β) = β from h'] at p2
    rw [p1, hP, hQ] at hOneLeCo
    obtain ⟨ψ, hψ⟩ := hWeightedMulLe 1 w' hOneLeCo.symm
    rw [hP, hQ, hψ.2.2] at p1 p2
    have h2 := (hDiffMemSpan 1 w' ψ hψ).2.1 2
    rw [(hB' ψ).2 (inj p1) (inj p2)] at    h2
    have a1 := e1 2 φ 1 (by rw [pow_two,   Equiv.Perm.mul_apply, h, h']) h1 h2
    rw [((hA L _ (S.X w')).1 P).2, mul_one] at a1
    rw [a1, ← h, (D.len β hn).2, two_mul]

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
