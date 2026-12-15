/- Reading edition
Builds a linearly independent family step by step where each vector satisfies a property
relative to the span of earlier vectors, then completes it to a basis.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.F.FlagFiltrationReductionChain

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace exists_adapted_basis3

theorem exists_linearIndependent_adapted {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (p : Submodule K W → W → Prop) (hp : ∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) :
    ∀ k, k ≤ finrank K W → ∃ f : Fin k → W, LinearIndependent K f ∧
      ∀ i, p (.span K (f '' {j | j < i})) (f i) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨f, hf, hfp⟩ := ih (Nat.le_of_succ_le hk)
    have hSpanNeTop : Submodule.span K (Set.range f) ≠ ⊤ := by
      intro h
      have h2 := finrank_span_eq_card hf
      rw [h, finrank_top, Fintype.card_fin] at h2
      omega
    obtain ⟨w, hw, hwPair⟩ := hp _ hSpanNeTop
    refine ⟨Fin.snoc f w, linearIndependent_finSnoc.2 ⟨hf, hw⟩, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hs : (Fin.snoc f w : Fin (k + 1) → W) '' {j | j < Fin.last k} = Set.range f := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt hj)
          exact ⟨j', by simp⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp⟩
      rw [hs]
      simpa using hwPair
    · have hs : (Fin.snoc f w : Fin (k + 1) → W) '' {j | j < i.castSucc} = f '' {j | j < i} := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hjl : j ≠ Fin.last k := ne_of_lt (lt_trans hj (Fin.castSucc_lt_last i))
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hjl
          exact ⟨j', Fin.castSucc_lt_castSucc_iff.1 hj, by simp⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by simp⟩
      rw [hs]
      simpa using hfp i

end exists_adapted_basis3

theorem exists_adapted_basis3 : GradedFlagStatement := by
  intro K W _ _ _ _ p hp ρ hρ
  obtain ⟨f, hf, hfp⟩ := exists_adapted_basis3.exists_linearIndependent_adapted p hp ρ hρ.ge
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' f hf (by simpa using hρ.symm), fun i => ?_⟩
  simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hfp i

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
