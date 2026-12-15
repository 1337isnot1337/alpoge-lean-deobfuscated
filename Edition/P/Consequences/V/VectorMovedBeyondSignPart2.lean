/- Reading edition
Proves that an element of SL2 over a prime field distinct from both signed identities
sends some nonzero vector to neither signed copy of itself.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem exists_vector_moved_up_to_sign {p : ℕ} [Fact p.Prime] (g : SL(2, ZMod p)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ g.1.mulVec a ≠ a ∧ g.1.mulVec a ≠ -a := by
  by_contra! hcon
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = v 1) ∨
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = -v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = -v 1) := by
    intro v hvNe
    have hMulVecEq : ∀ i, g.1.mulVec v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := fun i => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : g.1.mulVec v = v
    · exact Or.inl ⟨by rw [← hMulVecEq, h], by rw [← hMulVecEq, h]⟩
    · have h' := hcon v hvNe h
      exact Or.inr ⟨by rw [← hMulVecEq, h', Pi.neg_apply], by rw [← hMulVecEq, h', Pi.neg_apply]⟩
  have hFirstBasis := key ![1, 0] (fun h => by simpa using congrFun h 0)
  have hSecondBasis := key ![0, 1] (fun h => by simpa using congrFun h 1)
  have hBasisSum := key ![1, 1] (fun h => by simpa using congrFun h 0)
  simp at hFirstBasis hSecondBasis hBasisSum
  have hc : g.1 1 0 = 0 := by rcases hFirstBasis with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hb : g.1 0 1 = 0 := by rcases hSecondBasis with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [hb, hc, add_zero, zero_add] at hBasisSum
  rcases hBasisSum with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine h1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine h2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end ArithmeticResults
