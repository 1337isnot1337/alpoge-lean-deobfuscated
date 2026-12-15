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
    intro v hWitness
    have hAction4 : ∀ i, g.1.mulVec v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := fun i => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : g.1.mulVec v = v
    · exact Or.inl ⟨by rw [← hAction4, h], by rw [← hAction4, h]⟩
    · have h' := hcon v hWitness h
      exact Or.inr ⟨by rw [← hAction4, h', Pi.neg_apply], by rw [← hAction4, h', Pi.neg_apply]⟩
  have hK6 := key ![1, 0] (fun h => by simpa using congrFun h 0)
  have k1_2 := key ![0, 1] (fun h => by simpa using congrFun h 1)
  have k2 := key ![1, 1] (fun h => by simpa using congrFun h 0)
  simp at hK6 k1_2 k2
  have hc : g.1 1 0 = 0 := by rcases hK6 with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hb : g.1 0 1 = 0 := by rcases k1_2 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [hb, hc, add_zero, zero_add] at k2
  rcases k2 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine h1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine h2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end ArithmeticResults
