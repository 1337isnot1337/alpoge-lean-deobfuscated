/- Reading edition
Combines support, threshold, atom count, and rule join estimates to bound each rule
piece’s finite index by weighted relative values plus 10wε.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem rel_eq_zero_of_le2 {𝔏 : Type} [Lattice 𝔏] [ValuedLattice 𝔏] {a b : 𝔏} (hab : a ≤ b) : ValuedLattice.rel a b = 0 := by
  simp [ValuedLattice.rel, inf_eq_left.mpr hab]

theorem derive_rule_piece_finite_index_bound : deriveRulePieceFiniteIndexBound := by
  unfold deriveRulePieceFiniteIndexBound rulePieceFiniteIndexBound
  intro hWindowEst hConstraint2 hWithin2 _ hAtomBound2 hRS hW hInfBounds T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set thetaEval := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hFactors2⟩ := hRS T hH.wf r hr
  obtain ⟨hWithinBounds, hAtomBound⟩ := hFactors2 f hf
  have hAtomCountLe : atomCount f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hPWithin := hWithin2 T s m hH f.P hWithinBounds
  have hAtomWithin := hWithin2 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hAtomBound, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have hAtomCount2 : atomCount (up T s false f.P) + atomCount (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := hAtomBound2 T s m hH false f.P
    have h2 := hAtomBound2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : atomCount (LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ)) : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * atomCount f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hAtomCountLe.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * atomCount f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.finiteIndex_triangle r hr f hf S (P ⊓ O) K
  have e2 := L.rel_bound r hr f hf (P ⊓ O) K
  have hInfLeK : P ⊓ O ≤ K := (hInfBounds T s L.val r).2 f hf
  rw [rel_eq_zero_of_le2 hInfLeK, mul_zero] at e2
  have e3 := L.inf_bound r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have hAuxOEstimate := L.finiteIndex_triangle r hr f hf S thetaEval O
  have hPEstimate := L.rel_bound r hr f hf S P
  have hSix2 := L.rel_bound r hr f hf S thetaEval
  have hSeven := hConstraint2 T s m dp w ε L hH hε hw r hr f hf
  have hProduct4 := hWindowEst T s m dp w ε L hε none _ _ hPWithin hAtomWithin hAtomCount2
  change L.finiteIndex r f S (P ⊓ O) ≤ L.finiteIndex r f S P + L.finiteIndex r f S O + L.io P O at e3
  change L.io P O ≤ 3 * w * ε at hProduct4
  change L.finiteIndex r f S K ≤ c * (ValuedLattice.rel S P + ValuedLattice.rel S thetaEval) + 10 * w * ε
  rw [mul_add]
  linarith

end ArithmeticCore.E.LiftedConstraints
