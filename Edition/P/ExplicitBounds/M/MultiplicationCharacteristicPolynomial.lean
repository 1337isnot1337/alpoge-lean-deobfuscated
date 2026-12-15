/- Reading edition
Defines the characteristic polynomial of multiplication by A modulo a monic polynomial g
and proves monicity, the degree formula, and vanishing at specialized values.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {R : Type} [CommRing R]

def mulCharpoly (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem mul_charpoly_monic (g A : R[X][X]) (hg : g.Monic) : (mulCharpoly g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem mul_charpoly_natDegree [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (mulCharpoly g A hg).natDegree = g.natDegree := by
  rw [mulCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem mul_charpoly_eval_eq_zero {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (mulCharpoly g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have hAevalMkZero : aeval (AdjoinRoot.mk g A) (mulCharpoly g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, mulCharpoly, Matrix.aeval_self_charpoly]
  have h := congrArg φ hAevalMkZero
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end ArithBounds.FunctionFieldReduction
