/- Reading edition
Defines the statement that, for a suitable period matrix with nonvanishing differentiable
theta values and dense torsion, complex theta relations lie in the extension of the
algebraic relation ideal.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual.NumberFieldModelExists

def ThetaRelationsAlgebraicGeneration : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < g → 0 < M →
  IsAlgebraicPeriod τ → (∀ z, thetaSeries M τ z ≠ 0) → DenseRange (remaining_condition τ) →
  (∀ c, Differentiable ℂ fun z => thetaSeries M τ z c) →
  thetaRelationIdeal ℂ (RingHom.id ℂ) τ M ≤
    Ideal.map (MvPolynomial.map (algebraMap AlgebraicNumbers3 ℂ)) (thetaRelationIdeal AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 ℂ) τ M)

end ArithmeticCore.AbelianHeights2.Dual.NumberFieldModelExists
