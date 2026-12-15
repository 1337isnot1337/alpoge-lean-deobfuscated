/- Reading edition
Defines admissibility conditions on theta Jacobian data, requiring a cyclotomic polynomial
of order 8M², characteristic images for even theta constants, and cancellation modulo
integers.
-/

module
public import P.AbelianHeights.H.HomogeneousFractionsAndThetaConesPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

structure ThetaConeRealization.IsAdmissible7 {g M : ℕ} (T : ThetaConeRealization g M) : Prop where
  hPhiCyclotomic : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  hExistsChart : ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsParityLift σ → selectedThetaProduct M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1
  hCharCancel : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end ArithmeticCore.AbelianHeights2
