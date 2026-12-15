/- Reading edition
Defines a bidegree on theta constants and theta functions, states a polynomial dimension
bound for bihomogeneous spaces of independent theta polynomials, and its implication
toward algebraic dependence.
-/

module
public import P.AbelianHeights.T.ThetaWronskianAndImageClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

def thetaBidegree (g M : ℕ) : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def thetaConstantAndSeries (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  Sum.elim (thetaConstantVector M τ) fun c => thetaSeries M τ z c

def bigradedThetaDimensionBound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (thetaBidegree g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} × (Fin g → ℂ) =>
          aeval (thetaConstantAndSeries M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def algebraicDependenceFromDimension : Prop :=
  bigradedThetaDimensionBound → ThetaImageAlgebraicDependence

end ArithmeticCore.AbelianHeights2
