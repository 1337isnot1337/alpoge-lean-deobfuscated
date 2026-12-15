/- Reading edition
States a logarithmic height bound for values of weighted homogeneous integer relations at
a root of unity and numbers, and a kernel statement forcing a symmetric matrix to vanish.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module

def RelationHeightBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [Fintype κ]
  (s m : ℕ) (ζ : K) (x : ι → K) (R : κ → MvPolynomial (Option ι) ℤ), 0 < m → ζ ^ m = 1 →
  (∀ q, Bounded2 s (R q) ∧ (R q).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) →
  logHeight (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) ≤ 3 * logHeight x + s * finrank ℚ K

def ThetaTangentNondegeneracy : Prop := ∀ (g M s : ℕ) (R : ThetaCharacteristic g M → EvenChar g M →
    EvenChar g M → ThetaCharacteristic g M → MvPolynomial (Option (ThetaCharacteristic g M)) ℤ),
  IsGradientRelationFamily s R → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ E₀ : Fin g → EvenChar g M,
  gradientThetaDet M τ (Subtype.val ∘ E₀) ≠ 0 → ∀ (a : ThetaCharacteristic g M) (κ μ : ℂ)
  (B : Matrix (Fin g) (Fin g) ℂ), κ * thetaConstant M τ a ≠ 0 → B.IsSymm →
  (∀ e e', ∑ c, aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) fun b =>
      κ * thetaConstant M τ b) (R a e e' c) *
    (μ * (κ * thetaConstant M τ c) + ∑ j, ∑ k, B j k * weightedThetaSeries2 {j, k} M τ 0 c) = 0) → B = 0

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction
