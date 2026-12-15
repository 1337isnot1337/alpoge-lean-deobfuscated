/- Reading edition
Defines hypotheses on level-group invariance of theta ideals, Galois-fixed complex numbers
lying in a number field, Galois-stable ideal descent and eventual theta nonvanishing,
linking them into a definability assembly.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField

def eventualThetaIdealInvariance : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      IsProjectiveThetaStabilizer M γ → sourceSiegel τ →
        thetaRelationIdeal ℂ (RingHom.id ℂ) (siegelAction γ τ) M = thetaRelationIdeal ℂ (RingHom.id ℂ) τ M

def galoisFixedInRange : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def galoisStableIdealDescends : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def idealDescentOfFixedField : Prop :=
  galoisFixedInRange → galoisStableIdealDescends

def eventualThetaNonvanishing : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → thetaConstant M τ ≠ 0

def thetaNonvanishingOfInput : Prop :=
  ThetaClassNonvanishing → eventualThetaNonvanishing

def thetaFieldDefinitionAssembly : Prop :=
  eventualThetaNonvanishing →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ComplexAutThetaTransformation g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → thetaProjectiveDeterminesOrbit g M) →
    eventualThetaIdealInvariance → galoisStableIdealDescends → ThetaIdealBaseChangeEventually

end ArithmeticCore.AbelianHeights2
