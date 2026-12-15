/- Reading edition
States the homogenization and bounded dehomogenization propositions for integer
polynomials, specifying degree, coefficient and variable control together with compatible
evaluations and partial derivatives.
-/

module
public import P.AbelianHeights.H.HeightBoundStatementCatalog

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.liftRelativeHeightBound
open MvPolynomial ArithmeticCore.V.Vojta

def BoundedHomogenizationExists : Prop := ∀ (κ ι : Type) [DecidableEq ι] (φ : κ → ι) (a : ι), Function.Injective φ →
  (∀ k, φ k ≠ a) → ∀ (g : ℕ) (P : MvPolynomial κ ℤ), Bounded2 g P → ∃ Q : MvPolynomial ι ℤ,
    (∃ k, Q.IsHomogeneous k) ∧ Q.totalDegree ≤ g ∧ (∀ m, (Q.coeff m).natAbs ≤ 2 ^ g) ∧
    (∀ j ∈ Q.vars, j = a ∨ j ∈ Set.range φ) ∧
    ∀ (A : Type) [CommRing A] (z : ι → A), z a = 1 → aeval z Q = aeval (z ∘ φ) P ∧
      ∀ k, aeval z (pderiv (φ k) Q) = aeval (z ∘ φ) (pderiv k P)

def BoundedDehomogenization : Prop := ∀ (κ : Type) [Fintype κ] (n k : ℕ) (H : MvPolynomial (Option κ) ℤ), H ≠ 0 →
  H.IsHomogeneous k → H.totalDegree ≤ n → (∀ m, (H.coeff m).natAbs ≤ n) → ∃ H' : MvPolynomial κ ℤ, H' ≠ 0 ∧
    Bounded2 ((n + 1) ^ (Fintype.card κ + 2)) H' ∧
      ∀ (A : Type) [CommRing A] (z : κ → A), aeval (fun o => o.elim 1 z) H = aeval z H'

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.liftRelativeHeightBound
