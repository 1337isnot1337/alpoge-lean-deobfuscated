/- Reading edition
States three inputs, namely discriminant-scaled expressions of integral elements with
monic bounded relations, a criterion for an adjoined algebra to be integrally closed, and
weighted homogeneity plus size bounds for discriminants.
-/

module

public import P.AbelianHeights.C.ConeModelInterfaceStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists

open MvPolynomial ArithmeticCore.V.Vojta Fintype ArithmeticCore.Specialization12

def DiscriminantIntegralBasis : Prop := ∀ G, Good G → ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G → ∀ (E : IndependentParameterField) (s : ℕ)
  (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (κ : Type) [Fintype κ] (x : κ → E.K),
  card E.τ ≤ s → card κ ≤ s → F.Monic → UnivariateCoefficientBound s F →
  (∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) →
  (∀ l, x l ∈ gen (fun o : Option E.τ => o.elim Y E.y) ∧
    IsIntegral (rationalAdjoin fun o : Option E.τ => o.elim Y E.y) (x l) ∧ AlgOfSize2 s E.y (x l)) →
  ∃ (N : ℕ) (P W : κ → Polynomial (MvPolynomial E.τ ℤ)), 0 < N ∧ N ≤ G^[40] s ∧
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 ∧
    ∀ l, UnivariateCoefficientBound (G^[40] s) (P l) ∧ UnivariateCoefficientBound (G^[40] s) (W l) ∧ (W l).Monic ∧
      (P l).eval₂ (aeval E.y).toRingHom Y =
        (N : E.K) * aeval E.y (F.resultant F.derivative F.natDegree (F.natDegree - 1)) * x l ∧
      (W l).eval₂ (aeval E.y).toRingHom ((N : E.K) * x l) = 0

def AdjoinIntegrallyClosedCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (ι μ : Type) (w : ι → K) (v : μ → K),
  (∀ l, w l ∈ rationalAdjoin v) → (∀ k, v k ∈ gen w ∧ IsIntegral (rationalAdjoin w) (v k)) →
  (∀ x ∈ gen w, IsIntegral (rationalAdjoin w) x → x ∈ rationalAdjoin v) → IsIntegrallyClosed (rationalAdjoin v)

def DiscriminantHomogeneousBound : Prop := ∀ (σ : Type) (s wt : ℕ) (F : Polynomial (MvPolynomial σ ℤ)), F.Monic →
  UnivariateCoefficientBound s F → (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) →
  (F.resultant F.derivative F.natDegree (F.natDegree - 1)).IsHomogeneous (F.natDegree * (F.natDegree - 1) * wt) ∧
    Bounded2 (8 * s ^ 2) (F.resultant F.derivative F.natDegree (F.natDegree - 1))

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists
