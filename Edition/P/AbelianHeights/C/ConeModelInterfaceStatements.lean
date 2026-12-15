/- Reading edition
Defines cone coordinates as linear forms evaluated at the transcendental and parameter
values, and states interfaces for integrally closed presentations, homogeneous common
denominators, and clearing a triple product of values.
-/

module

public import P.AbelianHeights.C.ConesModelsAndCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone

open MvPolynomial ArithmeticCore.V.Vojta Fintype ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

section
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

def coneCoordinates (C : primalityImpliesLift.Cone s ρ w θ u T n) : Fin (n + 2) → L := forms2 C.ℓ ρ θ u (transcendentalExtension T w)

def evaluationHom2 (C : primalityImpliesLift.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) : L :=
  P.eval₂ (aeval (coneCoordinates C)).toRingHom C.y

end

def ConeValueMonomial : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ n : ℕ) (ι α β : Type)
  [Fintype α] [Fintype β] (w : ι → K) (θ : α → ι) (u : β → ι) (T : L), Transcendental K T →
    ∀ C : primalityImpliesLift.Cone s ρ w θ u T n, ∃ c : K, C.y = algebraMap K L c * T ^ C.wt

def IntegralPresentationExists : Prop := ConeValueMonomial → ∀ G, Good G → ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G → ∀ (E : IndependentParameterField) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.StructuralData s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : primalityImpliesLift.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ) (N : ℕ)
    (polys4 eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (base : Fin (n + 2) → Fin N)
    (product : β × α × α → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ),
    (Bounded2 (G^[2000] s) D ∧ N ≤ G^[2000] s ∧
      (∀ k, UnivariateCoefficientBound (G^[2000] s) (polys4 k) ∧ UnivariateCoefficientBound (G^[2000] s) (eqn k)) ∧
      (∀ i, Bounded2 (G^[2000] s) (rel i)) ∧ ∀ i, G^[2000] s ≤ i → rel i = 0) ∧
    D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ Polynomial.C D ∈ Ideal.span {C.F, C.F.derivative} ∧
    (∀ k, (eqn k).Monic) ∧
    (∀ j, evaluationHom2 C (polys4 (base j)) = aeval (coneCoordinates C) D * coneCoordinates C j) ∧
    (∀ q, evaluationHom2 C (polys4 (product q)) = aeval (coneCoordinates C) D * ((C.lead : L) * weightedTripleMonomial ρ θ u (transcendentalExtension X w) q)) ∧
    (∀ k, (eqn k).eval₂ (aeval (coneCoordinates C)).toRingHom (evaluationHom2 C (polys4 k) / aeval (coneCoordinates C) D) = 0) ∧
    RingHom.ker (aeval (R := ℚ) fun k => evaluationHom2 C (polys4 k) / aeval (coneCoordinates C) D) =
      Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∧
    IsIntegrallyClosed (Specialization12.rationalAdjoin fun k => evaluationHom2 C (polys4 k) / aeval (coneCoordinates C) D)

def ConeNumeratorRepresentation : Prop := ConeValueMonomial → ∀ G, Good G → ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G → ∀ (E : IndependentParameterField) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.StructuralData s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : primalityImpliesLift.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded2 (G^[2000] s) D ∧ (∀ o, UnivariateCoefficientBound (G^[2000] s) (num o)) ∧ D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) ∧
    ∀ o, evaluationHom2 C (num o) = aeval (coneCoordinates C) D * transcendentalExtension X w o

def TripleProductClearing : Prop := ConeValueMonomial → ∀ G, Good G → ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G → ∀ (E : IndependentParameterField) (s g ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.StructuralData s w → card α + card β + ρ ≤ s → s ≤ g → Transcendental E.K X →
  ∀ (C : primalityImpliesLift.Cone s ρ w θ u X n) (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded2 g D → (∀ o, UnivariateCoefficientBound g (num o)) → D ≠ 0 → D.IsHomogeneous D.totalDegree →
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) →
    (∀ o, evaluationHom2 C (num o) = aeval (coneCoordinates C) D * transcendentalExtension X w o) →
    ∀ a b : ι, w a ≠ 0 → w b ≠ 0 → ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ)
      (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded2 (G^[2000] g) D' ∧ UnivariateCoefficientBound (G^[2000] g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      evaluationHom2 C p * (transcendentalExtension X w none * transcendentalExtension X w (some a) * transcendentalExtension X w (some b)) = aeval (coneCoordinates C) D'

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone
