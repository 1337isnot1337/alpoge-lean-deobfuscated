/- Reading edition
Defines `linearFormAndConstants` and `specializedPoint`. States
`BoundedGenericRelation`, `GenericDerivativeExtraction`,
`MinimalFactorExtraction`, and `GenericRelationFromElimination` as
propositions. It proves none of them. The namespace name `WittBounds` does
not match the contents. No Witt vector object, condition, or estimate
appears in this module.
-/

import P.ExplicitBounds.E.EffectivePointModelRequirements
import P.ExplicitBounds.P.ProjectiveGrowthStepDefinitions

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittBounds
open ArithmeticCore MvPolynomial ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels
open Fintype (card)

def linearFormAndConstants {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def specializedPoint {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def BoundedGenericRelation : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, Bounded2 g (ρ i)) → IsRegularSystemAt (Finset.univ.map e)
      (fun i => DifferentialSpecialization.RationalExtensions.subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, Bounded2 (G g) P ∧ DifferentialSpecialization.RationalExtensions.subst
        c P ≠ 0 ∧
      aeval (linearFormAndConstants x (x ∘ e)) (DifferentialSpecialization.RationalExtensions.subst c P) = 0

def GenericDerivativeExtraction : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (linearFormAndConstants x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (specializedPoint μ x t) V = 0 ∧
    aeval (specializedPoint μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (specializedPoint μ x t) (pderiv (.inr none) V) =
        -aeval (specializedPoint μ x t) (pderiv (.inl l) V)

def MinimalFactorExtraction : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
    MvPolynomial (Option (Fin s)) F, V ∣ W ∧ (∃ α, V.coeff α = 1) ∧
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def GenericRelationFromElimination : Prop := ∀ a G, AdmissibleGrowth a G → RegularSystemElimination a G → BoundedGenericRelation a G^[2]

end ArithBounds.ProjectiveEstimates.WittBounds
