/- Reading edition
States propositions for Noether normalization, a polynomial dependence degree bound, an
effective Nullstellensatz with explicit degree, and uniform certificates for solvability
of integer polynomial systems.
-/

module
public import P.AdditionalResults.B.BoundedIntegerPolynomialDefinitions

@[expose] public section

noncomputable section
namespace EffectiveAlgebra.Nullstellensatz2
open MvPolynomial EffectiveAlgebra.Vojta
open Fintype (card)

def certificateDegreeBound2 (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def uniformCertificateBound (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def NoetherNormalization2 : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def DependenceBound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def EffectiveWeakNullstellensatz : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ certificateDegreeBound2 (card ι) g) ∧ ∑ i, h i * f i = 1

def HasCommonZeroAt {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def UniformCertificate : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, Bounded2 g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), Bounded2 (uniformCertificateBound M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, Bounded2 (uniformCertificateBound M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (HasCommonZeroAt Y c' ↔ HasCommonZeroAt Y c)

def NullstellensatzOfNormalizationAndDependence : Prop := NoetherNormalization2 → DependenceBound → EffectiveWeakNullstellensatz

def UniformCertificateOfNullstellensatz : Prop := EffectiveWeakNullstellensatz → UniformCertificate

end EffectiveAlgebra.Nullstellensatz2
