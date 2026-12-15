/- Reading edition
States transported core hypotheses on Frobenius places, uniform auxiliary generators, a
refinement of Cartan double coset decompositions over discrete valuation rings, and
polynomial deformations of integral elements toward the torus.
-/

import P.PureShimura.A.ArithmeticSourceHypotheses
import P.PureShimura.C.ChevalleyGroupStructureStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicFrobeniusLift
open Matrix Complex Datum2 NumberField
open Transfer4 (RulePiece boundedIntegralGeneratorData coordWeight WeightedLieData)
open SourceHypotheses (Good shareChannel Condition weightedSimplex)

def tailComplementSum {p : ℕ} (v : RulePiece p) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖
def CoordinateDenominatorBound : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : RulePiece p, tailComplementSum v ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε
def uniformAuxiliaryPrimeGenerators (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : RulePiece p) y γ, tailComplementSum v → Condition D r₀ y → sameValueAt r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Good (S.C D) v y →
    (S.C D).GaloisCompatibleData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ boundedIntegralGeneratorData p (p ^ c') γ w δ
def BoundedSplitDataTransport (S : Scheme2) : Prop := UniformDedekindZetaZeroFreeRegion → ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : Vec2 D.n ℤ) (B : ℕ), Condition D r₀ y → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → D.IsAdmissibleExtension U y → D.PrimePowerOrbitLocalSpec U B →
  (∀ i, |t i| ≤ B) → matrixCentralizer t ∈ U → (∀ a ∈ U, ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : RulePiece p) γ, tailComplementSum v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisCompatibleData v.σ y y γ → sameValueAt r₀ (γ r₀) 1 → weightedSimplex r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        Transfer4.Sub p E U t y x γ w 𝔱
theorem uniform_generators_of_core_statement {S : Scheme2} (h : SourceHypotheses.uniformAuxiliaryPrimeGenerators S) : uniformAuxiliaryPrimeGenerators S := fun D s r₀ _ hr =>
  let ⟨c, c', ζ, a, b, f⟩ := h D s r₀ hr
  ⟨c, c', ζ, a, b, fun p v y γ _ => f p v y γ⟩

variable {n l : ℕ} (H : WeightedLieData n l) (Λ : FiniteGrowthAlgebra.AuxVar2 l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def InDoubleCoset (μ : Fin l → ℤ) (b : SquareMatrix n R) : Prop := ∃ k ∈ FiniteGrowthAlgebra.G H Λ A, ∃ k' ∈ FiniteGrowthAlgebra.G H Λ A, b = k * H.scale2 μ ϖ * k'
def isPrimrecApproximation (ν : Fin l → ℤ) (k : SquareMatrix n R) : Prop := k ∈ FiniteGrowthAlgebra.G H Λ A ∧ H.scale2 (-ν) ϖ * k * H.scale2 ν ϖ ∈ FiniteGrowthAlgebra.G H Λ A
def CartanDoubleCosetRefinement : Prop := FiniteGrowthAlgebra.everyAtom fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, FiniteGrowthAlgebra.IsDVRWithUniformizer O ϖ → FiniteGrowthAlgebra.withinBounds c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → InDoubleCoset H Λ O.toSubring ϖ μ b →
    InDoubleCoset H Λ O.toSubring ϖ μ (H.scale2 (-ν) ϖ * b * H.scale2 ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ FiniteGrowthAlgebra.G H Λ O.toSubring, ∀ u, w * H.scale2 μ u = H.scale2 μ' u * w) ∧ isPrimrecApproximation H Λ O.toSubring ϖ ν k₀ ∧
      isPrimrecApproximation H Λ O.toSubring ϖ (ν + μ') k ∧ isPrimrecApproximation H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.scale2 μ' ϖ * k'
def PolynomialDeformationToTorus : Prop := FiniteGrowthAlgebra.everyAtom fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  FiniteGrowthAlgebra.withinBounds c O.toSubring → ∀ ν k, isPrimrecApproximation H Λ O.toSubring ϖ ν k → ∃ B : SquareMatrix _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ FiniteGrowthAlgebra.T H O.toSubring ∧
    isPrimrecApproximation H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B

end PureShimura2.PadicFrobeniusLift
