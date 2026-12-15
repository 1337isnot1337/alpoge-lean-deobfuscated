/- Reading edition
States the propositions for the specialized kernel bound, covering derivation point
formulas, minor selection valuation bounds, finite field valuations, weighted value bounds
and nonzero minors.
-/

module
public import P.AbelianHeights.A.ArchimedeanBoundInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SpecializedKernelBound

open MvPolynomial ArithmeticCore.V.Vojta Matrix

def JetsHolomorphic : Prop := pDerivationChainRule → ∀ (𝒞 : Cone) (g r k : ℕ) (𝓗 : ConePolynomialData 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g)
  (ι K τ : Type) [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : TangentSpecialization2 𝓗 σ w τ)
  (p : ℕ) [Fact p.Prime], ∃ ξ : 𝒞.θ → MvPolynomial ι ℤ, ∀ (S : Type) [CommRing S] (x : ι → S)
  (δ : MvPolynomial ι ℤ → S), (p : S) = 0 → Specialises2 w x → IsConeDerivation p (Specialization12.differenceChartEquations w) x δ → ∀ c,
    δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p

def MinorSelectionBound : Prop := ∀ (S : Type) [Field S] (O : ValuationSubring S) (r k g : ℕ) (σ : Fin r ⊕ Fin k ≃ Fin g)
  (ν A : Fin r → Fin g → S) (h : Fin g → Fin g → S) (β : S), (∀ i e, O.valuation (A i ⬝ᵥ h e) ≤ O.valuation β) →
  ∃ E₂ : Fin k → Fin g, O.valuation ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν i').det) ≤
    O.valuation (β ^ r * (Matrix.of fun i j => Sum.elim ν (h ∘ E₂) i (σ j)).det)

def FiniteFieldValuationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S]
  (O : ValuationSubring S) (t : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p), O.valuation (algebraMap _ S t) ≤ 1

def WeightedValueBound : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : ConePolynomialData 𝒞 g) (b p : ℕ) [Fact p.Prime]
  (P : 𝓗.LinearRelationSystem (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)),
  (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.lossWeight (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.lossWeight (p * 𝒞.k₁ + b)) →
  ∀ (S : Type) [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] (O : ValuationSubring S) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (ξ : 𝒞.θ → S) (a : 𝒞.θ), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    (∀ l f e, ∑ c, aeval x (P.lin l f e c) * x (.inl c) ^ p = 0) → isIntegralWittPoint p O (x ∘ .inl) ξ a →
    ∀ l f e, O.valuation (P.value2 x ξ l f e) ≤ O.valuation (x (.inl a) ^ (p * (𝒞.k₁ + 1) + b))

def SimultaneousNonzeroLinearCombination : Prop := ∀ (K ι : Type) [Field K] [Infinite K] (d : ℕ) (m : Fin d → MvPolynomial ι K)
  (z : Fin d → ι → K), (∀ j, eval (z j) (m j) ≠ 0) → ∃ c : Fin d → K, ∀ j, eval (z j) (∑ j', C (c j') * m j') ≠ 0

def LinIndepNonzeroMinor : Prop := ∀ (K L : Type) [Field K] (r : ℕ) (v : Fin r → L → K), LinearIndependent K v →
  ∃ col : Fin r → L, (Matrix.of fun i i' => v i (col i')).det ≠ 0

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SpecializedKernelBound
