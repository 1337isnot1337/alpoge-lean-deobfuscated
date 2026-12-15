/- Reading edition
Defines a cost combining scaled total weights and truncated integral differences of
profiles, and bundles the numerical and structural hypotheses needed for a quantitative
transfer argument over Galois automorphisms.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.AuxiliaryBounds.S.ShearGramLowerBoundBudget

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def transferCost2 {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (component2 : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) (t : ℝ) : ℝ :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, totalWeight5 n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, totalWeight5 n (b (some γ, τ'))

open Classical in
structure TransferHypotheses (w : Setup2 L) (ω : PrimeWeights2) (n : ℕ) (T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L)
    (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k) : Prop where
  hT : 100 ≤ T
  hn : ∀ P ∈ ω.S, n * Real.log P ≤ T
  hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T
  hb : ∀ i, IsDecreasingProfile n (b i)
  hScaleLarge : 100 ≤ scale12
  hLowerBound17 : ∀ i m μ, (b i m μ : ℝ) ≤ scale12
  he₁ : e₁ ≤ scale12
  hScaledSqLeR : scale12 ^ 2 * T ^ 2 + 1 ≤ R
  hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < supportUpper
  hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ)
  hint : ∀ m μ, b (some (.inr j), component2) m μ ≤ b (none, component2) m μ ∧
    b (none, component2) (m + 1) μ ≤ b (some (.inr j), component2) m μ
  hk : 3 ≤ k
  hEval13 : ∀ m μ, (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≠ 0 → μ ≤ scale12 ∧
    2 * μ / k ≤ (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ∧
    (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≤ μ
  heq : ∀ τ', τ' ≠ component2 → b (none, τ') = b (some (.inr j), τ')
  hV : ∀ α, Loc (V α)
  hω : w.Support2 ω
  hHeightLeT : w.supportedSet ≤ T
  hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n τ E V
  hτ : 0 ≤ τ
  hTauLeErr : τ ≤ gatherBound
  hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * gatherBound ≤ 1 / 2
  hc : Function.Injective cN
  hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  hLogBound28 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2
  hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.isFiniteBasic (D.z v)
  hD : ∀ v, w.negativeDegreeIntegral (D.z v) ≤ B
  hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
    w.conjugatesNearResidues P n τ E V →
    dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b
      (rowShear2 E (none, component2) (some (.inr j), component2) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end ZeroEstimates.Field.Quantitative2
