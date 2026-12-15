/- Reading edition
Formulates quantitative existence conditions for rational approximants to interval and
band profiles and for combined approximation bounds at related depth scales.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.B.BandApproximantHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def IntervalApproximantExists (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.supportedSet ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : PrimeWeights2) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.SupportedIn (lam ^ c) Y → w.HasVanishingLift ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.RationalApproximantFamily ω β q n (glue2 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def BandApproximantExists (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasWitnessAtScale c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.RationalApproximantFamily sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def InductiveDepthStep (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : Setup2 L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : InfiniteDepthScaling) (g : ExtendedGridPoint) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.HasBalancedWitness c' sc g → w.supportedSet ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (hConstants2 : Fin k → TowerConstants2 g Lp) (iA tA : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (integerShift : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ integerShift ∧ integerShift ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (hConstants2 α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (tA α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < tA α → (hConstants2 α).hConstants2 i = 1) ∧ (∀ α i, tA α ≤ i → (hConstants2 α).hConstants2 i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (hConstants2 α).depthProfile μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * integerShift * quarticKernel (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (hConstants2 α).depthProfile (r α * μ) ≤ (∑ α, r α) * integerShift * quarticKernel (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (hConstants2 α).n ≤ 4 * (∑ α, r α) * integerShift + k * ℓ ^ c ∧
      ∀ (fieldAut hBLe4 : L ≃ₐ[ℚ] L) (commonModulus : ℕ) [NeZero commonModulus] (degreeBound18 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ commonModulus → Real.log commonModulus ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ degreeBound18 (hConstants2 α).n + 1 ∧ degreeBound18 (hConstants2 α).n + 1 ≤ commonModulus ∧
          Real.exp (ℓ ^ c) ≤ degreeBound18 (hConstants2 α).n + 1) →
        ∀ (weightsA : ∀ α, w.VanishingWeights sc₁ fieldAut (degreeBound18 (hConstants2 α).n + 1) (g.bandIndicatorProfile (iA α) (tA α)))
          (JB : ∀ α, w.VanishingWeights sc hBLe4 commonModulus ((hConstants2 α).truncatedDifferenceProfile (iA α))),
          w.CombinedApproxBound weightsA ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (degreeBound18 (hConstants2 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.CombinedApproxBound JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end ZeroEstimates.Field.Quantitative2
