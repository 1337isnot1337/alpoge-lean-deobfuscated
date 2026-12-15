/- Reading edition
Defines exponential grid intervals, rectangular weight profiles, decreasing towers, scale
constraints, and conditions for combining approximants with controlled errors at most
primes.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

structure ExtendedGridPoint where
  β : ℝ
  η : ℝ
  K : ℕ
  beta_pos : 0 < β
  eta_pos : 0 < η
  etaLe2 : η ≤ 1 / 50

namespace ExtendedGridPoint

def windowBand (g : ExtendedGridPoint) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end ExtendedGridPoint

structure RectangleRepresentation (g : ExtendedGridPoint) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  mono_le : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace RectangleRepresentation
variable {g : ExtendedGridPoint} (s : RectangleRepresentation g)

def toBoundedStep : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.windowBand i).indicator 1 μ else 0

def smoothedWeight (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.windowBand i).indicator 1 μ

def weightedIndicatorSum (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.windowBand i).indicator 1 μ

def ImportedBelow (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end RectangleRepresentation

structure InfiniteDepthScaling where
  ω : PrimeWeights2
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  bounded2 : ω.SupportedIn lo Y
  one_le_n : 1 ≤ n
  depthBound2 : n * Real.log Y ≤ T
  hundred_le_T : 100 ≤ T
  threshold_le_half : T ≤ G
  tPowInvPos : 0 < e
  power_bound : e ≤ 1 / T
  eps_pos : 0 < τ
  tLe : τ ≤ (e / T) ^ 4
  card_le2 : (G / e) ^ 20 ≤ ω.Λ

def GridSizeBounds (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.InDyadicRange ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

def ScalingGridBounds (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ GridSizeBounds c sc g sc.T

structure TowerConstants2 (g : ExtendedGridPoint) (L : ℕ) where
  hConstants2 : ℕ → ℕ
  anti : Antitone hConstants2
  flat : ∀ i < L, hConstants2 i = hConstants2 0
  zero : ∀ i, g.K ≤ i → hConstants2 i = 0

namespace TowerConstants2
variable {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L)

def n : ℕ := t.hConstants2 0

def tensorPowBinomTerm (i : ℕ) : ℕ := t.hConstants2 i - t.hConstants2 (i + L)

def depthProfile (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.hConstants2 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.hConstants2 i : ℝ) * (g.windowBand i).indicator 1 μ

def truncatedDifferenceProfile (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.tensorPowBinomTerm i then (g.windowBand i).indicator 1 μ else 0

end TowerConstants2

def ExtendedGridPoint.bandIndicatorProfile (g : ExtendedGridPoint) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.windowBand i).indicator 1 μ else 0

namespace Setup2
variable (w : Setup2)

structure VanishingWeights (sc : InfiniteDepthScaling) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.RationalApproximantFamily sc.ω q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  toBoundedStep : IsDecreasingProfile sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * sc.Y ^ sc.n ≤ sc.τ * q
  q_le : Real.log q ≤ sc.T

theorem VanishingWeights.of_le_params {sc sc' : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ) (hMeasurable2 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.VanishingWeights sc' q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, hScCond, h7, hScBound, hScGrowth, hScAux⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ hMeasurable2 ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.toBoundedStep, J.le_one, J.supp, hMeasurable2,
    J.q_le.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
  · have h := J.names X hX
    unfold EncodesPermutation PrimeWeights2.ForMostGoodPrimes at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def combinedApproximant {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (X : ∀ α, SampleDomain → ZMod (q α)) : w.A.M.F :=
  coneSum Finset.univ fun α => (J α).Y (X α)

def CombinedApproxBound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, SampleDomain → ZMod (q α), Uniform2 (fun ω α => X α ω) →
    w.PathApproximation (w.combinedApproximant J X) R D (ε * Real.sqrt (Fintype.card σ))

def IsGoodCombinedPoint (sc : InfiniteDepthScaling) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → ℤ) (x : w.A.M.F) : Prop :=
  x.mean2 = 0 ∧ w.PathApproximation x sc.G sc.G sc.e ∧ sc.ω.ForMostGoodPrimes (1 / 10) fun P =>
    ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) →
      (∀ α, prob (fun ω => E α ω ≠ project2 _ (V α) ω) ≤ sc.τ) →
      dist (w.A.restrictValue P x) (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α)) ≤ sc.e

end Setup2

end ZeroEstimates
