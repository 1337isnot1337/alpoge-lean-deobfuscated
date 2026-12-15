/- Reading edition
Defines approximant families with bounded supported weights, transfer to compatible scale
data, combined approximants summed over an index, combined approximation bounds and the
notion of a good combined point.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

structure VanishingWeights (sc : InfiniteDepthScaling) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.RationalApproximantFamily sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  supported4 : w.Support2 sc.ω
  toBoundedStep : IsDecreasingProfile sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  q_le : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem VanishingWeights.of_le_params {sc sc' : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (hMeasurable2 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.VanishingWeights sc' β q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, hScCond, h7, hScBound, hScGrowth, hScAux⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ hMeasurable2 ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.outputNode, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.supported4, J.toBoundedStep, J.le_one, J.supp,
    hMeasurable2, J.q_le.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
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

variable {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def combinedApproximant {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) :
    w.W.M.F :=
  coneSum Finset.univ fun α => (J α).Y (X α)

def CombinedApproxBound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, SampleDomain → ResidueVector w.D (q α), Uniform2 (fun o α => X α o) →
    w.PathApproximation (w.combinedApproximant J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
def conjugatesNearResidues {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (V : ν → SampleDomain → 𝓞 L) : Prop :=
  Uniform2 (fun o i => E i o) ∧ ∀ α τ', prob (fun o => E (α, τ') o ≠ w.primePowerReduction P n (τ' • V α o)) ≤ ε

open Classical in
def IsGoodCombinedPoint {ν : Type} [Fintype ν] (sc : InfiniteDepthScaling) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → SampleDomain → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.mean2 = 0 ∧ w.PathApproximation x sc.G sc.G sc.e ∧ sc.ω.ForMostGoodPrimes (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.conjugatesNearResidues P sc.n sc.τ E V →
      dist (w.reduce2 P x) (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) ≤ sc.e

end Setup2

end ZeroEstimates.Field.Quantitative2
