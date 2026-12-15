/- Reading edition
Defines admissibility of a modulus relative to step and depth parameters, plus the
single-site depth function and the weight profiles supported on one site or on all fixed
sites.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L)

def piSuffixProd (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) : E.w.W.M.F :=
  coneSum (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) X)

def IsAdmissibleModulus3 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 ≤ q ∧ E.P ^ r * E.Υ ^ 4 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

open Classical in
def singleDepth (τ : L ≃ₐ[ℚ] L) (i f : ℕ) : DepthProfile L := fun τ' j => if τ' = τ ∧ j = i then f else 0

open Classical in
def singleSiteProfile (σ : ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : WeightProfile L :=
  fun τ j k => if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0

open Classical in
def fixedSiteProfile (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) : WeightProfile L :=
  fun τ j k => if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0

end ZetaTheory.ZeroDensityData2

end
