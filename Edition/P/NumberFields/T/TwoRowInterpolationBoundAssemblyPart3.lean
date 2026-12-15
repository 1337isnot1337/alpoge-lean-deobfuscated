/- Reading edition
Formulates how shear identities, adjacent-level Gram formulas, a scaled distance estimate
and interpolation bounds combine to give the two-row bound.
-/

import P.NumberFields.T.TwoRowPrimePowerWeightsAndShearPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

def TwoRowShearBoxIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix Bool A (ResidueClosureWittVectors p)) (j : Fin n) (N N' s : ResidueClosureWittVectors p), Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
      IsUnit (N - N') →
      ξ Z (twoRowShear N w) (adjacentLevelWeights j) ⊞₂ ξ Z (twoRowShear N' w) (adjacentLevelWeights j) = ξ Z (twoRowShear s w) (adjacentLevelWeights2 j)

def AdjacentLevelGramIdentities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix Bool A (ResidueClosureWittVectors p)) (j : Fin n), Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
      norm2 (ξ Z w (adjacentLevelWeights j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      pairing2 (ξ Z w (adjacentLevelWeights j)) (ξ Z w (adjacentLevelWeights2 j)) = 2 * norm2 (ξ Z w (adjacentLevelWeights j)) ^ 2 - κ ∧
      pairing2 (ξ Z w (adjacentLevelWeights2 j)) (ξ Z w (adjacentLevelWeights2 j)) + 4 * norm2 (ξ Z w (adjacentLevelWeights j)) ^ 2 -
        4 * pairing2 (ξ Z w (adjacentLevelWeights j)) (ξ Z w (adjacentLevelWeights2 j)) = 2 * κ

def ScaledDistanceBoundOfGram : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * norm2 z ^ 2 - κ ≤ pairing2 h z → dist h V ≤ c * norm2 z → pairing2 z V = 2 * norm2 z ^ 2 - κ →
    pairing2 V V + 4 * norm2 z ^ 2 - 4 * pairing2 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def TwoRowInterpolationGramLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → rowInterpolationGramBound ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix Bool A (ResidueClosureWittVectors p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : ResidueClosureWittVectors p),
      Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : ResidueClosureWittVectors p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * norm2 (ξ Z (twoRowShear s w) (adjacentLevelWeights j)) ^ 2 - κ ≤
        pairing2 (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) (fun v => c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j))
          (wittResiduePoint s)) (ξ Z (twoRowShear s w) (adjacentLevelWeights j))

def InterpolationDistanceToFirstPair : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : ResidueClosureWittVectors p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, norm2 (u v.succ.succ)

def TwoRowBoundAssembly : Prop := TwoRowShearBoxIdentity → AdjacentLevelGramIdentities → ScaledDistanceBoundOfGram → TwoRowInterpolationGramLowerBound → InterpolationDistanceToFirstPair → TwoRowBoundOfRowGramBound

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
