/- Reading edition
Defines lifted residue sets, excluded projective points, orbit points and orbit field
elements, and packages the many numerical and geometric hypotheses of a general position
argument into one structure.
-/

module
public import P.AuxiliaryBounds.D.DigitEdgeConfigurationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}

open Classical in
def liftResidueSet {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p => (c : OnePoint (ZMod p))

def excludedProjectivePoints (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (PrimeFieldClosure p)) :=
  {s | ∃ c : ZMod p, s = embed2 (K := PrimeFieldClosure p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def orbitPoint5 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup RenamingGroup) (x : Θ × G) : OnePoint (PrimeFieldClosure p) :=
  embed2 (K := PrimeFieldClosure p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def orbitFieldElement (system : Scheme2 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset CoordSlot)
    (G : Subgroup RenamingGroup) {Θ : Type} (lv : Θ → SampleDomain → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : RenamingGroup) • indexElement W I₀))

structure GeneralPositionData (system : Scheme2 D) (n : ℕ) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset CoordSlot) (G : Subgroup RenamingGroup) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → SampleDomain → ℤ)
    (ε₁ δ' δ M η errorTerm9 ζ ρ : ℝ) where
  hw : StandardWindowConventions
  hyps : ProfileHypotheses t lam e S k i₀ n om
  exists_uniform_multiplier_of_lifts : Uniform2 (pair2 firstCoord secondCoord)
  T : CombinedTestEstimate system n firstCoord secondCoord t lam e k om (liftResidueSet N') ε₁ δ'
  hDeltaNonneg10 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  hNormBound23 : norm2 (partitionValue W (restrictTo I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : PairConesNearFixed system n I₀ ![firstCoord, secondCoord] errorTerm9 (S + n + 2)
  lifts : canTransfer W n firstCoord secondCoord I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
  hLiftCondition : 3 ≤ k
  hKtLeP : k * t ≤ p
  hG : ∀ g ∈ G, rename2 g (restrictTo I₀) = restrictTo I₀
  hpr : ∀ s : ZMod p, dist (Lift.subgroupProj G (stabilizerProj (restrictTo I₀) (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W I₀))
    (stabilizerProj (restrictTo I₀) (stabilizerProj (restrictTo I₀) (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W I₀)) ≤ errorTerm9
  hη : 0 ≤ η
  hErrorTermNonneg3 : 0 ≤ errorTerm9
  hErrorLeDeltaSq : errorTerm9 + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  hDeltaNonneg : 0 ≤ δ
  hKLower10 : 0 ≤ δ'
  hParameterBound8 : 0 ≤ ζ

end ZeroEstimates.Field.Quantitative2.GeneralPosition2
