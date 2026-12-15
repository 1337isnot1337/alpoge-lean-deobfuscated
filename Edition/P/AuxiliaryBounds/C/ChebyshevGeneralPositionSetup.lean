/- Reading edition
Specializes the general position setup to Chebyshev branch data, defining paired digit
sums, orbit elements, a tangent defect pairing minus a Gram term, and the structure
collecting all required hypotheses.
-/

module
public import P.AuxiliaryBounds.B.BranchSpaceFirstRowEstimates
public import P.AuxiliaryBounds.S.SampledProjectiveLimitEnergy
public import P.ZeroEstimates.T.TwoIntervalResidueSampling
public import P.AuxiliaryBounds.N.NearFixedConesFromSparseApprox
public import P.AuxiliaryBounds.F.FiniteDirectionWindowWitness
public import P.AuxiliaryBounds.S.ShiftedDigitResidueDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}

open Classical in
def liftResidueSet (p H' k : ℕ) : Finset (OnePoint (ZMod p)) :=
  (Branching.glue2 p H' k).image fun c : ZMod p => (c : OnePoint (ZMod p))

def excludedProjectivePoints (p H' k : ℕ) [Fact p.Prime] : Set (OnePoint (PrimeFieldClosure p)) :=
  {s | ∃ c : ZMod p, s = embed2 (K := PrimeFieldClosure p) p (c : OnePoint (ZMod p)) ∧ c ∉ Branching.glue2 p H' k ∧ c ≠ 0}

def orbitPoint5 (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup RenamingGroup) (x : (Bool × Fin H') × G) : OnePoint (PrimeFieldClosure p) :=
  embed2 (K := PrimeFieldClosure p) p (((Branching.branchSpace Y H' x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def digitPairSum (system : Scheme2 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) : W.M.F :=
  layeredDigitSum system n om firstCoord ⊞₂ layeredDigitSum system n om secondCoord

def orbitFieldElement (system : Scheme2 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (t e : ℝ) (Y N' H' : ℕ)
    (I₀ : Finset CoordSlot) (G : Subgroup RenamingGroup) (x : (Bool × Fin H') × G) : W.M.F :=
  t.toNNReal • ((digitPairSum system n om firstCoord secondCoord ⊞₂ partitionValue W (shiftedDigitCombination Y N' (Branching.branchSpace Y H' x.1))) ⊞₂
    (1 / 2 + e.toNNReal) • ((x.2 : RenamingGroup) • indexElement W I₀))

def tangentDefect (system : Scheme2 D) (n : ℕ) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : FrobeniusProjectiveFiltration p W.M)
    (s : OnePoint (PrimeFieldClosure p)) (w : FrobeniusProjectiveFiltration p W.M) : ℝ :=
  ProjectiveFiltration.localPairing s (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord
    (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s)) w - t * pairing2 β w

structure ChebyshevPositionData (system : Scheme2 D) (n : ℕ) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset CoordSlot) (G : Subgroup RenamingGroup) [Fintype G] (Y N' H' : ℕ)
    (ε₁ δ' δ M η errorTerm9 ζ : ℝ) where
  hw : StandardWindowConventions
  hyps : ProfileHypotheses t lam e S k i₀ n om
  exists_uniform_multiplier_of_lifts : Uniform2 (pair2 firstCoord secondCoord)
  T : CombinedTestEstimate system n firstCoord secondCoord t lam e k om (liftResidueSet p H' k) ε₁ δ'
  hDeltaNonneg10 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  hNormBound23 : norm2 (partitionValue W (restrictTo I₀)) + 1 ≤ M
  normLeM : ∀ v : ℤ, norm2 (partitionValue W (shiftedDigitCombination Y N' v)) ≤ M
  ht : 1 ≤ t
  hH : PairConesNearFixed system n I₀ ![firstCoord, secondCoord] errorTerm9 (S + n + 2)
  edges : ∀ v : ℤ, |v| ≤ H' → |v + p - Y| ≤ 2 * H' →
    Nonempty (ShearLiftData W n v firstCoord secondCoord I₀ (shiftedDigitCombination Y N' v) (shiftedDigitCombination Y N' (v + p)) η)
  hYLeP : Y ≤ p
  hPrimeGapLe : (p : ℝ) - Y ≤ ζ * H'
  hζ : ζ ≤ 1
  hPLower7 : 4 * H' + k ≤ p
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
  hThreeBranchPos : 0 < H'

end ZeroEstimates
