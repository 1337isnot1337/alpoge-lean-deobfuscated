/- Reading edition
Defines mixed lift sums of graded families over finite digit sets, adapted bases, subspace
lift sums selected by choice, and kernel lifts with correction terms built from weighted
support systems.
-/

module

public import P.PrimeCoordinates.G.GrowthMatchingClosureLemmasPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

def mixedLiftSum (G : LevelFunction W j) (g : LinearGroup p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  coneSum (Finset.range d) fun l => if l ∈ s then prependDigit G (evenLinearForm (survives g l)) else G.up (j + 1) (evenLinearForm (survives g l))

def IsAdaptedBasis (g : LinearGroup p j) (s : Finset ℕ) (d : ℕ) (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) : Prop :=
  finitaryLinearGroup.Support2 g d ∧ s ⊆ Finset.range d ∧ baseSubmodule = Submodule.span (ZMod p) ((fun l => reduceCoeffs (survives g l)) '' s)

open Classical in
def subspaceLiftSum (G : LevelFunction W j) (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) (d : ℕ) : W.M.F :=
  if h : ∃ primeWeights : LinearGroup p j × Finset ℕ, IsAdaptedBasis primeWeights.1 primeWeights.2 d baseSubmodule then mixedLiftSum G h.choose.1 h.choose.2 d else 0

def firstCoordsSubmodule (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (CoordSpace p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

def fullLiftSum (G : LevelFunction W j) (d : ℕ) : W.M.F := subspaceLiftSum G (firstCoordsSubmodule p d) d

def correctionSum (D : WeightedSupportSystem W) (η l : ℝ) (g : LinearGroup p j) (d : ℕ) : W.M.F :=
  coneSum (Finset.range d) (fun i => tailComplementSum D η l j (evenLinearForm (survives g i))) ⊞₂ indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)

def kernelLiftWithCorrection (D : WeightedSupportSystem W) (η l : ℝ) (G : LevelFunction W j) (g : LinearGroup p j) (φ : CoordDual p) (d : ℕ) : W.M.F :=
  subspaceLiftSum G (LinearMap.ker φ ⊓ firstCoordsSubmodule p d) d ⊞₂ correctionSum D η l g d

open Classical in
def functionalElement (D : WeightedSupportSystem W) (η l : ℝ) (G : LevelFunction W j) (φ : CoordDual p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then kernelLiftWithCorrection D η l G 1 φ h.choose else 0

end AuxiliaryTheory.PrimeCoordinates
