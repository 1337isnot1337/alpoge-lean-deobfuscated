/- Reading edition
Defines mixed lift sums over generators, adapted basis data for a spanned subspace, the
subspace indexed lift sum, correction sums from the weight system, and a functional
element from an eventually vanishing dual vector.
-/

module

public import P.AuxiliaryBounds.G.GrowthMatchingClosureIsometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

def mixedBasisLiftSum (G : DigitFamily W j) (g : LinearGroup p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  coneSum (Finset.range d) fun l => if l ∈ s then prependDigit G (evenForm (basisImage g l)) else G.up (j + 1) (evenForm (basisImage g l))

def IsReducedSpan (g : LinearGroup p j) (s : Finset ℕ) (d : ℕ) (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) : Prop :=
  finitaryLinearGroup.Support2 g d ∧ s ⊆ Finset.range d ∧ baseSubmodule = Submodule.span (ZMod p) ((fun l => reduceCoeffs (basisImage g l)) '' s)

open Classical in
def levelContribution (G : DigitFamily W j) (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) (d : ℕ) : W.M.F :=
  if h : ∃ choicePair : LinearGroup p j × Finset ℕ, IsReducedSpan choicePair.1 choicePair.2 d baseSubmodule then mixedBasisLiftSum G h.choose.1 h.choose.2 d else 0

def initialCoordSubspace (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (CoordSpace p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

def fullSubspaceLiftSum (G : DigitFamily W j) (d : ℕ) : W.M.F := levelContribution G (initialCoordSubspace p d) d

def oppositeLiftSum (D : WeightedSupportData W) (η l : ℝ) (g : LinearGroup p j) (d : ℕ) : W.M.F :=
  coneSum (Finset.range d) (fun i => shiftedComplementSum D η l j (evenForm (basisImage g i))) ⊞₂ indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)

def finiteHyperplaneLift (D : WeightedSupportData W) (η l : ℝ) (G : DigitFamily W j) (g : LinearGroup p j) (φ : CoordDual p) (d : ℕ) : W.M.F :=
  levelContribution G (LinearMap.ker φ ⊓ initialCoordSubspace p d) d ⊞₂ oppositeLiftSum D η l g d

open Classical in
def hyperplaneLift (D : WeightedSupportData W) (η l : ℝ) (G : DigitFamily W j) (φ : CoordDual p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then finiteHyperplaneLift D η l G 1 φ h.choose else 0

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
