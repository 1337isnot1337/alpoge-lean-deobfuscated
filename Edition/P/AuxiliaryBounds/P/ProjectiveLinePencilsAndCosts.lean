/- Reading edition
Defines the map from optional integers to the projective line over ZMod p, pencil
combinations of two coordinate families, and a cost functional mixing cone masses with
logarithmic inner products.
-/

module
public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

def optionToProjLine (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

def pencilCombination {p n : ℕ} {I : Type} (E : I → SampleDomain → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : SampleDomain → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

def pencilCost (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.mass2 p n (b j) +
    ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p fun μ => b i m μ - b j m μ) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.mass2 p n (b α)

end ZeroEstimates.Field
