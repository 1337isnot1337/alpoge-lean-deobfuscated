/- Reading edition
Defines projective reduction of optional integer slopes to the one-point compactification
of ZMod p, sheared linear combinations modulo prime powers, and a cone-mass and
logarithmic inner-product functional.
-/

module
public import P.ZeroEstimates.F.FiberFamilyErrorBound
public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps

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
    ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p fun μ => b i m μ - b j m μ) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.mass2 p n (b α)

end ZeroEstimates.Field
