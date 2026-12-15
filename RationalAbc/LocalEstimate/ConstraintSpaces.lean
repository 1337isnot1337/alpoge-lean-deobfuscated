import RationalAbc.LocalEstimate.Annihilators
import RationalAbc.LocalEstimate.PairConstraints
import RationalAbc.PreliminaryRules

/-!
# Measuring a rule on the dual of a polynomial space

Project 11, `P.M56484`. The constraints and rule records are in
`RationalAbc.PreliminaryRules`. Here each atom specifies a space of linear
functionals on the polynomials of weight below N. A point test selects
polynomials whose translated weight is strictly above θN. A weight test
selects polynomials of weight strictly below γN. We take annihilators in
both cases. Joining the dual spaces adds them. On the polynomial side this corresponds to intersecting the test spaces.

The final definition fixes the vanishing condition for rational prime
selection. It states which prime must exist and makes no existence claim
about the thresholds at which the condition holds.
-/

open RationalAbcReading.Certificates RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M71008 · lines 18–19
/-- Additional dimension contributed by A when B is already present. -/
def dimensionGain {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
  (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

-- Project 11 · P.M56484 · lines 30–32
def constraintSpace : Constraint ι V → Submodule (PrimeFieldClosure p) (TruncatedDual p dep (PrimeFieldClosure p) N)
  | .atPoint z T θ => truncatedAnnihilator p dep _ N
      (translatedWeightAbove dep _ (integerWittPoint p _ (y z)) (indicatorWeight T) (θ * N))
  | .weightCut ω γ => truncatedAnnihilator p dep _ N (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N))

-- Project 11 · P.M56484 · lines 33–34
/-- Evaluate the two expressions, then divide the gain by the dimension of the ambient dual. -/
def relativeDimensionGain (x x' : LatticeExpression (Constraint ι V)) : ℝ :=
  dimensionGain (x.eval (constraintSpace p dep N y)) (x'.eval (constraintSpace p dep N y)) /
    Module.finrank (PrimeFieldClosure p) (TruncatedDual p dep (PrimeFieldClosure p) N)

end

end RationalAbcReading.LocalEstimate

namespace RationalAbcReading

-- Project 11 · P.M56484 · lines 90–101
/-- The required prime exceeds k, avoids M and makes every polynomial in the last space vanish. -/
def RationalPrimeSelection : FiniteBound := PrimeSelection terminalVanishing

end RationalAbcReading
