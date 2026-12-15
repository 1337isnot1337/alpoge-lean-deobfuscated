/- Reading edition
Defines degree and height bounds for iterated derivatives of curve functions and records
implications using these bounds and specialized form hypotheses.
-/

module
public import P.Consequences.L.LocalBoundsPipelineStatements
public import P.Consequences.C.CurveFunctionArithmeticBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

def IteratedDerivativeBounds2 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y f : K) (D : Derivation F K K) (g : ℕ) (H : ℝ), importedIsModel P t y → D t = 1 → DegreeLe2 P g →
    height2 P ≤ H → DegreeCompatible F t y g H f → ∀ m : ℕ,
      DegreeCompatible F t y (G g * (m + 1)) (G g * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f)

def IteratedDerivativeBoundsReduction : Prop := InverseBound → IteratedDerivativeBounds2 fun g => arithmeticBound^[4] (g + 1)

def ReductionFromIteratedDerivativeBounds : Prop := IteratedDerivativeBoundsReduction → LocalBoundsAssembly

def DerivativeAndSpecializationAssembly : Prop := InverseBound → IteratedDerivativeBoundsReduction →
  SpecializedNonvanishingReduction → LocalBoundsAssembly

end ArithmeticResults.Curves2
