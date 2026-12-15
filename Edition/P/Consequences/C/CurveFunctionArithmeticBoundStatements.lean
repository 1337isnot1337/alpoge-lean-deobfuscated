/- Reading edition
Defines degree and height bounds for arithmetic and differentiation of curve functions,
exceptional point counts, and implications combining these estimates.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

def arithmeticBound (g : ℕ) : ℕ := (4 * (g + 1)) ^ 4

def SumProductBounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (g : ℕ) (H : ℝ) (a b : K), DegreeCompatible F t y g H a → DegreeCompatible F t y g H b →
    DegreeCompatible F t y (arithmeticBound g) (arithmeticBound g * (1 + H)) (a + b) ∧
      DegreeCompatible F t y (arithmeticBound g) (arithmeticBound g * (1 + H)) (a * b)

def InverseBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ) (a : K), importedIsModel P t y → DegreeLe2 P g → height2 P ≤ H →
    DegreeCompatible F t y g H a → DegreeCompatible F t y (arithmeticBound g) (arithmeticBound g * (1 + H)) a⁻¹

def DerivativeBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a : K), importedIsModel P t y → D t = 1 →
    DegreeLe2 P g → height2 P ≤ H → DegreeCompatible F t y g H a →
      DegreeCompatible F t y (arithmeticBound^[3] (g + 1)) (arithmeticBound^[3] (g + 1) * (1 + H)) (D a)

def TranscendentalFunctionDegreeBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), importedIsModel P t y → DegreeLe2 P g → DegreeCompatible F t y g H a →
    Transcendental F a → FiniteDimensional F⟮a⟯ K ∧ finrank F⟮a⟯ K ≤ 2 * (g + 1) ^ 3

def ValueHeightExceptionBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), importedIsModel P t y → DegreeLe2 P g → DegreeCompatible F t y g H a →
    {O : points2 F K | ¬ (a ∈ O.1 ∧ ht (residueValue O a) ≤
      arithmeticBound g * (1 + H + ht (residueValue O t) + ht (residueValue O y)))}.encard ≤ arithmeticBound g

def ZeroValueCountBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), importedIsModel P t y → DegreeLe2 P g → DegreeCompatible F t y g H a →
    a ≠ 0 → {O : points2 F K | residueValue O a = 0}.encard ≤ 4 * (g + 1) ^ 3

def RelativeValueHeightExceptionBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a b : K), importedIsModel P t y →
    D t = 1 → DegreeLe2 P g → height2 P ≤ H → DegreeCompatible F t y g H a → DegreeCompatible F t y g H b → D a ≠ 0 →
      {O : points2 F K | (arithmeticBound^[2] g : ℝ) * (1 + H + ht (residueValue O a)) <
        ht (residueValue O b)}.encard ≤ arithmeticBound^[2] g

def DerivationStabilityExceptionBound : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ), importedIsModel P t y → D t = 1 → DegreeLe2 P g →
    {O : points2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ arithmeticBound g

def DerivativeBoundFromArithmetic : Prop := SumProductBounds → InverseBound → DerivativeBound
def ValueHeightBoundFromPointProperties : Prop := PlaceResidueProperties → ValueHeightExceptionBound
def ZeroCountFromFunctionDegree : Prop := PlaceResidueProperties → TranscendentalFunctionDegreeBound → ZeroValueCountBound
def RelativeHeightFromFunctionDegree : Prop := PlaceResidueProperties → TranscendentalFunctionDegreeBound → RelativeValueHeightExceptionBound
def DerivationStabilityFromZeroCount : Prop := PlaceResidueProperties → ZeroValueCountBound → DerivationStabilityExceptionBound

def AssembleFunctionArithmeticBounds : Prop := SumProductBounds → InverseBound → DerivativeBound → ValueHeightExceptionBound →
  ZeroValueCountBound → RelativeValueHeightExceptionBound → DerivationStabilityExceptionBound → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G'

end ArithmeticResults.Curves2
