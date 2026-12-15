/- Reading edition
Defines uniform bounds on consecutive square values of separable rational polynomials and
formulates reductions through powerful values, root heights, discriminants and Mahler
measure.
-/

module
public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.DiscriminantIdealSquareCriterion

open NumberField IsDedekindDomain Module Polynomial StatementData IntermediateField

open scoped Classical in
def algebraicComplexHeight (z : ℂ) : ℝ :=
  if h : IsAlgebraic ℚ z then
    haveI : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
    haveI : NumberField ℚ⟮z⟯ := ⟨⟩
    ht (IntermediateField.AdjoinSimple.gen ℚ z)
  else 0

def SeparableSquareRunBound : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def CubicSquareProgressionBound : Prop :=
  ∃ M : ℕ, ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def EndpointExclusionToSquareRun : Prop := UniformSeparablePolynomialHeightBound → SeparableSquareRunBound

def EndpointExclusionToCubicProgression : Prop := UniformSeparablePolynomialHeightBound → CubicSquareProgressionBound

def SquareRunToCubicProgression : Prop := SeparableSquareRunBound → CubicSquareProgressionBound

def RatPolyPrimitiveDecomposition : Prop :=
  ∀ f : ℚ[X], f ≠ 0 → ∃ (c : ℤ) (s : ℚ) (g : ℤ[X]), Squarefree c ∧ s ≠ 0 ∧ g.IsPrimitive ∧
    f = Polynomial.C ((c : ℚ) * s ^ 2) * g.map (Int.castRingHom ℚ)

def SquarefreeMultiplierDividesFactorial : Prop :=
  ∀ (r J : ℕ) (c : ℤ) (g : ℤ[X]), Squarefree c → g.IsPrimitive → g.natDegree ≤ r → r < J →
    (∀ i : ℕ, i < J → IsSquare (c * g.eval (i : ℤ))) → c ∣ (r.factorial : ℤ)

def SquareProductImpliesPowerfulAway : Prop :=
  ∀ c m : ℤ, m ≠ 0 → IsSquare (c * m) → IsPowerfulAwayFrom c m

def SeparableImpliesDiscrNonzero : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable → g.discr ≠ 0

def LogDiscrMahlerBound : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
      (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure

def LogMahlerRootHeightBound : Prop :=
  ∀ g : ℤ[X], g.IsPrimitive → g ≠ 0 →
    Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((g.natDegree : ℝ) + 1) *
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun z => ((minpoly ℚ z).natDegree : ℝ) * algebraicComplexHeight z).sum

def PowerfulRootLocalBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (i D : ℤ)
      (v : HeightOneSpectrum (𝓞 F)), aeval x g = 0 → g.leadingCoeff * g.discr ∣ D →
    g.eval i ≠ 0 → IsPowerfulAwayFrom D (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (D : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def PowerfulTruncatedCountBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (J : ℕ) (D : ℤ), D ≠ 0 →
    g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ IsPowerfulAwayFrom D (g.eval (i : ℤ))) →
      truncCount2 (initialSegmentPolynomial J) x ≤
        Real.log |(D : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def SupportBoundsToPowerfulTruncCount : Prop :=
  SquareDivisorSupportHeightBound → IntegerNumeratorSupportBound → PowerfulRootLocalBound → PowerfulTruncatedCountBound

def PowerfulRootHeightBound : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (g : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ IsPowerfulAwayFrom D (g.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def PowerfulRootHeightAssembly : Prop :=
  UniformSeparablePolynomialHeightBound → InitialSegmentSeparableDegree → PowerfulTruncatedCountBound → HeightSubBound → NatCastHeightBound →
    PowerfulRootHeightBound

def BoundedMahlerMeasureStatement : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, r < J ∧ ∃ B : ℝ, ∀ (g : ℤ[X]) (c : ℤ), g.IsPrimitive → g.natDegree ≤ r →
    g.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ IsPowerfulAwayFrom c (g.eval (i : ℤ))) →
      (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B

def MahlerBoundReduction : Prop :=
  PowerfulRootHeightBound → LogMahlerRootHeightBound → LogDiscrMahlerBound → FieldDiscrFromGeneratorBound → HeightNonneg →
    BoundedMahlerMeasureStatement

def MahlerBoundToSquareRun : Prop :=
  BoundedMahlerMeasureStatement → RatPolyPrimitiveDecomposition → SquarefreeMultiplierDividesFactorial → SquareProductImpliesPowerfulAway →
    SeparableImpliesDiscrNonzero → SeparableSquareRunBound

end ArithmeticResults.DiscriminantIdealSquareCriterion
