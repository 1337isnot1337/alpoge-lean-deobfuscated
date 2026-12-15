/- Reading edition
Defines a bounded plane presentation and formulates a uniform coefficient height bound in
terms of genus, number field degree, discriminant and exceptional primes.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
public import P.Arithmetic.R.ResidueReductionOfFunctionFields

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain IntermediateField Module StatementData

def HasPlaneModel2 (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B

def conductorSize2 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

def PlaneHeightBoundForGenusDegree (g d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
      [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
      Algebra.IsPushout F K (AlgebraicClosure F) L → coordinateData.V.hasGraphSizeBound (AlgebraicClosure F) L →
      coordinateData.V.genus2 (AlgebraicClosure F) L = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ l ∉ S, HasGoodFrobeniusReduction K (AlgebraicClosure F) L l) →
        HasPlaneModel2 F K (8 * g - 8) (A * conductorSize2 F S)

def UniformPlaneHeightBound : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ A : ℝ, PlaneHeightBoundForGenusDegree g d A

end ArithmeticCore.FrobeniusProjectiveFiltration
