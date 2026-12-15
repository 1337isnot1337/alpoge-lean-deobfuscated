/- Reading edition
Defines rational tangent systems, logarithmic differential modules and determinant
conditions, then formulates specialization and height principles for generated cotangent
systems.
-/

module
public import P.Consequences.C.CotangentGenerationHeightBounds
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

structure NormalizedFunctionField (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [algebra : Algebra k K]
  ξ : Fin (r + 1) → K
  o : Fin (r + 1)
  one : ξ o = 1
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation ℚ K K)
attribute [instance] NormalizedFunctionField.field NormalizedFunctionField.charZero NormalizedFunctionField.algebra

namespace NormalizedFunctionField
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)
def IsSpecialization (G : Finset Z.K) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : ArithmeticCore.V.RationalPoint2 Z.K F) : Prop :=
  z Z.o ≠ 0 ∧ (∀ g ∈ G, g ∈ φ.A) ∧ (∀ l, Z.ξ l ∈ φ.A ∧ φ.val (Z.ξ l) = z l / z Z.o) ∧
    ∀ c : k, algebraMap k Z.K c ∈ φ.A ∧ φ.val (algebraMap k Z.K c) = algebraMap k F c
def chart2 (b : Fin (r + 1)) : Subalgebra k Z.K := Algebra.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b)
def derivationVector (u : Z.K) : Fin Z.n → Z.K := fun i => Z.D i u
def chartDifferentialSpan (b : Fin (r + 1)) : Submodule (Z.chart2 b) (Fin Z.n → Z.K) := Submodule.span _ (Z.derivationVector '' Z.chart2 b)
def logDifferentialModule (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Submodule (Z.chart2 b) (Fin Z.n → Z.K) :=
  Z.chartDifferentialSpan b ⊔ Submodule.span _ {(t / Z.ξ b ^ e)⁻¹ • Z.derivationVector (t / Z.ξ b ^ e)}
def IsLogDeterminantSection (t : Z.K) (e κ : ℕ) (f : Z.K) : Prop := ∀ b, Z.ξ b ≠ 0 → f / Z.ξ b ^ κ ∈ Submodule.span (Z.chart2 b)
  {y | ∃ M : Matrix (Fin Z.n) (Fin Z.n) Z.K, (∀ i, M i ∈ Z.logDifferentialModule t e b) ∧ y = M.det}
variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
def tripleForm (ω : CotangentGenerators ρ) (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) : Z.K := ∑ l, aeval Z.ξ (ω.c a Z.o l) * δ (Z.ξ l)
def selectedRowDet {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (I : Fin Z.n → Fin g) : Z.K := (Matrix.of fun i => w (I i)).det
end NormalizedFunctionField

def UniformBoundFromTangentSystems : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ)
  (P : ℝ → ∀ (F : Type) [Field F] [Algebra k F], (Fin (r + 1) → F) → Prop),
  (∀ C C' (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), C ≤ C' → P C F z → P C' F z) →
  (∀ Z : NormalizedFunctionField k r, ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : ArithmeticCore.V.RationalPoint2 Z.K F), Z.IsSpecialization G z φ → P C F z) →
  ∃ C, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → P C F z
def LogDeterminantHeightUpperBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : NormalizedFunctionField k r)
  (s : MvPolynomial (Fin (r + 1)) k) (e κ : ℕ), s.IsHomogeneous e → aeval Z.ξ s ≠ 0 → ∀ (τ : Type) [Fintype τ] (f : τ → Z.K),
  (∀ i, Z.IsLogDeterminantSection (aeval Z.ξ s) e κ (f i)) → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : Finset Z.K) (C : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ (z : Fin (r + 1) → F) (φ : ArithmeticCore.V.RationalPoint2 Z.K F), Z.IsSpecialization G z φ →
      logHeight (fun i => φ.val (f i)) ≤ logCoordinateRadical z (aeval z s) e + (κ + ε) * logHeight z + C * (1 + Real.log |(discr F : ℝ)|)
def CotangentGeneratorProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : CotangentGenerators ρ) (Z : NormalizedFunctionField k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  (∀ a b, Z.ξ b ≠ 0 → (fun i => Z.tripleForm ω a (Z.D i)) ∈ Z.chartDifferentialSpan b) ∧
  Submodule.span Z.K (Set.range fun a i => Z.tripleForm ω a (Z.D i)) = ⊤ ∧
  (ω.Closed2 → ∀ a δ δ', δ (Z.tripleForm ω a δ') - δ' (Z.tripleForm ω a δ) = Z.tripleForm ω a ⁅δ, δ'⁆)
def LogDeterminantHeightGain : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : NormalizedFunctionField k r), 0 < Z.n →
  ∀ (g : ℕ) (w : Fin g → Fin Z.n → Z.K), (∀ a b, Z.ξ b ≠ 0 → w a ∈ Z.chartDifferentialSpan b) → Submodule.span Z.K (Set.range w) = ⊤ →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → aeval Z.ξ s ≠ 0 →
  ∃ (N : ℕ) (f : Fin N → Z.K) (G : Finset Z.K) (c C : ℝ), 0 < c ∧ (∀ i, Z.IsLogDeterminantSection (aeval Z.ξ s) e 1 (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : ArithmeticCore.V.RationalPoint2 Z.K F), Z.IsSpecialization G z φ →
      (1 + c) * logHeight z ≤ logHeight (fun i => φ.val (f i)) + C * finrank ℚ F
def HeightBoundOfAlgebraicCoordinates : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : NormalizedFunctionField k r) (τ : Type) [Fintype τ]
  (f : τ → Z.K) (i₀ : τ), f i₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i => f i / f i₀)) (Z.ξ l)) →
  ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : ArithmeticCore.V.RationalPoint2 Z.K F), Z.IsSpecialization G z φ →
    logHeight z ≤ C * (logHeight (fun i => φ.val (f i)) + finrank ℚ F)
def RelativeDifferentialRankBound {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : CotangentGenerators ρ) (Z : NormalizedFunctionField k r) : Prop := ∃ E : IntermediateField k Z.K, 0 < finrank Z.K Ω[Z.K⁄E] ∧
  finrank E (Submodule.span E (Set.range fun a =>
    ∑ l, aeval Z.ξ (ω.c a Z.o l) • KaehlerDifferential.D E Z.K (Z.ξ l))) ≤ finrank Z.K Ω[Z.K⁄E]
def MinorRatioAlgebraicityAlternative : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : CotangentGenerators ρ), ω.Closed2 → ∀ Z : NormalizedFunctionField k r,
  (∀ i, aeval Z.ξ (ρ i) = 0) → let f := Z.selectedRowDet fun a i => Z.tripleForm ω a (Z.D i); ∀ I₀, f I₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I => f I / f I₀)) (Z.ξ l)) ∨ RelativeDifferentialRankBound ω Z
def DifferentialDefectImpliesLocus : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : CotangentGenerators ρ) (Z : NormalizedFunctionField k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  RelativeDifferentialRankBound ω Z → ∃ G : Finset Z.K, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : ArithmeticCore.V.RationalPoint2 Z.K F), Z.IsSpecialization G z φ →
    ω.HasFullRankDifferentialModel fun l => algebraMap F (AlgebraicClosure F) (z l)
def HeightOffDivisorFromTangentPrinciples : Prop := UniformBoundFromTangentSystems → LogDeterminantHeightUpperBound → CotangentGeneratorProperties → LogDeterminantHeightGain → HeightBoundOfAlgebraicCoordinates → HeightBoundOffDivisor
def HeightOutsideLocusFromMinorRatios : Prop := UniformBoundFromTangentSystems → LogDeterminantHeightUpperBound → CotangentGeneratorProperties → HeightBoundOfAlgebraicCoordinates → MinorRatioAlgebraicityAlternative →
  DifferentialDefectImpliesLocus → HeightBoundOutsideLocus
end ArithmeticResults.GeneratedCotangent2
