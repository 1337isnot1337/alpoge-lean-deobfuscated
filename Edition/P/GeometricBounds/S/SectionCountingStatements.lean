/- Reading edition
Defines the propositional statements for elimination, fiber integrability, dimension
recursion, cusp L² criteria, determinant asymptotics, adapted bases and section dimension
formulas, plus the implications chaining them together.
-/

import P.GeometricBounds.W.WeightedSectionDimensionPrinciples

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Count2
open Hyperbolic2 (ComplexVec normSq2)

def CommutingKernelElimination : Prop := ∀ (M ι : Type) [AddCommGroup M] [Module ℂ M] [Fintype ι] (T : ι → Module.End ℂ M)
  (A : Submodule ℂ M), (∀ i j, Commute (T i) (T j)) → (∀ q, (∀ i, T i q = 0) → q = 0) → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ q ∈ A, (∑ i, w i • T i) q = 0 → q = 0

def GenericLinearFormCancellation : Prop := ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Fintype ι] (W : ι → R) (H A : Submodule ℂ R)
  (E : ℕ → Submodule ℂ R), (∀ i, ∀ g ∈ H, W i * g ∈ H) → (∀ m i, ∀ g ∈ E m, W i * g ∈ E (m + 1)) →
  (∀ m, ∀ g ∈ H, (∀ i, W i * g ∈ E (m + 1)) → g ∈ E m) → A ≤ H → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ g ∈ A, (∑ i, w i • W i) * g ∈ E 1 → g ∈ E 0

def GenericFiberIntegrability : Prop := ∀ (n : ℕ) (G : ComplexVec (n + 1) → ℝ≥0∞), Measurable G → ∫⁻ z, G z < ⊤ → ∀ᵐ a : ComplexVec (n + 1),
  ∫⁻ z : ComplexVec n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + normSq2 z) < ⊤

def GenericSliceMassFinite : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (g : X → ℝ≥0∞), U.IsFiniteCover →
  ContinuousOn g U.Ω → U.mass2 g < ⊤ → ∀ᵐ a : ComplexVec (n + 1),
    (U.slice a).mass2 (fun x => g x * ENNReal.ofReal (1 + normSq2 ((U.slice a).p x))) < ⊤

def LinearFormDivisionProperty : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (φ : X → ℝ), U.IsFiniteCover →
  U.IsAdmissibleFunction φ → ∃ χ, U.IsAdmissibleFunction χ ∧ ∀ a g, U.IsRegularAlong g → (∀ x ∉ U.Ω, g x = 0) → U.linearForm9 a * g ∈ U.bergmanSpaceWithPotential φ → g ∈ U.boundedStepPoints χ

def SliceDimensionRecursion : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (B : X → ℝ) (m : ℕ),
  U.IsFiniteCover → U.IsLogSumOfSquares B → 1 ≤ m → ∀ᵐ a : ComplexVec (n + 1), dim (U.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
    dim (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α)) + dim ((U.slice a).bergmanSpaceWithPotential (B + (m : ℝ) • (U.slice a).α))

def SectionDimensionFormula : Prop := ∀ (X : Type) [TopologicalSpace X] (U : BranchedDomain X 0) (φ : X → ℝ), U.IsFiniteCover →
  dim (U.bergmanSpaceWithPotential φ) = U.indexWeight

def orderBoundAtZero (F : ℂ → ℂ) (ν : ℤ) : Prop := ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ c * ‖s‖ ^ ν

def cuspOrderSections {X ι : Type} [TopologicalSpace X] (C : BranchedDomain X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (ν : ι → ℤ) (m : ℤ) : Set (X → ℂ) :=
  {f | C.IsRegularAlong f ∧ (∀ x ∉ C.Ω, f x = 0) ∧ ∀ i, orderBoundAtZero (f ∘ σ i) (ν i - (β i).elim (m * e i) fun _ => 0)}

def puiseuxDerivOrder (β : Option ℂ) (e : ℕ) : ℤ := β.elim (-(e + 1)) fun _ => e - 1

def CuspL2Characterization : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (φ : X → ℝ), C.IsFiniteCover → C.HasCuspCharts β e σ r → ContinuousOn φ C.Ω →
  (∀ a : Fin k → ℝ, (∀ i, HasLogGrowth (σ i) φ (a i)) →
    (C.mass2 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ ↔ ∀ i, -1 < a i + puiseuxDerivOrder (β i) (e i))) ∧
  ∀ (a : Fin k → ℤ) (m : ℕ), (∀ i, HasLogGrowth (σ i) φ (a i)) →
    C.bergmanSpaceWithPotential (φ + (m : ℝ) • C.α) = cuspOrderSections C β e σ (fun i => a i - puiseuxDerivOrder (β i) (e i)) m

def ShiftFiltrationBasis : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : Module.End ℂ M) (F : ℤ → Submodule ℂ M)
  (ρ : ℕ), Monotone F → (∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) → (∃ m, F m = ⊥) → (∀ f, ∃ m, f ∈ F m) →
  (∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ) →
    ∃ (k : ℕ) (b : Fin k → M) (w : Fin k → ℤ), k ≤ ρ ∧ (∀ i, b i ∈ F (w i)) ∧
      LinearIndependent ℂ (fun z : Fin k × ℕ => (t ^ z.2) (b z.1)) ∧
      ∀ m, F m = Submodule.span ℂ {f | ∃ (i : Fin k) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}

def RootSumDeterminantAsymptotic : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι → ℕ) (ν : ι → ℤ)
  (F : κ → ι → ℂ → ℂ), (∀ i, 0 < e i) → Fintype.card κ = ∑ i, e i →
  (∀ a i, orderBoundAtZero (F a i) (ν i) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F a i) s) →
  (∀ c : κ → ℂ, (∀ i, orderBoundAtZero (∑ a, c a • F a i) (ν i + e i)) → c = 0) → ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det /
      u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c)

def AdaptedBasisExists : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.IsFiniteCover → C.HasCuspCharts β e σ r →
  ∃ (b : Fin C.indexWeight → X → ℂ) (w : Fin C.indexWeight → ℤ), (∀ a, b a ∈ cuspOrderSections C β e σ ν (w a)) ∧
    (∀ᶠ m : ℕ in atTop, (dim (cuspOrderSections C β e σ ν m) : ℤ) = ∑ a, (m - w a + 1)) ∧ ∀ c : Fin C.indexWeight → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.stableLead ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → orderBoundAtZero (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → orderBoundAtZero (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) (ν i + e i)) → c = 0)

def CurveDimensionAsymptotic : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.IsFiniteCover → C.HasCuspCharts β e σ r → ∀ᶠ m : ℕ in atTop,
    2 * (dim (cuspOrderSections C β e σ ν m) : ℤ) = 2 * (m + 1) * C.indexWeight - ∑ i, (2 * ν i + e i - 1)

def CurveSectionDimension : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (B : X → ℝ) (m : ℕ), C.IsFiniteCover → C.HasCuspCharts β e σ r → C.IsLogSumOfSquares B → 1 ≤ m →
    2 * (dim (C.bergmanSpaceWithPotential (B + (m : ℝ) • C.α)) : ℝ) = 2 * m * C.indexWeight + 2 * C.degree3 B + ∑ i, (puiseuxDerivOrder (β i) (e i) : ℝ)

def GenericCancellationFromHypothesis : Prop := CommutingKernelElimination → GenericLinearFormCancellation

def SaturationImpliesConvexity : Prop := BoxEstimates → GenericLinearFormCancellation → SectionDimensionConvexity

def SliceDivisionImplication : Prop := BoxEstimates → HolomorphicSliceDivision

def SliceMassImplication : Prop := BoxEstimates → GenericFiberIntegrability → GenericSliceMassFinite

def QuotientBoundImplication : Prop := BoxEstimates → LinearFormDivisionProperty

def DimensionRecursionImplication : Prop := BoxEstimates → L2ExtensionFromSlice → GenericLinearFormCancellation → HolomorphicSliceDivision → GenericSliceMassFinite → LinearFormDivisionProperty → SliceDimensionRecursion

def SectionDimensionFromEstimates : Prop := BoxEstimates → SectionDimensionFormula

def PointConsequenceImplication : Prop := BoxEstimates → SliceDimensionRecursion → GenericSliceDimensionFormula

def LineIntegrabilityImplication : Prop := BoxEstimates → GenericSliceMassFinite → GenericLineIntegrability

def SeparationImplication : Prop := BoxEstimates → PointwiseL2Interpolation → SeparatesFiberPoints

def CuspCharacterizationImplication : Prop := BoxEstimates → CuspL2Characterization

def AdaptedBasisImplication : Prop := BoxEstimates → SeparatesFiberPoints → ShiftFiltrationBasis → AdaptedBasisExists

def WeightSumImplication : Prop := BoxEstimates → RootSumDeterminantAsymptotic → AdaptedBasisExists → CurveDimensionAsymptotic

def SectionFormulaImplication : Prop := BoxEstimates → SliceDimensionRecursion → SectionDimensionFormula → CuspL2Characterization → CurveDimensionAsymptotic → CurveSectionDimension

def AdjunctionImplication : Prop := BoxEstimates → CurveSectionDimension → CurveSectionDimensionFormula

def RationalExtensionImplication : Prop := BoxEstimates → CuspL2Characterization → CurveSectionDimension → AdjunctionInequality

structure AuxiliaryParameterEstimates : Prop where
  generation2 : CommutingKernelElimination
  stability : GenericFiberIntegrability
  boundedness2 : ShiftFiltrationBasis
  finiteness5 : RootSumDeterminantAsymptotic
  saturation : GenericCancellationFromHypothesis
  saturationResult : SaturationImpliesConvexity
  step8 : SliceDivisionImplication
  sliceMass : SliceMassImplication
  saturated2 : QuotientBoundImplication
  pointEstimate : DimensionRecursionImplication
  pointCount : SectionDimensionFromEstimates
  pointConsequence : PointConsequenceImplication
  levelEstimate : LineIntegrabilityImplication
  separation : SeparationImplication
  levelGeometry : CuspCharacterizationImplication
  separationBound2 : AdaptedBasisImplication
  combinedEstimate2 : WeightSumImplication
  riemann_roch_dimension_formula : SectionFormulaImplication
  riemannRochStep : AdjunctionImplication
  adjunction : RationalExtensionImplication

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (l : BoxEstimates) (x : L2ExtensionFromSlice) (p : PointwiseL2Interpolation) :
    GeometricInputs2 := by
  have saturation := s.saturation s.generation2
  have saturationResult := s.saturationResult l saturation
  have step8 := s.step8 l
  have sliceMass := s.sliceMass l s.stability
  have saturated2 := s.saturated2 l
  have pointEstimate := s.pointEstimate l x saturation step8 sliceMass saturated2
  have pointCount := s.pointCount l
  have pointConsequence := s.pointConsequence l pointEstimate
  have levelEstimate := s.levelEstimate l sliceMass
  have separation := s.separation l p
  have levelGeometry := s.levelGeometry l
  have separationBound2 := s.separationBound2 l separation s.boundedness2
  have combinedEstimate2 := s.combinedEstimate2 l s.finiteness5 separationBound2
  have riemann_roch_dimension_formula := s.riemann_roch_dimension_formula l pointEstimate pointCount levelGeometry combinedEstimate2
  have riemannRochStep := s.riemannRochStep l riemann_roch_dimension_formula
  have adjunction := s.adjunction l levelGeometry riemann_roch_dimension_formula
  exact ⟨saturationResult, step8, pointConsequence, levelEstimate, riemannRochStep, adjunction, separation⟩

end ArithmeticCore.MilnorWood2.Count2
