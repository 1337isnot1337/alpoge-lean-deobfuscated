/- Reading edition
Defines admissible chart systems with logarithmic charts and evaluation data, and states
the reductions from integral models and singular mass to weighted bases and admissible
generators.
-/

import P.SurfaceInequalities.M.MultiplicityWeightedEvaluationPoints
import P.SurfaceInequalities.L.LocalSpreadWeightVolumeBounds
import P.SurfaceInequalities.A.AdmissibleRescalingSpreadBounds
import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def base_scale_input : Ideal (∀ i, B i) := Ideal.pi fun i => Ideal.span {c : B i | ∃ b ∈ B i, (c : K) = d b / θ i}

def IsAdmissibleChartSystem [IsDiscreteValuationRing O] (s : ℝ) : Prop := (∀ i, IsLogChart O d (B i) (θ i)) ∧
  (∀ W, IsCompatible6 O W → (B (ch W) : Set K) ⊆ W) ∧ ∃ (P : Type) (_ : Finite P)
    (ev : P → (∀ i, B i) →+* AlgebraicClosure (ResidueField O)) (m : P → ℕ), PointEvaluationData O (base_scale_input O d B θ) ev m s ∧
      ∀ h : ∀ i, B i, (∀ p, ev p h = 0) → Vanishes O d B θ ch fun i => h i

end

def AffineChartLogStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants2 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart2 t U θ → ∃ B θ', IsLogChart O d B θ' ∧ (B : Set C.field) = e '' regularFunctions U ∧
        (∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ regularFunctions U, IsUnitAt2 y (e.symm (d (e b) / θ'))) ∧
        ∀ b ∈ regularFunctions U, D (Base t) _ b = e.symm (d (e b) / θ') • θ

def ChartSystemFromSingularMass : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (s : ℝ) (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → HasModelWithSingularMass C O s →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), IsAdmissibleChartSystem O d B θ ch s

def WeightedBasisVanishingStatement : Prop := forAllLocalDerivations fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch
  (s : ℝ) (N : ℕ → ℕ), IsAdmissibleChartSystem O d B θ ch s → (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧
    ∀ φ, IsRegular3 d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ (ν : ℕ) (m : ℕ → ℕ) (G : ∀ w, Fin (N w) → K), ν ≤ N 2 ∧
    (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ (∀ w ≥ 2, IsSectionBasis O d B θ w (G w)) ∧
    (∀ j : Fin (N 2), ν ≤ j → Vanishes O d B θ ch fun i => G 2 j / θ i ^ 2) ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
      (∀ i i' l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, (G n₀ i * d (G n₀ i') - G n₀ i' * d (G n₀ i)) * G n₁ l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, j.1 < ν → y j ∈ maximalIdeal O ^ m j.1) ∧
      ∀ (i : Fin (N 2)) l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, G 2 i * G (2 * n₀ + n₁ - 1) l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, ν ≤ i.1 → j.1 < ν → y j ∈ maximalIdeal O

def AdmissibleGeneratorsFromCharts : Prop := forAllDescendedFrames fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : GaloisEquivariantPlaneModel F K n') (l : FinitePlace F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch (s : ℝ), O ≠ ⊤ → d ≠ 0 →
  2 ≤ genus2 Qbar K → (∀ a, a ∈ O ↔ l a ≤ 1) → (∀ y, C.IsDefinedOver F y ↔ y ∈ Set.range (algebraMap K₀ K)) →
  IsAdmissibleChartSystem O d B θ ch s → ∃ (ν : ℕ) (m : ℕ → ℕ), ν ≤ dim (genus2 Qbar K) 2 ∧ (∀ i, 0 < m i) ∧
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ HasAdmissibleGenerators C X (genus2 Qbar K) l ν m

def LocalMultiplicityData : Prop := HodgeIndexProperty.ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genus2 Qbar K → (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → P.IsDefinedOver F X.x →
    HasModelWithSingularMass C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genus2 Qbar K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        HasAdmissibleGenerators P X (genus2 Qbar K) l ν m

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
