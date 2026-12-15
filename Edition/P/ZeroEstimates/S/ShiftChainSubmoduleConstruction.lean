/- Reading edition
Defines submodules cut out by shifted steps of integral support data, intersects them over
the indices, and states a chain condition requiring an antitone word-generated family
squeezed between consecutive shifts.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.E.EvaluationDefectSumBound

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

def vertexSymPowSub {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (v : Fin k) (a : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (LocalModels.productSub fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def jointVertexSub {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  ⨅ v, vertexSymPowSub E v (n * s v) e

structure IsCommonStepApproximation {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (W : ℤ → A.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, A.Generated (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

end ZeroEstimates
