/- Reading edition
Defines linear forms from expansion matrices, their products, homogeneous evaluation, and
the coefficient matrices relating signed digit subspaces to torus conjugate and rounded
subspaces, plus the resulting score gap.
-/

module
public import P.ZeroEstimates.S.ShiftedSubmoduleSlicesAndEvalRow
public import P.ZeroEstimates.E.ExpansionDataUnimodularMove

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) {k : ℕ}

def expansionSize (k b : ℕ) : ℕ := 2 * k * b

def shiftOverlap {h : LocalExpansionData L} (E : h.ExpansionData k) (v : Fin k) : (𝓞 L)[X] := LocalModels.linearForm (E.mappedLift v) 0

def secondLinearForm {h : LocalExpansionData L} (E : h.ExpansionData k) (v : Fin k) : (𝓞 L)[X] := LocalModels.linearForm (E.mappedLift v) 1

def linearFactorProduct2 {h : LocalExpansionData L} (E : h.ExpansionData k) : (𝓞 L)[X] := ∏ v, shiftOverlap E v

def evalHomogenized (F : (𝓞 L)[X]) (d : ℕ) (p : L × L) : L :=
  ∑ i ∈ Finset.range (d + 1), ((F.coeff i : 𝓞 L) : L) * p.1 ^ i * p.2 ^ (d - i)

def localBranchSub {h : LocalExpansionData L} (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (LocalModels.productSub fun i : Fin e => (z v).step ((a : ℝ) - (i : ℝ)))

def stepTensor2 (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin k × Fin (2 * b)) :=
  LocalModels.productSub fun p : Fin k × Fin (2 * b) => (z p.1).step ((b : ℝ) - (p.2 : ℝ))

def vertexProduct {h : LocalExpansionData L} (E : h.ExpansionData k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) (𝓞 L) :=
  fun p j => (LocalModels.linearForm (E.mappedLift p.1)⁻¹ 0 ^ (j : ℕ) * LocalModels.linearForm (E.mappedLift p.1)⁻¹ 1 ^ (expansionSize k b - 1 - j)).coeff p.2

def expansionCoeffMatrix {h : LocalExpansionData L} (E : h.ExpansionData k) (b : ℕ) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  fun r p => (shiftOverlap E p.1 ^ (p.2 : ℕ) * secondLinearForm E p.1 ^ (2 * b - 1 - p.2) *
    ∏ v' ∈ Finset.univ.erase p.1, shiftOverlap E v' ^ (2 * b)).coeff r

def productPowerCoeffMatrix {h : LocalExpansionData L} (E : h.ExpansionData k) (b : ℕ) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) (𝓞 L) :=
  fun r m => (linearFactorProduct2 E ^ ((expansionSize k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r

def indicatorWeight (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (expansionSize k b)) :=
  SubmoduleModel.Sub.comap2 (toF (vertexProduct E b)) (stepTensor2 h z b)

def expansionComap (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (expansionSize k b)) :=
  SubmoduleModel.Sub.comap2 (toF (productPowerCoeffMatrix E b)) (indicatorWeight h E z b)

def normalizedDegreeScoreDiff (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (b : ℕ) : ℝ :=
  h.normalizedDegreeScore (expansionComap h E z b) - h.normalizedDegreeScore (stepTensor2 h z b)

def truncateAll (z : Fin k → h.W.M.F) (b : ℕ) : Fin k → h.W.M.F := fun v => (z v).truncate2 (b : ℝ≥0)

end ZetaTheory.GridApproximation.Scatter
