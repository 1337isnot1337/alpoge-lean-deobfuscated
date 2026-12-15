/- Reading edition
Defines per vertex symmetric power subobjects built from shifted filtration steps, their
joint infimum over vertices, and the pullback under multiplication by Xᵠ, and identifies
the coordinate matrix with an evaluation row.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.F.FrobeniusFamilyScoreInvariance
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

def vertexSymPowSub (E : h.ExpansionData k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  SubmoduleModel.Sub.map (LocalModels.symPowMatrix (E.g v) e) (LocalModels.productSub fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def jointVertexSub (E : h.ExpansionData k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, vertexSymPowSub E v (n * s v) e

open Polynomial in
def shiftComap (h : LocalExpansionData L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  SubmoduleModel.Sub.comap2 (toF (LocalModels.multMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def cellClosure (h : LocalExpansionData L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  SubmoduleModel.Sub.map (toF (LocalModels.coord2 (𝓞 L) (r - i) 0)) (shiftComap h i G)

theorem coordMatrix_eq_evalRow (e : ℕ) :
    (toF (LocalModels.coord2 (𝓞 L) e 0) : Matrix Unit (Fin e) L) = LocalModels.evalRow ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, LocalModels.coord2, LocalModels.evalRow, hj]
  · simp [toF, LocalModels.coord2, LocalModels.evalRow, hj, zero_pow hj]

end ExpansionMatrix
end ZeroEstimates.Field
