/- Reading edition
Defines degree estimates for matrix images, graphs, preimages, sections, and translations,
together with the jet filtration degree formula and the empty coordinate case.
-/

import P.NumberFields.U.UpperUnipotentShearAction
import P.NumberFields.G.GenericFiberFinitenessAndDegreeStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates
    AuxiliaryTheory.LocalModels

def MatrixMapDegreeBound : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toEquivariantModel.Generated S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (intMatrixCast A.F t)) +
      A.B.tau2 t S ≤ FiniteRankModel.relativeDimension (S.map (intMatrixCast A.F t)) * Real.log q + 2 * sizeLogCost (Fintype.card ι + Fintype.card κ)

def EvaluationGraphDegreeBound : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toEquivariantModel.Generated Λ →
    A.dg.deg (SupportReduction.graphSubspace (intMatrixCast A.F t) Λ) ≤
      A.dg.deg (Λ.comap2 (intMatrixCast A.F t)) + sizeLogCost (Fintype.card ι + Fintype.card κ)

def ComapDegreeLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toEquivariantModel.Generated Λ → 1 ≤ N → matrixHeight t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).blockSum Λ).map (intMatrixCast A.F (SupportReduction.graphEquationMatrix t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.localMapDefect ℓ (SupportReduction.graphEquationMatrix t) ((⊤ : A.M.Sub ι).blockSum Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * sizeLogCost (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.comap2 (intMatrixCast A.F t))

def LamDegreeFormula : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k), A.dg.deg (SupportReduction.lam E.z E.R) = ∑ v, -A.D (E.z v)

def SectionDegreeWithDefectsLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.totalRadius →
      e ≤ 2 * E.totalRadius + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.localMapDefect P (SupportReduction.graphEquationMatrix
        (SupportReduction.co E.mappedLift E.R e))
      ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R))).toReal -
      90 * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius) ≤ A.dg.deg (E.sectionSpace e)

def EmptyCoordinateDegreeZero : Prop := ∀ (A : LocalExpansionData) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def TranslatedEvaluationDegreeBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (s : A.CoordPolynomial), E.IsAdapted ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (shearedSections E s (e + 1)) ≤ A.dg.deg (shearedSections E s e) +
      A.indexWeight ((E.sectionSpace (e + 1)).map (evalRow ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def SymPowTranslationDegreeBound : Prop :=
  ∀ (A : LocalExpansionData) (s : A.CoordPolynomial) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toEquivariantModel.Generated S →
    A.dg.deg S - e * (e * (Real.log 2 + logHouse s) + degreeErrorConstant A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (toFieldMatrix (symPowMatrix (shearMatrix4 s) e)))

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
