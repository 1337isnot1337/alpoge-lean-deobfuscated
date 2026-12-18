/- Reading edition
Defines integral support forms and formulates bounds for evaluation volume, shifted
degrees, local defects, individual filtration steps and their sum.
-/

import P.NumberFields.Z.ZeroEvaluationAndFiberBoundFramework

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def supportLinearForm {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.mappedLift v 0 0 * p.1 + E.mappedLift v 0 1 * p.2

def mapDegreeDefect3 (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (intMatrixCast A.F t)) +
    A.B.tau2 t S

def EvalVolumeUpperBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.IsAdapted ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.totalRadius →
    mapDegreeDefect3 A (E.sectionSpace (j + 1)) (LocalModels.evalRow p (j + 1)) ≤
      j * ht p * FiniteRankModel.relativeDimension ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.totalRadius : ℝ) - j)) + 3 * sizeLogCost
          (4 * E.totalRadius + 1)

def ShiftDegreeUpperBound : Prop :=
  ∀ (A : LocalExpansionData) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.toEquivariantModel.Generated S →
    A.dg.deg (S.map (intMatrixCast A.F (LocalModels.shiftMatrix p.2 (-p.1) e))) ≤
        A.dg.deg S - FiniteRankModel.relativeDimension S * ht p + 2 * sizeLogCost (2 * e + 1)

def LocalEvalDefectLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.IsAdapted ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).firstMoment) * padicValInt ℓ (supportLinearForm E v p) *
        FiniteRankModel.relativeDimension ((E.sectionSpace e).map (intMatrixCast A.F (LocalModels.evalRow p e))) -
      A.B.localHeight ℓ ((E.sectionSpace e).map (intMatrixCast A.F (LocalModels.evalRow p e)))
        ((A.bracket2 ℓ).centeredLift ((padicValInt ℓ (supportLinearForm E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.localMapDefect ℓ (LocalModels.evalRow p e) (E.sectionSpace e)).toReal

def AdaptedEvalStepInequality : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.IsAdapted ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sectionSpace (j + 1)) - A.dg.deg (E.sectionSpace j) + FiniteRankModel.relativeDimension
        (E.sectionSpace j) * ht p - 2 * sizeLogCost (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (supportLinearForm E v p) * Real.log ℓ) *
          FiniteRankModel.relativeDimension ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.totalRadius : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.localHeight ℓ
            ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.totalRadius : ℝ) - j))
          ((A.bracket2 ℓ).centeredLift ((padicValInt ℓ (supportLinearForm E v p) : ℝ≥0) • E.z v)) -
        mapDegreeDefect3 A (E.sectionSpace (j + 1)) (LocalModels.evalRow p (j + 1)) ≤
      A.indexWeight ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.totalRadius : ℝ) - j))

def AdaptedEvalTowerInequality : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.IsAdapted ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sectionSpace (2 * E.totalRadius)) + ht p * (norm2 (E.eval2 ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.totalRadius ^ 2) +
        (E.totalRadius + (E.eval2 ((p.1 : A.F), (p.2 : A.F))).firstMoment) *
          ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (supportLinearForm E v p) * Real.log ℓ -
        200 * E.totalRadius ^ 2 * Real.log (2 * E.totalRadius) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.bracket2 ℓ).b (E.eval2 ((p.1 : A.F), (p.2 : A.F)))
          ((A.bracket2 ℓ).centeredLift ((padicValInt ℓ (supportLinearForm E v p) : ℝ≥0) • E.z v)) -
        A.D (E.eval2 ((p.1 : A.F), (p.2 : A.F)))

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
