/- Reading edition
Defines valuation-compatible coprime polynomial pairs fixing marked points, together with
capped linear and linear deficit weight profiles supported on a set.
-/

module

public import P.Zeta.C.ConeGramMonotonicity
public import P.Zeta.I.InterlacedPullbackAssembly

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ValuationCompatibleWeights

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter ZetaTheory.Filter.TransportedFamily

def HasPrescribedRamificationAndValue (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) (e : Fin 3 → ℕ) (t : IntegralProjectivePoint) : Prop :=
  IsCoprime f g ∧ 1 ≤ pairDegree f g ∧
    (∀ v, e v ≠ 0 → projectiveMapOverClosure f g (embed2 p (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v))) = embed2 p (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)) ∧
      e v ≤ ramificationOrder f g (embed2 p (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)))) ∧
    embed2 (K := PrimeFieldClosure p) p (t.weightLevelSet p) = projectiveMapOverClosure f g (embed2 p (IntegralProjectivePoint.weightLevelSet p (some 0)))

def cappedLinearWeight (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => min a ((k : ℝ) * μ).toNNReal

def linearDeficitWeight (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => a - ((k : ℝ) * μ).toNNReal

end ZetaTheory.Filter.ValuationCompatibleWeights
