/- Reading edition
Bounds the distance from a reduced element to a support fiber limit using individual
approximation errors and first moments under determinant and separation hypotheses.
-/

module
public import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix
public import P.AuxiliaryBounds.M.MatrixCombinationDistanceBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem dist_reduce_supportFiberLimit_le (w : Setup2 L) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.Support2 ω)
    (hc : w.supportedSet ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * (p.1 : 𝓞 L) + mappedLift v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (hOneLeHn4 : 1 ≤ Hn) (hLogBound28 : Real.log Hn ≤ S) (hHtLe3 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.supportedSet * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.ForMostGoodPrimes δ fun P => ∀ hP : P ∈ w.SubFamily, ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
        (∀ v, firstRowForm (w.ι P hP) (mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
        (LocalModels.point2 s).1 * (p.2 : algClosureZMod P) = (LocalModels.point2 s).2 * (p.1 : algClosureZMod P) → ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
          dist (w.reduce2 P x) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.reduce2 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mean2| := by
  exact MatrixCombinationDistance.dist_matrix_combination_le w ω hS hω hc hδ hδ₁ mappedLift hDetOne5 hap hH hp hoff hOneLeHn4 hLogBound28 hHtLe3 hy hρ hB
    hΛ

end ZeroEstimates.Field.Quantitative2
