/- Reading edition
Expresses a step integral for a finite basic element as a negated global term plus
weighted Gram pairings of reductions with zero-first-moment elements.
-/

module
public import P.AuxiliaryBounds.L.LocalPointScoreFunction
import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
import P.Auxiliary.H.HeightFunctionsOnClosedSystems
import P.Auxiliary.B.BusemannSlopeHeightIntegral
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.G.GramPairingLayerCakeFormula
import P.Auxiliary.F.FiltrationConstructionsAndMaps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.HeightScores
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem integral_step_eq_neg_add_sum_gram (ν : h.LocalPointData) (s : Finset (Place2 L)) (u : ∀ p : Place2 L, (h.A.res p.1.P).M.F)
    (hFirstMomentZero9 : ∀ p, (u p).mean2 = 0) {y : h.W.M.F} (hy : h.isFiniteBasic y) :
    ∫ a, ratIndicator h ν s u (y.step a) = -h.adjustedD ν y + ∑ p ∈ s, h.logPrimeWeight p * pairing2 (h.restrictValue p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage (y.step a)) (ν.n p).pt.1 := fun p =>
    Filtration2.integrable_step_of_finite_range hfin (fun S => (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage S) (ν.n p).pt.1)
      (by rw [IndexSet.lift_bot]; exact Closed2.heightAt_bot (ν.n p).pt.2)
      (by rw [IndexSet.lift_top2, Closed2.PureLift.heightAt_origin_eq_volume (ν.n p).pt.2]; exact ν.volume3 p)
  have hStepEqRed : ∀ p a, (h.restrictValue p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map]
  have hip : ∀ p, Integrable fun a => pairing2 (Filtration2.indicator2 ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [hStepEqRed, hFirstMomentZero9] using Filtration2.integrable_centered_inner_step (h.restrictValue p y) (u p)
  have hGramEqIntegral : ∀ p, pairing2 (h.restrictValue p y) (u p) = ∫ a, pairing2 (Filtration2.indicator2 ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [Filtration2.inner_eq_integral_centered_step]; simp [hStepEqRed, hFirstMomentZero9]
  have hStageBEqIntegral : ∀ p, (h.stageFactor p).b y (ν.n p) =
      ∫ a, (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.stageFactor p).busemann_eq_integral y hfin _ (ν.volume3 p)
  have hd := Ext.integrable_score_step h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.logPrimeWeight p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.logPrimeWeight p)
  have hSumIntegrable : Integrable fun a => h.normalizedDegreeScore (y.step a) +
      ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [ratIndicator]
  rw [integral_add hSumIntegrable hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.logPrimeWeight p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.logPrimeWeight p)]
  simp only [integral_const_mul, ← hStageBEqIntegral, ← hGramEqIntegral, LocalExpansionData.adjustedD, Ext.negativeDegreeIntegral]
  ring

end ZeroEstimates.Field.HeightScores
