/- Reading edition
Shows that summing Gram pairings with Boolean indicator filtrations over a family
satisfying the prescribed condition recovers the first moment of a filtration.
-/

module
public import P.AuxiliaryBounds.F.FixedSubspaceAtomicDecomposition
public import P.Filtrations.G.GramPairingLayerCakeFormula

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace IndicatorPairings
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem sum_gram_bool_indicator_eq_first_moment {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedAtomicDecomposition k A) (x : h.W.M.F) :
    ∑ j, pairing2 x (Filtration2.indicator2 (A j)) = x.mean2 := by
  have hj : ∀ j, pairing2 x (Filtration2.indicator2 (A j)) =
      ∫ a, (AuxiliaryTheory.ValuedLattice.val (A j ⊓ x.step a) - if a ≤ 0 then AuxiliaryTheory.ValuedLattice.val (A j) else 0) := by
    intro j
    rw [MetricCone.inner_comm]
    exact AuxiliaryTheory.Filtration2.FiltrationGeometry.inner_indicator_eq_integral (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => AuxiliaryTheory.Filtration2.FiltrationGeometry.integrable_centered_val_inf_step (A j) x)]
  rw [← AuxiliaryTheory.Filtration2.FiltrationGeometry.inner_indicator_top x, AuxiliaryTheory.Filtration2.FiltrationGeometry.inner_indicator_eq_integral]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, AuxiliaryTheory.ValuedLattice.val (A j ⊓ x.step a) = AuxiliaryTheory.ValuedLattice.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [FiniteRankModel.val_eq_dim, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, AuxiliaryTheory.ValuedLattice.val (A j) = AuxiliaryTheory.ValuedLattice.val (⊤ : h.W.M.Sub Unit) := by
    simp only [FiniteRankModel.val_eq_dim]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end IndicatorPairings

end ZeroEstimates.Field
