/- Reading edition
Builds local point data from a finite set of places and a family of points, records its
support and values, and bounds its support weight by weighted centered norms.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L}

open Classical in
def localPointOfFamily (Ps : Finset (Place2 L)) (x : Place2 L → h.W.M.F) : h.LocalPointData where
  supp := Ps
  n := fun p => (h.stageFactor p).nu2 (if p ∈ Ps then x p else 0)
  volume3 := fun p => ((h.stageFactor p).center_properties _ 0).2.1

theorem localPointOfFamily_supp (Ps : Finset (Place2 L)) (x : Place2 L → h.W.M.F) : (localPointOfFamily Ps x).supp = Ps := rfl

theorem localPointOfFamily_apply {Ps : Finset (Place2 L)} (x : Place2 L → h.W.M.F) {p : Place2 L} (hp : p ∈ Ps) :
    (localPointOfFamily Ps x).n p = (h.stageFactor p).nu2 (x p) := by
  simp [localPointOfFamily, hp]

theorem supportWeight_localPointOfFamily_le {Ps : Finset (Place2 L)} (x : Place2 L → h.W.M.F) (M : Place2 L → ℝ)
    (hM : ∀ p ∈ Ps, norm2 (x p).center2 ≤ M p) : h.supportWeight (localPointOfFamily Ps x) ≤ ∑ p ∈ Ps, h.logPrimeWeight p * M p := by
  unfold LocalExpansionData.supportWeight
  rw [localPointOfFamily_supp]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [localPointOfFamily_apply x hp, (h.stageFactor p).dist_center_origin]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end ZeroEstimates.Field.Quantitative2
