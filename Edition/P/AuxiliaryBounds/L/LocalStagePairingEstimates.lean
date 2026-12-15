/- Reading edition
Collects Lipschitz and nonnegativity estimates for local stage pairings, concluding that
pairings at fixed polar points built from independent local data are nonnegative.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem prime_weight_nonneg (p : Place2 L) : 0 ≤ h.logPrimeWeight p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem abs_sub_b_le_dist_mul_dist (p : Place2 L) (u u' : h.W.M.F) {n : (h.stageFactor p).T.toMeasuredLattice.X} (hn : (h.stageFactor p).volume3 n = 0) :
    |(h.stageFactor p).b u n - (h.stageFactor p).b u' n| ≤ dist u u' * dist n ImportedChain.o := by
  have key := ((h.stageFactor p).center_properties u u').2.2.2.2 n ImportedChain.o hn (h.stageFactor p).height_origin
  simp only [(h.stageFactor p).busemann_origin, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le (h.stageFactor p).mass_eq_one u u') dist_nonneg)

theorem abs_sub_weighted_support_sum_le (ν : h.LocalPointData) (u u' : h.W.M.F) :
    |weightedSum8 ν u - weightedSum8 ν u'| ≤ dist u u' * h.supportWeight ν := by
  unfold weightedSum8 LocalExpansionData.supportWeight
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := prime_weight_nonneg h p
  calc |h.logPrimeWeight p * (h.stageFactor p).b u (ν.n p) - h.logPrimeWeight p * (h.stageFactor p).b u' (ν.n p)|
      = h.logPrimeWeight p * |(h.stageFactor p).b u (ν.n p) - (h.stageFactor p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.logPrimeWeight p * (dist u u' * dist (ν.n p) ImportedChain.o) :=
        mul_le_mul_of_nonneg_left (abs_sub_b_le_dist_mul_dist h p u u' (ν.volume3 p)) hw
    _ = dist u u' * (h.logPrimeWeight p * dist (ν.n p) ImportedChain.o) := by ring

theorem supportWeight_nonneg (ν : h.LocalPointData) : 0 ≤ h.supportWeight ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (prime_weight_nonneg h p) dist_nonneg

theorem stagePairing_nonneg_of_indep {Γ Δ : Type} {W₀ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hW : Loc W₀) (hDataZ : Loc Z)
    (hIndep41 : Indep W₀ Z) {S t : h.W.M.F} (hS : InFixedPolar S) (hSFixed : Invariant2 Z S) (ht : InFixedPolar t) (htFixed : Invariant2 W₀ t)
    (htP : InAdaptedPathRange h t) (p : Place2 L) : 0 ≤ (h.stageFactor p).b S ((h.stageFactor p).nu2 t) := by
  haveI := h.isDense
  have h0 : pairing2 t S = 0 := PrimeCoordinates.gram_eq_zero_of_indep hIndep41 ht htFixed hSFixed
  have hc : pairing2 S.center2 t.center2 = 0 := by
    rw [Filtration2.inner_truncation (h.stageFactor p).mass_eq_one, PrimeCoordinates.InFixedPolar.mean2 hS, inner_comm, h0]; ring
  exact hc ▸ ((h.stageFactor p).inner_le_busemann S t).1

end ZeroEstimates.Field.Quantitative2.admissibleDefect
