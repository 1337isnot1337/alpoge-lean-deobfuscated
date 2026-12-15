/- Reading edition
Shows fibre interpolation of a constant family equals the constant scaled by the node
count, and likewise the projective filtration of a constant family is the constant lift of
that multiple.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Invariance2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

theorem fibreInterp_const (y : M.F) (s : OnePoint (ZMod p)) : fibreInterp p N (fun _ => y) s = (N.card : ℝ≥0) • y := by
  have h := fibre_interp_box_add_const N (z := fun _ => (0 : M.F)) (V := y) s (by simp [ImportedGap.forty_sigma_le_two_hundred_sq N s])
  simpa [ImportedGap.forty_sigma_le_two_hundred_sq N s] using h

theorem projectiveFiltration_const (y : M.F) : hEval6 N (fun _ => y) = ProjectiveFiltration.constantLift _ ((N.card : ℝ≥0) • y) := by
  have H := projective_filtration_supporting N (fun _ => y)
  have hfin : (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) ((N.card : ℝ≥0) • y)).HasFiniteDegree2 := by
    unfold ProjectiveFiltration.HasFiniteDegree2
    rw [ProjectiveFiltration.extendedDegree_constantLift]
    exact ENNReal.zero_ne_top
  refine (H.eq_of_bound hfin ?_).symm
  have hn : norm2 (hEval6 N fun _ => y) = (N.card : ℝ) * norm2 y := by
    unfold hEval6
    rw [norm_projective_limit_eq_fiber p _ _ (embed2 (K := PrimeFieldClosure p) p (OnePoint.infty))]
    have e := fibreInterp_const N y OnePoint.infty
    unfold fibreInterp at e
    rw [e, normOf_smul]
    simp
  rw [ProjectiveFiltration.filtrationScore_constantLift, Finset.sum_const, Finset.card_map, hn,
    ← inner_self (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) ((N.card : ℝ≥0) • y)), ProjectiveFiltration.gram_constantLift, inner_smul_smul, inner_smul_right2, inner_self]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * norm2 y)]

end ZeroEstimates.Cone.Invariance2
