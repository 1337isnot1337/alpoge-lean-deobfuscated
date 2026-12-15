/- Reading edition
Shows a homogeneous polynomial of degree below δ in the third variable that vanishes on a
normalized branch must be zero, assuming the curve divides all such vanishing forms.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.HomogeneousLowDegreeVanishing

open ArithmeticCore.MilnorWood2.PlaneCurveHeights

variable {R : Type} [CommRing R] [IsDomain R]

theorem eq_zero_of_aeval_eq_zero_of_degreeOf_lt (hK : DivisibilityOfBranchVanishing) {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩}
    (hP : IsNormalizedPlaneBranch δ G X) {n : ℕ} {H : CoordDual R} (hH : H.IsHomogeneous n) (hIndexWeightEq : degreeOf 2 H < δ)
    (h0 : aeval X H = 0) : H = 0 := by
  obtain ⟨Q, rfl⟩ := hK δ R G X hP n H hH h0
  by_contra hNonzero
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hNonzero) (right_ne_zero_of_mul hNonzero)] at hIndexWeightEq
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hP.2.2.1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  omega

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.HomogeneousLowDegreeVanishing
