/- Reading edition
Counts the index pairs (k, j) with k < δ and 0 < j < k, showing their number equals the
genus of a smooth plane curve of degree δ by induction.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.GenusIndexCount

theorem card_sigma_ioo_eq_genus (δ : ℕ) :
    ((Finset.range δ).sigma fun k => Finset.Ioo 0 k).card = genus2 δ := by
  rw [Finset.card_sigma, genus2]
  simp only [Nat.card_Ioo]
  induction δ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1]
      simp
      omega

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.GenusIndexCount
