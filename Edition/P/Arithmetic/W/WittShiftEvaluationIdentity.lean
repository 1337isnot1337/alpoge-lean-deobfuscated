/- Reading edition
Proves that a unit-scaled translated evaluation of a Witt coordinate polynomial agrees
with its shifted evaluation, by rewriting both sides as the same evaluation map.
-/

import P.Arithmetic.S.StageChainsAndWittSegmentTransfer

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses

theorem ev_constant_lift : IdentitySegmentEqualsShift := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * wittVariables p (fun _ : ι => m + 1) S k) =
      CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) x + wittVariables p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end ArithmeticCore.FixedDegree2
