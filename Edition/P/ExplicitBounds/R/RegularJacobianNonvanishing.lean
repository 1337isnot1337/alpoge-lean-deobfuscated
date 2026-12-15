/- Reading edition
Proves that the Jacobian determinant restricted to the dependent coordinates evaluates to
a nonzero value at a regular solution.
-/

import P.ExplicitBounds.J.JacobianAndPrimeLiftingStatements

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.StripLift
open MvPolynomial

theorem regular_jacobian_nonvanishing : RegularJacobianNonvanishing := by
  intro ι R F _ _ _ _ _ T ρ x hx hRho
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} =>
        pderiv (j : ι) (ρ i))).symm.trans hRho
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have hVZero : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have hCoord := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at hCoord
    rw [← hCoord]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun hVZero j
  simpa [v, j.2] using hj

end ArithBounds.DifferentialSpecialization.StripLift
