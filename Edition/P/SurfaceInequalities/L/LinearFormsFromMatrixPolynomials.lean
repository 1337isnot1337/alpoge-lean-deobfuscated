/- Reading edition
Proves a statement about multivariate polynomials over a field by forming the linear forms
Σᵢ Xᵢ·mᵢⱼ from a square matrix m and working with this linear change of variables.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open scoped Classical

theorem linear_change_of_variables : DiagonalFunctionalStep := by
  intro L ι _ _ _ m hm
  let P : ι → MvPolynomial ι L := fun j => ∑ i, MvPolynomial.X i * MvPolynomial.C (m i j)
  have hP : ∀ j, P j ≠ 0 := by
    intro j h
    have h1 := congrArg (MvPolynomial.eval (Pi.single j (1 : L))) h
    simp [P, Pi.single_apply] at h1
    exact hm j h1
  have hQ : ∏ j, P j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hP j
  by_contra hcon
  push Not at hcon
  apply hQ
  apply MvPolynomial.funext
  intro x
  obtain ⟨j, hj⟩ := hcon x
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [P, hj])

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
