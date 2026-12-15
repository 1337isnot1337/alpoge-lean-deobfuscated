/- Reading edition
Expands the determinant over permutations and applies the nonarchimedean inequality to
bound its absolute value by the product of column bounds.
-/

import P.Arithmetic.P.PlaceCostMinorFrameworkPart2

namespace ArithmeticCore.UniformExplicitBoundsForm

theorem nonarchimedean_det_bound : NonarchimedeanDetBound := by
  intro L _ v s N b hb hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := hb.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have hSignVal : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, hSignVal, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end ArithmeticCore.UniformExplicitBoundsForm
