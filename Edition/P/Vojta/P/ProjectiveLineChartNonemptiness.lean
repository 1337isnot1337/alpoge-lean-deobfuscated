/- Reading edition
Shows both standard projective line charts are nonempty by exhibiting points in the
spectra of their nontrivial homogeneous localization rings.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private instance instNontrivialChartRing (i : Fin 2) :
    Nontrivial (HomogeneousLocalization.Away gradedPieces (X i)) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at h'
  have hX : (X i : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero i
  have hinj := IsLocalization.injective (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hX)
  exact zero_ne_one (hinj (by rw [map_zero, map_one]; exact h'))

theorem projective_line_charts_nonempty : chartsNonempty := by
  intro i
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away gradedPieces (X i)))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  have hp : Proj.awayι gradedPieces (X i) (X_mem_degree_one i) one_pos p ∈
      (Proj.awayι gradedPieces (X i) (X_mem_degree_one i) one_pos).opensRange := ⟨p, rfl⟩
  rw [Proj.opensRange_awayι] at hp
  exact ⟨⟨_, hp⟩⟩

end ArithmeticCore.V.SchemeSetting2
