/- Reading edition
Proves that the affine coordinate is nonzero by transporting the nonvanishing of its
homogeneous fraction through the injective chart and germ maps.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma away_coord_ratio_ne_zero :
    HomogeneousLocalization.Away.mk gradedPieces (X_mem_degree_one 0) 1 (X 1)
      (by simpa using X_mem_degree_one 1) ≠ 0 := by
  intro h
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨m, hm⟩, hm0⟩ := h'
  obtain ⟨k, rfl⟩ := hm
  simp only [mul_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_self] at hm0

theorem affine_coord_ne_zero : affineCoordNonzero := by
  intro _ _ h
  apply away_coord_ratio_ne_zero
  unfold affineCoordinate at h
  have h1 := ((Scheme.germToFunctionField_injective projectiveLine (chartOpen 0)).eq_iff'
    (map_zero _)).mp h
  have h2 := congrArg
    (Proj.basicOpenIsoAway gradedPieces (X 0) (X_mem_degree_one 0) one_pos).inv.hom h1
  simpa using h2

end ArithmeticCore.V.SchemeSetting2
