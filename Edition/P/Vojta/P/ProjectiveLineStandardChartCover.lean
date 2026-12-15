/- Reading edition
Shows that the two standard charts cover the projective line because a projective prime
cannot contain the irrelevant ideal.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projective_line_charts_cover : chartsCover := by
  intro x
  by_contra! h
  simp only [Proj.mem_basicOpen, not_not] at h
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi p hp
  have hSpanLe : Ideal.span (X '' Set.univ) ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨j, -, rfl⟩
    fin_cases j
    exacts [h.1, h.2]
  refine hSpanLe (mem_ideal_span_X_image.2 fun m hm => ?_)
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! imported_bound_spec
    have hm0 : m = 0 := Finsupp.ext imported_bound_spec
    have := (mem_homogeneousSubmodule i p).1 hp (mem_support_iff.1 hm)
    simp [hm0] at this
    omega
  exact ⟨j, Set.mem_univ _, hj⟩

end ArithmeticCore.V.SchemeSetting2
