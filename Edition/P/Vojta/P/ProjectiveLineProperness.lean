/- Reading edition
Identifies the degree-zero homogeneous subring with ℚ and uses finite generation of the
graded polynomial ring to prove properness of the projective line.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma bijective_algebraMap_degree_zero :
    Function.Bijective (algebraMap ℚ (gradedPieces 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) ℚ (by simpa using congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)⟩
  exact ⟨c, rfl⟩

theorem projective_line_proper : lineIsProper := by
  have : Algebra.FiniteType (gradedPieces 0) (MvPolynomial (Fin 2) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (gradedPieces 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 bijective_algebraMap_degree_zero
  unfold lineIsProper structureMorphism
  infer_instance

end ArithmeticCore.V.SchemeSetting2
