/- Reading edition
Constructs a ℚ-rational point on the projective line over ℚ by evaluating the degree-zero
localization away from the first coordinate at (1, 0) and composing with the affine chart
immersion.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def evalAtOneZeroHom :
    HomogeneousLocalization.Away gradedPieces (X 0 : MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  (IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) ℚ)
      (g := MvPolynomial.eval (Pi.single 0 1)) (by simp)).comp
    (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)))

private noncomputable def rationalPointMorphism : Spec (CommRingCat.of ℚ) ⟶ projectiveLine :=
  Spec.map (CommRingCat.ofHom evalAtOneZeroHom) ≫
    Proj.awayι gradedPieces (X 0) (X_mem_degree_one 0) one_pos

theorem exists_rational_point : existsRationalPoint := by
  set p := Scheme.SpecToEquivOfField ℚ projectiveLine rationalPointMorphism
  let s : ℚ →+* projectiveLine.residueField p.1 :=
    (projectiveLine.residue p.1).hom.comp ((projectiveLine.presheaf.germ ⊤ p.1 trivial).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ structureMorphism.appTop).hom)
  have hs : ∀ c, p.2.hom (s c) = c := fun c => by
    rw [← RingHom.comp_apply, Subsingleton.elim (p.2.hom.comp s) (RingHom.id ℚ)]
    rfl
  exact ⟨p.1, RingEquiv.ofBijective p.2.hom ⟨p.2.hom.injective, fun c => ⟨s c, hs c⟩⟩, hs⟩

end ArithmeticCore.V.SchemeSetting2
