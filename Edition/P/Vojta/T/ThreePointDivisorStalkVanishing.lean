/- Reading edition
Shows that X0 X1 (X1 - X0) is homogeneous of degree three and that germs of ideal-sheaf
sections lie in stalk maximal ideals, deducing a conditional vanishing statement.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private lemma divisor_poly_is_homogeneous :
    boundaryPoly.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2))).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)))

private lemma ideal_sheaf_germ_mem_maximal_ideal {X : Scheme} (D : X.IdealSheafData) {x : X}
    (hxD : x ∈ D.support) {U : X.affineOpens} (hxU : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ D.ideal U) :
    X.presheaf.germ U.1 x hxU f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X f x hxU]
  exact (Scheme.mem_zeroLocus_iff X _ x).1 ((D.mem_support_iff_of_mem hxU).1 hxD) f hf

theorem three_point_divisor_stalk_vanishing : StalkVanishingOfBoundaryEquations := by
  intro hExpandEq
  refine ⟨⟨3, divisor_poly_is_homogeneous⟩, ?_⟩
  intro x hx b hb
  obtain ⟨h, hSpan, hVal2⟩ := hExpandEq b
  have hmem : h ∈ boundaryIdeal.ideal (lineAffineChart b) :=
    hSpan ▸ Ideal.subset_span rfl
  exact ⟨_, ideal_sheaf_germ_mem_maximal_ideal boundaryIdeal hx hb hmem, hVal2 x hb⟩

end ArithmeticCore.V.SchemeSetting2
