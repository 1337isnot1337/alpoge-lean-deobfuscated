/- Reading edition
Proves that every nonempty affine open of a variety admits finitely many coordinate
functions, using that the constant map into its section ring is of finite type and
compatible with the function field.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2 Variety2

namespace AffineCoordinatesExist

private def baseToSections {k : Type} [Field k] (V : Variety2 k) (U : V.X.affineOpens) :
    k →+* Γ(V.X, U.1) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appLE ⊤ U.1 le_top).hom

private theorem constantsMap_finiteType {k : Type} [Field k] (V : Variety2 k) (U : V.X.affineOpens) :
    (baseToSections V U).FiniteType := by
  have h : (V.toBase.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType V.toBase inferInstance
      ⟨⊤, isAffineOpen_top _⟩ U le_top
  exact h.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)

private theorem germ_comp_constants_eq_algebraMap {k : Type} [Field k] (V : Variety2 k)
    (U : V.X.affineOpens) [Nonempty U.1] :
    (V.X.germToFunctionField U.1).hom.comp (baseToSections V U) = algebraMap k V.K := by
  rw [V.algebraMap_eq, baseToSections, ← CommRingCat.hom_comp]
  congr 1
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.germToFunctionField,
    TopCat.Presheaf.germ_res]
  rfl

end AffineCoordinatesExist

open AffineCoordinatesExist in
theorem affine_coordinates_exist : AffineCoordinatesExist := by
  intro k _ V U ⟨x, hx⟩
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  let _ : Algebra k Γ(V.X, U.1) := (baseToSections V U).toAlgebra
  have hft : Algebra.FiniteType k Γ(V.X, U.1) := constantsMap_finiteType V U
  obtain ⟨s, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let φ : Γ(V.X, U.1) →ₐ[k] V.K :=
    { (V.X.germToFunctionField U.1).hom with
      commutes' := fun c => congrArg (· c) (germ_comp_constants_eq_algebraMap V U) }
  refine ⟨s, fun i => φ (F (MvPolynomial.X i)), fun f => ?_⟩
  rw [← mem_range_germ_to_function_field_iff U.2, Algebra.adjoin_range_eq_range_aeval]
  have hFa : F = MvPolynomial.aeval fun i => F (MvPolynomial.X i) :=
    MvPolynomial.algHom_ext fun i => by simp
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := hF a
    refine ⟨p, ?_⟩
    change MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p = φ (F p)
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]
  · rintro ⟨p, rfl⟩
    refine ⟨F p, ?_⟩
    change φ (F p) = MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]

end ArithmeticCore.Complete2
