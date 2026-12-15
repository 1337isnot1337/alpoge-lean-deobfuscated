/- Reading edition
Shows that algebraic functions on a smooth proper geometrically integral curve are
constant, using a degree-one criterion for extensions with integral tensor square.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

open scoped TensorProduct in
theorem finrank_eq_one_of_tensor_isDomain (F L : Type) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsDomain (L ⊗[F] L)] : Module.finrank F L = 1 := by
  have : IsArtinianRing (L ⊗[F] L) := IsArtinianRing.of_finite L _
  have hf : IsField (L ⊗[F] L) := IsArtinianRing.isField_of_isDomain _
  let m : L ⊗[F] L →ₐ[F] L := Algebra.TensorProduct.lmul' F
  have hinj : Function.Injective m := by
    let := hf.toField
    exact m.toRingHom.injective
  have hsurj : Function.Surjective m := fun x => ⟨x ⊗ₜ 1, by simp [m]⟩
  let e := LinearEquiv.ofBijective m.toLinearMap ⟨hinj, hsurj⟩
  have h := e.finrank_eq
  rw [Module.finrank_tensorProduct] at h
  have hpos : 0 < Module.finrank F L := Module.finrank_pos
  nlinarith

open CategoryTheory AlgebraicGeometry Limits TensorProduct in
theorem algebraic_functions_constant_proof : AlgebraicFunctionsAreConstant := by
  intro F _ C f hf
  have hint : IsIntegral F f := hf.isIntegral
  obtain ⟨U, hGenericMem, s, hs⟩ := C.X.presheaf.exists_germ_eq (x := genericPoint C.X) f
  obtain ⟨_, ⟨V, hV, rfl⟩, hGenericMemV, hVU⟩ :=
    C.X.isBasis_affineOpens.exists_subset_of_mem_open hGenericMem U.2
  have hVU' : V ≤ U := hVU
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨genericPoint C.X, hGenericMemV⟩⟩
  let A := Γ(C.X, V)
  let a : A := C.X.presheaf.map (homOfLE hVU').op s
  let ψ : F →+* A := ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫
    C.X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
  let : Algebra F A := ψ.toAlgebra
  let g : A →ₐ[F] C.field :=
    { (C.X.presheaf.germ V (genericPoint C.X) hGenericMemV).hom with
      commutes' := fun c => by
        change (C.X.presheaf.germ V _ hGenericMemV).hom (ψ c) = (SmoothCurveData.constants2 C.hom) c
        simp only [ψ, SmoothCurveData.constants2]
        rw [← CommRingCat.comp_apply]
        simp only [Category.assoc, TopCat.Presheaf.germ_res] }
  have hg : Function.Injective g := germ_injective_of_isIntegral _ _ hGenericMemV
  have hga : g a = f := by
    change (C.X.presheaf.germ V _ hGenericMemV).hom (C.X.presheaf.map (homOfLE hVU').op s) = f
    rw [TopCat.Presheaf.germ_res_apply]
    exact hs
  have hp : Polynomial.aeval a (minpoly F f) = 0 := by
    apply hg
    rw [← Polynomial.aeval_algHom_apply, hga, minpoly.aeval, map_zero]
  have : Fact (Irreducible (minpoly F f)) := ⟨minpoly.irreducible hint⟩
  have hp0 : minpoly F f ≠ 0 := minpoly.ne_zero hint
  let L := AdjoinRoot (minpoly F f)
  have : FiniteDimensional F L := (AdjoinRoot.powerBasis hp0).finite
  let j : L →ₐ[F] A := AdjoinRoot.liftAlgHom (minpoly F f) (Algebra.ofId F A) a
    (by simpa [Polynomial.aeval_def] using hp)
  have hj : Function.Injective j := j.toRingHom.injective
  have hP : IsIntegral (pullback C.hom (Spec.map (CommRingCat.ofHom (algebraMap F L)))) :=
    (geometrically_iff_of_commRing.mp (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)))
      (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
  have hcomp : hV.fromSpec ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F A)) := by
    have h1 : C.hom = C.X.toSpecΓ ≫ Spec.map C.hom.appTop ≫
        Spec.map (Scheme.ΓSpecIso (.of F)).inv := by
      rw [← Scheme.isoSpec_Spec_inv, ← Scheme.toSpecΓ_naturality_assoc,
        Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
    rw [h1, ← Category.assoc, hV.fromSpec_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  let ι := Spec.map (CommRingCat.ofHom (algebraMap F L))
  let e : Spec (.of (A ⊗[F] L)) ⟶ pullback C.hom ι :=
    (pullbackSpecIso F A L).inv ≫ (pullback.congrHom hcomp.symm rfl).hom ≫
      (pullbackRightPullbackFstIso C.hom ι hV.fromSpec).inv ≫ pullback.snd _ _
  let t : L ⊗[F] L →ₐ[F] A ⊗[F] L := Algebra.TensorProduct.map j (AlgHom.id F L)
  have ht : Function.Injective t :=
    Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
  have : Nontrivial (L ⊗[F] L) := Module.nontrivial_of_finrank_pos (R := L)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  have : Nontrivial (A ⊗[F] L) := ht.nontrivial
  have : IsOpenImmersion e := by
    have h0 : IsOpenImmersion hV.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hV
    have h1 : IsOpenImmersion (pullback.snd hV.fromSpec (pullback.fst C.hom ι)) := inferInstance
    have h2 : IsOpenImmersion (pullbackRightPullbackFstIso C.hom ι hV.fromSpec).inv :=
      inferInstance
    have h3 : IsOpenImmersion (pullback.congrHom hcomp.symm (rfl : ι = ι)).hom := inferInstance
    have h4 : IsOpenImmersion (pullbackSpecIso F A L).inv := inferInstance
    simp only [e]
    infer_instance
  have : IsIntegral (Spec (.of (A ⊗[F] L))) := isIntegral_of_isOpenImmersion e
  have : IsDomain (A ⊗[F] L) := (affine_isIntegral_iff (.of (A ⊗[F] L))).mp this
  have : IsDomain (L ⊗[F] L) := Function.Injective.isDomain t.toRingHom ht
  have h1 := finrank_eq_one_of_tensor_isDomain F L
  rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim] at h1
  exact minpoly.natDegree_eq_one_iff.mp h1

theorem algebraic_functions_are_constant : AlgebraicFunctionsAreConstant := algebraic_functions_constant_proof

end ArithmeticCore.SmoothCurveData
