/- Reading edition
Compares ranks of Kähler differentials under formally unramified maps, fraction fields and
ring isomorphisms. Standard smooth affine charts then show that the function field of a
model has the expected differential rank.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace kaehler_rank_of_model

open CategoryTheory AlgebraicGeometry


open KaehlerDifferential

theorem rank_kaehler_eq_of_formallyUnramified (R S K : Type) [CommRing R] [CommRing S] [Field K] [Algebra R S]
    [Algebra S K] [Algebra R K] [IsScalarTower R S K] [Algebra.FormallyUnramified R S] :
    Module.rank K Ω[K⁄R] = Module.rank K Ω[K⁄S] := by
  have hs := KaehlerDifferential.map_surjective R S K
  have hi : Function.Injective (KaehlerDifferential.map R S K K) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map R S K x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  exact (LinearEquiv.ofBijective _ ⟨hi, hs⟩).rank_eq

theorem formallyUnramified_of_surjective (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Surjective (algebraMap R S)) : Algebra.FormallyUnramified R S :=
  Algebra.FormallyUnramified.of_surjective (Algebra.ofId R S) h

theorem rank_kaehler_fractionRing_eq (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B]
    [Algebra B K] [Algebra A K] [IsScalarTower A B K] [IsDomain B] [IsFractionRing B K]
    [Module.Free B Ω[B⁄A]] :
    Module.rank K Ω[K⁄A] = Module.rank B Ω[B⁄A] := by
  have : Algebra.FormallyEtale B K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  rw [← (tensorKaehlerEquivOfFormallyEtale A B K).rank_eq, Module.rank_baseChange,
    Cardinal.lift_id]

theorem rank_kaehler_eq_of_ringEquiv (R K L : Type) [CommRing R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] (e : K ≃+* L) (he : ∀ r : R, e (algebraMap R K r) = algebraMap R L r) :
    Module.rank K Ω[K⁄R] = Module.rank L Ω[L⁄R] := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r => (he r).symm
  have : Algebra.FormallyEtale K L :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  rw [← (tensorKaehlerEquivOfFormallyEtale R K L).rank_eq, Module.rank_baseChange,
    Cardinal.lift_id]


abbrev functionFieldAlgebra3 {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y) :
    Algebra Γ(Y, ⊤) X.functionField :=
  (f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra

theorem appLE_germ_functionField_eq {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    [Nonempty V] (e : V ≤ f ⁻¹ᵁ U) :
    Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op ≫ f.appLE U V e ≫ X.germToFunctionField V =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  rw [← Category.assoc, Scheme.Hom.map_appLE]
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, Scheme.germToFunctionField, Category.assoc]
  rw [TopCat.Presheaf.germ_res]
  rfl

theorem rank_kaehler_of_standardSmooth {X Y : Scheme.{0}} [IsIntegral X] [IsAffine Y] (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) [Nonempty V] (e : V ≤ f ⁻¹ᵁ U)
    (h : (f.appLE U V e).hom.IsStandardSmooth) (n : ℕ) :
    letI := functionFieldAlgebra3 f
    ((f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n ↔
      Module.rank X.functionField Ω[X.functionField⁄Γ(Y, ⊤)] = n) := by
  let := functionFieldAlgebra3 f
  algebraize [(f.appLE U V e).hom]
  let : Algebra Γ(Y, U) X.functionField :=
    ((f.appLE U V e) ≫ X.germToFunctionField V).hom.toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, V) X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra Γ(Y, ⊤) Γ(Y, U) := (Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom.toAlgebra
  have : IsScalarTower Γ(Y, ⊤) Γ(Y, U) X.functionField := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    change (f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom = _
    rw [← appLE_germ_functionField_eq f e]
    rfl
  have : Algebra.FormallyUnramified Γ(Y, ⊤) Γ(Y, U) := by
    have hu := Scheme.Hom.formallyUnramified_appLE (𝟙 Y) (isAffineOpen_top Y) hU (by simp)
    have heq : Scheme.Hom.appLE (𝟙 Y) ⊤ U (by simp) =
        Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op := by
      simp [Scheme.Hom.appLE]
    rw [heq] at hu
    exact hu
  have : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  have : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V) := h
  change Algebra.IsStandardSmoothOfRelativeDimension n Γ(Y, U) Γ(X, V) ↔ _
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    rank_kaehler_eq_of_formallyUnramified Γ(Y, ⊤) Γ(Y, U), rank_kaehler_fractionRing_eq Γ(Y, U) Γ(X, V)]

theorem rank_kaehler_model_eq {F : Type} [Field F] (C : SmoothCurveData F) (O : ValuationSubring F)
    (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O))
    (e : 𝒳.functionField ≃+* C.field)
    (he : ∀ a : O, e (constants2 t a) = algebraMap F C.field a) :
    letI := functionFieldAlgebra3 t
    Module.rank 𝒳.functionField Ω[𝒳.functionField⁄Γ(Spec (.of O), ⊤)] = 1 := by
  let := functionFieldAlgebra3 t
  have hC : letI := functionFieldAlgebra3 C.hom
      Module.rank C.field Ω[C.field⁄Γ(Spec (.of F), ⊤)] = 1 := by
    obtain ⟨U, hU, V, hV, hx, hle, hs⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom)
        (genericPoint C.X)
    have : Nonempty V := ⟨⟨_, hx⟩⟩
    exact_mod_cast (rank_kaehler_of_standardSmooth C.hom hU hV hle hs.isStandardSmooth 1).mp hs
  let R₁ := Γ(Spec (.of O), ⊤)
  let R₂ := Γ(Spec (.of F), ⊤)
  let : Algebra R₁ C.field := (e.toRingHom.comp (algebraMap R₁ 𝒳.functionField)).toAlgebra
  rw [rank_kaehler_eq_of_ringEquiv R₁ 𝒳.functionField C.field e (fun _ => rfl)]
  let : Algebra O C.field := ((algebraMap F C.field).comp (algebraMap O F)).toAlgebra
  let : Algebra R₁ O := (Scheme.ΓSpecIso (.of O)).hom.hom.toAlgebra
  have : IsScalarTower R₁ O C.field := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    have h := he ((Scheme.ΓSpecIso (.of O)).hom r)
    simp only [constants2, CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [CommRingCat.inv_hom_apply] at h
    exact h
  have : Algebra.FormallyUnramified R₁ O := formallyUnramified_of_surjective _ _ fun a =>
    ⟨(Scheme.ΓSpecIso (.of O)).inv a, by simp [RingHom.algebraMap_toAlgebra]⟩
  rw [rank_kaehler_eq_of_formallyUnramified R₁ O C.field]
  have : IsScalarTower O F C.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified O F :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors O)
  rw [rank_kaehler_eq_of_formallyUnramified O F C.field]
  let := functionFieldAlgebra3 C.hom
  let : Algebra F R₂ := (Scheme.ΓSpecIso (.of F)).inv.hom.toAlgebra
  have : IsScalarTower F R₂ C.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified F R₂ := formallyUnramified_of_surjective _ _ fun a =>
    ⟨(Scheme.ΓSpecIso (.of F)).hom a, by simp [RingHom.algebraMap_toAlgebra]⟩
  rw [rank_kaehler_eq_of_formallyUnramified F R₂ C.field]
  exact hC

end kaehler_rank_of_model

theorem kaehler_rank_of_model : SchemeInputConsequence := by
  intro hMFBound F _ C O _ 𝒳 t i ht hpb
  obtain ⟨-, hCurve, e, he⟩ := hMFBound F C O 𝒳 t i ht hpb
  have hr := _root_.ArithmeticCore.SmoothCurveData.kaehler_rank_of_model.rank_kaehler_model_eq C O 𝒳 t e he
  have : AlgebraicGeometry.Smooth t := ht
  constructor
  intro x
  obtain ⟨U, hU, V, hV, hx, hle, hs⟩ :=
    AlgebraicGeometry.Smooth.exists_isStandardSmooth t x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact ⟨U, hU, V, hV, hx, hle,
    (_root_.ArithmeticCore.SmoothCurveData.kaehler_rank_of_model.rank_kaehler_of_standardSmooth t hU hV hle hs 1).mpr
      (by exact_mod_cast hr)⟩

end ArithmeticCore.SmoothCurveData
