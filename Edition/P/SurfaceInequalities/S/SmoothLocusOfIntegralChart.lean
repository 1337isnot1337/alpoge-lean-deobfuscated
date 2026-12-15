/- Reading edition
On an integral scheme over a Dedekind base, relates basic opens to prime ideals and germs
to the function field, then characterizes formal smoothness of stalks inside a chart by
nonvanishing of the chart derivative.
-/

import P.SurfaceInequalities.S.SmoothnessCriterionViaDerivation
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
open CategoryTheory AlgebraicGeometry SmoothCurveData

lemma mem_basicOpen_iff_not_mem_primeIdeal {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (y : U) (a : Γ(X, U)) :
    (y : X) ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf y).asIdeal := by
  let p : Spec Γ(X, U) := hU.primeIdealOf y
  have hp : hU.fromSpec p = y := hU.fromSpec_primeIdealOf y
  rw [← hp]
  change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

lemma generic_point_mem_of_mem2 {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨y, trivial, hy⟩

lemma stalk_germ_to_functionField_eq_generic_germ {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) (g : Γ(X, W)) :
    algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.germ W y hy).hom g) =
      (X.presheaf.germ W (genericPoint X) (generic_point_mem_of_mem2 W y hy)).hom g :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hy ((genericPoint_spec X).specializes trivial) g

theorem chart2 (point_bound_inputs : CurveFoundationInputs) {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : SmoothCurveData E) [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of A)) (e : 𝒳.functionField ≃+* C.field)
    (he : ∀ a, e (constants2 f a) = algebraMap A C.field a) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U))
    (hc : IsAffineChart f U δ) (y : 𝒳) (hy : y ∈ U) :
    (f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a) := by
  obtain ⟨V, h, hU, hV, d, hdProp, hd, -⟩ := hc
  let yPt : U := ⟨y, hy⟩
  have hfy : f y ∈ V := h hy
  let fyPt : V := ⟨f y, hfy⟩
  let R := Γ(Spec (.of A), V)
  let B := Γ(𝒳, U)
  let S := 𝒳.presheaf.stalk (yPt : 𝒳)
  let stalk2 := (Spec (.of A)).presheaf.stalk (fyPt : Spec (.of A))
  let globalSec := Γ(Spec (.of A), ⊤)
  letI : Algebra R B := (f.appLE V U h).hom.toAlgebra
  letI : Algebra B S := (𝒳.presheaf.germ U y hy).hom.toAlgebra
  letI : Algebra R stalk2 := ((Spec (.of A)).presheaf.germ V (f y) hfy).hom.toAlgebra
  have : IsLocalization.AtPrime S (hU.primeIdealOf yPt).asIdeal := hU.isLocalization_stalk yPt
  have : IsLocalization.AtPrime stalk2 (hV.primeIdealOf fyPt).asIdeal := hV.isLocalization_stalk fyPt
  letI : Algebra stalk2 S := (f.stalkMap y).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R stalk2 S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (𝒳.presheaf.germ U y hy).hom ((f.appLE V U h).hom r) =
      (f.stalkMap y).hom (((Spec (.of A)).presheaf.germ V (f y) hfy).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  letI : Algebra S C.field := (e.toRingHom.comp (algebraMap S 𝒳.functionField)).toAlgebra
  have : IsFractionRing S C.field :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  letI : Algebra stalk2 C.field := ((algebraMap S C.field).comp (algebraMap stalk2 S)).toAlgebra
  have : IsScalarTower stalk2 S C.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A globalSec := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  letI : Algebra globalSec stalk2 := ((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom.toAlgebra
  letI : Algebra A stalk2 := ((algebraMap globalSec stalk2).comp (algebraMap A globalSec)).toAlgebra
  have : IsScalarTower A globalSec stalk2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A globalSec := Algebra.FormallyUnramified.of_surjective (Algebra.ofId A globalSec)
    (fun x => ⟨(Scheme.ΓSpecIso (.of A)).hom x, by
      change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom x) = x
      simp⟩)
  have : IsLocalization.AtPrime stalk2 ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_stalk ⟨f y, trivial⟩
  have : Algebra.FormallyEtale globalSec stalk2 := Algebra.FormallyEtale.of_isLocalization
    ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal.primeCompl
  have : Algebra.FormallyUnramified A stalk2 := Algebra.FormallyUnramified.comp A globalSec stalk2
  have : IsScalarTower A stalk2 C.field := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [← he a]
    change e _ = e (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField ((f.stalkMap y).hom
      (((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))))
    have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) (Scheme.Hom.germ_stalkMap f ⊤ y trivial)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    exact congrArg e (stalk_germ_to_functionField_eq_generic_germ (X := 𝒳) (f ⁻¹ᵁ ⊤) y trivial _).symm)
  have hE : Module.finrank C.field Ω[C.field⁄E] = 1 := by
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := point_bound_inputs.separable2 E C.field (point_bound_inputs.baseData13 E C).1
    exact finrank_differentials_eq_one_of_bijective E C.field t (hbij t ht)
  have key := formally_smooth_iff_exists_deriv_not_mem A R stalk2 B S C.field E (hV.primeIdealOf fyPt).asIdeal.primeCompl (hU.primeIdealOf yPt).asIdeal hE
    point_bound_inputs.rank point_bound_inputs.tangent3 d hd
  refine key.trans ?_
  simp only [← hdProp]
  exact exists_congr fun a => (mem_basicOpen_iff_not_mem_primeIdeal hU yPt (d a)).symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
