/- Reading edition
Proves every function field element is a ratio of stalk elements with nonzero denominator,
using an affine open chart and injectivity of the base ring into its fraction field.
-/

module
public import P.AbelianHeights.G.GenericFiberMapProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth

open CategoryTheory AlgebraicGeometry Limits

public theorem regular_fraction_on_affine2 : FunctionFieldFractionsOfStalk := by
  intro L R _ _ _ _ _ A 𝒩 z h x
  haveI := genericMap_isAffineHom 𝒩
  have hFracInj := IsFractionRing.injective R L
  obtain ⟨_, ⟨U, hU, rfl⟩, hZMemU, -⟩ :=
    𝒩.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let V := 𝒩.generic2 ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage 𝒩.generic2
  haveI : Nonempty V := ⟨⟨_, h.mem_open U.isOpen hZMemU⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen A.toOver.left V hV
  have hiso := isIso_pushoutSection_of_isAffineOpen 𝒩.isPullback (US := ⊤)
    (UT := Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) (UX := U) (UY := V)
    le_rfl (by simp) (by simp [V]) (isAffineOpen_top _) (by simpa using isAffineOpen_top _) hU
  have hpo := (isIso_pushoutSection_iff ..).mp hiso
  let rToSections : CommRingCat.of R ⟶ Γ(𝒩.left, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appLE ⊤ U (by simp)
  let fL : CommRingCat.of L ⟶ Γ(A.toOver.left, V) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) V
      (by simp)
  have hPushout : IsPushout rToSections (CommRingCat.ofHom (algebraMap R L)) (𝒩.generic2.app U) fL :=
    hpo.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) (by simp [rToSections])
      (by
        rw [← Scheme.Hom.app_eq_appLE]
        exact Scheme.ΓSpecIso_naturality _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE])
      (by simp [fL])
  letI : Algebra R Γ(𝒩.left, U) := rToSections.hom.toAlgebra
  letI : Algebra L Γ(A.toOver.left, V) := fL.hom.toAlgebra
  letI : Algebra Γ(𝒩.left, U) Γ(A.toOver.left, V) := (𝒩.generic2.app U).hom.toAlgebra
  letI : Algebra R Γ(A.toOver.left, V) := (rToSections ≫ 𝒩.generic2.app U).hom.toAlgebra
  haveI : IsScalarTower R Γ(𝒩.left, U) Γ(A.toOver.left, V) := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L Γ(A.toOver.left, V) :=
    .of_algebraMap_eq fun r => congrArg (fun f => f.hom r) hPushout.w
  have hIP : Algebra.IsPushout R Γ(𝒩.left, U) L Γ(A.toOver.left, V) :=
    CommRingCat.isPushout_iff_isPushout.mp hPushout
  haveI := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) L).mpr hIP
  let ι := algebraMap Γ(A.toOver.left, V) A.functionField2
  let j := (𝒩.generic2.app U).hom
  have hψ (s : Γ(𝒩.left, U)) : (stalkToFunctionField 𝒩 h).hom (𝒩.left.presheaf.germ U z hZMemU s) = ι (j s) :=
    stalkToFunctionField_germ 𝒩 h U hZMemU s
  have hunit (r : R) (hr : r ∈ nonZeroDivisors R) : ι (j (algebraMap R Γ(𝒩.left, U) r)) ≠ 0 := by
    have e1 : j (algebraMap R Γ(𝒩.left, U) r) = algebraMap L Γ(A.toOver.left, V) (algebraMap R L r) :=
      congrArg (fun f => f.hom r) hPushout.w
    rw [e1]
    intro h0
    have hinj : Function.Injective (ι.comp (algebraMap L Γ(A.toOver.left, V))) := RingHom.injective _
    exact nonZeroDivisors.ne_zero hr
      ((injective_iff_map_eq_zero _).mp hFracInj _ ((injective_iff_map_eq_zero _).mp hinj _ h0))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(A.toOver.left, V)) x
  obtain ⟨⟨a0, hA0Mem⟩, ha⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) a
  obtain ⟨⟨bDenom, hBDenMem⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) (b : Γ(A.toOver.left, V))
  obtain ⟨preA, hra, hMapA⟩ := Submonoid.mem_map.mp hA0Mem.2
  obtain ⟨preB, hPreBMem, hmb⟩ := Submonoid.mem_map.mp hBDenMem.2
  have ha' : j a0 = a * j hA0Mem := ha.symm
  have hb' : j bDenom = b * j hBDenMem := hb.symm
  have hIotaBNe : ι (b : Γ(A.toOver.left, V)) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨𝒩.left.presheaf.germ U z hZMemU (a0 * hBDenMem), 𝒩.left.presheaf.germ U z hZMemU (bDenom * hA0Mem), ?_, ?_⟩
  · rw [hψ, map_mul, hb', map_mul, map_mul, ← hMapA, ← hmb]
    exact mul_ne_zero (mul_ne_zero hIotaBNe (hunit preB hPreBMem)) (hunit preA hra)
  · rw [hψ, hψ]
    simp only [map_mul]
    rw [hb', ha']
    simp only [map_mul]
    rw [← hab]
    ring

end ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth
