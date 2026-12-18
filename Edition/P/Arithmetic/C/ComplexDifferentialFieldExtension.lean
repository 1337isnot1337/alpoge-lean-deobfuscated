/- Reading edition
Builds the algebraic closure of a complex rational function field with a transcendence
basis and embeds any model so its transcendence basis maps to a complex transcendence
basis.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace complex_differential_field_extension

open MvPolynomial

abbrev ComplexRationalFunctionField (n : ℕ) : Type := FractionRing (MvPolynomial (Fin n) ℂ)

abbrev Ω (n : ℕ) : Type := AlgebraicClosure (ComplexRationalFunctionField n)

def T (n : ℕ) (i : Fin n) : Ω n :=
  algebraMap (ComplexRationalFunctionField n) (Ω n) (algebraMap (MvPolynomial (Fin n) ℂ) (ComplexRationalFunctionField n) (X i))

theorem coords_is_transcendence_basis (n : ℕ) : IsTranscendenceBasis ℂ (T n) := by
  have := IsLocalization.isAlgebraic (ComplexRationalFunctionField n) (nonZeroDivisors (MvPolynomial (Fin n) ℂ))
  have h1 : IsTranscendenceBasis ℂ (algebraMap (MvPolynomial (Fin n) ℂ) (ComplexRationalFunctionField n) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) ℂ).algebraMap_comp
  exact h1.algebraMap_comp (S := ComplexRationalFunctionField n) (A := Ω n)

theorem transcendence_basis_of_intermediate_field {E : Type} [Field E] [Algebra ℂ E]
    (F : IntermediateField ℂ E) {ι : Type} (v : ι → F)
    (h : IsTranscendenceBasis ℂ (F.val ∘ v)) : IsTranscendenceBasis ℂ v := by
  refine ⟨h.1.of_comp F.val, fun s hs hvs => ?_⟩
  have hinj : Function.Injective F.val := F.val.injective
  have hs1 : AlgebraicIndependent ℂ (F.val ∘ fun x : s => (x : F)) := hs.map' hinj
  have hIndepImage : AlgebraicIndepOn ℂ id (F.val '' s) :=
    (algebraicIndependent_image hinj.injOn).mp hs1
  have h3 := h.2 (F.val '' s) hIndepImage (by rw [Set.range_comp]; exact Set.image_mono hvs)
  rw [Set.range_comp] at h3
  exact Set.image_injective.mpr hinj h3

end complex_differential_field_extension

open complex_differential_field_extension in
theorem complex_differential_field_extension : ComplexBaseChangeWithTranscendenceBasis := by
  intro L K _ _ _ _ n τ hX hτ
  obtain ⟨X⟩ := hX
  classical
  let E := IntermediateField.adjoin L (Set.range τ)
  have hgi : Function.Injective ((algebraMap (MvPolynomial (Fin n) ℂ) (ComplexRationalFunctionField n)).comp
      (MvPolynomial.map (algebraMap L ℂ))) :=
    (IsFractionRing.injective _ _).comp
      (MvPolynomial.map_injective _ (algebraMap L ℂ).injective)
  let ψ : E →+* Ω n := (algebraMap (ComplexRationalFunctionField n) (Ω n)).comp
    ((IsFractionRing.lift hgi).comp hτ.1.reprField.toRingHom)
  let _ : Algebra E (Ω n) := ψ.toAlgebra
  have : Algebra.IsAlgebraic E K := hτ.isAlgebraic_field
  have : FaithfulSMul E (Ω n) :=
    (faithfulSMul_iff_algebraMap_injective E (Ω n)).mpr ψ.injective
  have : Module.IsTorsionFree E (Ω n) := FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree E K := FaithfulSMul.to_isTorsionFree _ _
  let liftAlg : K →ₐ[E] Ω n := IsAlgClosed.lift
  let liftHom : K →+* Ω n := liftAlg.toRingHom
  have hLiftComm : ∀ e : E, liftHom (e : K) = ψ e := fun e => liftAlg.commutes e
  have hL : ∀ a : L, liftHom (algebraMap L K a) = algebraMap ℂ (Ω n) (algebraMap L ℂ a) := by
    intro a
    have h1 : algebraMap L K a = ((algebraMap L E a : E) : K) := rfl
    rw [h1, hLiftComm]
    show algebraMap (ComplexRationalFunctionField n) (Ω n) (IsFractionRing.lift hgi (hτ.1.reprField (algebraMap L E a))) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L)
      (FractionRing (MvPolynomial (Fin n) L)), IsFractionRing.lift_algebraMap]
    simp only [RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hT : ∀ i, liftHom (τ i) = T n i := by
    intro i
    have hmem : τ i ∈ E := IntermediateField.subset_adjoin L _ ⟨i, rfl⟩
    have h1 : τ i = ((⟨τ i, hmem⟩ : E) : K) := rfl
    rw [h1, hLiftComm]
    have hr : hτ.1.reprField ⟨τ i, hmem⟩ =
        algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L))
          (MvPolynomial.X i) := by
      apply hτ.1.aevalEquivField.injective
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
        MvPolynomial.aeval_X]
      exact congrArg Subtype.val (hτ.1.aevalEquivField.apply_symm_apply _)
    show algebraMap (ComplexRationalFunctionField n) (Ω n) (IsFractionRing.lift hgi (hτ.1.reprField ⟨τ i, hmem⟩)) = _
    rw [hr, IsFractionRing.lift_algebraMap]
    simp [T]
  let A : IntermediateField ℂ (Ω n) := IntermediateField.adjoin ℂ (Set.range (liftHom ∘ X.x))
  have hA : ∀ k, liftHom k ∈ A := by
    let S : Subfield K := A.toSubfield.comap liftHom
    let subfield : IntermediateField L K := S.toIntermediateField (fun a => by
      show liftHom (algebraMap L K a) ∈ A
      rw [hL]
      exact A.algebraMap_mem _)
    have hle : IntermediateField.adjoin L (Set.range X.x) ≤ subfield :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨b, rfl⟩
        exact IntermediateField.subset_adjoin ℂ _ ⟨b, rfl⟩)
    rw [X.coordinatesGenerateField] at hle
    intro k
    exact hle IntermediateField.mem_top
  let φ : K →+* A := liftHom.codRestrict A hA
  refine ⟨A, inferInstance, inferInstance, φ, fun a => ?_, ⟨?_⟩, ?_⟩
  · apply Subtype.ext
    exact hL a
  · refine { M := X.M, x := φ ∘ X.x, x_zero := ?_, x_ne := ?_, coordinatesGenerateField := ?_ }
    · simp [X.x_zero]
    · intro b
      exact (map_ne_zero φ).mpr (X.x_ne b)
    · rw [eq_top_iff]
      intro y _
      have hy : (y : Ω n) ∈
          (IntermediateField.adjoin ℂ (Set.range (φ ∘ X.x))).map A.val := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]
        exact y.2
      rw [← SetLike.mem_coe, IntermediateField.coe_map] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hzEqY : z = y := Subtype.ext hzy
      exact hzEqY ▸ hz
  · apply transcendence_basis_of_intermediate_field A (φ ∘ τ)
    have h1 : A.val ∘ (φ ∘ τ) = T n := funext fun i => hT i
    rw [h1]
    exact coords_is_transcendence_basis n

end ArithmeticCore.imports
