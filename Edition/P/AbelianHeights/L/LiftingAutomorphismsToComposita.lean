/- Reading edition
Lifts each base field automorphism of a finite extension to an automorphism of the
compositum fixing the image of the other field pointwise.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria
import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open scoped TensorProduct

private theorem exists_lift_of_independent_generators {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (hsq : φ.comp (algebraMap K E) = (algebraMap L E').comp (algebraMap K L))
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x))
    (hClosureTop3 : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤)
    (γ : L ≃ₐ[K] L) : ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  let _ : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φK : E →ₐ[K] E' := { φ with commutes' := fun r => RingHom.congr_fun hsq r }
  let A := φK.fieldRange
  let basisE := Module.Basis.ofVectorSpace K E
  let basisA : Module.Basis _ K A := basisE.map (AlgEquiv.ofInjectiveField φK).toLinearEquiv
  have hab : ∀ i, A.val (basisA i) = φ (basisE i) := fun i => rfl
  have hLinIndep : LinearIndependent L (φ ∘ basisE) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := hli s.card (basisE ∘ Subtype.val ∘ s.equivFin.symm)
      (basisE.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 h
  have hdis : A.LinearDisjoint L := by
    refine IntermediateField.LinearDisjoint.of_basis_left basisA ?_
    convert hLinIndep using 1
    exact funext hab
  let rangeField := (IsScalarTower.toAlgHom K L E').fieldRange
  have hFinDim : FiniteDimensional K rangeField :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L E')).toLinearEquiv.finiteDimensional
  have hSupTop : A ⊔ rangeField = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) :=
      hClosureTop3 ▸ Subfield.mem_top y
    refine (Subfield.closure_le (t := (A ⊔ rangeField).toSubfield)).2 ?_ hy
    rintro y (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact (le_sup_right : rangeField ≤ A ⊔ rangeField) ⟨a, rfl⟩
    · exact (le_sup_left : A ≤ A ⊔ rangeField) ⟨x, rfl⟩
  have hsup : A.toSubalgebra ⊔ (IsScalarTower.toAlgHom K L E').range = ⊤ := by
    rw [← AlgHom.fieldRange_toSubalgebra, ← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right,
      hSupTop, IntermediateField.top_toSubalgebra]
  let Φ := hdis.mulMapLeftOfSupEqTop hsup
  have hΦ : ∀ (u : A.toSubalgebra) (v : (IsScalarTower.toAlgHom K L E').range),
      Φ (u ⊗ₜ[K] v) = (u : E') * v := fun _ _ => rfl
  let eL := AlgEquiv.ofInjective (IsScalarTower.toAlgHom K L E') (algebraMap L E').injective
  let conjugateEquiv := eL.symm.trans (γ.trans eL)
  let T := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) conjugateEquiv
  refine ⟨Φ.symm.toRingEquiv.trans (T.toRingEquiv.trans Φ.toRingEquiv), fun x => ?_, fun a => ?_⟩
  · have h1 : Φ.symm (φ x) =
        (⟨φ x, x, rfl⟩ : A) ⊗ₜ[K] (1 : (IsScalarTower.toAlgHom K L E').range) := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp
  · have h1 : Φ.symm (algebraMap L E' a) = (1 : A) ⊗ₜ[K] eL a := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp only [OneMemClass.coe_one, one_mul]
      rfl
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp [conjugateEquiv, eL]
    rfl


theorem compositum_automorphism_lift : compositumAutomorphismLift := by
  intro K L E E' _ _ _ _ _ _ _ _ φ h γ
  obtain ⟨hsq, hli, hClosureTop3⟩ := h
  refine exists_lift_of_independent_generators φ hsq ?_ hClosureTop3 γ
  intro n x hx
  have e1 : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e2 : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have h := hli n x
  rw [e1, e2] at h
  exact h hx

end ArithmeticCore.AbelianHeights2
