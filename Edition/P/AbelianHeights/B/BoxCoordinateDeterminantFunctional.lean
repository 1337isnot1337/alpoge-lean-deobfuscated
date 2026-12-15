/- Reading edition
Defines a linear functional on forms via a determinant with one replaced column, proves
additivity, homogeneity, vanishing on derivative vectors, and its transformation under
compatible morphisms of models.
-/

module
public import P.AbelianHeights.A.AtlasRelationAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open SlotRelation Matrix

variable {k : Type} [Field k] {𝒮 : ProductCompatibility k} {T : Type} [CommRing T] [Algebra k T] (M : ImportedModel 𝒮 T)

theorem boxCoord_eq_det_updateCol (l : FunctionDualIndex 𝒮) (ω : M.dualNumberDatum.forms2) :
    augmentedFormDet M l ω = (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.dualFormData.form (l.2 i) (j.elim 0 fun b => M.dualNumberDatum.derivVector (M.dualFormData.func (l.1 b)))) none
      fun i => M.dualFormData.form (l.2 i) ω).det := by
  unfold augmentedFormDet
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply]

theorem boxCoord_add (l : FunctionDualIndex 𝒮) (ω ω' : M.dualNumberDatum.forms2) : augmentedFormDet M l (ω + ω') = augmentedFormDet M l ω + augmentedFormDet M l ω' := by
  have h : (fun i => M.dualFormData.form (l.2 i) (ω + ω')) =
      (fun i => M.dualFormData.form (l.2 i) ω) + fun i => M.dualFormData.form (l.2 i) ω' :=
    funext fun i => map_add _ _ _
  rw [boxCoord_eq_det_updateCol, boxCoord_eq_det_updateCol, boxCoord_eq_det_updateCol M l ω', h, det_updateCol_add]

theorem boxCoord_smul (l : FunctionDualIndex 𝒮) (t : T) (ω : M.dualNumberDatum.forms2) : augmentedFormDet M l (t • ω) = t * augmentedFormDet M l ω := by
  have h : (fun i => M.dualFormData.form (l.2 i) (t • ω)) = t • fun i => M.dualFormData.form (l.2 i) ω :=
    funext fun i => map_smul _ _ _
  rw [boxCoord_eq_det_updateCol, boxCoord_eq_det_updateCol, h, det_updateCol_smul]

def boxCoordLinear (l : FunctionDualIndex 𝒮) : M.dualNumberDatum.forms2 →ₗ[T] T where
  toFun := augmentedFormDet M l
  map_add' := boxCoord_add M l
  map_smul' := boxCoord_smul M l

@[simp] theorem boxCoordLinear_apply (l : FunctionDualIndex 𝒮) (ω : M.dualNumberDatum.forms2) : boxCoordLinear M l ω = augmentedFormDet M l ω := rfl

theorem boxCoord_derivVector_eq_zero (l : FunctionDualIndex 𝒮) (z : M.dualNumberDatum.poleBoundedSubmodule2 𝒮.order) :
    augmentedFormDet M l (M.dualNumberDatum.derivVector z) = 0 := by
  have h := M.dual_form_orthonormal (fun j => Option.elim (finSuccEquiv 𝒮.rank j) z fun b => M.dualFormData.func (l.1 b))
    fun i => l.2 (finSuccEquiv 𝒮.rank i)
  rw [augmentedFormDet, ← det_submatrix_equiv_self (finSuccEquiv 𝒮.rank)]
  convert h using 2
  ext i j
  simp only [submatrix_apply, of_apply]
  cases finSuccEquiv 𝒮.rank j <;> rfl

theorem map_boxCoord_of_compatible {T' : Type} [CommRing T'] [Algebra k T'] {M' : ImportedModel 𝒮 T'}
    {φ : M.dualNumberDatum.Morphism2 M'.dualNumberDatum} {u v : T'} (hc : M.dualFormData.FormsCompatible M'.dualFormData φ u v) (l : FunctionDualIndex 𝒮)
    (ω : M.dualNumberDatum.forms2) : φ.onBase2 (augmentedFormDet M l ω) = u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * augmentedFormDet M' l (φ.push ω) := by
  have hdiff : ∀ γ j, φ.onBase2 (M.dualFormData.form γ (M.dualNumberDatum.derivVector (M.dualFormData.func j))) =
      v * u * M'.dualFormData.form γ (M'.dualNumberDatum.derivVector (M'.dualFormData.func j)) := by
    intro γ j
    have hz : (⟨φ.onFun (M.dualFormData.func j), φ.onFun_mem_regularFunctions (M.dualFormData.func j).2⟩ :
        M'.dualNumberDatum.poleBoundedSubmodule2 𝒮.order) = u • M'.dualFormData.func j := Subtype.ext (hc.1 j)
    rw [hc.2, φ.push_derivVector, hz, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hM : φ.onBase2.mapMatrix (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.dualFormData.form (l.2 i) (j.elim ω fun b => M.dualNumberDatum.derivVector (M.dualFormData.func (l.1 b)))) =
      Matrix.of fun i j => (Option.elim j v fun _ => v * u) *
        (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
          M'.dualFormData.form (l.2 i) (j.elim (φ.push ω) fun b => M'.dualNumberDatum.derivVector (M'.dualFormData.func (l.1 b)))) i j := by
    ext i (_ | b)
    · simp [hc.2]
    · simp [hdiff]
  rw [augmentedFormDet, RingHom.map_det, hM, det_mul_row, Fintype.prod_option]
  simp only [Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin, augmentedFormDet]
  ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
