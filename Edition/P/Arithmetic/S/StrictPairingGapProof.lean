/- Reading edition
Proves the strict pairing gap statement from the toolkit, pairing nondegeneracy after
extension and the coordinate duality package, for function fields of genus at least three
over algebraically closed fields.
-/

import P.Arithmetic.C.ConstructingGoodFamilyMembers

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3

open IntermediateField curve2 GoodFamilyConstruction

theorem strict_pairing_gap_of_toolkit : GrowthOfScalarDescent := by
  intro hK hV hAux g hg Ω F _ _ _ _ hG
  have := hG.saturated_of_lift_base
  have := hG.saturated_of_lift_base.isAlgClosed2
  have hGProp := hAux g hg Ω F hG
  have hIdHom : IsFunctionFieldBaseChange (AlgHom.id ℂ Ω).toRingHom (RingHom.id F) :=
    scalar_extension_of_surjective _ _ Function.surjective_id fun _ => rfl
  refine ⟨fun σ => ⟨fun h => ?_, fun ⟨j, hj⟩ μ hμ => ?_⟩, fun j => ?_, hGProp.1, ?_,
    exists_field_of_span_eq_top hK hGProp.2.1 hG⟩
  · exact hK.descend g Ω F hG (by omega) σ.toRingEquiv h
  · have hσ : IsFunctionFieldBaseChange σ.toAlgHom.toRingHom (j : F →+* F) :=
      scalar_extension_of_surjective _ _ j.surjective hj
    exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingHom.id F) j hIdHom hσ).symm
  · obtain ⟨x, hx, -⟩ := hG.saturated_of_lift_base.exists_transcendental5
    obtain ⟨D, hD⟩ := hK.saturated_of_lift_base.valMul2 Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
    let X : Frame Ω F := ⟨x, D, hD⟩
    exact hK.hTrivialAut Ω F X (hG.genus_eq ▸ hg) (hV g hg Ω F hG Ω F (AlgHom.id ℂ Ω) _ hIdHom X) j
  · rw [eq_top_iff]
    intro f _
    have hf : f ∈ Submodule.span Ω (semilinearFixedField Ω F : Set F) := hGProp.2.1 ▸ Submodule.mem_top
    have hle : Submodule.span Ω (semilinearFixedField Ω F : Set F) ≤
        (adjoin Ω (semilinearFixedField Ω F : Set F)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin Ω _)
    exact hle hf

end ArithmeticCore.ValuedFunctionFields.Slope3
