/- Reading edition
Defines a monotone transfer of extended subobjects through a power equivalence and
Frobenius lift, proving compatibility with dimension, block sums, intersections, group
actions and scaled relation defects.
-/

import P.NumberFields.P.PowerAndScalarRestrictionCompatibilityPart3

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : TensorIdentityEquivalence (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def EquivariantScalarExtension.restrictScalarsSub (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.placeImage ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.placeImage ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace EquivariantScalarExtension

@[simp] theorem transport_restrictScalarsSub (S : E.B.M.Sub ι) : h.e ι (E.restrictScalarsSub ℓ h ι S) = A.placeImage ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem restrictScalarsSub_saturated_growth (S : E.B.M.Sub ι) : T'.isIntegralSaturated (E.restrictScalarsSub ℓ h ι S) ∧ T'.growthRate (E.restrictScalarsSub ℓ h ι S) = FiniteRankModel.size2 S := by
  refine ⟨(h.isIntegralSaturated_transport_iff _).2 (by rw [transport_restrictScalarsSub]; exact (A.pure2 ℓ _).1), ?_⟩
  have key := h.growthRate_transport (E.restrictScalarsSub ℓ h ι S)
  rw [transport_restrictScalarsSub, (A.pure2 ℓ _).2, E.st.size2] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem restrictScalarsSub_blockSum (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.restrictScalarsSub ℓ h (ι ⊕ κ) (S.blockSum S') = (E.restrictScalarsSub ℓ h ι S).blockSum (E.restrictScalarsSub ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.embed_block_sum, transport_restrictScalarsSub, transport_restrictScalarsSub, transport_restrictScalarsSub, E.st.embed_block_sum, ← top_inf_eq ((E.st.e ι S).comap2 _),
    ← SubmodulePresentations.castMatrix_selectionMatrix (R := ℚ), ← SubmodulePresentations.castMatrix_selectionMatrix (R := ℚ), A.frobeniusLift_comap, A.frobeniusLift_comap,
    show A.placeImage ℓ ⊤ = _ from (A.placeEmbedding ℓ).lift_top2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  have h1 := (SubmoduleModel.Sub.mem_comap_reindex.1 hx.1)
  have h2 := (SubmoduleModel.Sub.mem_comap_reindex.1 hx.2)
  rw [SubmoduleModel.Sub.mem_step_iff_fixed]
  rintro ⟨j | j, m⟩
  · exact SubmoduleModel.Sub.mem_step_iff_fixed.1 ((A.pure2 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SubmoduleModel.Sub.mem_step_iff_fixed.1 ((A.pure2 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem restrictScalarsSub_inf_comap (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.restrictScalarsSub ℓ h ι (S ⊓ S'.comap2 (intMatrixCast 𝔽 t)) = E.restrictScalarsSub ℓ h ι S ⊓ (E.restrictScalarsSub ℓ h κ S').comap2 t := by
  apply (h.e ι).injective
  rw [transport_restrictScalarsSub, map_inf, E.st.transport_comap_intMatrix, A.frobeniusLift_comap, map_inf, h.comap, transport_restrictScalarsSub, transport_restrictScalarsSub]

theorem restrictScalarsSub_action_compat (a : T'.GroupAction2 (finiteRenamingGroup CoordSlot))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAction ℓ).app g (h.e ι S)) (g : finiteRenamingGroup CoordSlot) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.restrictScalarsSub ℓ h ι S) = E.restrictScalarsSub ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, transport_restrictScalarsSub, transport_restrictScalarsSub, A.actionCompat, E.act]

theorem rel_restrictScalarsSub_eq_defect (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.restrictScalarsSub ℓ h κ (S.map (intMatrixCast 𝔽 t))) ((E.restrictScalarsSub ℓ h ι S).map t) =
      A.localMapDefect ℓ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.restrictScalarsSub ℓ h κ (S.map (intMatrixCast 𝔽 t))) ((E.restrictScalarsSub ℓ h ι S).map t)
  rw [Fintype.card_fin, transport_restrictScalarsSub, h.map, transport_restrictScalarsSub, E.st.transport_map_intMatrix] at key
  exact key

end EquivariantScalarExtension
end ArithmeticCore.NumberFields
