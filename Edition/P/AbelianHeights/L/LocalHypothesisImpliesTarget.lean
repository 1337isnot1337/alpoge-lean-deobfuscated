/- Reading edition
Shows that a localization-type hypothesis implies the target proposition by checking three
components for arbitrary rings, fields, index types and points. Both propositions are only
named in the excerpt.
-/

module
public import P.AbelianHeights.L.LocalizationStabilityStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

theorem local_hypothesis_implies_target : chartPropertiesFromEquiv := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] chart2 B y c ≃ₐ[B] L ⊗[A] chart2 A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have hSymmCoord : f.symm ⟨_, coord_div_coord_mem_chart y a c⟩ = (1 : B) ⊗ₜ ⟨_, coord_div_coord_mem_chart y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, coord_div_coord_mem_chart y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, coord_div_coord_mem_chart y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, coord_div_coord_mem_chart y a c⟩ : chart2 B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, hSymmCoord]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : chart2 A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end ArithmeticCore.AbelianHeights2.LogChartPatching
