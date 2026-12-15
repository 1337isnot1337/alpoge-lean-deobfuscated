/- Reading edition
Combines arithmetic inputs, point evaluation and marked basis changes to construct a
geometrically good marked model from an injective family of algebra characters.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.M.MarkedReductionAtFinitePlaces
import P.GeometricBounds.P.PointedSmoothDiskFromScaledBounds

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2

open ArithmeticCore.MilnorWood2 ArithmeticCore.MilnorWood2.Genus2 ArithmeticCore.MilnorWood2.StepBounds
open MarkedReductionTransfer PointedSmoothDisk

theorem marked_model_from_algebra_characters : AlgebraCharacterModelReduction := by
  intro fieldInputs auxInputs hInput18 F _ _ g n A χ hg hA hχ
  obtain ⟨C, Φ, hStd, hCe, hNLarge, hCProp, hΦ, hCA, -⟩ := fieldInputs.cells.hModelReduction F g A hg hA
  let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have hPhiMem : ∀ a : A, Φ a.1 ∈ C.ring := fun a => by
    rw [← hCA]
    exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
  have hκ : ∀ a : A, κ ⟨Φ a.1, hPhiMem a⟩ = a := fun a => Subtype.ext (by simp [κ])
  choose p hp hvAux6 using fun i => (auxInputs F g C hStd).1 ((χ i).comp κ)
  have hChiValue2 : ∀ i (a : A), χ i a = nonpositiveCoeffPairing (p i) (Φ a) := fun i a => by
    rw [← hvAux6 i ⟨Φ a.1, hPhiMem a⟩, AlgHom.comp_apply, hκ]
  have hInjective : Function.Injective p := by
    intro i j hij
    refine hχ (AlgHom.ext fun a => ?_)
    rw [hChiValue2, hChiValue2, hij]
  refine ⟨⟨C, p⟩, ⟨⟨hStd, hCe, hNLarge, rfl⟩, hStd, hp⟩, ?_, fun w hw => ?_, ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(hCProp L ρ).1 ⟨(), by simp⟩, fun i j hij => hInjective ?_⟩, fun _ => ⟨(), by simp⟩⟩
    funext k
    exact ρ.injective (congrFun hij k)
  · exact marked_filtration_of_marked_reduction fieldInputs auxInputs χ hg hA C Φ hStd hΦ hCA p hp hChiValue2 w hw
  · intro E _ _ D Ψ μ v hD hiso hμ hb
    exact pointed_smooth_disk_of_scaled_bounds fieldInputs auxInputs χ C Φ hStd hΦ hCA p hp hChiValue2 D Ψ μ v hD hiso hμ hb

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
