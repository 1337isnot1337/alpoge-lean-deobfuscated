/- Reading edition
Shows that a general-type property passes along base changes compatible with a ring map
when the image generates, and assembles several hypotheses into a Galois action statement
on domain points.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.L.LinearlyDisjointBaseChangeDescent
import P.AdditionalResults.I.IntermediateFieldsAndOrbitDegreeBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.CommonExtensionBounds
open IntermediateField GT Set

lemma frobeniusRootMatrix (hS : GeneralTypeStableUnderBaseChange) {F F' W W' : Type} [Field F] [CharZero F] [Field F'] [Field W] [Field W'] [Algebra F W] [Algebra F' W']
    (s : F →+* F') (β : W →+* W') (h : ∀ c, β (algebraMap F W c) = algebraMap F' W' (s c)) (hW : GeneralType2 F W)
    (hg : adjoin F' (range β) = ⊤) : GeneralType2 F' W' := by
  let _ := s.toAlgebra
  let _ : Algebra F W' := ((algebraMap F' W').comp s).toAlgebra
  have : IsScalarTower F F' W' := .of_algebraMap_eq fun _ => rfl
  let j : W →ₐ[F] W' := ⟨β, h⟩
  exact hS F F' W' W j hW (fg_top_of_generating_embedding j hg hW.1) (isAlgebraic_of_eq_top2 _ hg)

theorem is_galois_of_algebraic_alg_closed (hT : UniformBounds2.BaseChangeProperties2) (hC : UniformBounds2.HolomorphicCoordinateHeightComparison) (hS : UniformBounds2.GeneralTypeStableUnderBaseChange) (hD : UniformBounds2.GeneralTypeDescends) : UniformBounds2.GeneralTypeSubfieldsBoundedByDescent := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ hfg hG hF W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨-, hl, he⟩ := hT.1 k F L K j hfg hG hF
  have hf : ∀ C : IntermediateField k K, C.FG := fun C => GT.IntermediateFieldTheory.fg_of_le_of_fg le_top hfg
  obtain ⟨C, ι, _, α, hα, h1, h2⟩ := exists_intermediateField_adjoin_eq_iSup_image j hF.1 (fun s => he F L j s hF) hf W
  have h3 : GeneralType2 F (⨆ i, adjoin F (α i '' W) :) := hC F L ι (fun i => adjoin F (α i '' W)) fun i => by
    obtain ⟨s, hs⟩ := hα i
    obtain ⟨β, h4, h5⟩ := exists_image_restriction_generating (α i) W
    exact frobeniusRootMatrix hS s β (fun c => Subtype.ext ((h4 _).trans (hs c))) hW h5
  rw [h1] at h3
  obtain ⟨j', h4⟩ := exists_restrict_trdeg_eq j hl C
  exact ⟨C, hD k F _ C j' (fg_top_of_fg C (hf C)) h4 h3, h2⟩

end UniformBounds2.CommonExtensionBounds
