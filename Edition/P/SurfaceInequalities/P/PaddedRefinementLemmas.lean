/- Reading edition
Proves monotonicity of ratio-closed finite sets, existence of a common such set for two
nonzero families, preservation of nonzeroness under ring maps, and the pairing value
identity for good forms.
-/

import P.SurfaceInequalities.I.IntersectionPairingConstructionSteps
import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ] {t : Ω}

omit [Fintype ι] in
theorem ContainsSectionRatios.mono {Φ Φ' : Finset F} {s : ι → F} (h : ContainsSectionRatios Φ s) (hΦ : Φ ⊆ Φ') : ContainsSectionRatios Φ' s :=
  ⟨h.1, fun i j => hΦ (h.2 i j)⟩

theorem exists_finset_containing_section_ratios {s : ι → F} (hs : s ≠ 0) : ∃ Φ, ContainsSectionRatios Φ s :=
  ⟨Finset.univ.image fun p : ι × ι => s p.1 / s p.2, hs,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

theorem exists_common_padded_refinement {s : ι → F} {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) : ∃ Φ, ContainsSectionRatios Φ s ∧ ContainsSectionRatios Φ s' := by
  obtain ⟨Φ, h⟩ := exists_finset_containing_section_ratios hs
  obtain ⟨Φ', h'⟩ := exists_finset_containing_section_ratios hs'
  exact ⟨Φ ∪ Φ', h.mono Finset.subset_union_left, h'.mono Finset.subset_union_right⟩

theorem Good.mono {Φ Φ' : Finset F} {s : ι → F} {σ : F} (h : Good L t Φ' s σ) (hΦ : Φ ⊆ Φ') : Good L t Φ s σ :=
  ⟨h.1, h.2.1, fun b => let ⟨S, M, r, h₁, h₂, h₃⟩ := h.2.2 b; ⟨S, M, r, h₁, h₂.mono hΦ, h₃⟩⟩

variable {K : Type} [Field K] [Algebra Ω K] {x : K} {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ}

theorem exists_weight_level_set_eq_single {s : ι → K} (hs : s ≠ 0) : ∃ T : Scheme2 K, T.1 = Finset.univ.image s ∧ localSelection s = Finsupp.single T 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact ⟨⟨_, h⟩, rfl, dif_pos h⟩

omit [Fintype ι] in
theorem comp_ring_hom_ne_zero {F' : Type} [Field F'] (j : F →+* F') {s : ι → F} (hs : s ≠ 0) : j ∘ s ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  exact Function.ne_iff.2 ⟨i, (map_ne_zero j).2 hi⟩

theorem AgreesOnGenerators.intersectionValue (h : AgreesOnGenerators L t x B) (C : Sub Ω x) {s : ι → C.F} {s' : κ → C.F} {Φ : Finset C.F} {σ : C.F}
    (hs : ContainsSectionRatios Φ s) (hs' : ContainsSectionRatios Φ s') (hσ : Good L t Φ s σ) : finrank Ω⟮C.y⟯ C.F *
      B (localSelection (algebraMap C.F K ∘ s')) (localSelection (algebraMap C.F K ∘ s)) = Inter.intersectionValue L t s' s σ := by
  obtain ⟨T, hT, e⟩ := exists_weight_level_set_eq_single (comp_ring_hom_ne_zero (algebraMap C.F K) hs.1)
  obtain ⟨T', hT', e'⟩ := exists_weight_level_set_eq_single (comp_ring_hom_ne_zero (algebraMap C.F K) hs'.1)
  rw [e, e']
  exact h T' T C ι κ s s' Φ σ hT.symm hT'.symm hs hs' hσ

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
