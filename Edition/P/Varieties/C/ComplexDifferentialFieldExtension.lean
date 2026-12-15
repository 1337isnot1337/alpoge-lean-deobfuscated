/- Reading edition
Embeds a differential field over an algebraically closed subfield of ℂ into a field over
ℂ, compatibly with derivations and valuation rings, so that k-linearly independent complex
combinations detect integrality.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.A.AlgebraicallyClosedBaseChange

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2

theorem complex_embedding_consequence : DirectionsIncluded → complexDifferentialFieldExtension := by
  intro o k E _ _ _ _ _ p τ δ hb
  have _i : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨L, _, _, _, _, j, top, ht⟩ := UniformBounds2.FieldTensorLift.exists_base_change_field hb.basis ℂ
  have hSpan := UniformBounds2.FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq j hb.basis top ht
  obtain ⟨δ', hδ⟩ := (o.latticeInput ℂ L).2.1 p _ hSpan
  refine ⟨L, inferInstance, inferInstance, j.toRingHom, δ',
    ⟨AlgClosedBaseChange.fg_of_adjoin_range_top j hb.fg top, hSpan.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds2.FieldTensorLift.curve_valuation_ratio_cases j hb.basis top), hδ⟩,
    fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c), fun a x => ?_, top,
    fun x hx => AlgClosedBaseChange.mem_span_of_integral_everywhere j hb.fg hb.basis hSpan top x hx, fun O hO => ?_⟩
  · let _i : Algebra E L := j.toRingHom.toAlgebra
    have _i : IsScalarTower k E L := .of_algebraMap_eq fun c => (j.commutes c).symm
    have h := ((o.latticeInput k L).2.2 E).2 p τ δ hb.basis hb.dual ((δ' a).restrictScalars k) x
    have h' : δ' a (j x) = ∑ b, j (δ b x) * δ' a ((j ∘ τ) b) := h
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  · obtain ⟨O', h1, h2, h3⟩ := AlgClosedBaseChange.exists_valuationSubring_extension_linIndep j (UniformBounds2.FieldTensorLift.tensorLift_injective2 (F := ℂ) AlgClosedBaseChange.hSign5 j hb.basis hSpan) O hO
    refine ⟨O', h1, SetLike.ext fun x => ⟨fun hx => ?_, h2 x⟩, h3⟩
    refine h3 1 (fun _ => 1) (fun _ => x) (linearIndependent_unique_iff.2 one_ne_zero) ?_ 0
    rw [Fin.sum_univ_one, one_smul]
    exact hx

end ProjectiveVarieties2
