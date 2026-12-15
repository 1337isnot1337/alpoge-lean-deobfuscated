/- Reading edition
Establishes the CM field properties used in the torsion argument, choosing the
multiplicative inverse as the witness in the first part.
-/

import P.AdditionalResults.A.AbelianVarietyUniformBoundStatements

set_option autoImplicit false

open NumberFieldHeights4 NumberField ComplexEmbedding

theorem TorsionPoints2.P.cm_field_properties : TorsionPoints2.CMFieldProperties2 := by
  unfold TorsionPoints2.CMFieldProperties2 TorsionPoints2.IsCM2
  refine ⟨fun ζ hζ => ⟨ζ⁻¹, fun e => ?_⟩, fun F _ hF x hx => ?_⟩
  · obtain ⟨n, hn, hPowOne⟩ := hζ.exists_pow_eq_one
    have h1 : ‖e ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hPowOne, map_one]) hn.ne'
    rw [map_inv₀]
    exact Complex.inv_eq_conj h1
  · rcases hF with hF | hF
    · refine ⟨x, fun e => ?_⟩
      have hr := IsTotallyReal.complexEmbedding_isReal (e.comp (algebraMap F Algebraic2))
      have h' : e x = ((hr.embedding ⟨x, hx⟩ : ℝ) : ℂ) := (hr.coe_embedding_apply ⟨x, hx⟩).symm
      first
        | rw [h', Complex.conj_ofReal]
        | (rw [h']; simp)
    · refine ⟨(IsCMField.complexConj F ⟨x, hx⟩ : Algebraic2), fun e => ?_⟩
      have h := IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F Algebraic2)) ⟨x, hx⟩
      first
        | exact h
        | simpa only [RingHom.comp_apply, IntermediateField.algebraMap_apply] using h
