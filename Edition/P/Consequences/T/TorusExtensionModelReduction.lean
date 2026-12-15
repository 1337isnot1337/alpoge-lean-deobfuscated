/- Reading edition
Uses a change of projective presentation to reduce the construction of models for torus
extensions to the infinitesimal form existence hypothesis.
-/

module
public import P.Consequences.R.RefineTorusExtensionForLocalSections
public import P.Consequences.P.ProjectiveLogFormsFromNaturalSections

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2

theorem extension_model_of_infinitesimal_forms : DeriveTorusExtensionModel := by
  intro hF k _ r ι ρ hρ T hT t X
  obtain ⟨r₁, n₁, ρ₁, T₁, X₁, φ₁, hRhoSpec, hT₁, hφ₁, hX₁⟩ := X.exists_equiv_extension_with_sections hρ hT
  obtain ⟨r', n, ρ', T', φ, o, e, ω, h, hSpec, hφ, h0, hΛ, hmo⟩ := X₁.projective_model_of_natural_sections hF hRhoSpec hT₁ hX₁
  refine ⟨r', n, ρ', T', fun R _ _ => (φ₁ R).trans (φ R), o, e, ω, h, hSpec, ?_, h0, hΛ, hmo⟩
  intro R S _ _ _ _ f P
  simp only [AddEquiv.trans_apply, hφ₁, hφ]

end ArithmeticResults.LogCotangent2
