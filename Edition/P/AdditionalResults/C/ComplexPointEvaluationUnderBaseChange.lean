/- Reading edition
Shows that precomposing a complex scheme point with the spectrum map of a field
endomorphism transports section evaluation by that endomorphism.
-/

import P.AdditionalResults.N.NormalizedComplexExponentialMap

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic
variable {f f' : ℂ → ℂ → ℂ}
namespace ComplexPointBaseChange

theorem eval_commutes_with_ring_hom {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (Hypotheses.specMap2 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, Hypotheses.ev (Hypotheses.specMap2 σ ≫ x) U s = σ (Hypotheses.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : Hypotheses.specMap2 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (Hypotheses.specMap2 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [Hypotheses.ev, Hypotheses.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (Hypotheses.specMap2 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end ComplexPointBaseChange

end ThetaArithmetic.T
