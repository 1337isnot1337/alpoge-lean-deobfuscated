/- Reading edition
Combines finite coefficient expansions and substitution identities to establish analytic
dependence, convergence and a derivative formula for varying linear substitutions of
forms.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs
import P.Hypersurfaces.M.MatrixSubstitutionAnalyticityAndDerivatives
set_option autoImplicit false

namespace SmoothHypersurfaces2.OperatorModel

theorem substitution_calculus_of_coeff_bounds : FoundationalBounds → SubstAlgebraLaws → SubstAnalyticLaws := by
  intro sz sl n d
  obtain ⟨-, ⟨s, -, hs⟩, -, hHomogBound⟩ := sz n d
  have hom : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (F : ComplexPolynomial n), F.IsHomogeneous d → (subst g F).IsHomogeneous d := fun g F => (sl ℂ n d g 1 F).2.2.1
  have hs' := fun F h => (hs F h).1
  exact ⟨fun g Φ t₀ hg h => ⟨JacobianTransfer.analytic_at_coeff_subst hs' hg h, h.2.mono fun t => hom _ _⟩, fun T l g g₀ Φ F hg h => ⟨hom _ _ h.1, h.2.1.mono fun t => hom _ _, JacobianTransfer.tendsto_coeff_subst hs' hg h⟩,
    fun g Y Φ η t₀ h v => JacobianTransfer.has_deriv_subst_and_varying_subst hs' g Y h v ((hHomogBound Φ t₀ h).2.2 η v).1⟩

end SmoothHypersurfaces2.OperatorModel
