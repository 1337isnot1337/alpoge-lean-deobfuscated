/- Reading edition
Assembles the homogeneous multiplier lemma with transcendence basis data to establish the
stated proposition producing homogeneous polynomial representations of products of span
elements.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.H.HomogeneousPolynomialMultipliers

set_option autoImplicit false
namespace UniformBounds2.LangFieldBounds
theorem multiplierStatement_holds : UniformBounds2.HomogeneousCompletionOfMinor := by
  intro Ω R _ _ _ _ _ κ _ _ y D h M x l J w d hd d0
  exact exists_homogeneous_multiplier_poly w h.tb (toFamily2 Ω x) (fun b => Submodule.subset_span ⟨J b, rfl⟩) hd d0
end UniformBounds2.LangFieldBounds
