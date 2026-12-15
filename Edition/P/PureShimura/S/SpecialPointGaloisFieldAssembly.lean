/- Reading edition
Combines countability and density of special points with a further input to show Galois
actions at special points factor through suitable number fields with good reduction
behavior.
-/

import P.PureShimura.A.AlgebraicThetaRatiosGiveSpecialty
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open IntermediateField

theorem curve_point_gives_solution (powAct : GaloisTransportOfLieDomains) (frameworkInput : F.SpecialPointCountabilityAndDensity) (S : Scheme2) : unipotentGrowth := special_of_algebraic_theta_ratios fun D C x hx i j => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : Scheme2, S.C D = C := ⟨⟨Function.update S.C D C⟩, Function.update_self D C S.C⟩
  have := adjoin.finiteDimensional ((S.C D).base 3 three_pos dvd_rfl).2.isIntegral
  refine isIntegral_trans (A := ℚ⟮(S.C D).ζ 3⟯) _ (IsAlgebraic.isIntegral ((Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence ℚ⟮(S.C D).ζ 3⟯.toSubfield
    (Module.finBasis ℚ ℚ⟮(S.C D).ζ 3⟯).equivFun.injective.countable).2.1 _
    (((frameworkInput D).1.image fun y => (S.C D).θ 3 y i / (S.C D).θ 3 y j).mono ?_)))
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := (S.C D).ex 3 σ three_pos dvd_rfl (f _ (mem_adjoin_simple_self ℚ _))
  obtain ⟨x', u, m, c⟩ := a x hx.1
  exact ⟨x', ((frameworkInput D).2.1 x' (b _ _ _ m c).2.1).2 ((powAct S D σ x x' u m).1.trans (((frameworkInput D).2.1 x hx.1).1 hx)),
    (ratio_eq_of_proportional4 (b _ _ _ m c).2.2 i j).trans (map_div₀ σ _ _).symm⟩

end PureShimura2.hasTranslationInvariantSize
