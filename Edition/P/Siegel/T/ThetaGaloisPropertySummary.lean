/- Reading edition
Restates the main Galois transport results for theta values as named propositions,
covering normalized conjugates, symplectic transport, inverses and commutants, composition
at level four, lifts at all levels, and level monotonicity.
-/

import P.Siegel.N.NormalizedConjugateThetaExistence
import P.Siegel.L.LieDomainGaloisTransportCriteria
import P.Siegel.H.HalfCharacteristicThetaBases
set_option autoImplicit false

namespace Siegel2.GaloisActionOnDomainPoints

theorem normalized_galois_theta_existence (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hB : ThetaBaseExistence) (hC : GaloisThetaTwist) : NormalizedThetaGaloisExistence := normalized_theta_galois_existence l1 routing_lower_bound hB hC
theorem galois_symplectic_transport (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) : GaloisSymplecticActionTransport := galois_symplectic_action_transport l1 routing_lower_bound
theorem galois_inverse_commutant_transport (l1 : coefficientNorm2) : GaloisInverseAndCommutantTransport := galois_inverse_and_commutant l1
theorem galois_composition_level_four (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) : GaloisCompositionAndLevelFourAction := galois_composition_and_level_four l1 routing_lower_bound
theorem conjugate_existence_every_level (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (h : NormalizedThetaGaloisExistence) : ConjugateExistenceAtEveryLevel := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  exists_lift_at_every_level l1 routing_lower_bound h τ τ' u hm N hN τ₁ h₁
theorem theta_translation_level_monotone : ThetaTranslationAndLevelMonotonicity := fun _ => ⟨thetaValue_add_int, thetaForms_mono_of_dvd⟩

end Siegel2.GaloisActionOnDomainPoints
