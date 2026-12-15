/- Reading edition
Proves that the weight projectors and sign operator built from Lagrange interpolation
commute with commuting elements and act as expected on weight vectors, using integral
lifts of branch matrices.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.L.LagrangeWeightProjectorsForSl2
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel

theorem spectralProjectorFacts : SpectralProjectorFacts := by
  intro A _ _ n T
  obtain ⟨construction, st, re⟩ := FiniteExpansion2.sl2_weights_injective_step_real n (sl2Weight n) fun _ => rfl
  have s : ∀ T : A, alternatingProjectorSum n T = Polynomial.aeval T (FiniteExpansion2.alternatingLagrangeSum n (sl2Weight n)) := fun T => FiniteExpansion2.sum_aeval_lagrange_alternating T
  refine ⟨fun T' X h => ⟨fun k => FiniteExpansion2.aeval_mul_intertwine2 h _, ?_⟩, fun R T' a b c d => ?_,
    fun g => FiniteExpansion2.additionLawsExistIff construction st g (fun k => prob n k T) (alternatingProjectorSum n T) (fun _ => rfl) (s T), fun V _ _ ρ k v l h => ⟨fun j _ => ?_, ?_⟩⟩
  · rw [s, s]
    exact FiniteExpansion2.aeval_mul_intertwine2 h _
  · rw [s, s]
    exact FiniteExpansion2.rel re R a b c d
  · refine (FiniteExpansion2.aeval_apply_eigenvector ρ h _).trans ?_
    rw [FiniteExpansion2.ev construction j l, ite_smul, one_smul, zero_smul]
  · rw [s, FiniteExpansion2.aeval_apply_eigenvector ρ h, FiniteExpansion2.alternatingLagrange_eval_node construction l]

end ProjectiveVarieties2.OperatorModel
