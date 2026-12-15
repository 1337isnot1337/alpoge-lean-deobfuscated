/- Reading edition
Combines coordinate weight, valuation dichotomy and weight zero quotient hypotheses to
derive a statement about generators of bounded seminorm kernels, with predicates defined
elsewhere.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.J.JacobiansOverTranscendenceBases
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations
open DerivationHeights.Frame2.J

theorem rel (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (coordinate_bound_of_frame : UniformBounds2.jacobianBoundOrAdaptedBasis) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformBounds2.BoundedSeminormKernelGenerators := by
  intro k F L _ _ _ _ _ _ _ _ σ τ _ _ _ _ z D D' e f f' hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hDualSpec := derivation_eq_of_dual_bases f.tb f.dual f'.dual hF
  refine ⟨hDualSpec, fun O o m g γ => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    have key : ∃ w : τ → L, (∀ i, w i ∈ O) ∧ O.valuation (map_log_jacobian_det D u) ≤ O.valuation (map_log_jacobian_det D' w) := by
      rcases coordinate_bound_of_frame F L f'.fg τ (z ∘ e) D' f' O o with a | ⟨w, i, hWitness37, un⟩
      · obtain ⟨w, hw, q⟩ := a (map_log_jacobian_det D u)
        exact ⟨w, hw, by rwa [one_mul, pow_one] at q⟩
      · refine ⟨w, (dvr_of_transcendence_center F L f'.fg τ O w i hWitness37).2.1, valuation_jacobian_le f.tb f'.tb f.dual hDualSpec hF O o.2 w hWitness37.1 (fun δ p q a ha => ?_) u hu⟩
        refine shiftDerivation F L f'.fg τ O w i (δ.restrictScalars ℤ) hWitness37 un ?_ a trivial ha
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
        · exact p c
        · exact q j
    obtain ⟨w, hw, q⟩ := key
    exact ⟨w, hw, h.trans (mul_le_mul_right (pow_le_pow_left' q m) γ)⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨extendByComplement e z u, fun i => ?_, by rwa [jacobian_extendCoords f.dual hDualSpec]⟩
    obtain ⟨x, rfl⟩ := (sumComplEquiv e).surjective i
    rw [extendCoords_apply]
    rcases x with j | b
    · exact hu j
    · obtain ⟨c, hc⟩ := hF b.1 b.2
      show z b.1 ∈ O
      rw [← hc]
      exact o.2 c

end UniformBounds2.AdaptedBasisValuations
