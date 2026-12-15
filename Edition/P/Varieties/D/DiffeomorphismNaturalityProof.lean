/- Reading edition
Shows the Laplacian type operators are natural under diffeomorphisms, using pullback
action properties, contraction identities and the ∂̄ identities of the Clifford model.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates
import P.Varieties.E.EquivariantOperatorChartTransport

set_option autoImplicit false
noncomputable section
open Complex
namespace ProjectiveVarieties2.OperatorModel

theorem diffeoNaturality_of_laws : PullbackActionProperties → ContractionIdentities → DelBarIdentities → DiffeoNaturality := by
  intro ga _ dl n V _ _ _ G f τ y hτ hf
  let ap : E n → (E n →L[ℝ] V) →ₗ[ℂ] V := fun x => ⟨⟨fun L => L x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (E n →L[ℝ] V) →ₗ[ℂ] V, ∀ f y, G.fullOperator f y = D (fderiv ℝ f y) :=
    ⟨∑ j, (G.a j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) - I • ap (Pi.single j I))) +
      ∑ j, (G.b j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) + I • ap (Pi.single j I))), fun f y => by
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl⟩
  rw [hD, hD]
  exact EuclideanPlane.dbar_equivariant_under_pullback D G.e G.Γ G.pairing_gamma_eq_det_mul G.cyc G.fixVacuum G.conj4 (ga n V G).2.2.1
    (fun f y hf φ hφ => by simpa only [hD] using (dl n V G f y hf).2.2.2.2.2.2.2.2.2.1 φ hφ) hτ hf

end ProjectiveVarieties2.OperatorModel
