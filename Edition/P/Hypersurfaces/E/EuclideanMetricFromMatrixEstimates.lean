/- Reading edition
Combines Gram determinant support, pairing continuity and a nilpotent commutator lower
bound to obtain a positive metric constant for the vectorized matrix family.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework
set_option autoImplicit false

namespace SmoothHypersurfaces2.OperatorModel
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

theorem euclidean_metric_of_matrix_theta : FrobeniusMatrixProperties → FoundationalBounds → GramDeterminantProperties → NilpotentCommutatorLowerBound → GramSupportFromCommutators → ThetaPairingContinuity → EuclideanMetricFromMatrixTheta := by
  intro hInit _ gp hNorm hs hc n d r θ h
  obtain ⟨c, c0, hN⟩ := hNorm r
  have inj := (hInit r).1.1
  refine ⟨c, c0, fun F ξ hF hξ => (map_eq_zero_iff exists_bounded_bezout_coefficients inj).trans (h.ker F ξ hF hξ), hc n d r θ h, ?_⟩
  intro p Φ ξ η t₀ hPhi hXi hEta isVector_sum_elim pos
  have pos' : 0 < gramDet fun a => exists_bounded_bezout_coefficients (θ (Φ t₀) (ξ a t₀)) := pos
  obtain ⟨y, on, sp, dt⟩ := (gp _ p fun a => exists_bounded_bezout_coefficients (θ (Φ t₀) (ξ a t₀))).2.2.2.2.2 pos'
  have le : Submodule.span ℂ (Set.range fun a => exists_bounded_bezout_coefficients (θ (Φ t₀) (ξ a t₀))) ≤
      (homogeneousSubmodule (Fin n) ℂ d).map (exists_bounded_bezout_coefficients ∘ₗ θ (Φ t₀)) := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact ⟨ξ a t₀, (hEta a).2.self_of_nhds, rfl⟩)
  have ex : ∀ a, ∃ ζ, exists_bounded_bezout_coefficients (θ (Φ t₀) ζ) = y a := fun a => by
    obtain ⟨ζ, -, e⟩ := le (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    exact ⟨ζ, e⟩
  choose ζ hζ using ex
  obtain rfl : (fun a => exists_bounded_bezout_coefficients (θ (Φ t₀) (ζ a))) = y := _root_.funext hζ
  have key := fun κ => hs n d r θ h p Φ ξ η t₀ (fun a => θ (Φ t₀) (ζ a)) κ hPhi hXi hEta isVector_sum_elim pos' (fun a => ⟨on.1 a, ζ a, rfl⟩) dt
  refine ⟨key 0 (Finset.sum_nonneg fun a _ => sq_nonneg _), fun m => key _ (hN (θ (Φ t₀) η) p _ ?_ on (sp.ge m))⟩
  obtain ⟨ω, hω, e⟩ := le m
  have e' : θ (Φ t₀) ω = θ (Φ t₀) η := inj e
  rw [← e']
  exact h.nil _ ω ⟨hPhi.2.self_of_nhds, hXi⟩ hω

end SmoothHypersurfaces2.OperatorModel
