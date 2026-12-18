/- Reading edition
Combines a bounded common field extension hypothesis and another stated input to prove
existence of an admissible theta choice for finitely generated extensions.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.V.ValuationBoundsToSubmodulePowers

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ValuativePowerInclusions
open GT BoundContext DerivationHeights.Frame2.J Submodule Set

theorem transportModel (bound_of_analytic_frame_coordinates : UniformBounds2.jacobianBoundAtAllValuations) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) : UniformBounds2.GeneralTypeHasCertificate := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D coordForm gt
  obtain ⟨Z₀, hZ0⟩ := id fg
  obtain ⟨m, m0, g, hRegular, hg⟩ := (hundred_le_lam Ω R fg κ y D coordForm Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, TaggedIndex D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (map_log_jacobian_det D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := exists_submodule_pow_le_of_valuation_bound (map_log_jacobian_det D) (q := Fintype.card κ + 1) m0 (fun _ x => HasUniformBound Ω (D ·) x) (fun M x t u t0 r => by
    choose J hIndexJ using r
    exact subset_span ⟨J, (congrArg (wronskian9 (D ·)) (funext hIndexJ)).trans (det_scaled_jacobian_eq_pow_mul D t0 u)⟩) y hZ0 hRegular fun j O o => bound_of_analytic_frame_coordinates Ω R fg κ y D coordForm m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end UniformBounds2.ValuativePowerInclusions
