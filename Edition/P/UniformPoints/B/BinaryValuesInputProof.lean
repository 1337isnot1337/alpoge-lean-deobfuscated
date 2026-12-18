/- Reading edition
Proves the binary values input statement by reducing valuation-integral points to a
residue point and applying ideal and partial derivative arguments.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.J.JacobianDeterminantNonvanishing

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.JacobianNonvanishing
open MvPolynomial Set
open BoundContext (defectIdeal)

theorem base_scale_input : UniformPoints2.existsUnitJacobianMinor := by
  intro k K _ _ _ _ _ σ _ _ z D hDSpec ι _ ξ top _ tg O o m
  classical
  obtain ⟨q, hq⟩ := exists_point_vanishing_on_residue_kernel o m
  have hI : ∀ F ∈ defectIdeal k ξ, aeval ξ F = 0 := fun F h => h
  obtain ⟨J, hJSpec⟩ := tg q fun F h => hq F (by rw [hI F h, map_zero]; exact zero_lt_one)
  choose F hF hFEntry using exists_pderiv_delta_of_tangent_injectivity (defectIdeal k ξ) q (range J) fun w h s => hJSpec w h (_root_.funext fun a => s _ ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ : ∃ d : MvPolynomial ι k, d = (Matrix.of fun i l : {i // i ∉ range J} => pderiv l.1 (F i)).det := ⟨_, rfl⟩
  have d1 : aeval q d = 1 := by
    rw [hd, AlgHom.map_det, ← Matrix.det_one (n := {i // i ∉ range J})]
    refine congrArg Matrix.det (Matrix.ext fun i l => (hFEntry i l).trans ?_)
    rw [Matrix.one_apply]
  have v1 : O.valuation (aeval ξ d) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (pm o m d))
    (not_lt.1 fun h => one_ne_zero (d1.symm.trans (hq d h)))
  have hPartials : ∀ i ∉ range J, ∃ G ∈ defectIdeal k ξ, aeval ξ (pderiv i G) = aeval ξ d ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l G) = 0 := fun i n => by
    obtain ⟨G, mG, e⟩ := exists_mem_ideal_pderiv_eq_det (defectIdeal k ξ) hI (fun l : {i // i ∉ range J} => l.1) F hF ⟨i, n⟩
    exact ⟨G, mG, (e ⟨i, n⟩).trans ((if_pos rfl).trans (congrArg _ hd.symm)), fun l n' ne =>
      (e ⟨l, n'⟩).trans (if_neg fun r => ne (congrArg Subtype.val r).symm)⟩
  refine ⟨J, aeval ξ d, ⟨?_, hPartials⟩, v1, UniformBounds2.AdaptedBasisBounds.Descent6.transcendence_basis_of_jacobian_ne_zero hDSpec.2 (derivation_det_ne_zero hDSpec.3 top fun δ h i => ?_)⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨d, rfl⟩
  have hr : ∀ l ∈ range J, δ (ξ l) = 0 := by
    rintro _ ⟨a, rfl⟩
    exact h a
  by_cases r : i ∈ range J
  · exact hr i r
  obtain ⟨G, mG, e, e'⟩ := hPartials i r
  refine derivation_eq_zero_of_pderiv_ne_zero δ (hI G mG) i (e.trans_ne fun z => ?_) fun l ne => (em (l ∈ range J)).symm.imp (fun n => e' l n ne) (hr l)
  rw [z, map_zero] at v1
  exact zero_ne_one v1

end UniformPoints2.JacobianNonvanishing
