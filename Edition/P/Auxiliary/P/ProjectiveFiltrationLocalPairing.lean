/- Reading edition
Lifts local pairing properties to projective filtrations, including vanishing, scaling,
Lipschitz and concavity bounds, and compatibility with change of coordinates, Frobenius
iteration and pushforward.
-/

module
public import P.Auxiliary.G.GenericFibersOfProjectiveFiltrations
import P.Auxiliary.P.ProjectiveFiltrationContinuityPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ProjectiveFiltration
variable (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (z z' : M.F)
theorem extension_basic : localPairing s z (constantLift Λ z') = pairing2 z z' := by
  rw [localPairing, constantLift, Filtration2.integratedDegree_map, inner_comm, Filtration2.inner_eq_indicator_extension]
  exact congrArg (Filtration2.integratedDegree · z') (funext fun S => ApproximableFamily.extension_basic s z S)
theorem local_pairing_zero_left : localPairing s (0 : M.F) ξ = 0 := PairingRestriction.local_pairing_zero_left ξ s
theorem local_pairing_zero_right : localPairing s z (0 : ProjectiveFiltration Λ M) = 0 := Filtration2.integratedDegree_zero (PairingRestriction.local_pairing_bot s z)
theorem local_pairing_smul_right (a : ℝ≥0) : localPairing s z (a • ξ) = a * localPairing s z ξ := PairingRestriction.local_pairing_smul_right s z a ξ
theorem extended_degree_smul (a : ℝ≥0) : extendedDegree (a • ξ) = a * ξ.extendedDegree :=
  Filtration2.lintegral_step_smul (by rw [← ApproximableFamily.const_bot]; exact ApproximableFamily.energy_basic_eq_zero _)
    (by rw [← ApproximableFamily.const_top]; exact ApproximableFamily.energy_basic_eq_zero _) a ξ
theorem local_pairing_sub_le_norm_mul_dist : localPairing s z ξ - localPairing s z η ≤ norm2 z * dist ξ η := PairingRestriction.local_pairing_sub_le_norm_mul_dist ξ η s z
theorem local_pairing_add_limit_le : localPairing s z ξ + pairing2 (constantLift Λ z') ξ ≤ localPairing s (z ⊞₂ z') ξ :=
  PairingRestriction.le_of_le_on_generated (F := fun ξ => localPairing s z ξ + pairing2 (constantLift Λ z') ξ) (G := localPairing s (z ⊞₂ z'))
    (by unfold pairing2 norm2; fun_prop) (by fun_prop) (fun f c => PairingRestriction.is_finite_basic_box c f s z z') ξ
theorem local_pairing_le_fiber_gram : localPairing s z ξ ≤ pairing2 z (ξ.eval2 s) :=
  PairingRestriction.le_of_le_on_generated (F := localPairing s z) (G := fun ξ => pairing2 z (ξ.eval2 s)) (by fun_prop)
    (continuous_inner2.comp (continuous_const.prodMk (PairingRestriction.continuous_genericFiber s)))
    (fun f c => PairingRestriction.local_pairing_le_fiber_inner c f s z) ξ
theorem local_pairing_mixed_diff_le : (localPairing s z ξ - localPairing s z' ξ) - (localPairing s z η - localPairing s z' η) ≤ dist z z' * dist ξ η :=
  PairingRestriction.le_of_le_on_generated_pairs (F := fun ξ η => (localPairing s z ξ - localPairing s z' ξ) - (localPairing s z η - localPairing s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' => PairingRestriction.local_pairing_mixed_sub_le c c' f s z z') ξ η
theorem local_pairing_sub_le_dist_mul_norm : localPairing s z ξ - localPairing s z' ξ ≤ dist z z' * norm2 ξ :=
  PairingRestriction.le_of_le_on_generated (F := fun ξ => localPairing s z ξ - localPairing s z' ξ) (G := fun ξ => dist z z' * norm2 ξ)
    (by fun_prop) (by unfold norm2; fun_prop) (fun f c => PairingRestriction.local_pairing_sub_le_dist_mul_norm2 c f s z z') ξ
theorem local_pairing_concave : isGeodesicConcave fun z => localPairing s z ξ := by
  intro x y t ht
  exact PairingRestriction.le_of_le_on_generated (F := fun ξ => (1 - t) * localPairing s x ξ + t * localPairing s y ξ) (G := localPairing s (interp x y t))
    (by fun_prop) (by fun_prop) (fun f c => PairingRestriction.geodesic_concave_local_pairing c f s x y t ht) ξ
theorem local_pairing_diff_lower_bound2 : pairing2 ξ η - √(dist z z' ^ 2 + norm2 ξ ^ 2 - 2 * (localPairing s z' ξ - localPairing s z ξ)) * norm2 η ≤
    localPairing s z' η - localPairing s z η :=
  PairingRestriction.le_of_le_on_generated_pairs
    (F := fun ξ η => pairing2 ξ η - √(dist z z' ^ 2 + norm2 ξ ^ 2 - 2 * (localPairing s z' ξ - localPairing s z ξ)) * norm2 η)
    (G := fun _ η => localPairing s z' η - localPairing s z η) (by unfold pairing2 norm2; fun_prop) (by fun_prop)
    (fun f c c' => PairingRestriction.inner_sub_radical_le_pairing_sub c c' f s z z') ξ η
theorem local_pairing_difference_lower_bound (h : dist z z' * norm2 ξ ≤ localPairing s z' ξ - localPairing s z ξ) :
    dist z z' * pairing2 ξ η ≤ norm2 ξ * (localPairing s z' η - localPairing s z η) := by
  rcases (normOf_nonneg ξ).eq_or_lt with h0 | h0
  · obtain rfl := normOf_eq_zero.1 h0.symm; simp
  have e := local_pairing_diff_lower_bound2 ((dist z z' / norm2 ξ).toNNReal • ξ) η s z z'
  have hΔ : localPairing s z' ξ - localPairing s z ξ = dist z z' * norm2 ξ := le_antisymm (by simpa [dist_comm] using local_pairing_sub_le_dist_mul_norm ξ s z' z) h
  rw [inner_smul_left2, normOf_smul, local_pairing_smul_right, local_pairing_smul_right, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / norm2 ξ * (dist z z' * norm2 ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
theorem generic_fiber_hom : (ξ.hom φ hφ).eval2 s = FiniteRankModel.mapFiltration φ hφ (ξ.eval2 s) := rfl
theorem local_pairing_hom : localPairing s (FiniteRankModel.mapFiltration φ hφ z) (ξ.hom φ hφ) = localPairing s z ξ := by
  rw [localPairing, localPairing, hom, Filtration2.integratedDegree_map]; exact congrArg (Filtration2.integratedDegree · ξ) (funext (ApproximableFamily.local_pairing_hom φ hφ s z))
end
theorem generic_fiber_change_coordinates [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.changeCoordinates γ).eval2 s = ξ.eval2 (γ • s) := rfl
theorem change_coordinates_pairing_formulas [DecidableEq K] (γ : GL (Fin 2) K) : pairing2 (ξ.changeCoordinates γ) (η.changeCoordinates γ) = pairing2 ξ η ∧ (ξ.changeCoordinates γ).extendedDegree = ξ.extendedDegree ∧
    localPairing s z (ξ.changeCoordinates γ) = localPairing (γ • s) z ξ := by
  refine ⟨Filtration2.inner_map _ _ _ (fun a b => (ApproximableFamily.changeCoordinates γ).map_inf a b) ξ η,
    lintegral_congr fun a => ApproximableFamily.degree_change_coordinates γ _, ?_⟩
  exact (Filtration2.integratedDegree_map _ _ _ _ ξ).trans (congrArg (Filtration2.integratedDegree · ξ) (funext (ApproximableFamily.local_pairing_change_coordinates γ s z)))
theorem generic_fiber_iterate_frobenius : ξ.iterateFrobenius2.eval2 s = ξ.eval2 (Λ.up 1 s) := Filtration2.ext (funext fun _ => ApproximableFamily.iterate_frobenius_apply _ s)
theorem frobenius_pairing_formulas : pairing2 ξ.iterateFrobenius2 η.iterateFrobenius2 = pairing2 ξ η ∧ ξ.iterateFrobenius2.extendedDegree = Λ.q * ξ.extendedDegree ∧
    localPairing s ((Λ.q : ℝ≥0) • z) ξ.iterateFrobenius2 = Λ.q * localPairing (Λ.up 1 s) z ξ := by
  refine ⟨Filtration2.inner_map _ _ _ (fun a b => ApproximableFamily.iterateFrobenius2.map_inf a b) ξ η, ?_, ?_⟩
  · rw [extendedDegree, extendedDegree, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a => ApproximableFamily.degree_iterate_frobenius _
  · exact (Filtration2.integratedDegree_map _ _ _ _ ξ).trans
      ((congrArg (Filtration2.integratedDegree · ξ) (funext (ApproximableFamily.local_pairing_iterate_frobenius s z))).trans (Filtration2.integratedDegree_const_mul _ _ ξ))
theorem pushforward_gram_le_and_norm_eq {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) :
    pairing2 ξ η ≤ pairing2 (ξ.pushforward2 d) (η.pushforward2 d) ∧ norm2 (ξ.pushforward2 d) = norm2 ξ :=
  Filtration2.inner_le_map_and_norm_map (ApproximableFamily.pushforward2 d) (ApproximableFamily.val_pushforward d) (ApproximableFamily.pushforward_top d) ξ η
end ProjectiveFiltration
end LocalModels
end AuxiliaryTheory
