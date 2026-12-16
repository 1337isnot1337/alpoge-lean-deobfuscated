/- Reading edition
Over infinite K, extends local pairing bounds and geodesic concavity from generated filtrations
by continuity. Gives transformation laws for homomorphisms preserving dimensions on Unit,
coordinate changes and Frobenius. Pushforward preserves norms and can only increase the pairing.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationFibersAndApproximation
import P.Auxiliary.P.ProjectiveFiltrationContinuity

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
theorem local_pairing_zero_left : localPairing s (0 : M.F) ξ = 0 := GeneratedLocalPairing.local_pairing_zero_left ξ s
theorem local_pairing_zero_right : localPairing s z (0 : ProjectiveFiltration Λ M) = 0 := Filtration2.integratedDegree_zero (GeneratedLocalPairing.local_pairing_bot s z)
theorem local_pairing_smul_right (a : ℝ≥0) : localPairing s z (a • ξ) = a * localPairing s z ξ := GeneratedLocalPairing.local_pairing_smul_right s z a ξ
theorem extended_degree_smul (a : ℝ≥0) : extendedDegree (a • ξ) = a * ξ.extendedDegree :=
  Filtration2.lintegral_step_smul (ApproximableFamily.const_bot (Λ := Λ) (M := M) ▸ ApproximableFamily.energy_basic_eq_zero ⊥) (ApproximableFamily.const_top (Λ := Λ) (M := M) ▸ ApproximableFamily.energy_basic_eq_zero ⊤) a ξ
theorem local_pairing_sub_le_norm_mul_dist : localPairing s z ξ - localPairing s z η ≤ norm2 z * dist ξ η := GeneratedLocalPairing.local_pairing_sub_le_norm_mul_dist ξ η s z
theorem local_pairing_add_limit_le : localPairing s z ξ + pairing2 (constantLift Λ z') ξ ≤ localPairing s (z ⊞₂ z') ξ :=
  GeneratedLocalPairing.le_of_le_on_generated (F := fun ξ => localPairing s z ξ + pairing2 (constantLift Λ z') ξ) (by unfold pairing2 norm2; fun_prop) (by fun_prop)
    (fun f c => GeneratedLocalPairing.local_pairing_add_inner_le_box c f s z z') ξ
theorem local_pairing_le_fiber_gram : localPairing s z ξ ≤ pairing2 z (ξ.eval2 s) :=
  GeneratedLocalPairing.le_of_le_on_generated (by fun_prop) (continuous_inner2.comp (continuous_const.prodMk (GeneratedLocalPairing.continuous_eval s)))
    (fun f c => GeneratedLocalPairing.local_pairing_le_fiber_inner c f s z) ξ
theorem local_pairing_mixed_diff_le : (localPairing s z ξ - localPairing s z' ξ) - (localPairing s z η - localPairing s z' η) ≤ dist z z' * dist ξ η :=
  GeneratedLocalPairing.le_of_le_on_generated_pairs (F := fun ξ η => (localPairing s z ξ - localPairing s z' ξ) - (localPairing s z η - localPairing s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => GeneratedLocalPairing.local_pairing_mixed_sub_le c c' f s z z') ξ η
theorem local_pairing_sub_le_dist_mul_norm : localPairing s z ξ - localPairing s z' ξ ≤ dist z z' * norm2 ξ := by
  simpa only [local_pairing_zero_right, sub_zero, norm2] using local_pairing_mixed_diff_le ξ 0 s z z'
theorem local_pairing_concave : isGeodesicConcave fun z => localPairing s z ξ := fun z z' t ht =>
  GeneratedLocalPairing.le_of_le_on_generated (F := fun ξ => (1 - t) * localPairing s z ξ + t * localPairing s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => GeneratedLocalPairing.geodesic_concave_local_pairing c f s z z' t ht) ξ
theorem local_pairing_diff_lower_bound2 : pairing2 ξ η - √(dist z z' ^ 2 + norm2 ξ ^ 2 - 2 * (localPairing s z' ξ - localPairing s z ξ)) * norm2 η ≤
    localPairing s z' η - localPairing s z η :=
  GeneratedLocalPairing.le_of_le_on_generated_pairs
    (F := fun ξ η => pairing2 ξ η - √(dist z z' ^ 2 + norm2 ξ ^ 2 - 2 * (localPairing s z' ξ - localPairing s z ξ)) * norm2 η)
    (G := fun _ η => localPairing s z' η - localPairing s z η) (by unfold pairing2 norm2; fun_prop) (by fun_prop)
    (fun f c c' => GeneratedLocalPairing.inner_sub_radical_le_pairing_sub c c' f s z z') ξ η
theorem local_pairing_diff_lower_bound (h : dist z z' * norm2 ξ ≤ localPairing s z' ξ - localPairing s z ξ) :
    dist z z' * pairing2 ξ η ≤ norm2 ξ * (localPairing s z' η - localPairing s z η) := by
  rcases (normOf_nonneg ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, normOf_eq_zero.1 h₀.symm, inner_zero_left2, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * norm2 ξ :=
    ⟨⟨dist z z' / norm2 ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := local_pairing_diff_lower_bound2 (a • ξ) η s z z'
  rw [local_pairing_smul_right, local_pairing_smul_right, normOf_smul, inner_smul_left2, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A)
theorem generic_fiber_hom : (ξ.hom φ hφ).eval2 s = FiniteRankModel.mapFiltration φ hφ (ξ.eval2 s) := rfl
theorem local_pairing_hom : localPairing s (FiniteRankModel.mapFiltration φ hφ z) (ξ.hom φ hφ) = localPairing s z ξ := by
  rw [localPairing, hom, Filtration2.integratedDegree_map, funext (ApproximableFamily.local_pairing_hom φ hφ s z), localPairing]
end
theorem generic_fiber_change_coordinates [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.changeCoordinates γ).eval2 s = ξ.eval2 (γ • s) := rfl
theorem change_coordinates_pairing_formulas [DecidableEq K] (γ : GL (Fin 2) K) : pairing2 (ξ.changeCoordinates γ) (η.changeCoordinates γ) = pairing2 ξ η ∧ (ξ.changeCoordinates γ).extendedDegree = ξ.extendedDegree ∧
    localPairing s z (ξ.changeCoordinates γ) = localPairing (γ • s) z ξ :=
  ⟨Filtration2.inner_map _ _ _ (ApproximableFamily.changeCoordinates γ).map_inf ξ η, lintegral_congr fun a => ApproximableFamily.degree_change_coordinates γ (ξ.step a),
    (Filtration2.integratedDegree_map ..).trans (congrArg (Filtration2.integratedDegree · ξ) (funext (ApproximableFamily.local_pairing_change_coordinates γ s z)))⟩
theorem generic_fiber_iterate_frobenius : ξ.iterateFrobenius2.eval2 s = ξ.eval2 (Λ.up 1 s) := rfl
theorem frobenius_pairing_formulas : pairing2 ξ.iterateFrobenius2 η.iterateFrobenius2 = pairing2 ξ η ∧ ξ.iterateFrobenius2.extendedDegree = Λ.q * ξ.extendedDegree ∧
    localPairing s ((Λ.q : ℝ≥0) • z) ξ.iterateFrobenius2 = Λ.q * localPairing (Λ.up 1 s) z ξ :=
  ⟨Filtration2.inner_map _ _ _ (ApproximableFamily.iterateFrobenius2 (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => ApproximableFamily.degree_iterate_frobenius (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (Filtration2.integratedDegree_map ..).trans ((congrArg (Filtration2.integratedDegree · ξ) (funext (ApproximableFamily.local_pairing_iterate_frobenius s z))).trans
      (Filtration2.integratedDegree_const_mul ..))⟩
theorem pushforward_gram_le_and_norm_eq {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) :
    pairing2 ξ η ≤ pairing2 (ξ.pushforward2 d) (η.pushforward2 d) ∧ norm2 (ξ.pushforward2 d) = norm2 ξ := Filtration2.inner_le_map_and_norm_map _ _ _ ξ η
end ProjectiveFiltration
end LocalModels
end AuxiliaryTheory
