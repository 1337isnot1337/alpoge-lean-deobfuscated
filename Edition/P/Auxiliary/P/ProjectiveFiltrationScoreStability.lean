/- Reading edition
Defines IsSupportingFiltration over infinite K, proving extendedDegree subadditivity,
filtrationScore rules, uniqueness, and stability in z. Shows level-0 supportFiltration
supports (N, z) when nd enumerates N with vanishing forms and matching z.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationPairingTransformations
public import P.AdditionalResults.S.SingleModuleReexportJ
import P.Auxiliary.F.FrobeniusScalingOfSupportScores

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ProjectiveFiltration
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : ProjectiveFiltration Λ M}
theorem extendedDegree_box_le (ξ η : ProjectiveFiltration Λ M) : extendedDegree (ξ ⊞₂ η) ≤ ξ.extendedDegree + η.extendedDegree := by
  by_cases h : ξ.extendedDegree + η.extendedDegree = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := FiltrationScoreEstimates.finiteDegree_box_and_score_le ∅ (fun _ => 0) hξ hη
  simp only [filtrationScore, degree4, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem HasFiniteDegree2.box (h : ξ.HasFiniteDegree2) (h' : η.HasFiniteDegree2) : HasFiniteDegree2 (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (extendedDegree_box_le ξ η)
theorem HasFiniteDegree2.smul (h : ξ.HasFiniteDegree2) (a : ℝ≥0) : HasFiniteDegree2 (a • ξ) :=
  (extended_degree_smul ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem filtrationScore_add_le_box (h : ξ.HasFiniteDegree2) (h' : η.HasFiniteDegree2) : filtrationScore N z ξ + filtrationScore N z η ≤ filtrationScore N z (ξ ⊞₂ η) :=
  (FiltrationScoreEstimates.finiteDegree_box_and_score_le N z h h').2
theorem filtrationScore_smul (a : ℝ≥0) (ξ : ProjectiveFiltration Λ M) : filtrationScore N z (a • ξ) = a * filtrationScore N z ξ := by
  simp only [filtrationScore, degree4, local_pairing_smul_right, extended_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem filtrationScore_constantLift (y : M.F) : filtrationScore N z (constantLift Λ y) = ∑ v ∈ N, pairing2 (z v) y := by
  simp only [filtrationScore, degree4, extension_basic, extendedDegree_constantLift, ENNReal.toReal_zero, sub_zero]
theorem finiteDegree_pushforward_and_score_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h : ξ.HasFiniteDegree2) :
    (ξ.pushforward2 d).HasFiniteDegree2 ∧ filtrationScore N z ξ ≤ filtrationScore N (fun v => d.toFiltration3 (z v)) (ξ.pushforward2 d) := FiltrationScoreEstimates.finiteDegree_pushforward_and_score_le N z d h
structure IsSupportingFiltration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : ProjectiveFiltration Λ M) : Prop where
  fin : h.HasFiniteDegree2
  le : ∀ ξ : ProjectiveFiltration Λ M, ξ.HasFiniteDegree2 → filtrationScore N z ξ ≤ pairing2 ξ h
  eq : filtrationScore N z h = norm2 h ^ 2
variable {N z} {h h' : ProjectiveFiltration Λ M}
theorem IsSupportingFiltration.twice_score_sub_norm_sq_le (H : IsSupportingFiltration N z h) (hξ : ξ.HasFiniteDegree2) : 2 * filtrationScore N z ξ - norm2 ξ ^ 2 ≤ norm2 h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_sq_eq_norm_sq_sub_inner ξ h]
theorem IsSupportingFiltration.eq_of_norm_sq_le (H : IsSupportingFiltration N z h) (hξ : ξ.HasFiniteDegree2) (h₁ : norm2 h ^ 2 ≤ 2 * filtrationScore N z ξ - norm2 ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.twice_score_sub_norm_sq_le hξ]) (sq_nonneg _)))
theorem IsSupportingFiltration.localPairing_sum_sub_degree_le_gram (H : IsSupportingFiltration N z h) {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) :
    ∑ v ∈ N, ApproximableFamily.localPairing v (z v) x - x.degree4.toReal ≤ pairing2 (Filtration2.indicator2 x) h :=
  (FiltrationScoreEstimates.filtrationScore_indicator N z hx).ge.trans (H.le _ (FiltrationScoreEstimates.indicator_hasFiniteDegreeSteps hx).hasFiniteDegree)
private theorem filtrationScore_mixed_difference_le (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : ProjectiveFiltration Λ M) :
    (filtrationScore N z ξ - filtrationScore N z' ξ) - (filtrationScore N z η - filtrationScore N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => local_pairing_mixed_diff_le ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [filtrationScore]
  linarith
theorem IsSupportingFiltration.dist_le2 {z' : OnePoint K → M.F} (H : IsSupportingFiltration N z h) (H' : IsSupportingFiltration N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [filtrationScore_mixed_difference_le N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, dist_sq_eq_norm_sq_sub_inner h h', inner_comm h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem IsSupportingFiltration.norm_sq_variation_bounds {z' : OnePoint K → M.F} (H : IsSupportingFiltration N z h) (H' : IsSupportingFiltration N z' h') :
    0 ≤ norm2 h' ^ 2 - norm2 h ^ 2 - 2 * (filtrationScore N z' h - filtrationScore N z h) ∧
      norm2 h' ^ 2 - norm2 h ^ 2 - 2 * (filtrationScore N z' h - filtrationScore N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.twice_score_sub_norm_sq_le H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [filtrationScore_mixed_difference_le N z z' h h', H.eq, H'.eq, H.le h' H'.fin, dist_sq_eq_norm_sq_sub_inner h h', inner_comm h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end ProjectiveFiltration
theorem Data2.supportFiltration_supports_score {k : ℕ} (D : Data2 M k) (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.formValue v (point2 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : ProjectiveFiltration.IsSupportingFiltration N z (D.supportFiltration.generatedFiltration Λ 0) := by
  have enum : FiltrationScoreEstimates.PointEnumeration N nd := ⟨FiltrationScoreEstimates.nodes_injective_of_vanishing D hg, hN⟩
  have fin : (D.supportFiltration.generatedFiltration Λ 0).HasFiniteDegree2 := (D.supportFiltration.generatedFiltration_finite_degree_le 0).1
  exact ⟨fin, fun _ => FiltrationScoreEstimates.filtrationScore_le_support_gram D Λ hg enum hz,
    ((FiltrationScoreEstimates.filtrationScore_le_support_gram D Λ hg enum hz fin).trans_eq (inner_self _)).antisymm (FiltrationScoreEstimates.support_norm_sq_le_filtrationScore D Λ hg enum hz)⟩
end LocalModels
end AuxiliaryTheory
