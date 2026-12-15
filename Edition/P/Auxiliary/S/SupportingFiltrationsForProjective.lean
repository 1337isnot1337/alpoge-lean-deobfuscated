/- Reading edition
Proves degree subadditivity and score superadditivity for box sums of projective
filtrations, defines supporting filtrations maximizing a score, and shows they are unique
and Lipschitz in the input data.
-/

module
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing
public import P.Analytic.S.SingleModuleReexportJ
import P.Auxiliary.G.GeneratedFiltrationScaling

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
  rcases eq_or_ne ξ.extendedDegree ⊤ with h | h; · simp [h]
  rcases eq_or_ne η.extendedDegree ⊤ with h' | h'; · simp [h']
  obtain ⟨hf, hle⟩ := ShiftDiscretize.finiteDegree_box_and_score_le ∅ (fun _ => (0 : M.F)) h h'
  rw [← ENNReal.toReal_le_toReal hf (ENNReal.add_ne_top.2 ⟨h, h'⟩), ENNReal.toReal_add h h']
  simp only [filtrationScore, degree4, Finset.sum_empty] at hle; linarith
theorem HasFiniteDegree2.box (h : ξ.HasFiniteDegree2) (h' : η.HasFiniteDegree2) : HasFiniteDegree2 (ξ ⊞₂ η) :=
  (ShiftDiscretize.finiteDegree_box_and_score_le ∅ (fun _ => (0 : M.F)) h h').1
theorem HasFiniteDegree2.smul (h : ξ.HasFiniteDegree2) (a : ℝ≥0) : HasFiniteDegree2 (a • ξ) := by
  unfold HasFiniteDegree2 at *; rw [extended_degree_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h
theorem finiteDegree_box_and_score_le (h : ξ.HasFiniteDegree2) (h' : η.HasFiniteDegree2) : filtrationScore N z ξ + filtrationScore N z η ≤ filtrationScore N z (ξ ⊞₂ η) :=
  (ShiftDiscretize.finiteDegree_box_and_score_le N z h h').2
theorem filtrationScore_smul (a : ℝ≥0) (ξ : ProjectiveFiltration Λ M) : filtrationScore N z (a • ξ) = a * filtrationScore N z ξ := by
  simp only [filtrationScore, degree4, local_pairing_smul_right, extended_degree_smul, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub]
theorem filtrationScore_constantLift (y : M.F) : filtrationScore N z (constantLift Λ y) = ∑ v ∈ N, pairing2 (z v) y := by
  simp [filtrationScore, degree4, extension_basic, extendedDegree_constantLift]
theorem finiteDegree_pushforward_and_score_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h : ξ.HasFiniteDegree2) :
    (ξ.pushforward2 d).HasFiniteDegree2 ∧ filtrationScore N z ξ ≤ filtrationScore N (fun v => d.toFiltration3 (z v)) (ξ.pushforward2 d) := ShiftDiscretize.finiteDegree_pushforward_and_score_le N z d h
structure IsSupportingFiltration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : ProjectiveFiltration Λ M) : Prop where
  fin : h.HasFiniteDegree2
  le : ∀ ξ : ProjectiveFiltration Λ M, ξ.HasFiniteDegree2 → filtrationScore N z ξ ≤ pairing2 ξ h
  eq : filtrationScore N z h = norm2 h ^ 2
variable {N z} {h h' : ProjectiveFiltration Λ M}
theorem IsSupportingFiltration.twice_score_sub_norm_sq_le (H : IsSupportingFiltration N z h) (hξ : ξ.HasFiniteDegree2) : 2 * filtrationScore N z ξ - norm2 ξ ^ 2 ≤ norm2 h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, MetricCone.dist_sq_eq_norm_sq_sub_inner ξ h]
theorem IsSupportingFiltration.eq_of_bound (H : IsSupportingFiltration N z h) (hξ : ξ.HasFiniteDegree2) (h₁ : norm2 h ^ 2 ≤ 2 * filtrationScore N z ξ - norm2 ξ ^ 2) : ξ = h :=
  dist_le_zero.1 (by nlinarith [H.twice_score_sub_norm_sq_le hξ, dist_nonneg (x := ξ) (y := h)])
theorem IsSupportingFiltration.localPairing_sum_sub_degree_le_gram (H : IsSupportingFiltration N z h) {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) :
    ∑ v ∈ N, ApproximableFamily.localPairing v (z v) x - x.degree4.toReal ≤ pairing2 (Filtration2.indicator2 x) h := by
  have := H.le _ (ShiftDiscretize.indicator_hasFiniteDegreeSteps hx).hasFiniteDegree
  rwa [ShiftDiscretize.filtrationScore_indicator N z hx] at this
private theorem filtrationScore_mixed_difference_le (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : ProjectiveFiltration Λ M) :
    (filtrationScore N z ξ - filtrationScore N z' ξ) - (filtrationScore N z η - filtrationScore N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => local_pairing_mixed_diff_le ξ η v (z v) (z' v)
  simp only [filtrationScore, Finset.sum_mul, Finset.sum_sub_distrib] at this ⊢; linarith
theorem IsSupportingFiltration.dist_le2 {z' : OnePoint K → M.F} (H : IsSupportingFiltration N z h) (H' : IsSupportingFiltration N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have s1 := H.twice_score_sub_norm_sq_le H'.fin; rw [dist_comm h' h] at s1
  have : dist h h' ^ 2 ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [H'.twice_score_sub_norm_sq_le H.fin, filtrationScore_mixed_difference_le N z z' h h', H.eq, H'.eq]
  nlinarith [dist_nonneg (x := h) (y := h'),
    Finset.sum_nonneg fun v (_ : v ∈ N) => dist_nonneg (x := z v) (y := z' v)]
theorem IsSupportingFiltration.norm_sq_variation_bounds {z' : OnePoint K → M.F} (H : IsSupportingFiltration N z h) (H' : IsSupportingFiltration N z' h') :
    0 ≤ norm2 h' ^ 2 - norm2 h ^ 2 - 2 * (filtrationScore N z' h - filtrationScore N z h) ∧
      norm2 h' ^ 2 - norm2 h ^ 2 - 2 * (filtrationScore N z' h - filtrationScore N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  have s1 := H.twice_score_sub_norm_sq_le H'.fin; rw [dist_comm h' h] at s1
  have s2 := H'.twice_score_sub_norm_sq_le H.fin
  constructor
  · nlinarith [H.eq, sq_nonneg (dist h h')]
  · nlinarith [H.eq, H'.eq, filtrationScore_mixed_difference_le N z z' h h', sq_nonneg ((∑ v ∈ N, dist (z v) (z' v)) - dist h h'),
      sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end ProjectiveFiltration
theorem Data2.supportFiltration_supports_score {k : ℕ} (D : Data2 M k) (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : ProjectiveFiltration.IsSupportingFiltration N z (D.supportFiltration.generatedFiltration Λ 0) := by
  have hE : ShiftDiscretize.PointEnumeration N nd := ⟨ShiftDiscretize.nodes_injective_of_vanishing D hg, hN⟩
  have le := fun (ξ : ProjectiveFiltration Λ M) (hξ : ξ.HasFiniteDegree2) => ShiftDiscretize.filtrationScore_le_support_gram D Λ hg hE hz hξ
  have fin := (D.supportFiltration.generatedFiltration_finite_degree_le (Λ := Λ) 0).1
  exact ⟨fin, le, le_antisymm ((le _ fin).trans_eq (MetricCone.inner_self _)) (ShiftDiscretize.support_norm_sq_le_filtrationScore D Λ hg hE hz)⟩
end LocalModels
end AuxiliaryTheory
