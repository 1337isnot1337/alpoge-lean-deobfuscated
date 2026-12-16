/- Reading edition
Telescopes section-degree and local-defect bounds across 2 * E.totalRadius steps, derives
plain and Laurent evalRow volume bounds, and sums restricted Laurent corrections.
-/

module

public import P.Auxiliary.F.FrobeniusLiftLocalDefectBounds
public import P.Auxiliary.H.HeightBoundsForShiftAndEvaluationMaps

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace IntegralEvaluation
open ArithmeticModel LocalModels
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ} (ν :
    LocalPointData A) {𝔓 : Fin k → Finset Nat.Primes}

theorem step_degree_defect_bound (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.adjustedSubspaceDegree ν (E.sectionSpace (j + 1)) - d.adjustedSubspaceDegree ν (E.sectionSpace j) +
        FiniteRankModel.relativeDimension (E.sectionSpace j) * ht p - 2 * sizeLogCost (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        FiniteRankModel.relativeDimension ((E.eval2 (intPairToRat p)).step (E.totalRadius - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localHeight ℓ ((E.eval2 (intPairToRat p)).step (E.totalRadius - j))
        ((A.pl ℓ).centeredLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.volume3 (E.sectionSpace (j + 1)) (evalRow p (j + 1)) ≤ d.adjustedSubspaceDegree ν ((E.eval2
          (intPairToRat p)).step (E.totalRadius - j)) := by
  classical
  have volume3 := d.adjustedDegree_add_defects_le_volume ν (evalRow p (j + 1)) (generated_sections_of_finite_basic _ E.fin
      (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := adjusted_degree_shift_matrix_le d ν hc (generated_sections_of_finite_basic _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (local_defect_lower_bound2 ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, eval_kernel_eq_shift_image E hp, eval_image_eq_step E hp] at volume3
  simp only [eval_image_eq_step E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      FiniteRankModel.relativeDimension ((E.eval2 (intPairToRat p)).step (E.totalRadius - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).firstMoment) * padicValInt ℓ (E.u v p) * FiniteRankModel.relativeDimension ((E.eval2 (intPairToRat p)).step
            (E.totalRadius - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem telescoped_evaluation_bound (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.totalRadius, d.volume3 (E.sectionSpace (j + 1)) (evalRow p (j + 1)) ≤
      j * ht p * FiniteRankModel.relativeDimension ((E.eval2 (intPairToRat p)).step (E.totalRadius - j)) + V j + 3 * sizeLogCost (4 * E.totalRadius + 1)) :
    d.adjustedSubspaceDegree ν (E.sectionSpace (2 * E.totalRadius)) + ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.totalRadius ^ 2) +
      (E.totalRadius + (E.eval2 (intPairToRat p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.totalRadius ^ 2 * Real.log (2 * E.totalRadius) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.totalRadius), V j -
      d.adjustedFiltrationDegree ν (E.eval2 (intPairToRat p)) := by
  have int := supportFiltration_eval_boundedBy E hp
  set y := E.eval2 (intPairToRat p)
  set L := ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localHeight ℓ (y.step (E.totalRadius - j))
    ((A.pl ℓ).centeredLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.totalRadius), ((d.adjustedSubspaceDegree ν (E.sectionSpace (j + 1)) -
      d.adjustedSubspaceDegree ν (E.sectionSpace j)) +
      ht p * (FiniteRankModel.relativeDimension (E.sectionSpace j) - j * FiniteRankModel.relativeDimension (y.step (E.totalRadius -
          j))) + FiniteRankModel.relativeDimension (y.step (E.totalRadius - j)) * L -
      5 * sizeLogCost (4 * E.totalRadius + 1)) ≤ ∑ j ∈ Finset.range (2 * E.totalRadius), (b j + V j + d.adjustedSubspaceDegree ν
          (y.step (E.totalRadius - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [step_degree_defect_bound d E ν hc hp hd hν j, hV j hj, sizeLogCost_mono (show 2 * j + 1 ≤ 4 * E.totalRadius + 1 by omega)]
  have hSumEq : ∑ j ∈ Finset.range (2 * E.totalRadius), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [localValuationPairing, local_b_eq_sum_height ℓ int _ ((A.pl ℓ).centeredLift_bounds _ 0).2.1, ← Finset.mul_sum,
      sum_Ioc_eq_sum_range_reverse _ fun a => A.localHeight ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.totalRadius), d.adjustedSubspaceDegree ν (y.step (E.totalRadius - j)) = -d.adjustedFiltrationDegree ν y := by
    rw [d.adjustedD_eq_neg_sum ν (finite_basic_data_fiber _ E.fin _) int, neg_neg, sum_Ioc_eq_sum_range_reverse _ fun a =>
        d.adjustedSubspaceDegree ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * sizeLogCost _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.adjustedSubspaceDegree ν (E.sectionSpace j),
      SubmoduleModel.Sub.eq_of_isEmpty (E.sectionSpace 0) ⊥, d.adjustedDegree_bot,
    sum_section_dim_sub_eq_norm_sq_sub E hp, sum_rank_steps_eq int, hSumEq, height, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at steps
  linarith [tower_error_le E.totalRadius]

theorem eval_volume_le (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) {j : ℕ} (hj : j < 2 * E.totalRadius) :
    d.volume3 (E.sectionSpace (j + 1)) (evalRow p (j + 1)) ≤
      j * ht p * FiniteRankModel.relativeDimension ((E.eval2 (intPairToRat p)).step (E.totalRadius - j)) + 0 + 3 * sizeLogCost (4 * E.totalRadius + 1) := by
  have volume3 := volume_eval_row_le_height d hc (generated_sections_of_finite_basic _ E.fin (j + 1))
  rw [eval_image_eq_step E hp] at volume3
  linarith [sizeLogCost_mono (show j + 2 ≤ 4 * E.totalRadius + 1 by omega), sizeLogCost_nonneg (4 * E.totalRadius + 1)]

theorem eval_volume_le_with_laurent (hp : E.IsAdapted (intPairToRat p)) {v : Fin k} (hLiftOne : E.integralMatrices v =
    1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.totalRadius) :
    d.volume3 (E.sectionSpace (j + 1)) (evalRow p (j + 1)) ≤ j * ht p * FiniteRankModel.relativeDimension ((E.eval2
        (intPairToRat p)).step (E.totalRadius - j)) +
      (d.restrictedVolume (stepTensor (E.z v) (E.R v)) (laurentEvaluation (p.2 / p.1) (E.R v))
          ((E.eval2 (intPairToRat p)).step (E.totalRadius - j)) -
        FiniteRankModel.relativeDimension ((E.eval2 (intPairToRat p)).step (E.totalRadius - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * sizeLogCost (4 * E.totalRadius + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [IntegralSupportData.u, hLiftOne] using u_ne_zero_of_adapted E hp v
  have range : E.R v ≤ E.totalRadius := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have volume3 := volume_eval_row_le_laurent_bound d h₀ h (E.fin v) (E.int v) (generated_sections_of_finite_basic _ E.fin
      (j + 1)) (sections_le_step_sum_of_identity E hLiftOne _)
  rw [eval_image_eq_step E hp] at volume3
  linarith [sizeLogCost_mono (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.totalRadius + 1 by omega)]

theorem sum_restrictedVolume_sub_eq_correction {y : A.M.F} {R' : ℕ} (hy : IsIntegerStep y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.restrictedVolume (stepTensor z R) (laurentEvaluation x R) (y.step (R' - j)) -
      FiniteRankModel.relativeDimension (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.laurentVolumeCorrection y z R' R x - (R' + y.firstMoment) * ((R - z.firstMoment) * Real.log |(x : ℝ)|) := by
  rw [DegreeTheory.laurentVolumeCorrection, sum_Ioc_eq_sum_range_reverse _ fun a =>
      d.restrictedVolume (stepTensor z R) (laurentEvaluation x R) (y.step a) -
    FiniteRankModel.relativeDimension (y.step a) * (z.firstMoment * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_rank_steps_eq hy]
  ring

end IntegralEvaluation
end AuxiliaryTheory
