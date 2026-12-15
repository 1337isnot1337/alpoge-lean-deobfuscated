/- Reading edition
Proves properties of the generic inner product and local pairing of saturated filtrations,
including limits along the projective line, Lipschitz bounds, concavity and comparison
with fiber Gram pairings.
-/

module
public import P.Auxiliary.L.LocalPairingProperties
import P.Auxiliary.G.GenericFiberLimitsAndJetPairings
import P.Auxiliary.J.JetIntersectionAndLocalPairingBounds
import P.Auxiliary.S.SecantLimitJetPairing

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section EvaluationDefects
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 otherFamily4 : SaturatedFamily M) (c c' : SaturatedFiltration M)
private theorem genericFiber_step (p : K × K) (a : ℝ) : (c.eval2 p).step a = (c.step a).eval2 p := IsFiltration.toFiltration_step _ a
private theorem jets_step (q : ℕ) (a : ℝ) : (c.jets g hg q).step a = (c.step a).jets g q := IsFiltration.toFiltration_step _ a
private theorem dist_shiftedJetFiltration2 (z z' : M.F) (q : ℕ) : dist (shiftedJetFiltration z q) (shiftedJetFiltration z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, dist_shiftedJetFiltration_sq, Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
variable [Infinite K]
theorem SaturatedFiltration.tendsto_fiber_gram_generic_inner :
    Tendsto (fun s : OnePoint K => pairing2 (c.eval2 (point2 s)) (c'.eval2 (point2 s))) cofinite (𝓝 (c.genericInner c')) :=
  c.genericInner_eq_intersectionPairing c' ▸ c.tendsto_inner_eval_cofinite c'
theorem SaturatedFiltration.generic_inner_le_fiber_gram {p : K × K} (hp : p ≠ 0) : c.genericInner c' ≤ pairing2 (c.eval2 p) (c'.eval2 p) := by
  simpa [← c.genericInner_eq_intersectionPairing] using (evaluation_bound_of_ne_zero (M := M) hp).scaled_intersectionPairing_le_inner (genericFiber_step c p) (genericFiber_step c' p)
theorem SaturatedFiltration.generic_self_eq_fiber_norm_sq {p : K × K} (hp : p ≠ 0) : c.genericInner c = norm2 (c.eval2 p) ^ 2 := by
  simpa [← c.genericInner_eq_intersectionPairing] using (evaluation_bound_of_ne_zero (M := M) hp).scaled_self_pairing_eq_norm_sq (genericFiber_step c p)
theorem SaturatedFiltration.exists_limit_gram_generic_fiber (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => pairing2 z (c.eval2 (point2 s))) cofinite (𝓝 r) := c.exists_tendsto_gram_genericFiber z
include hg
theorem SaturatedFiltration.mul_generic_inner_le_jet_gram (q : ℕ) : q * c.genericInner c' ≤ pairing2 (c.jets g hg q) (c'.jets g hg q) :=
  c.genericInner_eq_intersectionPairing c' ▸ (matrix_action_bound_of_det_ne_zero hg q).scaled_intersectionPairing_le_inner (jets_step hg c q) (jets_step hg c' q)
theorem SaturatedFiltration.norm_from_zero_sq_eq_mul (q : ℕ) : norm2 (c.jets g hg q) ^ 2 = q * c.genericInner c :=
  c.genericInner_eq_intersectionPairing c ▸ ((matrix_action_bound_of_det_ne_zero hg q).scaled_self_pairing_eq_norm_sq (jets_step hg c q)).symm
private theorem SaturatedFiltration.jet_norm_eq_sqrt_mul (q : ℕ) : norm2 (c.jets g hg q) = √q * √(c.genericInner c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.norm_from_zero_sq_eq_mul hg q, Real.sqrt_sq (normOf_nonneg _)]
private theorem SaturatedFiltration.jet_dist_le_sqrt_mul_generic_dist (q : ℕ) : dist (c.jets g hg q) (c'.jets g hg q) ≤ √q * c.genericDist c' := by
  rw [SaturatedFiltration.genericDist, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_norm_sq_sub_inner, c.norm_from_zero_sq_eq_mul hg, c'.norm_from_zero_sq_eq_mul hg]
  nlinarith [c.mul_generic_inner_le_jet_gram hg c' q]
theorem SaturatedFiltration.local_pairing_add_limit_le (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => pairing2 z' (c.eval2 (point2 s))) cofinite (𝓝 r)) :
    c.localPairing g z + r ≤ c.localPairing g (z ⊞₂ z') := by
  refine RealScaling.le_of_normalized_limits (((c.tendsto_localPairing hg z).add (RealScaling.tendsto_mul_div r)).congr
    fun q => (add_div _ _ _).symm) (c.tendsto_localPairing hg (z ⊞₂ z')) fun q => ?_
  simp only [shiftedJetFiltration_box, inner_comm _ (c.jets g hg q)]
  linarith [c.mul_limit_le_gram_jets hg hr q, inner_box_left_of_compatible (c.jets g hg q) (shiftedJetFiltration z q) (coordinateFiltration fun _ => z')]
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.local_pairing_le_fiber_gram (z : M.F) : c.localPairing g z ≤ pairing2 z (c.eval2 (kernelVector g)) := by
  have R := evaluation_bound_of_ne_zero (M := M) (p := kernelVector g) fun h => hg <| by
    simp_all [kernelVector, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.pairing_eq_stepIntegral (z := z) (by rw [SaturatedFamily.localPairing_const hg, Filtration2.inner_indicator_top]), inner_comm, R.inner_eq_stepIntegral (genericFiber_step c _)]
  refine c.stepIntegral_mono ?_ ?_ ?_ fun a => SaturatedFamily.local_pairing_le_fiber_gram _ hg z <;>
    simp [SaturatedFamily.localPairing_const hg, Filtration2.indicator_bot, pairing2, norm2, dist_comm,
      R.map_const_bot, R.top]
theorem SaturatedFiltration.local_pairing_mixed_diff_le (z z' : M.F) :
    (c.localPairing g z - c.localPairing g z') - (c'.localPairing g z - c'.localPairing g z') ≤ dist z z' * c.genericDist c' := by
  refine RealScaling.le_of_normalized_limits (((c.tendsto_jetGramDiff_div hg z' z).sub (c'.tendsto_jetGramDiff_div hg z' z)).congr
    fun q => (sub_div _ _ _).symm) (RealScaling.tendsto_mul_div _) fun q => ?_
  have hq := inner_four_point_le (shiftedJetFiltration z q) (shiftedJetFiltration z' q) (c.jets g hg q) (c'.jets g hg q)
  rw [dist_shiftedJetFiltration2] at hq
  have := mul_le_mul_of_nonneg_left (c.jet_dist_le_sqrt_mul_generic_dist hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [SaturatedFiltration.jetGramDiff]
  linarith [RealScaling.sqrt_mul_mul_sqrt_mul q (dist z z') (c.genericDist c')]
theorem SaturatedFiltration.local_pairing_sub_le_dist_mul_norm (z z' : M.F) : c.localPairing g z - c.localPairing g z' ≤ dist z z' * √(c.genericInner c) := by
  refine RealScaling.le_of_normalized_limits (c.tendsto_jetGramDiff_div hg z' z) (RealScaling.tendsto_mul_div _) fun q => ?_
  have h := inner_sub_le_norm_mul_dist (c.jets g hg q) (shiftedJetFiltration z q) (shiftedJetFiltration z' q)
  rw [c.jet_norm_eq_sqrt_mul hg, dist_shiftedJetFiltration2] at h
  simp only [SaturatedFiltration.jetGramDiff, inner_comm _ (c.jets g hg q)]
  linarith [RealScaling.sqrt_mul_mul_sqrt_mul q (dist z z') √(c.genericInner c)]
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.local_pairing_concave : isGeodesicConcave (c.localPairing g) := fun x y t ht => by
  refine RealScaling.le_of_normalized_limits (u := fun q => (1 - t) * c.jetGramDiff hg 0 x q + t * c.jetGramDiff hg 0 y q)
    ((((c.tendsto_localPairing hg x).const_mul (1 - t)).add ((c.tendsto_localPairing hg y).const_mul t)).congr fun q => by
      unfold SaturatedFiltration.jetGramDiff; ring)
    (c.tendsto_localPairing hg (interp x y t)) fun q => ?_
  have h := geodesic_concave_inner (c.jets g hg q) (shiftedJetFiltration x q) (shiftedJetFiltration y q) t ht
  rw [← shiftedJetFiltration_geodesic x y q ht] at h
  simp only [SaturatedFiltration.jetGramDiff, inner_comm _ (c.jets g hg q)]
  linarith
theorem SaturatedFiltration.local_pairing_difference_lower_bound (z z' : M.F) :
    c.genericInner c' - √(dist z z' ^ 2 + c.genericInner c - 2 * (c.localPairing g z' - c.localPairing g z)) * √(c'.genericInner c') ≤
      c'.localPairing g z' - c'.localPairing g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.tendsto_jetGramDiff_div hg z z').const_mul 2)).sqrt).mul_const _)) (c'.tendsto_jetGramDiff_div hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := RealScaling.gram_sub_sqrt_mul_norm_le_gram_sub (shiftedJetFiltration z q) (shiftedJetFiltration z' q) (c.jets g hg q) (c'.jets g hg q)
  have e : dist (shiftedJetFiltration z q) (shiftedJetFiltration z' q) ^ 2 + norm2 (c.jets g hg q) ^ 2 -
      2 * (pairing2 (shiftedJetFiltration z' q) (c.jets g hg q) - pairing2 (shiftedJetFiltration z q) (c.jets g hg q)) =
      q * (dist z z' ^ 2 + c.genericInner c - 2 * (c.jetGramDiff hg z z' q / q)) := by
    rw [dist_shiftedJetFiltration_sq, c.norm_from_zero_sq_eq_mul hg, SaturatedFiltration.jetGramDiff]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.jet_norm_eq_sqrt_mul hg, RealScaling.sqrt_mul_mul_sqrt_mul] at key
  rw [le_div_iff₀ hq']
  simp only [SaturatedFiltration.jetGramDiff] at key ⊢
  nlinarith [c.mul_generic_inner_le_jet_gram hg c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem SaturatedFamily.extension_sub_le (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) (z : M.F) :
    𝔟.localPairing g z - otherFamily4.localPairing g z ≤ norm2 z * √(𝔟.growthRate + otherFamily4.growthRate - 2 * (𝔟.inf2 otherFamily4).growthRate) := by
  refine RealScaling.le_of_normalized_limits (((𝔟.tendsto_localPairing hg z).sub (otherFamily4.tendsto_localPairing hg z)).congr
    fun q => (sub_div _ _ _).symm) (RealScaling.tendsto_mul_div _) fun q => ?_
  have R := matrix_action_bound_of_det_ne_zero (M := M) hg q
  have hJetIndicatorDistLe : dist (Filtration2.indicator2 (𝔟.jets g q)) (Filtration2.indicator2 (otherFamily4.jets g q)) ≤
      √q * √(𝔟.growthRate + otherFamily4.growthRate - 2 * (𝔟.inf2 otherFamily4).growthRate) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_norm_sq_sub_inner, Filtration2.norm_indicator_sq, Filtration2.norm_indicator_sq, Filtration2.inner_indicator_indicator]
    nlinarith [R.val_eq 𝔟, R.val_eq otherFamily4, R.scaled_inter_rank_le_val_inf 𝔟 otherFamily4]
  have hq := inner_four_point_le (shiftedJetFiltration z q) (shiftedJetFiltration 0 q) (Filtration2.indicator2 (𝔟.jets g q)) (Filtration2.indicator2 (otherFamily4.jets g q))
  rw [show dist (shiftedJetFiltration z q) (shiftedJetFiltration (0 : M.F) q) = √q * norm2 z from dist_shiftedJetFiltration2 z 0 q] at hq
  have := mul_le_mul_of_nonneg_left hJetIndicatorDistLe (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (normOf_nonneg z))
  linarith [RealScaling.sqrt_mul_mul_sqrt_mul q (norm2 z) √(𝔟.growthRate + otherFamily4.growthRate - 2 * (𝔟.inf2 otherFamily4).growthRate)]
theorem truncated_local_pairing_bounds (c : SaturatedFiltration M) (z : M.F) (R : ℕ) (hz : IsIntegerStep z R) :
    limUnder cofinite (fun s : K => pairing2 z (c.eval2 (s, 1))) ≤ c.truncatedLocalPairing g z R ∧
      c.truncatedLocalPairing g z R ≤ pairing2 z (c.eval2 (-g 0 1, g 0 0)) := by
  rw [← c.localPairing_eq_truncated hg hz]
  obtain ⟨r, hr⟩ := c.exists_limit_gram_generic_fiber z
  have h0 : c.localPairing g 0 = 0 := tendsto_nhds_unique (c.tendsto_localPairing hg 0) (by simp)
  refine ⟨((tendsto_affine_of_onePoint (F := fun p => pairing2 z (c.eval2 p)) hr).limUnder_eq).trans_le ?_, c.local_pairing_le_fiber_gram hg z⟩
  have := c.local_pairing_add_limit_le hg 0 z hr
  rwa [h0, zero_add, box_comm, Filtration2.zero_eq_mk2, Filtration2.box_const, Filtration2.translate_zero] at this
end EvaluationDefects
end LocalModels
end AuxiliaryTheory
