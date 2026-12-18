/- Reading edition
Over an infinite field K, computes the mean and norm of D.supportFiltration.eval2 p
for nonzero p, bounds familyScore and filtrationScore by pairings to prove distance
bounds by sum of dist (D.z v) (D'.z v) for equal g, and evaluates k = 0, 1, 2.
-/

module

public import P.Auxiliary.S.SupportFiltrationConstruction
public import P.Auxiliary.G.GenericAndLocalFiltrationPairingBounds
import P.Auxiliary.I.IntegerStepAndConstantFamilyPairings
import P.Auxiliary.G.GeneratedSaturatedFamilyBounds
import P.Auxiliary.E.EvaluationBoundsForGradedFamilies
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem map_sections_le {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.toFiltration3 (D.z v)) (e : ℕ) : d.inducedMap _ (D.sectionSpace e) ≤ D'.sectionSpace e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.inducedMap _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (symPowMatrix (D.g v) e).det := (det_symPowMatrix_ne_zero (D.det v) e).isUnit
  rw [d.split_map_of_invertible (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact SubmoduleModel.Sub.map_mono2 _ (le_iInf (α := N.Sub _) fun j =>
    ((d.inducedMap _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data2
variable (D : Data2 M k)
theorem supportFiltration_eval_step (p : K × K) (a : ℝ) : (D.supportFiltration.eval2 p).step a = (D.generatedFamily (D.stepIndex a)).eval2 p := rfl
private theorem supportFiltration_eval_step_radius_sub (p : K × K) (j : ℕ) : (D.supportFiltration.eval2 p).step (D.totalRadius - j) = (D.generatedFamily (j + 1)).eval2 p := by
  rw [supportFiltration_eval_step, PairingEstimates.stepIndex_totalRadius_sub]
theorem supportFiltration_eval_of_adapted {p : K × K} (hp : D.IsAdapted p) : D.supportFiltration.eval2 p = D.eval2 p :=
  Filtration2.ext (funext fun a => by rw [supportFiltration_eval_step, D.eval_generatedFamily_off_support _ hp, D.eval_step_eq_map hp])
set_option linter.unusedVariables false in
theorem supportFiltration_eval_boundedBy {p : K × K} (hp : p ≠ 0) : IsIntegerStep (D.supportFiltration.eval2 p) D.totalRadius := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [supportFiltration_eval_step, stepIndex, Int.ceil_intCast]
  · have := D.supportFiltration_eval_step_radius_sub p (2 * D.totalRadius)
    rwa [PairingEstimates.generatedFamily_eq_top_of_large D (Nat.lt_succ_self _), SaturatedFamily.eval_const2,
      show (D.totalRadius - (2 * D.totalRadius : ℕ) : ℝ) = -D.totalRadius by push_cast; ring] at this
  · have : D.stepIndex (D.totalRadius + 1) = 0 := by
      rw [stepIndex, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [supportFiltration_eval_step, this, PairingEstimates.generatedFamily_zero, SaturatedFamily.eval_const2]
theorem dim_sections_eq_sum_steps {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.relativeDimension (D.sectionSpace e) = ∑ j ∈ Finset.range e, FiniteRankModel.relativeDimension ((D.supportFiltration.eval2 p).step (D.totalRadius - j)) := by
  have hDimIncrement : ∀ j, D.sectionLengthIncrement (j + 1) = FiniteRankModel.relativeDimension (D.sectionSpace (j + 1)) - FiniteRankModel.relativeDimension (D.sectionSpace j) := fun _ => rfl
  simp only [supportFiltration_eval_step_radius_sub, SaturatedFamily.dim_eval_eq_growthRate _ hp, growthRate_generatedFamily, hDimIncrement]
  rw [Finset.sum_range_sub fun e => FiniteRankModel.relativeDimension (D.sectionSpace e), GradedSaturation.dim_fin_zero, sub_zero]
theorem supportFiltration_degree_eq_sum {p : K × K} (hp : p ≠ 0) : (D.supportFiltration.eval2 p).firstMoment = ∑ v, (D.z v).firstMoment := by
  have hermite := D.dim_sections_shift 0
  rw [zero_add, D.dim_sections_eq_sum_steps hp, ← (D.supportFiltration_eval_boundedBy hp).firstMoment_add_eq_step_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem sum_dim_sections_eq_norm_sq {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.totalRadius), FiniteRankModel.relativeDimension (D.sectionSpace (e + 1)) =
    (norm2 (D.supportFiltration.eval2 p) ^ 2 + (2 * D.totalRadius + 1) * ∑ v, (D.z v).firstMoment + D.totalRadius * (D.totalRadius + 1) * M.mass2) / 2 := by
  have first := (D.supportFiltration_eval_boundedBy hp).firstMoment_add_eq_step_sum
  have split : 2 * ∑ j ∈ Finset.range (2 * D.totalRadius), ((2 * D.totalRadius : ℕ) - j : ℝ) * FiniteRankModel.relativeDimension ((D.supportFiltration.eval2 p).step (D.totalRadius - j)) =
      ∑ j ∈ Finset.range (2 * D.totalRadius), (2 * (D.totalRadius - j : ℝ) - 1) * FiniteRankModel.relativeDimension ((D.supportFiltration.eval2 p).step (D.totalRadius - j)) +
        (2 * D.totalRadius + 1) * ∑ j ∈ Finset.range (2 * D.totalRadius), FiniteRankModel.relativeDimension ((D.supportFiltration.eval2 p).step (D.totalRadius - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.dim_sections_eq_sum_steps hp, PairingEstimates.sum_prefix_eq_weighted_sum]
  rw [(D.supportFiltration_eval_boundedBy hp).norm_sq_eq_weighted_step_sum, ← D.supportFiltration_degree_eq_sum hp]
  linear_combination split / 2 - (2 * D.totalRadius + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem tendsto_familyScore {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : Tendsto
    (fun e : ℕ => FiniteRankModel.relativeDimension (M := M) (𝔟.b e ⊓ D.sectionSpace e) - (e - D.totalRadius) * 𝔟.growthRate) atTop (𝓝 (D.familyScore 𝔟)) := by
  have hTendstoJetDim := 𝔟.tendsto_dim_distinct_jet_constraints D.g D.det D.pairwise_first_rows_independent (fun v => 2 * D.R v) fun v => jetStepSpace (D.z v) (D.R v)
  have lim := (hTendstoJetDim.sub h.tendsto_degree).sub_const (D.totalRadius * 𝔟.growthRate)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [sections_eq_iInf_jet_comap, ← Finset.mul_sum, totalRadius]
    push_cast
    ring
  · simp only [familyScore, SaturatedFamily.truncatedLocalPairing, totalRadius, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem familyScore_le_inner {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {p : K × K} (hp : p ≠ 0) :
    D.familyScore 𝔟 ≤ pairing2 (Filtration2.indicator2 (𝔟.eval2 p)) (D.supportFiltration.eval2 p) := by
  refine le_of_tendsto (D.tendsto_familyScore h) ((eventually_ge_atTop (2 * D.totalRadius)).mono fun e he => ?_)
  have hGramSum := PairingEstimates.gram_indicator_add_eq_dim_sum (D.supportFiltration_eval_boundedBy hp) (𝔟.eval2 p) he
  simp only [supportFiltration_eval_step_radius_sub, 𝔟.dim_eval_eq_growthRate hp] at hGramSum
  linarith [PairingEstimates.dim_inf_le_sum_genericFiber D 𝔟 hp e]
private theorem inner_generatedFamily_eq (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    pairing2 (Filtration2.indicator2 ((D.generatedFamily e).eval2 p)) (D.supportFiltration.eval2 p) = FiniteRankModel.relativeDimension (D.sectionSpace e) - (e - D.totalRadius) * D.sectionLengthIncrement e := by
  have hGramSum := PairingEstimates.gram_indicator_add_eq_dim_sum (D.supportFiltration_eval_boundedBy hp) ((D.generatedFamily e).eval2 p) (Nat.le_add_left (2 * D.totalRadius) e)
  have low : ∑ j ∈ Finset.range e, FiniteRankModel.relativeDimension (M := M) ((D.generatedFamily e).eval2 p ⊓ (D.supportFiltration.eval2 p).step (D.totalRadius - j)) =
      FiniteRankModel.relativeDimension (D.sectionSpace e) := by
    rw [D.dim_sections_eq_sum_steps hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.supportFiltration_eval_step_radius_sub p j).trans_le (SaturatedFamily.eval_mono (PairingEstimates.generatedFamily_mono D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.generatedFamily e).eval2 p ⊓ (D.supportFiltration.eval2 p).step (D.totalRadius - (e + j : ℕ)) = (D.generatedFamily e).eval2 p := fun j =>
    inf_eq_left.2 ((SaturatedFamily.eval_mono (PairingEstimates.generatedFamily_mono D (by omega)) p).trans_eq (D.supportFiltration_eval_step_radius_sub p _).symm)
  simp only [Finset.sum_range_add, low, high, SaturatedFamily.dim_eval_eq_growthRate _ hp, growthRate_generatedFamily, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hGramSum
  push_cast at hGramSum
  linarith
theorem familyScore_generatedFamily_eq_inner (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.familyScore (D.generatedFamily e) = pairing2 (Filtration2.indicator2 ((D.generatedFamily e).eval2 p)) (D.supportFiltration.eval2 p) := by
  refine (D.familyScore_le_inner (D.generatedFamily_hasFiniteDegree e) hp).antisymm
    (ge_of_tendsto (D.tendsto_familyScore (D.generatedFamily_hasFiniteDegree e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : FiniteRankModel.relativeDimension (D.shiftSpan e (e + j)) ≤ FiniteRankModel.relativeDimension (M := M) ((D.generatedFamily e).b (e + j) ⊓ D.sectionSpace (e + j)) :=
    FiniteRankModel.dim_strictMono.monotone (le_inf (D.shiftSpan_le_saturatedFamily he) (D.shiftSpan_le_sections he))
  rw [dim_shiftSpan] at le
  rw [D.inner_generatedFamily_eq e hp, growthRate_generatedFamily]
  push_cast
  linarith
theorem familyScore_add_le_join_inf {𝔟 otherFamily2 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) :
    D.familyScore 𝔟 + D.familyScore otherFamily2 ≤ D.familyScore (𝔟.join2 otherFamily2) + D.familyScore (𝔟.inf2 otherFamily2) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_familyScore h).add (D.tendsto_familyScore h'))
    ((D.tendsto_familyScore (h.join2 h')).add (D.tendsto_familyScore (h.inf2 h'))) fun e => ?_
  have hDimSupInf := FiniteRankModel.dim_sup_add_dim_inf (M := M) (𝔟.b e ⊓ D.sectionSpace e) (otherFamily2.b e ⊓ D.sectionSpace e)
  have join : FiniteRankModel.relativeDimension (M := M) (𝔟.b e ⊓ D.sectionSpace e ⊔ otherFamily2.b e ⊓ D.sectionSpace e) ≤
      FiniteRankModel.relativeDimension (M := M) ((𝔟.join2 otherFamily2).b e ⊓ D.sectionSpace e) := FiniteRankModel.dim_strictMono.monotone
    (sup_le (inf_le_inf_right _ (SaturatedFamily.le_join_left2 e)) (inf_le_inf_right _ (SaturatedFamily.le_join_right e)))
  have meet : 𝔟.b e ⊓ D.sectionSpace e ⊓ (otherFamily2.b e ⊓ D.sectionSpace e) = (𝔟.inf2 otherFamily2).b e ⊓ D.sectionSpace e := (inf_inf_distrib_right ..).symm
  rw [meet] at hDimSupInf
  linear_combination join - hDimSupInf + (e - D.totalRadius) * SaturatedFamily.growthRate_join_add_inf h h'
theorem familyScore_le_pushforward {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (D' : Data2 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.toFiltration3 (D.z v)) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : D.familyScore 𝔟 ≤ D'.familyScore (𝔟.pushforward2 d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.pushforward_degree_and_eval_limit d h
  refine le_of_tendsto_of_tendsto' (D.tendsto_familyScore h) (D'.tendsto_familyScore fin) fun e => ?_
  rw [rk, totalRadius, totalRadius, hR, ← d.rank_split_eq]
  refine sub_le_sub_right (FiniteRankModel.dim_strictMono.monotone (((d.inducedMap _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (GradedSaturation.le_saturation (fun e => d.inducedMap (Fin e) (𝔟.b e)) e) (map_sections_le d D D' hg hR hz e)
omit [Infinite K] in
private theorem filtrationScore_eq_integral (c : SaturatedFiltration M) :
    Integrable (fun a => D.familyScore (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) ∧
      D.filtrationScore c = ∫ a, (D.familyScore (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) := by
  have con := fun v => PairingEstimates.integrable_centered_step c (·.truncatedLocalPairing (D.g v) (D.z v) (D.R v))
    (by rw [PairingEstimates.truncated_local_pairing_const (D.det v) (D.int v), Filtration2.indicator_bot, inner_zero_left2])
    ((PairingEstimates.truncated_local_pairing_const (D.det v) (D.int v) ⊤).trans (Filtration2.inner_indicator_top _))
  have dg := PairingEstimates.integrable_centered_step c SaturatedFamily.degree4 (SaturatedFamily.const_finiteDegree_and_degree_zero _).2 (SaturatedFamily.const_finiteDegree_and_degree_zero _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.familyScore (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) = fun a =>
      ∑ v, ((c.step a).truncatedLocalPairing (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).firstMoment else 0) - (c.step a).degree4 := by
    funext a
    rw [familyScore, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem filtrationScore_le_inner_eval (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) : D.filtrationScore c ≤ pairing2 (c.eval2 p) (D.supportFiltration.eval2 p) := by
  obtain ⟨int, eq⟩ := D.filtrationScore_eq_integral c
  obtain ⟨hInnerIntegrable, eq'⟩ := PairingEstimates.inner_eq_integral_centered_step (c.eval2 p) (D.supportFiltration.eval2 p)
  rw [D.supportFiltration_degree_eq_sum hp] at hInnerIntegrable eq'
  rw [eq, eq']
  exact integral_mono int hInnerIntegrable fun a => sub_le_sub_right (D.familyScore_le_inner (c.deg a) hp) _
theorem filtrationScore_le_genericInner (c : SaturatedFiltration M) : D.filtrationScore c ≤ c.genericInner D.supportFiltration :=
  ge_of_tendsto' (c.tendsto_fiber_gram_generic_inner D.supportFiltration) fun s => D.filtrationScore_le_inner_eval c (pointToModel_ne_zero s)
theorem filtrationScore_supportFiltration : D.filtrationScore D.supportFiltration = D.supportFiltration.genericInner D.supportFiltration := by
  have hp := pointToModel_ne_zero (K := K) OnePoint.infty
  rw [D.supportFiltration.generic_self_eq_fiber_norm_sq hp, ← inner_self, (PairingEstimates.inner_eq_integral_centered_step _ _).2, D.supportFiltration_degree_eq_sum hp, (D.filtrationScore_eq_integral _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.familyScore_generatedFamily_eq_inner _ hp))
end Data2
theorem genericDist_supportFiltration_le (D D' : Data2 M k) (hg : D.g = D'.g) : D.supportFiltration.genericDist D'.supportFiltration ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : Data2 M k) (c : SaturatedFiltration M), E.filtrationScore c = ∑ v, c.localPairing (E.g v) (E.z v) - c.degree4 := fun E c => by
    simp only [Data2.filtrationScore, fun v => SaturatedFiltration.localPairing_eq_truncated (E.det v) c (E.int v)]
  have h₁ := D.filtrationScore_le_genericInner D'.supportFiltration
  have h₂ := D'.filtrationScore_le_genericInner D.supportFiltration
  have h₃ := D.filtrationScore_supportFiltration
  have h₄ := D'.filtrationScore_supportFiltration
  have hSumLe := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    SaturatedFiltration.local_pairing_mixed_diff_le (D.det v) D.supportFiltration D'.supportFiltration (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at hSumLe
  rw [PairingEstimates.generic_inner_comm] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact PairingEstimates.sqrt_le_of_le_mul_sqrt (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) hSumLe)
theorem dist_supportFiltration_eval_le (D D' : Data2 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (genericDist_supportFiltration_le D D' hg)
  rw [dist_sq_eq_norm_sq_sub_inner, D.supportFiltration.generic_self_eq_fiber_norm_sq hp, D'.supportFiltration.generic_self_eq_fiber_norm_sq hp]
  linarith [D.supportFiltration.generic_inner_le_fiber_gram D'.supportFiltration hp]
theorem sum_pairing_le_supportFiltration_eval (D : Data2 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, pairing2 (D.z v) y ≤ pairing2 (D.supportFiltration.eval2 p) y := by
  have step : ∀ S, ∑ v, pairing2 (Filtration2.indicator2 S) (D.z v) ≤ pairing2 (Filtration2.indicator2 S) (D.supportFiltration.eval2 p) := fun S => by
    simpa only [Data2.familyScore, fun v => PairingEstimates.truncated_local_pairing_const (D.det v) (D.int v), (SaturatedFamily.const_finiteDegree_and_degree_zero S).2, sub_zero,
      SaturatedFamily.eval_const2] using D.familyScore_le_inner (SaturatedFamily.const_finiteDegree_and_degree_zero S).1 hp
  simp only [inner_comm _ y, Filtration2.inner_eq_integral_centered_step y]
  rw [← integral_finsetSum _ fun v _ => y.integrable_centered_inner_step _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrable_centered_inner_step _) (y.integrable_centered_inner_step _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.supportFiltration_degree_eq_sum hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem supportFiltration_eval_two (D : Data2 M 2) (p : K × K) (hp : p ≠ 0) : D.supportFiltration.eval2 p = D.z 0 ⊞₂ D.z 1 := by
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) (by rw [D.supportFiltration_degree_eq_sum hp, Fin.sum_univ_two])).symm
  have := PairingEstimates.iInf_step_le_supportFiltration D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem supportFiltration_eval_one (D : Data2 M 1) (p : K × K) (hp : p ≠ 0) : D.supportFiltration.eval2 p = D.z 0 := by
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) (by rw [D.supportFiltration_degree_eq_sum hp, Fin.sum_univ_one])).symm
  have := PairingEstimates.iInf_step_le_supportFiltration D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem supportFiltration_eval_zero (D : Data2 M 0) (p : K × K) (hp : p ≠ 0) : D.supportFiltration.eval2 p = 0 := by
  have int : IsIntegerStep (D.supportFiltration.eval2 p) 0 := D.supportFiltration_eval_boundedBy hp
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) (by simp [D.supportFiltration_degree_eq_sum hp, Filtration2.first_moment_eq_zero2])).symm
  rw [Filtration2.zero_step]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.supportFiltration.eval2 p).anti (by simpa using ha))
  · exact bot_le

end LocalModels
end AuxiliaryTheory
