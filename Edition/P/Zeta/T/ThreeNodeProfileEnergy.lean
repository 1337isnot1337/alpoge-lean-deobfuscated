/- Reading edition
Constructs lifts of three auxiliary residue points and combines finite weight identities
with logarithmic integrals to bound the energy of scaled indicator profiles.
-/

module
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.D.DigitwiseInterpolationEnergy
public import P.Zeta.M.MaximizingPairScoreBounds
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.ZeroEstimates.S.SplitProfileNormCalculations
public import P.CoordinateModels.W.WindowStepApproximationOnUnitToPRange
public import P.PrimeCoordinates.L.LogCircleMeasureUniqueness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ThreeNodeInterpolation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

theorem injective_aux_node_weight_level_set : Function.Injective fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [IntegralProjectivePoint.weightLevelSet, nodeOfIndex2] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem aux_index_weight_level_set_aux_node (v : Fin 3) : nodeIndex p (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)) = v := by
  have hinj := injective_aux_node_weight_level_set (p := p)
  unfold nodeIndex
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_aux_points_eq_sum_fin {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ nodeLevels p, f (nodeIndex p x) = ∑ v, f v := by
  classical
  unfold nodeLevels
  rw [Finset.sum_image (fun a _ b _ h => injective_aux_node_weight_level_set h)]
  exact Finset.sum_congr rfl fun v _ => by rw [aux_index_weight_level_set_aux_node]

theorem card_aux_points : (nodeLevels p).card = 3 := by
  classical
  unfold nodeLevels
  rw [Finset.card_image_of_injective _ injective_aux_node_weight_level_set]
  simp

theorem weight_level_set_aux_node_of_mem {x : OnePoint (ZMod p)} (hx : x ∈ nodeLevels p) : IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 (nodeIndex p x)) = x := by
  classical
  unfold nodeLevels at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [aux_index_weight_level_set_aux_node]

def liftProjectivePoint (p : ℕ) (x : OnePoint (ZMod p)) : IntegralProjectivePoint :=
  open Classical in
  if x ∈ nodeLevels p then nodeOfIndex2 (nodeIndex p x) else Option.map (fun k : ZMod p => ((k.val : ℕ) : ℤ)) x

theorem weightLevelSet_rowPoint (x : OnePoint (ZMod p)) : IntegralProjectivePoint.weightLevelSet p (liftProjectivePoint p x) = x := by
  classical
  unfold liftProjectivePoint
  split_ifs with hx
  · exact weight_level_set_aux_node_of_mem hx
  · cases x with
    | infty => rfl
    | coe k =>
      show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
      simp

theorem is_decreasing_profile_smul_indicator {J : Set ℝ} (hIndexJ : MeasurableSet J) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨t, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [ZeroEstimates.Cone.prefixProfile, Pi.smul_def]
    split_ifs
    · exact (measurable_const.indicator hIndexJ).const_smul t
    · simpa using measurable_const
  · simp only [Pi.smul_apply, ZeroEstimates.Cone.prefixProfile, smul_eq_mul]
    split_ifs
    · by_cases h : μ ∈ J <;> simp [Set.indicator, h]
    · simp
  · simp only [Pi.smul_apply, ZeroEstimates.Cone.prefixProfile, smul_eq_mul]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (by omega) ‹¬ m < n› | simp
  · funext μ
    simp [ZeroEstimates.Cone.prefixProfile, show ¬ m < n by omega]

theorem is_decreasing_profile_zero3 : ZeroEstimates.IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem block_min_gram_smul_eq_mul_log_inner (γ : ℝ → ℝ≥0) (s t : ℝ≥0) :
    ZeroEstimates.Cone.blockMinGram p n (s • ZeroEstimates.Cone.prefixProfile n γ) (t • ZeroEstimates.Cone.prefixProfile n γ) =
      n * ((s : ℝ) * t * logInner p (ZeroEstimates.cut2 p γ) (ZeroEstimates.cut2 p γ)) := by
  unfold ZeroEstimates.Cone.blockMinGram
  rw [Finset.sum_congr rfl (g := fun _ => (s : ℝ) * t * logInner p (ZeroEstimates.cut2 p γ) (ZeroEstimates.cut2 p γ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro i hi
  have hi' : i < n := Finset.mem_range.1 hi
  simp only [Pi.smul_apply, ZeroEstimates.Cone.prefixProfile, if_pos hi', logInner, ← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ admissibleWindow p <;> simp [ZeroEstimates.cut2, h] <;> ring

theorem sum_reverse_indices (r : ℕ) : ∑ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((r - i : ℕ) : ℝ))) (r + 1), ← Nat.cast_sum]
  have h1 : ∑ j ∈ Finset.range (r + 1), (r - j) = ∑ j ∈ Finset.range (r + 1), j := by
    have := Finset.sum_range_reflect (fun j => j) (r + 1)
    simpa using this
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  rw [h1]
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  linarith

theorem sum_rho_eq_radius_add_first_moments (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i = 0 := by
  unfold ProjectiveLineShells.rho2
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  push_cast at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem rho_sq_le_rank_sq (r : ℕ) (i : Fin (r + 1)) : ProjectiveLineShells.rho2 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
  unfold ProjectiveLineShells.rho2
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hINonneg : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem unitA_bounds_and_sum : (∀ v, 0 ≤ complementWeight v ∧ complementWeight v ≤ 1) ∧ ∑ v, complementWeight v = 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> simp [complementWeight, A] <;> norm_num
  · simp [complementWeight, A, Fin.sum_univ_three]; norm_num

theorem logMeasure_univ2 : (logMeasure p).real Set.univ = Real.log p := by
  have h1 : (logMeasure p).real Set.univ = ((logMeasure p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  rw [h1, LogCircle.map_logMeasure_log, measureReal_restrict_apply_univ, Real.volume_real_Ico]
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simp [max_eq_left this]

theorem integral_sq_eq_logInner_cutOut (γ : ℝ → ℝ≥0) :
    ∫ μ in admissibleWindow p, (γ μ : ℝ) * γ μ ∂logMeasure p = logInner p (ZeroEstimates.cut2 p γ) (ZeroEstimates.cut2 p γ) := by
  unfold logInner
  rw [← integral_indicator ZeroEstimates.Cone.measurableSet_admissibleWindow]
  congr 1
  funext μ
  by_cases h : μ ∈ admissibleWindow p <;> simp [ZeroEstimates.cut2, h]

theorem three_node_profile_energy_le (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) {level2 : ℝ≥0} {J : Set ℝ} (hIndexJ : MeasurableSet J)
    (hJSubset2 : J ⊆ Set.Ici (2 * (level2 : ℝ)) ∩ admissibleWindow p) {j : ℕ} (hj : j < n) :
    nodeEnergyBound p r (nodeLevels p)
        (fun x => (level2 * (complementWeight (nodeIndex p x)).toNNReal) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0)))
        (fun _ => 0) j ≤
      (r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * level2) ^ 2 *
        logInner p (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0))) (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0))) := by
  classical
  set γ : ℝ → ℝ≥0 := J.indicator fun _ => (1 : ℝ≥0) with hγ
  set ω : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun x => (level2 * (complementWeight (nodeIndex p x)).toNNReal) • ZeroEstimates.Cone.prefixProfile n γ with hExpDef
  have := ProjectionDecomposition.is_finite_measure_log_measure2 (p := p)
  have hGammaMeas : Measurable γ := measurable_const.indicator hIndexJ
  have hGamma5 : ∀ μ, (γ μ : ℝ) = if μ ∈ J then 1 else 0 := fun μ => by
    by_cases h : μ ∈ J <;> simp [hγ, h]
  have hω : ∀ v μ, (ω v j μ : ℝ) = level2 * complementWeight (nodeIndex p v) * γ μ := fun v μ => by
    simp [hExpDef, ZeroEstimates.Cone.prefixProfile, hj, Real.coe_toNNReal _ (unitA_bounds_and_sum.1 _).1]
  have hS : ∀ μ, ∑ v ∈ nodeLevels p, (ω v j μ : ℝ) = 2 * level2 * γ μ := fun μ => by
    simp_rw [hω]
    rw [sum_aux_points_eq_sum_fin (fun k => (level2 : ℝ) * complementWeight k * γ μ), ← Finset.sum_mul, ← Finset.mul_sum, unitA_bounds_and_sum.2]
    ring
  have hK : ∀ μ, ∑ v ∈ nodeLevels p, ((((fun _ => (0 : ℕ → ℝ → ℝ≥0)) v j μ : ℝ≥0) : ℝ) + r * (ω v j μ : ℝ) / 2) =
      r * level2 * γ μ := fun μ => by
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    ring
  have hg : ∀ μ ∈ admissibleWindow p, (ZeroEstimates.Cone.scaledNormalizedWeight (nodeLevels p) ω j μ : ℝ) ≤ 1 := fun μ hμ' => by
    have hμ := ZeroEstimates.Cone.mem_window_bounds hW hμ'
    have hμ0 : 0 < μ := lt_trans one_pos hμ.1
    have hsum : ∑ v ∈ nodeLevels p, ω v j μ / μ.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, Real.coe_toNNReal _ hμ0.le, hGamma5]
      split_ifs with h
      · rw [div_le_one hμ0]
        have := (hJSubset2 h).1
        simp only [Set.mem_Ici] at this
        linarith
      · simp
    have hTwiceLeSum : ∀ v ∈ nodeLevels p, 2 * (ω v j μ / μ.toNNReal) ≤ ∑ u ∈ nodeLevels p, ω u j μ / μ.toNNReal := by
      intro v _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, hω, Real.coe_toNNReal _ hμ0.le]
      have h1 := (unitA_bounds_and_sum.2 ▸ unitA_bounds_and_sum).1 (nodeIndex p v)
      have hGammaNonneg : (0 : ℝ) ≤ γ μ := NNReal.coe_nonneg _
      have hConstNonneg : (0 : ℝ) ≤ level2 := NNReal.coe_nonneg _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hμ0.le
      nlinarith [mul_nonneg hConstNonneg hGammaNonneg, h1.1, h1.2]
    have hd := limitDensity_le_inv_p hp card_aux_points hsum hTwiceLeSum
    unfold ZeroEstimates.Cone.scaledNormalizedWeight
    push_cast
    rw [Real.coe_toNNReal _ hμ0.le]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc μ * (limitDensity (nodeLevels p) fun v => ω v j μ / μ.toNNReal : ℝ) ≤ μ * (1 / p) :=
          mul_le_mul_of_nonneg_left hd hμ0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one hp0]; exact hμ.2.le
  unfold nodeEnergyBound
  have hIntegrable : Integrable (fun μ => (γ μ : ℝ) * γ μ) (logMeasure p |>.restrict (admissibleWindow p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
    · exact ((measurable_coe_nnreal_real.comp hGammaMeas).mul (measurable_coe_nnreal_real.comp hGammaMeas)).aestronglyMeasurable
    · rw [hGamma5]; split_ifs <;> simp
  have hint : Integrable (fun μ => ((r : ℝ) + 1) * r ^ 2 + (r + 1) * ((r : ℝ) * level2) ^ 2 * ((γ μ : ℝ) * γ μ))
      (logMeasure p |>.restrict (admissibleWindow p)) :=
    (integrable_const _).add (hIntegrable.const_mul _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    (ae_restrict_of_forall_mem ZeroEstimates.Cone.measurableSet_admissibleWindow fun μ hμ => ?_)) ?_
  · simp only
    rw [hK μ]
    have hg0 : (0 : ℝ) ≤ ZeroEstimates.Cone.scaledNormalizedWeight (nodeLevels p) ω j μ := NNReal.coe_nonneg _
    have hg1 := hg μ hμ
    set g : ℝ := (ZeroEstimates.Cone.scaledNormalizedWeight (nodeLevels p) ω j μ : ℝ)
    have hSqExpand : ∀ i : Fin (r + 1), (g * ProjectiveLineShells.rho2 r i + r * level2 * γ μ) ^ 2 =
        g ^ 2 * ProjectiveLineShells.rho2 r i ^ 2 + 2 * g * (r * level2 * γ μ) * ProjectiveLineShells.rho2 r i + (r * level2 * γ μ) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hSqExpand i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_rho_eq_radius_add_first_moments, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hRhoSqSumLe : ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 ≤ (r + 1) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => rho_sq_le_rank_sq r i) ?_
      simp
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have hRhoSqNonneg : 0 ≤ ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    push_cast
    nlinarith [mul_le_mul hg2 hRhoSqSumLe hRhoSqNonneg zero_le_one]
  · rw [integral_add (integrable_const _) (hIntegrable.const_mul _),
      integral_const, integral_const_mul, integral_sq_eq_logInner_cutOut, smul_eq_mul, measureReal_restrict_apply_univ]
    have hm : (logMeasure p).real (admissibleWindow p) ≤ Real.log p :=
      logMeasure_univ2 (p := p) ▸ measureReal_mono (Set.subset_univ _)
    have hc : (0 : ℝ) ≤ (r + 1) * r ^ 2 := by positivity
    nlinarith

end ZetaTheory.ThreeNodeInterpolation
