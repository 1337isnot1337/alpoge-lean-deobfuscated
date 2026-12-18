/- Reading edition
Defines normalizedProfileAt a μ i j = a i j μ / μ.toNNReal and proves
specialized_coeff_truncated: if IsDecreasingTable n a then
IsTruncatedAntitone n (normalizedProfileAt a μ), for any real μ. Proves
exists_eventually_reindex_sequence: given StandardWindowConventions, a finite family of tables
a j with IsDecreasingTable n (a j), and δ > 0, there is a finite index type ι, pairwise disjoint
open sets U k ⊆ admissibleWindow p each satisfying withinBounds p (indicatorWeight (U k)) for
some lam and U k ⊆ Set.Icc lo ((1 + δ) * lo) for some lo > 0, and points μ k ∈ U k, such that for
every j the sum over i of logDistanceSq p n (a j i) against the windowProfileFamily2 sum of
normalizedProfileAt (a j) (μ k) over the U k is at most δ. Warning: despite its name,
exists_eventually_reindex_sequence states no eventuality and no reindexing sequence; it is an
existence statement for a finite family of windows and sample points.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks
public import P.Zeta.L.LogMeasureAndDisjointWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.LogMeasurePartitions

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

def normalizedProfileAt (a : ProfileFamily r) (μ : ℝ) : Fin (r + 1) → ℕ → ℝ≥0 := fun i j => a i j μ / μ.toNNReal

set_option maxHeartbeats 800000 in
theorem exists_eventually_reindex_sequence (hW : ZeroEstimates.StandardWindowConventions) {J : Type} [Fintype J] (a : J → ProfileFamily r)
    (ha : ∀ j, IsDecreasingTable n (a j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (μ : ι → ℝ),
      (∀ k, IsOpen (U k) ∧ U k ⊆ admissibleWindow p ∧ ∃ lam : ℝ≥0, withinBounds p (indicatorWeight (U k)) lam) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ k, ∃ lo : ℝ, 0 < lo ∧ U k ⊆ Set.Icc lo ((1 + δ) * lo)) ∧ (∀ k, μ k ∈ U k) ∧
      ∀ j, ∑ i, ZeroEstimates.Cone.logDistanceSq p n (a j i) (∑ k, windowProfileFamily2 (normalizedProfileAt (a j) (μ k)) (U k) i) ≤ δ := by
  classical
  have hWindowEq : admissibleWindow p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hWindowMeasurable : MeasurableSet (admissibleWindow p) := by rw [hWindowEq]; exact measurableSet_Ioo
  have hb : ∀ q : J × Fin (r + 1), ∃ B : ℝ≥0, ∀ m μ, a q.1 q.2 m μ ≤ B := fun q => (ha q.1 q.2).2.1
  choose bound17 hBoundSpec4 using hb
  set B : ℝ≥0 := ∑ q, bound17 q with hSumEq17
  have hB : ∀ j i m μ, a j i m μ ≤ B := fun j i m μ =>
    (hBoundSpec4 (j, i) m μ).trans (Finset.single_le_sum (fun q _ => zero_le) (Finset.mem_univ (j, i)))
  set C : ℝ := (B : ℝ) * (1 + p) with hC
  set ε0 : ℝ := δ / ((r + 1) * n + 1) with hEpsilonZeroEq
  have hε0 : 0 < ε0 := by positivity
  set delta : ℝ := min (1 / p) (ε0 / (2 * p ^ 2)) with hDeltaEq6
  have hDeltaPos : 0 < delta := lt_min (by positivity) (by positivity)
  set h : ℝ := δ / 3 with hDef2
  have hh : 0 < h := by positivity
  let g : Option (J × Fin (r + 1) × Fin n) → ℝ → ℝ := fun o μ =>
    o.elim (μ / h) fun t => (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / delta
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_id.div_const _
    | some t => exact (((ha t.1 t.2.1).1 t.2.2).coe_nnreal_real.div measurable_id).div_const _
  have hgb : ∀ o, ∃ B' : ℝ, ∀ μ ∈ admissibleWindow p, |g o μ| ≤ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨p / h, fun μ hμ => ?_⟩
      rw [hWindowEq] at hμ
      change |μ / h| ≤ p / h
      rw [abs_of_pos (div_pos (by linarith [hμ.1]) hh)]
      exact div_le_div_of_nonneg_right hμ.2.le hh.le
    | some t =>
      refine ⟨B / delta, fun μ hμ => ?_⟩
      rw [hWindowEq] at hμ
      change |(a t.1 t.2.1 t.2.2 μ : ℝ) / μ / delta| ≤ B / delta
      have h0 : 0 ≤ (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / delta :=
        div_nonneg (div_nonneg (NNReal.coe_nonneg _) (by linarith [hμ.1])) hDeltaPos.le
      rw [abs_of_nonneg h0]
      refine div_le_div_of_nonneg_right ?_ hDeltaPos.le
      exact (div_le_self (NNReal.coe_nonneg _) hμ.1.le).trans (NNReal.coe_le_coe.2 (hB _ _ _ _))
  obtain ⟨indexType, _, V, hVMeasurable, hVPairwiseDisjoint, hVU, hfl⟩ := exists_finite_partition_constant_floors hWindowMeasurable g hgm hgb
  choose levels3 hzf using hfl
  set cellTolerance : ℝ := ε0 / (2 * (C ^ 2 + 1) * (Fintype.card indexType + 1)) with hRatioEq6
  have hε2 : 0 < cellTolerance := by positivity
  have hVSubsetWindow : ∀ σ, V σ ⊆ admissibleWindow p := fun σ => hVU ▸ Set.subset_iUnion V σ
  have hK : ∀ σ, ∃ K ⊆ V σ, IsCompact K ∧ volume (V σ \ K) < ENNReal.ofReal cellTolerance := by
    intro σ
    refine (hVMeasurable σ).exists_isCompact_sdiff_lt ?_ (by simpa using hε2)
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo 1 (p : ℝ))) ?_
      (measure_mono ((hVSubsetWindow σ).trans hWindowEq.le))
    simp [Real.volume_Ioo]
  choose K hKV hKc hKMeasure using hK
  have hKPairwiseDisjoint : Pairwise (Function.onFun Disjoint K) := fun σ τ hSigmaNeTau => (hVPairwiseDisjoint hSigmaNeTau).mono (hKV σ) (hKV τ)
  obtain ⟨Wo, hWoOpen, hWoCond⟩ := exists_disjoint_open_supersets K hKc hKPairwiseDisjoint
  let ι := {σ : indexType // (K σ).Nonempty}
  let samplePoint : ι → ℝ := fun k => k.2.some
  let U : ι → Set ℝ := fun k =>
    Wo k.1 ∩ admissibleWindow p ∩ Set.Ioo (h * (levels3 none k.1 - 1)) (h * (levels3 none k.1 + 2))
  have hKMemU : ∀ (σ : indexType) (μ : ℝ) (hμ : μ ∈ K σ), μ ∈ U ⟨σ, ⟨μ, hμ⟩⟩ := by
    intro σ μ hμ
    have hV := hKV σ hμ
    have hfl := hzf none σ μ hV
    have h1 := Int.floor_le (μ / h)
    have h2 := Int.lt_floor_add_one (μ / h)
    change ⌊μ / h⌋ = _ at hfl
    rw [hfl] at h1 h2
    have e1 : h * levels3 none σ ≤ μ := by rw [le_div_iff₀ hh] at h1; linarith
    have e2 : μ < h * (levels3 none σ + 1) := by rw [div_lt_iff₀ hh] at h2; linarith
    exact ⟨⟨((hWoOpen σ).2 hμ), hVSubsetWindow σ hV⟩, by nlinarith, by nlinarith⟩
  have hChoiceMem : ∀ k, samplePoint k ∈ U k := fun k => hKMemU k.1 _ k.2.some_mem
  have hUI : ∀ k, U k ⊆ Set.Ioo 1 (p : ℝ) := fun k μ hμ => hWindowEq ▸ hμ.1.2
  have hUPairwiseDisjoint : Pairwise (Function.onFun Disjoint U) := by
    intro k l hKNeL
    have : k.1 ≠ l.1 := fun e => hKNeL (Subtype.ext e)
    exact (hWoCond this).mono (fun μ hμ => hμ.1.1) (fun μ hμ => hμ.1.1)
  have hSpecializedCoeffLeB : ∀ j i m k, normalizedProfileAt (a j) (samplePoint k) i m ≤ B := by
    intro j i m k
    have h1 : 1 < samplePoint k := (hUI k (hChoiceMem k)).1
    have hOneLeSampleNNReal : (1 : ℝ≥0) ≤ (samplePoint k).toNNReal := by simpa using Real.toNNReal_le_toNNReal h1.le
    exact (div_le_self zero_le hOneLeSampleNNReal).trans (hB _ _ _ _)

  refine ⟨ι, inferInstance, U, samplePoint, fun k => ?_, hUPairwiseDisjoint, fun k => ?_, hChoiceMem, fun j => ?_⟩
  · have hUo : IsOpen (U k) := ((hWoOpen k.1).1.inter (by rw [hWindowEq]; exact isOpen_Ioo)).inter isOpen_Ioo
    have hUSubsetWindow : U k ⊆ admissibleWindow p := fun μ hμ => hμ.1.2
    exact ⟨hUo, hUSubsetWindow, (p : ℝ).toNNReal,
      ⟨isWindowWeight_identityIndicator hUo.measurableSet hUSubsetWindow, grading_degree_le_of_relation (hUI k), logInner_indicator_self_pos hUo ⟨samplePoint k, hChoiceMem k⟩ (hUI k)⟩⟩
  · refine ⟨max (h * (levels3 none k.1 - 1)) 1, by positivity, fun μ hμ => ⟨?_, ?_⟩⟩
    · exact max_le hμ.2.1.le (hUI k hμ).1.le
    · have hm1 : (1 : ℝ) ≤ max (h * (levels3 none k.1 - 1)) 1 := le_max_right _ _
      have hProductLeMax : h * (levels3 none k.1 - 1) ≤ max (h * (levels3 none k.1 - 1)) 1 := le_max_left _ _
      have hDeltaMulLe := mul_le_mul_of_nonneg_left hm1 hδ.le
      have hMuCond := hμ.2.2
      nlinarith
  · have hG : ∀ i m μ, (∑ k, windowProfileFamily2 (normalizedProfileAt (a j) (samplePoint k)) (U k) i) m μ =
        ∑ k, normalizedProfileAt (a j) (samplePoint k) i m * indicatorWeight (U k) μ := by
      intro i m μ
      simp only [Finset.sum_apply, windowProfileFamily2, Pi.smul_apply, smul_eq_mul]
    let Z : Set ℝ := admissibleWindow p \ ⋃ σ, K σ
    have hZMeasurable : MeasurableSet Z := hWindowMeasurable.diff (MeasurableSet.iUnion fun σ => (hKc σ).isClosed.measurableSet)
    have hfin := is_finite_measure2 (p := p)
    have hLogMeasureZLe : (logMeasure p).real Z ≤ ε0 / (2 * (C ^ 2 + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hsub : Z ∩ Set.Ico 1 (p : ℝ) ⊆ ⋃ σ, V σ \ K σ := by
        intro μ hμ
        have hMuMemUnionV : μ ∈ ⋃ σ, V σ := hVU ▸ hμ.1.1
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 hMuMemUnionV
        exact Set.mem_iUnion.2 ⟨σ, hσ, fun hK => hμ.1.2 (Set.mem_iUnion.2 ⟨σ, hK⟩)⟩
      calc logMeasure p Z ≤ volume (Z ∩ Set.Ico 1 (p : ℝ)) := logMeasure_le_volume_inter Z hZMeasurable
        _ ≤ volume (⋃ σ, V σ \ K σ) := measure_mono hsub
        _ ≤ ∑ σ, volume (V σ \ K σ) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _σ : indexType, ENNReal.ofReal cellTolerance := Finset.sum_le_sum fun σ _ => (hKMeasure σ).le
        _ = ENNReal.ofReal (Fintype.card indexType * cellTolerance) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε0 / (2 * (C ^ 2 + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((Fintype.card indexType : ℝ) + 1) * cellTolerance = ε0 / (2 * (C ^ 2 + 1)) := by
            rw [hRatioEq6]; field_simp
          nlinarith

    have hLogDistSqLe : ∀ (i : Fin (r + 1)) (m : ℕ), m < n →
        logDistSq p (ZeroEstimates.cut2 p (a j i m)) (ZeroEstimates.cut2 p ((∑ k, windowProfileFamily2 (normalizedProfileAt (a j) (samplePoint k)) (U k) i) m)) ≤ ε0 := by
      intro i m hm
      have hPointwiseSqDiff : ∀ μ, ((ZeroEstimates.cut2 p (a j i m) μ : ℝ) - ZeroEstimates.cut2 p ((∑ k, windowProfileFamily2 (normalizedProfileAt (a j) (samplePoint k)) (U k) i) m) μ) ^ 2
          ≤ (p * delta) ^ 2 + C ^ 2 * Z.indicator 1 μ := by
        intro μ
        by_cases hMuMemWindow : μ ∈ admissibleWindow p
        swap
        · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hMuMemWindow, NNReal.coe_zero, sub_zero]
          have : 0 ≤ C ^ 2 * Z.indicator 1 μ :=
            mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          nlinarith [sq_nonneg ((p : ℝ) * delta)]
        simp only [ZeroEstimates.cut2, Set.indicator_of_mem hMuMemWindow]
        rw [hG]
        have hμ1 : 1 < μ := (hWindowEq ▸ hMuMemWindow).1
        have hμp : μ < p := (hWindowEq ▸ hMuMemWindow).2
        by_cases hNoWitness : ∃ σ, μ ∈ K σ
        · obtain ⟨σ, hσ⟩ := hNoWitness
          have hDataZ : μ ∉ Z := fun hz => hz.2 (Set.mem_iUnion.2 ⟨σ, hσ⟩)
          rw [Set.indicator_of_notMem hDataZ, mul_zero, add_zero]
          let k : ι := ⟨σ, μ, hσ⟩
          rw [sum_weighted_indicators_of_mem hUPairwiseDisjoint _ (hKMemU σ μ hσ : μ ∈ U k)]
          have hSampleMemK : samplePoint k ∈ K σ := k.2.some_mem
          have hOneLtSample : 1 < samplePoint k := (hUI k (hChoiceMem k)).1
          have e1 := hzf (some (j, i, ⟨m, hm⟩)) σ μ (hKV σ hσ)
          have e2 := hzf (some (j, i, ⟨m, hm⟩)) σ (samplePoint k) (hKV σ hSampleMemK)
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
          change |(a j i m μ : ℝ) / μ / delta - (a j i m (samplePoint k) : ℝ) / (samplePoint k) / delta| < 1 at hlt
          rw [← sub_div, abs_div, abs_of_pos hDeltaPos, div_lt_one hDeltaPos] at hlt
          have hc : ((normalizedProfileAt (a j) (samplePoint k) i m * μ.toNNReal : ℝ≥0) : ℝ) = (a j i m (samplePoint k) : ℝ) / samplePoint k * μ := by
            simp only [normalizedProfileAt, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ samplePoint k),
              Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
          rw [hc]
          have habs : |(a j i m μ : ℝ) - (a j i m (samplePoint k) : ℝ) / samplePoint k * μ| ≤ p * delta := by
            have : (a j i m μ : ℝ) - (a j i m (samplePoint k) : ℝ) / samplePoint k * μ =
                ((a j i m μ : ℝ) / μ - (a j i m (samplePoint k) : ℝ) / samplePoint k) * μ := by
              rw [sub_mul, div_mul_cancel₀ _ (by linarith : μ ≠ 0)]
            rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < μ)]
            nlinarith [abs_nonneg ((a j i m μ : ℝ) / μ - (a j i m (samplePoint k) : ℝ) / samplePoint k)]
          calc _ = |(a j i m μ : ℝ) - (a j i m (samplePoint k) : ℝ) / samplePoint k * μ| ^ 2 := (sq_abs _).symm
            _ ≤ (p * delta) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have hDataZ : μ ∈ Z := ⟨hMuMemWindow, fun hu => hNoWitness (Set.mem_iUnion.1 hu)⟩
          rw [Set.indicator_of_mem hDataZ, Pi.one_apply, mul_one]
          have hCoeffSumLe : (∑ k, normalizedProfileAt (a j) (samplePoint k) i m * indicatorWeight (U k) μ) ≤ B * (p : ℝ).toNNReal := by
            by_cases hU : ∃ k, μ ∈ U k
            · obtain ⟨k, hk⟩ := hU
              rw [sum_weighted_indicators_of_mem hUPairwiseDisjoint _ hk]
              exact mul_le_mul' (hSpecializedCoeffLeB j i m k) (Real.toNNReal_le_toNNReal (hUI k hk).2.le)
            · rw [sum_weighted_indicators_of_notMem _ fun k hk => hU ⟨k, hk⟩]
              exact zero_le
          have hRealCoeffSumLe : ((∑ k, normalizedProfileAt (a j) (samplePoint k) i m * indicatorWeight (U k) μ : ℝ≥0) : ℝ) ≤ B * p := by
            have := NNReal.coe_le_coe.2 hCoeffSumLe
            rwa [NNReal.coe_mul, Real.coe_toNNReal _ hp0.le] at this
          have hCoeffSumNonneg := NNReal.coe_nonneg (∑ k, normalizedProfileAt (a j) (samplePoint k) i m * indicatorWeight (U k) μ)
          have hA := NNReal.coe_le_coe.2 (hB j i m μ)
          have hCoeffNonneg := NNReal.coe_nonneg (a j i m μ)
          have hB0 := NNReal.coe_nonneg B
          have hsq : ((a j i m μ : ℝ) - (∑ k, normalizedProfileAt (a j) (samplePoint k) i m * indicatorWeight (U k) μ : ℝ≥0)) ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> rw [hC] <;> nlinarith
          nlinarith [sq_nonneg ((p : ℝ) * delta)]
      have hDeltaLeInvP : delta ≤ 1 / p := min_le_left _ _
      have hDeltaLeEpsilonDiv : delta ≤ ε0 / (2 * p ^ 2) := min_le_right _ _
      have hu1 : (p : ℝ) * delta ≤ 1 := by
        calc (p : ℝ) * delta ≤ p * (1 / p) := mul_le_mul_of_nonneg_left hDeltaLeInvP hp0.le
          _ = 1 := by field_simp
      have hu2 : (p : ℝ) * delta ≤ ε0 / (2 * p) := by
        calc (p : ℝ) * delta ≤ p * (ε0 / (2 * p ^ 2)) := mul_le_mul_of_nonneg_left hDeltaLeEpsilonDiv hp0.le
          _ = ε0 / (2 * p) := by field_simp
      have hu0 : 0 ≤ (p : ℝ) * delta := by positivity
      have hL := logMeasure_real_univ_le (p := p)
      have hMeasNonneg : 0 ≤ (logMeasure p).real Set.univ := measureReal_nonneg
      have hLogMeasureZNonneg : 0 ≤ (logMeasure p).real Z := measureReal_nonneg
      have hi1 : Integrable (fun μ => C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (logMeasure p) :=
        ((integrable_const (1 : ℝ)).indicator hZMeasurable).const_mul _
      have hint : Integrable (fun μ => (p * delta) ^ 2 + C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (logMeasure p) :=
        (integrable_const _).add hi1
      unfold logDistSq
      calc _ ≤ ∫ μ, ((p * delta) ^ 2 + C ^ 2 * Z.indicator 1 μ) ∂logMeasure p :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
              (Filter.Eventually.of_forall hPointwiseSqDiff)
        _ = (p * delta) ^ 2 * (logMeasure p).real Set.univ + C ^ 2 * (logMeasure p).real Z := by
          rw [integral_add (integrable_const _) hi1,
            integral_const, integral_const_mul, integral_indicator_one hZMeasurable, smul_eq_mul]
          ring
        _ ≤ ε0 / 2 + ε0 / 2 := by
          refine add_le_add ?_ ?_
          · have s1 : (p * delta) ^ 2 * (logMeasure p).real Set.univ ≤ (p * delta) * p := by
              nlinarith [mul_le_mul_of_nonneg_left hL hu0, mul_nonneg hu0 hMeasNonneg]
            have s2 : (p * delta) * p ≤ ε0 / (2 * p) * p := mul_le_mul_of_nonneg_right hu2 hp0.le
            have hHalfEq : ε0 / (2 * p) * p = ε0 / 2 := by field_simp
            linarith
          · have s1 : C ^ 2 * (logMeasure p).real Z ≤ (C ^ 2 + 1) * (logMeasure p).real Z := by nlinarith
            have s2 := mul_le_mul_of_nonneg_left hLogMeasureZLe (by positivity : (0 : ℝ) ≤ C ^    2 + 1)
            have hHalfEq : (C ^ 2 + 1) * (ε0 / (2 * (C ^ 2 + 1))) = ε0 / 2 := by field_simp
            linarith
        _ = ε0 := by ring
    calc ∑ i, ZeroEstimates.Cone.logDistanceSq p n (a j i) (∑ k, windowProfileFamily2 (normalizedProfileAt (a j) (samplePoint k)) (U k) i)
        ≤ ∑ _i : Fin (r + 1), ∑ _m ∈ Finset.range n, ε0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [ZeroEstimates.Cone.logDistanceSq]
          exact Finset.sum_le_sum fun m hm => hLogDistSqLe i m (Finset.mem_range.1 hm)
      _ = ((r : ℝ) + 1) * n * ε0 := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ δ := by
          have hden : (0 : ℝ) < ((r : ℝ) + 1) * n + 1 := by positivity
          have e : (((r : ℝ) + 1) * n + 1) * ε0 = δ := by rw [hEpsilonZeroEq]; exact mul_div_cancel₀ δ hden.ne'
          nlinarith

theorem specialized_coeff_truncated {a : ProfileFamily r} (ha : IsDecreasingTable n a) (μ : ℝ) : IsTruncatedAntitone n (normalizedProfileAt a μ) := by
  refine ⟨fun i => antitone_nat_of_succ_le fun j => ?_, fun i j hj => ?_⟩
  · exact div_le_div_of_nonneg_right ((ha i).2.2.1 j μ) zero_le
  · simp only [normalizedProfileAt, (ha i).2.2.2 j hj, Pi.zero_apply, zero_div]

end ZetaTheory.ProjectiveLineShells
