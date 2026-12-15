/- Reading edition
Expresses squared clamped rounding as a weighted indicator sum and shows unclamped and
clamped rounding agree on a middle range. Deduces the squared norm of the rounded stage
and bounds the combined stage distance.
-/

module

public import P.Zeta.B.BlockFloorReparametrization
public import P.Zeta.C.ClampedRoundingStageDefinitions
public import P.Auxiliary.J.JointMeasureMarginalsAndMoments
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiltrationCompositionAndJointMeasures
public import P.Auxiliary.F.FiltrationJointMeasureMoments
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.S.SaturatedFamilyJetsAndTransformations
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.RoundedNorm

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic.ClampedStage ZetaTheory.Probabilistic.JetComparison

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem clampedRound_sq_eq_sum2 {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) (θ x : ℝ) :
    clampedRound κ b radius8 θ x ^ 2 = ∑ i ∈ sampledJetOrders radius8 b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - radius8 - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨quot2, hK⟩ := hBDvd
  have hNonneg6 : (0 : ℝ) < b := by exact_mod_cast hb
  have hTwiceRDivBEqCount : 2 * radius8 / b = quot2 := by rw [hK]; exact Nat.mul_div_cancel_left quot2 (by omega)
  have hProdEq22 : (quot2 : ℝ) * b = 2 * (radius8 : ℝ) := by
    have : ((2 * radius8 : ℕ) : ℝ) = ((b * quot2 : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * radius8 / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold sampledJetOrders
  have hIccEqIco : Finset.Icc 1 quot2 = Finset.Ico 1 (quot2 + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, hTwiceRDivBEqCount, hIccEqIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + radius8 + θ with hy
  set m : ℝ := min (max y 0) (2 * (radius8 : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have hmLeTwiceR : m ≤ 2 * (radius8 : ℝ) := min_le_right _ _
  have hkNonneg : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 hNonneg6.le)
  have hkLeCount : k ≤ quot2 := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ quot2 := by rw [div_le_iff₀ hNonneg6]; linarith
    push_cast; linarith
  have hValueEqBMulK : clampedRound κ b radius8 θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range quot2, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - radius8 - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have htLtCount : t < quot2 := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (radius8 : ℝ) := by
      rw [← hProdEq22]
      have : ((1 + t : ℕ) : ℝ) ≤ quot2 := by exact_mod_cast (by omega : 1 + t ≤ quot2)
      exact mul_le_mul_of_nonneg_right this hNonneg6.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - radius8 - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - radius8 - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - radius8 - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - radius8 - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ hNonneg6]
        push_cast
        constructor <;> intro h <;> linarith
      have hStepLeMIffLeY : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, hStepLeMIffLeY]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set kNat : ℕ := k.toNat with hUpper13
  have hkNatCast : (kNat : ℤ) = k := Int.toNat_of_nonneg hkNonneg
  have hkNatLeCount : kNat ≤ quot2 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hkNatLeCount]
  have h1 : ∑ t ∈ Finset.range kNat, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range kNat, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico kNat quot2, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) kNat, hValueEqBMulK]
  have : ((kNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkNatCast
  rw [this]
  push_cast
  ring

theorem roundDown_eq_clampedRound {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ a : ℝ}
    (h0 : -κ * ((radius8 : ℝ) + θ) ≤ a) (h1 : a < κ * ((radius8 : ℝ) + b - θ)) :
    blockFloor κ b radius8 θ a = clampedRound κ b radius8 θ a := by
  obtain ⟨quot2, hK⟩ := hBDvd
  have hNonneg6 : (0 : ℝ) < b := by exact_mod_cast hb
  have hProdEq22 : (b : ℝ) * quot2 = 2 * (radius8 : ℝ) := by
    have : ((2 * radius8 : ℕ) : ℝ) = ((b * quot2 : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  unfold blockFloor clampedRound
  set y : ℝ := a / κ + radius8 + θ with hy
  have hy0 : 0 ≤ y := by
    have : -((radius8 : ℝ) + θ) ≤ a / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith
  have hy1 : y < 2 * (radius8 : ℝ) + b := by
    have : a / κ < (radius8 : ℝ) + b - θ := by
      rw [div_lt_iff₀ hκ]
      linarith
    linarith
  rw [max_eq_left hy0]
  rcases le_or_gt y (2 * (radius8 : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have hR : 2 * (radius8 : ℝ) / b = quot2 := by
      rw [← hProdEq22]
      field_simp
    have hfl : ⌊y / b⌋ = ⌊2 * (radius8 : ℝ) / b⌋ := by
      rw [hR, Int.floor_natCast, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hNonneg6]
        push_cast
        linarith
      · rw [div_lt_iff₀ hNonneg6]
        push_cast
        linarith
    rw [hfl]

theorem normFromZero_roundedStage_sq (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    (htop : ∀ x ≤ -κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊥) (q : ℕ) :
    norm2 (jetFiltration2 c g hg hκ b radius8 θ q) ^ 2 = q * weightedGrowthSum radius8 b (fun i => c.step (κ * ((i : ℝ) - radius8 - θ))) := by
  set x : Filtration2 (M.Sub (Fin q)) := c.jets g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (Filtration2.jointMeasure x x) := (Filtration2.exists_joint_measure x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.extendedGroupLaw := by unfold Filtration2.extendedGroupLaw; infer_instance
  have hNonneg6 : (0 : ℝ) < b := by exact_mod_cast hb
  have hStepEq : ∀ y, x.step y = (c.step y).jets g q := fun y => IsFiltration.toFiltration_step _ _
  have hlo : -κ * ((radius8 : ℝ) + θ) ≤ -κ * ((radius8 : ℝ) - b) := by nlinarith [mul_nonneg hκ.le hθ]
  have hhi : κ * ((radius8 : ℝ) + b - θ) > κ * ((radius8 : ℝ) - b) := by
    nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < 2 * b - θ)]
  have hLowerTailRealZero : x.extendedGroupLaw.real (Set.Iio (-κ * ((radius8 : ℝ) + θ))) = 0 := by
    rw [Filtration2.distribution_Iio, FiniteRankModel.val_eq_dim, hStepEq, htop _ hlo, LocalModels.SaturatedFamily.val_jet _ hg, SaturatedFamily.growthRate_const, FiniteRankModel.dim_top,
      FiniteRankModel.lattice_unitDim_pi, Fintype.card_fin, Fintype.card_unit, hM]
    ring
  have hUpperTailRealZero : x.extendedGroupLaw.real (Set.Ici (κ * ((radius8 : ℝ) + b - θ))) = 0 := by
    rw [Filtration2.distribution_Ici, FiniteRankModel.val_eq_dim, hStepEq, hbot _ hhi, LocalModels.SaturatedFamily.val_jet _ hg, SaturatedFamily.growthRate_const, FiniteRankModel.dim_bot,
      mul_zero]
  have hTailUnionZero : x.extendedGroupLaw (Set.Iio (-κ * ((radius8 : ℝ) + θ)) ∪ Set.Ici (κ * ((radius8 : ℝ) + b - θ))) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 hLowerTailRealZero)
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 hUpperTailRealZero)
  have hnot : ∀ᵐ a ∂x.extendedGroupLaw, a ∉ Set.Iio (-κ * ((radius8 : ℝ) + θ)) ∪ Set.Ici (κ * ((radius8 : ℝ) + b - θ)) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hTailUnionZero
  have hae : ∀ᵐ a ∂x.extendedGroupLaw, blockFloor κ b radius8 θ a ^ 2 = clampedRound κ b radius8 θ a ^ 2 := by
    filter_upwards [hnot] with a ha
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici, not_or, not_lt] at ha
    rw [roundDown_eq_clampedRound hκ hb hBDvd ha.1 (not_le.1 ha.2)]
  have hmeas : Measurable (blockFloor κ b radius8 θ) := (block_floor_frobenius_data hκ b radius8 θ).1.measurable
  rw [Filtration2.norm_sq_eq_integral_sq, jetFiltration2, Filtration2.FiltrationCalculus.distribution_comp,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    MeasureTheory.integral_congr_ae hae]
  simp_rw [clampedRound_sq_eq_sum2 hκ hb hBDvd θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold weightedGrowthSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    Filtration2.distribution_Ici, smul_eq_mul, mul_one, FiniteRankModel.val_eq_dim, hStepEq, LocalModels.SaturatedFamily.val_jet _ hg]
  beta_reduce
  ring

end ZetaTheory.Probabilistic.RoundedNorm

namespace ZetaTheory.Probabilistic.JetComparison

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem dist_stage_zero_le_sqrt_mul (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    (htop : ∀ x ≤ -κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊥) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (composeLeft c g hg hκ b radius8 θ q) (shiftedJetFiltration (0 : M.F) q) ≤
        √(q : ℝ) * (√(weightedGrowthSum radius8 b (fun i => c.step (κ * ((i : ℝ) - radius8 - θ)))) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (composeLeft c g hg hκ b radius8 θ q) (shiftedJetFiltration (0 : M.F) q) = norm2 (jetFiltration2 c g hg hκ b radius8 θ q) := by
    rw [dist_comm]
    exact dist_self_box _ _
  rw [hd]
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (ZetaTheory.Probabilistic.RoundedNorm.normFromZero_roundedStage_sq hM c hg hκ hb hBDvd hθ hNormEstimate htop hbot q).le)

end ZetaTheory.Probabilistic.JetComparison
