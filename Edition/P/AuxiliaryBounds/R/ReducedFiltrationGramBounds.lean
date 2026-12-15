/- Reading edition
Bounds growth rates of saturated families intersected with constants by dimensions, and
shows the summed Gram pairing against graded data is at most the pairing of reduced
filtrations modulo a prime.
-/

module

public import P.AuxiliaryBounds.R.ReducedSaturatedFamilies
public import P.AuxiliaryBounds.F.FiltrationGramLipschitzFacts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem growth_rate_inf_const_le_dim {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (U : A.M.Sub Unit) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) :
    (𝔟.inf2 (SaturatedFamily.const U)).growthRate ≤ FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).eval2 p ⊓ A.red P U) := by
  obtain ⟨hfin, -, -, hle⟩ := reducedSaturated_finiteDegree P h
  have hc : (𝔟.inf2 (SaturatedFamily.const U)).HasFiniteDegree := h.inf2 (SaturatedFamily.const_finiteDegree_and_degree_zero U).1
  have hd : ((reducedSaturatedFamily P 𝔟).inf2 (SaturatedFamily.const (A.red P U))).HasFiniteDegree := hfin.inf2 (SaturatedFamily.const_finiteDegree_and_degree_zero _).1
  have hlg : ∀ e : ℕ, FiniteRankModel.size2 ((𝔟.inf2 (SaturatedFamily.const U)).b e) ≤
      FiniteRankModel.size2 (((reducedSaturatedFamily P 𝔟).inf2 (SaturatedFamily.const (A.red P U))).b e) := by
    intro e
    rw [← A.dim_red P ((𝔟.inf2 (SaturatedFamily.const U)).b e), ← FiniteRankModel.val_eq_dim, ← FiniteRankModel.val_eq_dim]
    apply ValuedLattice.val_mono
    show A.red P (𝔟.b e ⊓ LocalModels.productSub fun _ : Fin e => U) ≤
      (reducedSaturatedFamily P 𝔟).b e ⊓ LocalModels.productSub fun _ : Fin e => A.red P U
    refine le_inf (((A.red P).monotone inf_le_left).trans (hle e)) ?_
    exact ((A.red P).monotone inf_le_right).trans (ArithmeticModel.red_sigmaTensor P (fun _ : Fin e => U)).le
  have key : (𝔟.inf2 (SaturatedFamily.const U)).growthRate ≤ ((reducedSaturatedFamily P 𝔟).inf2 (SaturatedFamily.const (A.red P U))).growthRate := by
    by_contra hlt
    push_neg at hlt
    have hconv := hc.tendsto_pairing.sub hd.tendsto_pairing
    have hScaledGrowthDiffTendsto : Filter.Tendsto (fun e : ℕ => (e : ℝ) * ((𝔟.inf2 (SaturatedFamily.const U)).growthRate -
        ((reducedSaturatedFamily P 𝔟).inf2 (SaturatedFamily.const (A.red P U))).growthRate)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlt)
    have hGrowthErrorTendsto : Filter.Tendsto (fun e : ℕ => ((e : ℝ) * (𝔟.inf2 (SaturatedFamily.const U)).growthRate -
        FiniteRankModel.size2 ((𝔟.inf2 (SaturatedFamily.const U)).b e)) - ((e : ℝ) * ((reducedSaturatedFamily P 𝔟).inf2 (SaturatedFamily.const (A.red P U))).growthRate -
        FiniteRankModel.size2 (((reducedSaturatedFamily P 𝔟).inf2 (SaturatedFamily.const (A.red P U))).b e))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun e => by nlinarith [hlg e]) hScaledGrowthDiffTendsto
    exact not_tendsto_nhds_of_tendsto_atTop hGrowthErrorTendsto _ hconv
  calc (𝔟.inf2 (SaturatedFamily.const U)).growthRate ≤ ((reducedSaturatedFamily P 𝔟).inf2 (SaturatedFamily.const (A.red P U))).growthRate := key
    _ ≤ FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).eval2 p ⊓ (SaturatedFamily.const (A.red P U)).eval2 p) :=
        SaturatedFamily.scaled_inter_rank_le_val_inf _ _ hp
    _ = _ := by rw [SaturatedFamily.eval_const2]

theorem step_profile_dim_bound {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) {q : ℚ × ℚ} (hq : q ≠ 0) {p : algClosureZMod P × algClosureZMod P}
    (hp : p ≠ 0) {y : A.M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (hStepRangeBound : ∀ U ∈ Set.range y.step, FiniteRankModel.size2 (M := A.M) (𝔟.eval2 q ⊓ U) ≤ (𝔟.inf2 (SaturatedFamily.const U)).growthRate + ε) :
    pairing2 (Filtration2.indicator2 (𝔟.eval2 q)) y ≤
      pairing2 (Filtration2.indicator2 ((reducedSaturatedFamily P 𝔟).eval2 p)) (A.restrictValue P y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := reducedSaturated_finiteDegree P h
  have hGenericFiberValEq : val (𝔟.eval2 q) = val ((reducedSaturatedFamily P 𝔟).eval2 p) := by
    rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, SaturatedFamily.dim_eval_eq_growthRate _ hq, SaturatedFamily.dim_eval_eq_growthRate _ hp, hrk]
  have hf := Filtration2.FiltrationGeometry.integrable_centered_val_inf_step (𝔟.eval2 q) y
  have hg := Filtration2.FiltrationGeometry.integrable_centered_val_inf_step ((reducedSaturatedFamily P 𝔟).eval2 p) (A.restrictValue P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hCoeffBound15 : ∀ b, (val (𝔟.eval2 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.eval2 q) else 0) ≤
      (val ((reducedSaturatedFamily P 𝔟).eval2 p ⊓ (A.restrictValue P y).step b) - if b ≤ 0 then val ((reducedSaturatedFamily P 𝔟).eval2 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    have hReducedStepEq : (A.restrictValue P y).step b = A.red P (y.step b) := by simp [ArithmeticModel.restrictValue]
    rw [hReducedStepEq, hGenericFiberValEq]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, A.reduction_top P, inf_top_eq, inf_top_eq, hGenericFiberValEq, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, ArithmeticModel.red_bot P, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [FiniteRankModel.val_eq_dim, FiniteRankModel.dim_bot]
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := hStepRangeBound (y.step b) ⟨b, rfl⟩
        have h2 := growth_rate_inf_const_le_dim P h (y.step b) hp
        simp only [FiniteRankModel.val_eq_dim]
        linarith
  rw [Filtration2.FiltrationGeometry.inner_indicator_eq_integral, Filtration2.FiltrationGeometry.inner_indicator_eq_integral]
  calc ∫ b, (val (𝔟.eval2 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.eval2 q) else 0)
      ≤ ∫ b, ((val ((reducedSaturatedFamily P 𝔟).eval2 p ⊓ (A.restrictValue P y).step b) -
          if b ≤ 0 then val ((reducedSaturatedFamily P 𝔟).eval2 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) hCoeffBound15
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem sum_gram_le_reduced_of_finite {k : ℕ} (D : LocalModels.Data2 A.M k) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) {y : A.M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, pairing2 (D.z v) y ≤ pairing2 (filtrationFiber P D.supportFiltration p) (A.restrictValue P y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := exists_step_thresholds_of_finite_range hy
  obtain ⟨a₀, ha₀⟩ := D.supportFiltration.low
  obtain ⟨a₁, ha₁⟩ := D.supportFiltration.high
  have htop : ∀ a ≤ a₀, D.supportFiltration.step a = SaturatedFamily.const ⊤ := fun a ha =>
    le_antisymm (le_const_top _) (ha₀ ▸ D.supportFiltration.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.supportFiltration.step a = SaturatedFamily.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.supportFiltration.anti ha) (const_bot_le _)
  set bVolume := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set aVolume := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have hBVolumeNonneg : 0 ≤ aVolume := ENNReal.toReal_nonneg
  have hAVolumeNonneg : 0 ≤ bVolume := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (aVolume * bVolume + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hEventuallySteps : ∀ᶠ s : OnePoint ℚ in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.supportFiltration.step, ∀ U ∈ Set.range y.step,
      FiniteRankModel.size2 (M := A.M) (𝔟.eval2 (LocalModels.point2 s) ⊓ U) ≤ (𝔟.inf2 (SaturatedFamily.const U)).growthRate + ε := by
    rw [Filter.eventually_all_finite D.supportFiltration.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := SaturatedFamily.tendsto_val_inf_apply (D.supportFiltration.deg a) (SaturatedFamily.const_finiteDegree_and_degree_zero U).1
    simp only [SaturatedFamily.eval_const2] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  haveI : Infinite (OnePoint ℚ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := hEventuallySteps.exists
  have hps := pointToModel_ne_zero s
  have hFirstMomentEq : (A.restrictValue P y).mean2 = y.mean2 := (AuxiliaryTheory.PrimeCoordinates.degree_reduce P y).1
  have hf := Filtration2.FiltrationGeometry.integrable_centered_inner_step (D.supportFiltration.eval2 (LocalModels.point2 s)) y
  have hg := Filtration2.FiltrationGeometry.integrable_centered_inner_step (filtrationFiber P D.supportFiltration p) (A.restrictValue P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => bVolume * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hCoeffBound15 : ∀ a, (pairing2 (Filtration2.indicator2 ((D.supportFiltration.eval2 (LocalModels.point2 s)).step a)) y - if a ≤ 0 then y.mean2 else 0) ≤
      (pairing2 (Filtration2.indicator2 ((filtrationFiber P D.supportFiltration p).step a)) (A.restrictValue P y) - if a ≤ 0 then (A.restrictValue P y).mean2 else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => bVolume * ε) a := by
    intro a
    have hc : (D.supportFiltration.eval2 (LocalModels.point2 s)).step a = (D.supportFiltration.step a).eval2 (LocalModels.point2 s) := by simp [LocalModels.SaturatedFiltration.eval2]
    rw [hc, reducedFiltration_step P D.supportFiltration hp a, hFirstMomentEq]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, SaturatedFamily.eval_const2, genericFiber_reduced_top P hp, Set.indicator_of_notMem hnot,
        Filtration2.FiltrationGeometry.inner_indicator_top, Filtration2.FiltrationGeometry.inner_indicator_top, hFirstMomentEq]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, SaturatedFamily.eval_const2, genericFiber_reduced_bot P p, Set.indicator_of_notMem hnot, Filtration2.indicator_bot,
          Filtration2.indicator_bot, gram_zero_left4, gram_zero_left4]
        simp
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := step_profile_dim_bound P (D.supportFiltration.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have hGramReductionLe : pairing2 (D.supportFiltration.eval2 (LocalModels.point2 s)) y ≤ pairing2 (filtrationFiber P D.supportFiltration p) (A.restrictValue P y) + aVolume * (bVolume * ε) := by
    rw [Filtration2.FiltrationGeometry.inner_eq_integral_centered_step, Filtration2.FiltrationGeometry.inner_eq_integral_centered_step (filtrationFiber P D.supportFiltration p)]
    calc _ ≤ ∫ a, ((pairing2 (Filtration2.indicator2 ((filtrationFiber P D.supportFiltration p).step a)) (A.restrictValue P y) -
            if a ≤ 0 then (A.restrictValue P y).mean2 else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => bVolume * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) hCoeffBound15
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, aVolume]
  have hVolumeErrorLeDelta : aVolume * (bVolume * ε) ≤ δ := by
    have : aVolume * (bVolume * ε) = δ * (aVolume * bVolume / (aVolume * bVolume + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : aVolume * bVolume / (aVolume * bVolume + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, pairing2 (D.z v) y ≤ pairing2 (D.supportFiltration.eval2 (LocalModels.point2 s)) y := LocalModels.scaled_adjoint_product_nonneg D (LocalModels.point2 s) hps y
    _ ≤ _ := hGramReductionLe
    _ ≤ _ := by linarith

theorem sum_gram_le_reduced {k : ℕ} (D : LocalModels.Data2 A.M k) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) (y : A.M.F) :
    ∑ v, pairing2 (D.z v) y ≤ pairing2 (filtrationFiber P D.supportFiltration p) (A.restrictValue P y) := by
  have hReductionLipschitz : LipschitzWith 1 (A.restrictValue P) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P y z
  have hL : Continuous fun y : A.M.F => ∑ v, pairing2 (D.z v) y :=
    continuous_finset_sum _ fun v _ => (gram_lipschitz_left (D.z v)).continuous
  have hR : Continuous fun y : A.M.F => pairing2 (filtrationFiber P D.supportFiltration p) (A.restrictValue P y) :=
    (gram_lipschitz_left _).continuous.comp hReductionLipschitz.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | ∑ v, pairing2 (D.z v) y ≤ pairing2 (filtrationFiber P D.supportFiltration p) (A.restrictValue P y)} :=
    fun y hy => sum_gram_le_reduced_of_finite P D hp hy
  have hClosureEq := (Filtration2.dense_finite_range.mono hsub).closure_eq
  rw [hC.closure_eq] at hClosureEq
  have hy : y ∈ {y : A.M.F | ∑ v, pairing2 (D.z v) y ≤ pairing2 (filtrationFiber P D.supportFiltration p) (A.restrictValue P y)} := by
    rw [hClosureEq]; exact Set.mem_univ y
  exact hy

end ZeroEstimates
