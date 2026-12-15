/- Reading edition
Establishes Lipschitz continuity of the Gram pairing and basic filtration fiber
properties, then combines finite-step comparison bounds with continuity approximation to
bound a sum of Gram pairings by the reduced fiber pairing.
-/

module
public import P.ZeroEstimates.R.ReducedFiberInvariantEquality
public import P.Auxiliary.S.SupportDataAndPolynomialFamiliesPart2
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Filtrations.G.GramPairingLayerCakeFormula
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.Auxiliary.S.SaturatedFiltrationStepIntegrals
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem lipschitzWith_gram {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) :
    LipschitzWith (Real.toNNReal (norm2 x)) fun y : Filtration2 L => pairing2 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (normOf_nonneg x)]
  exact abs_inner_sub_le_norm_mul_dist x y y'

theorem pointToModel_ne_zero4 {K : Type} [Field K] (s : OnePoint K) : LocalModels.point2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem exists_bounds_of_finite_step_range {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem genericFiber_step2 {K : Type} [Field K] {N : FiniteRankModel.{0} K} (c : SaturatedFiltration N) (p : K × K) (a : ℝ) :
    (c.eval2 p).step a = (c.step a).eval2 p := by
  show (c.eval_steps_form_filtration p).toFiltration3.step a = _
  rw [IsFiltration.toFiltration_step]

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem growth_rate_inf_const_le_dim {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (U : M.Sub Unit) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) :
    (𝔟.inf2 (SaturatedFamily.const U)).growthRate ≤ FiniteRankModel.size2 (M := R) ((Z.reducedSaturatedFamily 𝔟).eval2 p ⊓ Z.red U) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  have hc : (𝔟.inf2 (SaturatedFamily.const U)).HasFiniteDegree := h.inf2 (SaturatedFamily.const_finiteDegree_and_degree_zero U).1
  obtain ⟨-, hrk, -, -⟩ := Z.reduced_saturated_family_spec hc
  have h1 : Z.reducedSaturatedFamily (𝔟.inf2 (SaturatedFamily.const U)) ≤ Z.reducedSaturatedFamily 𝔟 := Z.reduced_saturated_family_mono (SaturatedFamily.inter_le_left _ _)
  have h2 : Z.reducedSaturatedFamily (𝔟.inf2 (SaturatedFamily.const U)) ≤ SaturatedFamily.const (Z.red U) := by
    rw [← Z.redFamily_const]; exact Z.reduced_saturated_family_mono (SaturatedFamily.inter_le_right _ _)
  rw [← hrk, ← SaturatedFamily.dim_eval_eq_growthRate _ hp]
  apply FiniteRankModel.dim_mono
  exact le_inf (SaturatedFamily.eval_mono h1 p) ((SaturatedFamily.eval_mono h2 p).trans (SaturatedFamily.eval_const2 _ p).le)

theorem bounded_steps_reduction_estimate {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {q : 𝔽 × 𝔽} (hq : q ≠ 0) {p : algClosureZMod P × algClosureZMod P}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (hStepDimBound : ∀ U ∈ Set.range y.step, FiniteRankModel.size2 (M := M) (𝔟.eval2 q ⊓ U) ≤ (𝔟.inf2 (SaturatedFamily.const U)).growthRate + ε) :
    pairing2 (Filtration2.indicator2 (𝔟.eval2 q)) y ≤
      pairing2 (Filtration2.indicator2 ((Z.reducedSaturatedFamily 𝔟).eval2 p)) (Z.restrictValue y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.reduced_saturated_family_spec h
  have hGenericFiberValEq : val (𝔟.eval2 q) = val ((Z.reducedSaturatedFamily 𝔟).eval2 p) := by
    rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, SaturatedFamily.dim_eval_eq_growthRate _ hq, SaturatedFamily.dim_eval_eq_growthRate _ hp, hrk]
  have hf := Filtration2.FiltrationGeometry.integrable_centered_val_inf_step (𝔟.eval2 q) y
  have hg := Filtration2.FiltrationGeometry.integrable_centered_val_inf_step ((Z.reducedSaturatedFamily 𝔟).eval2 p) (Z.restrictValue y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hCoeffBound15 : ∀ b, (val (𝔟.eval2 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.eval2 q) else 0) ≤
      (val ((Z.reducedSaturatedFamily 𝔟).eval2 p ⊓ (Z.restrictValue y).step b) - if b ≤ 0 then val ((Z.reducedSaturatedFamily 𝔟).eval2 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    rw [Z.step_reduce, hGenericFiberValEq]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, Z.red_top, inf_top_eq, inf_top_eq, hGenericFiberValEq, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, Z.red_bot, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [FiniteRankModel.val_eq_dim, FiniteRankModel.dim_bot]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := hStepDimBound (y.step b) ⟨b, rfl⟩
        have h2 := Z.growth_rate_inf_const_le_dim h (y.step b) hp
        simp only [FiniteRankModel.val_eq_dim]
        linarith
  rw [Filtration2.FiltrationGeometry.inner_indicator_eq_integral, Filtration2.FiltrationGeometry.inner_indicator_eq_integral]
  calc ∫ b, (val (𝔟.eval2 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.eval2 q) else 0)
      ≤ ∫ b, ((val ((Z.reducedSaturatedFamily 𝔟).eval2 p ⊓ (Z.restrictValue y).step b) -
          if b ≤ 0 then val ((Z.reducedSaturatedFamily 𝔟).eval2 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) hCoeffBound15
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem sum_gram_le_gram_fiber_of_finite_range {k : ℕ} (D : LocalModels.Data2 M k) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, pairing2 (D.z v) y ≤ pairing2 (Z.filtrationFiber D.supportFiltration p) (Z.restrictValue y) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := exists_bounds_of_finite_step_range hy
  obtain ⟨a₀, ha₀⟩ := D.supportFiltration.low
  obtain ⟨a₁, ha₁⟩ := D.supportFiltration.high
  have htop : ∀ a ≤ a₀, D.supportFiltration.step a = SaturatedFamily.const ⊤ := fun a ha =>
    le_antisymm (SaturatedFamily.le_const_top _) (ha₀ ▸ D.supportFiltration.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.supportFiltration.step a = SaturatedFamily.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.supportFiltration.anti ha) (SaturatedFamily.const_bot_le _)
  set bVolume := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set aVolume := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have hBVolumeNonneg : 0 ≤ aVolume := ENNReal.toReal_nonneg
  have hAVolumeNonneg : 0 ≤ bVolume := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (aVolume * bVolume + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hEventuallyStepPairs : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.supportFiltration.step, ∀ U ∈ Set.range y.step,
      FiniteRankModel.size2 (M := M) (𝔟.eval2 (LocalModels.point2 s) ⊓ U) ≤ (𝔟.inf2 (SaturatedFamily.const U)).growthRate + ε := by
    rw [Filter.eventually_all_finite D.supportFiltration.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := SaturatedFamily.tendsto_val_inf_apply (D.supportFiltration.deg a) (SaturatedFamily.const_finiteDegree_and_degree_zero U).1
    simp only [SaturatedFamily.eval_const2] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have : Infinite (OnePoint 𝔽) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := hEventuallyStepPairs.exists
  have hps := pointToModel_ne_zero4 s
  have hReduceFirstMoment : (Z.restrictValue y).mean2 = y.mean2 := (Z.degree_reduce y).1
  have hf := Filtration2.FiltrationGeometry.integrable_centered_inner_step (D.supportFiltration.eval2 (LocalModels.point2 s)) y
  have hg := Filtration2.FiltrationGeometry.integrable_centered_inner_step (Z.filtrationFiber D.supportFiltration p) (Z.restrictValue y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => bVolume * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hCoeffBound15 : ∀ a, (pairing2 (Filtration2.indicator2 ((D.supportFiltration.eval2 (LocalModels.point2 s)).step a)) y - if a ≤ 0 then y.mean2 else 0) ≤
      (pairing2 (Filtration2.indicator2 ((Z.filtrationFiber D.supportFiltration p).step a)) (Z.restrictValue y) - if a ≤ 0 then (Z.restrictValue y).mean2 else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => bVolume * ε) a := by
    intro a
    have hr : (Z.filtrationFiber D.supportFiltration p).step a = (Z.reducedSaturatedFamily (D.supportFiltration.step a)).eval2 p := genericFiber_step2 _ p a
    rw [genericFiber_step2, hr, hReduceFirstMoment]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, SaturatedFamily.eval_const2, Z.redFamily_const, Z.red_top, SaturatedFamily.eval_const2, Set.indicator_of_notMem hnot,
        Filtration2.FiltrationGeometry.inner_indicator_top, Filtration2.FiltrationGeometry.inner_indicator_top, hReduceFirstMoment]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, SaturatedFamily.eval_const2, Z.redFamily_const, Z.red_bot, SaturatedFamily.eval_const2, Set.indicator_of_notMem hnot,
          Filtration2.indicator_bot, Filtration2.indicator_bot, gram_zero_left4, gram_zero_left4]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.bounded_steps_reduction_estimate (D.supportFiltration.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have hGramLeReducedAddError : pairing2 (D.supportFiltration.eval2 (LocalModels.point2 s)) y ≤ pairing2 (Z.filtrationFiber D.supportFiltration p) (Z.restrictValue y) + aVolume * (bVolume * ε) := by
    rw [Filtration2.FiltrationGeometry.inner_eq_integral_centered_step, Filtration2.FiltrationGeometry.inner_eq_integral_centered_step (Z.filtrationFiber D.supportFiltration p)]
    calc _ ≤ ∫ a, ((pairing2 (Filtration2.indicator2 ((Z.filtrationFiber D.supportFiltration p).step a)) (Z.restrictValue y) -
            if a ≤ 0 then (Z.restrictValue y).mean2 else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => bVolume * ε) a) :=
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
    _ ≤ _ := hGramLeReducedAddError
    _ ≤ _ := by linarith

theorem sum_gram_le_gram_fiber {k : ℕ} (D : LocalModels.Data2 M k) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) (y : M.F) :
    ∑ v, pairing2 (D.z v) y ≤ pairing2 (Z.filtrationFiber D.supportFiltration p) (Z.restrictValue y) := by
  have hReduceLipschitz : LipschitzWith 1 Z.restrictValue :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Z.reduceFiltration_dist_le y z
  have hL : Continuous fun y : M.F => ∑ v, pairing2 (D.z v) y :=
    continuous_finsetSum _ fun v _ => (lipschitzWith_gram (D.z v)).continuous
  have hR : Continuous fun y : M.F => pairing2 (Z.filtrationFiber D.supportFiltration p) (Z.restrictValue y) :=
    (lipschitzWith_gram _).continuous.comp hReduceLipschitz.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, pairing2 (D.z v) y ≤ pairing2 (Z.filtrationFiber D.supportFiltration p) (Z.restrictValue y)} :=
    fun y hy => Z.sum_gram_le_gram_fiber_of_finite_range D hp hy
  have hClosureEq := (Filtration2.dense_finite_range.mono hsub).closure_eq
  rw [hC.closure_eq] at hClosureEq
  have hy : y ∈ {y : M.F | ∑ v, pairing2 (D.z v) y ≤ pairing2 (Z.filtrationFiber D.supportFiltration p) (Z.restrictValue y)} := by
    rw [hClosureEq]; exact Set.mem_univ y
  exact hy

end ReductionData6

end ZeroEstimates.Field
