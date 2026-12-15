/- Reading edition
Derives an exact squared norm formula for paired cone interpolation from window agreement,
interlacing profiles and an integrated quadratic identity.
-/

module
public import P.Zeta.F.FibreInterpGramLowerBounds
public import P.ZeroEstimates.P.ProjectivePairProfileConeProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsAdmissibleZeta.PairedConeInterpolation
open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

omit [W.IsDense] in
theorem layered_digit_sum_congr_on_window2 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ admissibleWindow p, a m μ = b m μ) (E : SampleDomain → ZMod (p ^ n)) :
    layeredDigitSum S n a E = layeredDigitSum S n b E := by
  unfold layeredDigitSum
  congr 1
  funext m
  congr 1
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
theorem paired_cone_congr_on_window {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ admissibleWindow p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    pairedCone S n a c E₁ E₂ v = pairedCone S n b e E₁ E₂ v := by
  have h1 : layeredDigitSum S n a = layeredDigitSum S n b := funext (layered_digit_sum_congr_on_window2 S hab)
  have h2 : layeredDigitSum S n c = layeredDigitSum S n e := funext (layered_digit_sum_congr_on_window2 S hce)
  simp only [pairedCone, h1, h2]

theorem integral_quadratic_transfer_identity {m : Measure ℝ} {A C B₁ B₂ T F : ℝ → ℝ} (κ : ℝ)
    (hASqIntegrable : Integrable (fun μ => A μ * A μ) m) (hCSqIntegrable : Integrable (fun μ => C μ * C μ) m)
    (hB₁ : Integrable (fun μ => B₁ μ * B₁ μ) m) (hB₂ : Integrable (fun μ => B₂ μ * B₂ μ) m)
    (hTSqIntegrable : Integrable (fun μ => T μ * T μ) m) (hF : Integrable F m)
    (h : ∀ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) =
      κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) :
    κ ^ 2 * ((∫ μ, B₁ μ * B₁ μ ∂m) + ∫ μ, B₂ μ * B₂ μ ∂m) =
      κ ^ 2 * ((∫ μ, A μ * A μ ∂m) + ∫ μ, C μ * C μ ∂m) - 2 * κ * (∫ μ, F μ ∂m) +
        2 * κ ^ 2 * ∫ μ, T μ * T μ ∂m := by
  have e : ∫ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) ∂m =
      ∫ μ, (κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) ∂m :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  have hQuadIntegrable : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ)) m := (hASqIntegrable.add hCSqIntegrable).const_mul _
  have hLinearIntegrable : Integrable (fun μ => 2 * κ * F μ) m := hF.const_mul _
  have hDiffIntegrable : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ) m := hQuadIntegrable.sub hLinearIntegrable
  have hTSqIntegrable2 : Integrable (fun μ => 2 * κ ^ 2 * (T μ * T μ)) m := hTSqIntegrable.const_mul _
  rw [integral_add hDiffIntegrable hTSqIntegrable2, integral_sub hQuadIntegrable hLinearIntegrable] at e
  simp only [integral_const_mul] at e
  rw [integral_add hB₁ hB₂, integral_add hASqIntegrable hCSqIntegrable] at e
  linear_combination e

omit [W.IsDense] in
theorem decreasing_profile_smul2 {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem paired_cone_interp_norm_sq_eq (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p)))
    (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleWindow p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => pairedCone S n a c E₁ E₂ v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * pairBlockMinGram p n a c - 2 * N.card * windowMomentDiff p n a c +
        2 * (N.card : ℝ) ^ 2 * blockMinGram p n (transferAmount N.card a c) (transferAmount N.card a c) := by
  have hIndepUnit : Indep (pair2 E₁ E₂) (fun _ : SampleDomain => ()) := FiniteProbability.indep_const_unit hE.1
  have hy : ∀ v ∈ N, Invariant2 (fun _ : SampleDomain => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [MetricCone.zero_smul2] using h
  have hs := fibreInterp_pairedCone_add_fixed S hW ha hc hac hk hd hE hIndepUnit hy s
  simp only [MetricCone.box_zero, ImportedGap.forty_sigma_le_two_hundred_sq] at hs
  rw [hs, MetricCone.normOf_smul, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with hKEqCard
  set t := transferAmount N.card a c with htDef2
  have hkNeZero : k ≠ 0 := by
    rw [hKEqCard]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := constant_mix_formula (N := N) hW ha hc hac hk hd
  have hA := isDecreasingProfile_upperMix (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := isDecreasingProfile_lowerMix (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • upperProjectiveProfile N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • lowerProjectiveProfile N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : IsDecreasingProfile n b₁ := decreasing_profile_smul2 hA _
  have hB₂ : IsDecreasingProfile n b₂ := decreasing_profile_smul2 hC _
  have e₁ : ∀ i, ∀ μ ∈ admissibleWindow p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ hkNeZero, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ admissibleWindow p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ hkNeZero, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have hcPlusTwoTLeA : ∀ i, ∀ μ ∈ admissibleWindow p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (WindowConstruction2.one_lt_of_mem_admissibleWindow hW hμ)
    simp only [htDef2, transferAmount]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ admissibleWindow p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := hcPlusTwoTLeA i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ admissibleWindow p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have hX : pairedCone S n (a - t) (c + t) E₁ E₂ s = pairedCone S n b₁ b₂ E₁ E₂ s :=
    paired_cone_congr_on_window S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, SaturatedFiltration.normSq_shiftedStep_eq S hB₁ hB₂ hE s]
  have hkSqEqCardSq : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [hKEqCard]
  rw [hkSqEqCardSq]
  simp only [pairBlockMinGram, windowMomentDiff, blockMinGram, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : ∀ μ, (ZeroEstimates.cut2 p (b₁ i) μ : ℝ) = ZeroEstimates.cut2 p (a i) μ - ZeroEstimates.cut2 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ admissibleWindow p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      exact e₁' i μ hμ
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have hT₂ : ∀ μ, (ZeroEstimates.cut2 p (b₂ i) μ : ℝ) = ZeroEstimates.cut2 p (c i) μ + ZeroEstimates.cut2 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ admissibleWindow p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      exact e₂' i μ hμ
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have hF : ∀ μ, (admissibleWindow p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ =
      (N.card : ℝ) * ZeroEstimates.cut2 p (t i) μ * (ZeroEstimates.cut2 p (a i) μ - ZeroEstimates.cut2 p (c i) μ) := fun μ => by
    by_cases hμ : μ ∈ admissibleWindow p
    · have hμ0 : 0 < μ := lt_trans one_pos (WindowConstruction2.one_lt_of_mem_admissibleWindow hW hμ)
      simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, htDef2, transferAmount]
      split_ifs with heq
      · simp [heq]
      · rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        have hc0 : (N.card : ℝ) ≠ 0 := hcard.ne'
        rw [show (N.card : ℝ) * (μ / N.card) = μ by field_simp]
        ring
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have pa := (isWindowWeight_cut (p := p) ha i).1
  have pc := (isWindowWeight_cut (p := p) hc i).1
  have pb₁ := (isWindowWeight_cut (p := p) hB₁ i).1
  have pb₂ := (isWindowWeight_cut (p := p) hB₂ i).1
  have hValAA := isDecreasingProfile_smul2 pa pa
  have hValCC := isDecreasingProfile_smul2 pc pc
  have hValBOneSq := isDecreasingProfile_smul2 pb₁ pb₁
  have hValBTwoSq := isDecreasingProfile_smul2 pb₂ pb₂
  have hValAB := isDecreasingProfile_smul2 pa pb₁
  have hValAC := isDecreasingProfile_smul2 pa pc
  have hValBA := isDecreasingProfile_smul2 pb₁ pa
  have hValBOneC := isDecreasingProfile_smul2 pb₁ pc
  have hWeightSqIntegrable : Integrable (fun μ => (ZeroEstimates.cut2 p (t i) μ : ℝ) * ZeroEstimates.cut2 p (t i) μ) (logMeasure p) := by
    refine ((hValAA.sub (hValAB.const_mul 2)).add hValBOneSq).congr (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hT μ]
    ring
  have hIndDiffIntegrable : Integrable (fun μ => (admissibleWindow p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ) (logMeasure p) := by
    refine ((((hValAA.sub hValAC).sub hValBA).add hValBOneC).const_mul (N.card : ℝ)).congr
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hF μ, hT μ]
    ring
  have hCardSqBound : ∀ μ, (N.card : ℝ) ^ 2 * ((ZeroEstimates.cut2 p (b₁ i) μ : ℝ) * ZeroEstimates.cut2 p (b₁ i) μ +
      (ZeroEstimates.cut2 p (b₂ i) μ : ℝ) * ZeroEstimates.cut2 p (b₂ i) μ) =
      (N.card : ℝ) ^ 2 * ((ZeroEstimates.cut2 p (a i) μ : ℝ) * ZeroEstimates.cut2 p (a i) μ + (ZeroEstimates.cut2 p (c i) μ : ℝ) * ZeroEstimates.cut2 p (c i) μ) -
        2 * N.card * (admissibleWindow p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ +
        2 * (N.card : ℝ) ^ 2 * ((ZeroEstimates.cut2 p (t i) μ : ℝ) * ZeroEstimates.cut2 p (t i) μ) := fun μ => by
    rw [hT μ, hT₂ μ, hF μ]
    ring
  have key := integral_quadratic_transfer_identity (m := logMeasure p) (N.card : ℝ) hValAA hValCC hValBOneSq hValBTwoSq hWeightSqIntegrable hIndDiffIntegrable hCardSqBound
  rw [← integral_indicator measurableSet_admissibleWindow]
  simp only [logInner]
  linear_combination key

end ZetaTheory.IsAdmissibleZeta.PairedConeInterpolation
