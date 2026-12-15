/- Reading edition
Shows layered cones depend only on profiles inside the admissible window, scale linearly,
and that fibre interpolation of paired cones transfers mass between profiles with an
explicit squared distance bound.
-/

module
public import P.AuxiliaryBounds.B.BlockMinGramLinearity
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.F.FibreInterpolationNormBound
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
public import P.AuxiliaryBounds.C.ConeStabilizerFixedness
public import P.AuxiliaryBounds.P.PairedFamilyBoxOrderLemmas
public import P.AuxiliaryBounds.D.DyadicWindowApproximation
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.AuxiliaryBounds.C.ConeInterpolationDistance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

private theorem admissible_smul {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [W.IsDense] in
private theorem layeredSum_congr_on_window {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ admissibleInterval p, a m μ = b m μ) (E : SampleDomain → ZMod (p ^ n)) :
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
private theorem pairedCone_congr_on_window {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ admissibleInterval p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ admissibleInterval p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    pairedCone S n a c E₁ E₂ v = pairedCone S n b e E₁ E₂ v := by
  have h1 : layeredDigitSum S n a = layeredDigitSum S n b := funext (layeredSum_congr_on_window S hab)
  have h2 : layeredDigitSum S n c = layeredDigitSum S n e := funext (layeredSum_congr_on_window S hce)
  simp only [pairedCone, h1, h2]

private theorem projective_pair_smul {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (t : ℝ≥0) (v : OnePoint (ZMod p)) : pairedCone S n (t • a) (t • c) E₁ E₂ v = t • pairedCone S n a c E₁ E₂ v := by
  have hl := (nondegenerate_shear (p := p) hE v).1
  simp only [pairedCone, component2]
  rw [layeredDigitSum_smul S ha t hl.of_pair_left, layeredDigitSum_smul S hc t hl.snd, MetricCone.smul_box]

theorem fibreInterp_pairedCone_add_fixed (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : Uniform2 (pair2 E₁ E₂)) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep (pair2 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => pairedCone S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • pairedCone S n (a - transferAmount N.card a c) (c + transferAmount N.card a c) E₁ E₂ s ⊞₂ fibreInterp p N y s := by
  have hw := dist_interp_cone_sq_le S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE hDataZ hy s
  obtain ⟨h0, hAC⟩ := constant_mix_formula (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  set k : ℝ≥0 := (N.card : ℝ≥0) with hKEqCard
  have hCardNe2 : k ≠ 0 := by
    rw [hKEqCard]
    exact_mod_cast (by omega : N.card ≠ 0)
  have hA := isDecreasingProfile_upperMix (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := isDecreasingProfile_lowerMix (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have eA : upperProjectiveProfile N (fun _ => a) (fun _ => c) = k • (k⁻¹ • upperProjectiveProfile N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ hCardNe2, one_smul]
  have hEqSmulInvSmul : lowerProjectiveProfile N (fun _ => a) (fun _ => c) = k • (k⁻¹ • lowerProjectiveProfile N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ hCardNe2, one_smul]
  rw [eA, hEqSmulInvSmul, projective_pair_smul S (admissible_smul hA _) (admissible_smul hC _) hE]
  congr 1
  refine pairedCone_congr_on_window S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ hCardNe2, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ hCardNe2, one_mul]

omit [W.IsDense] in
private theorem blockGram_parallelogram_identity {a b c e t : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hc : IsDecreasingProfile n c)
    (he : IsDecreasingProfile n e)
    (h : ∀ i, ∀ μ ∈ admissibleInterval p, ((b i μ : ℝ) - a i μ) ^ 2 + ((e i μ : ℝ) - c i μ) ^ 2 = 2 * (t i μ : ℝ) ^ 2) :
    blockMinGram p n b b + blockMinGram p n e e + (blockMinGram p n a a + blockMinGram p n c c) - 2 * (blockMinGram p n b a + blockMinGram p n e c) =
      2 * blockMinGram p n t t := by
  simp only [blockMinGram, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hValBBLeOne := isDecreasingProfile_smul2 (isWindowWeight_cut (p := p) hb i).1 (isWindowWeight_cut (p := p) hb i).1
  have hValEELeOne := isDecreasingProfile_smul2 (isWindowWeight_cut (p := p) he i).1 (isWindowWeight_cut (p := p) he i).1
  have hValAALeOne := isDecreasingProfile_smul2 (isWindowWeight_cut (p := p) ha i).1 (isWindowWeight_cut (p := p) ha i).1
  have hValCCLeOne := isDecreasingProfile_smul2 (isWindowWeight_cut (p := p) hc i).1 (isWindowWeight_cut (p := p) hc i).1
  have hValBALeOne := isDecreasingProfile_smul2 (isWindowWeight_cut (p := p) hb i).1 (isWindowWeight_cut (p := p) ha i).1
  have hValECLeOne := isDecreasingProfile_smul2 (isWindowWeight_cut (p := p) he i).1 (isWindowWeight_cut (p := p) hc i).1
  simp only [weightInner]
  have hBESqSumIntegrable : Integrable (fun μ => (cut2 p (b i) μ : ℝ) * cut2 p (b i) μ + (cut2 p (e i) μ : ℝ) * cut2 p (e i) μ)
      (logMeasure p) := hValBBLeOne.add hValEELeOne
  have hACSqSumIntegrable : Integrable (fun μ => (cut2 p (a i) μ : ℝ) * cut2 p (a i) μ + (cut2 p (c i) μ : ℝ) * cut2 p (c i) μ)
      (logMeasure p) := hValAALeOne.add hValCCLeOne
  have hBAECIntegrable : Integrable (fun μ => (cut2 p (b i) μ : ℝ) * cut2 p (a i) μ + (cut2 p (e i) μ : ℝ) * cut2 p (c i) μ)
      (logMeasure p) := hValBALeOne.add hValECLeOne
  have hCombinedSqSumIntegrable : Integrable (fun μ => ((cut2 p (b i) μ : ℝ) * cut2 p (b i) μ + (cut2 p (e i) μ : ℝ) * cut2 p (e i) μ) +
      ((cut2 p (a i) μ : ℝ) * cut2 p (a i) μ + (cut2 p (c i) μ : ℝ) * cut2 p (c i) μ)) (logMeasure p) := hBESqSumIntegrable.add hACSqSumIntegrable
  have hDoubleCrossIntegrable : Integrable (fun μ => 2 * ((cut2 p (b i) μ : ℝ) * cut2 p (a i) μ + (cut2 p (e i) μ : ℝ) * cut2 p (c i) μ))
      (logMeasure p) := hBAECIntegrable.const_mul 2
  rw [← integral_add hValBBLeOne hValEELeOne, ← integral_add hValAALeOne hValCCLeOne, ← integral_add hBESqSumIntegrable hACSqSumIntegrable, ← integral_add hValBALeOne hValECLeOne,
    ← integral_const_mul, ← integral_sub hCombinedSqSumIntegrable hDoubleCrossIntegrable, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    linear_combination h i μ hμ
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

theorem fibreInterp_pairedCone_dist_sq_le (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (fibreInterp p N (fun v => pairedCone S n a c E₁ E₂ v) s) ((N.card : ℝ≥0) • pairedCone S n a c E₁ E₂ s) ^ 2 ≤
      2 * N.card ^ 2 * blockMinGram p n (transferAmount N.card a c) (transferAmount N.card a c) := by
  have hDataZ : Indep (pair2 E₁ E₂) (fun _ : SampleDomain => ()) := FiniteProbability.indep_const_unit hE.1
  have hy : ∀ v ∈ N, Invariant2 (fun _ : SampleDomain => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [MetricCone.zero_smul2] using h
  have hs := fibreInterp_pairedCone_add_fixed S hW ha hc hac hk hd hE hDataZ hy s
  simp only [MetricCone.box_zero, ImportedGap.forty_sigma_le_two_hundred_sq] at hs
  rw [hs, MetricCone.dist_smul_smul, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with hKEqCard
  set t := transferAmount N.card a c with htDef2
  have hCardNe2 : k ≠ 0 := by
    rw [hKEqCard]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := constant_mix_formula (N := N) hW ha hc hac hk hd
  have hA := isDecreasingProfile_upperMix (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := isDecreasingProfile_lowerMix (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • upperProjectiveProfile N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • lowerProjectiveProfile N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : IsDecreasingProfile n b₁ := admissible_smul hA _
  have hB₂ : IsDecreasingProfile n b₂ := admissible_smul hC _
  have e₁ : ∀ i, ∀ μ ∈ admissibleInterval p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ hCardNe2, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ admissibleInterval p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ hCardNe2, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have hcPlusTwoTLeA : ∀ i, ∀ μ ∈ admissibleInterval p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (PiecewiseExcess.one_lt_of_mem_admissibleWindow hW hμ)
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
  have e₁' : ∀ i, ∀ μ ∈ admissibleInterval p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := hcPlusTwoTLeA i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ admissibleInterval p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have h21 : ∀ i, ∀ μ ∈ admissibleInterval p, b₂ i μ ≤ b₁ i μ := fun i μ hμ => by
    rw [← NNReal.coe_le_coe, e₁' i μ hμ, e₂' i μ hμ]
    linarith [hcPlusTwoTLeA i μ hμ]
  have hca : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ := fun i μ hμ => (hac i μ hμ).1
  have hX : pairedCone S n (a - t) (c + t) E₁ E₂ s = pairedCone S n b₁ b₂ E₁ E₂ s :=
    pairedCone_congr_on_window S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, gram_projectiveForm_same S hB₁ hB₁ hB₂ hB₂ h21 h21 hE,
    gram_projectiveForm_same S ha ha hc hc hca hca hE, gram_projectiveForm_same S hB₁ ha hB₂ hc h21 hca hE]
  have key := blockGram_parallelogram_identity (t := t) ha hB₁ hc hB₂ fun i μ hμ => by
    rw [e₁' i μ hμ, e₂' i μ hμ]
    ring
  rw [key]
  have hkSqEqCardSq : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [hKEqCard]
  rw [hkSqEqCardSq]
  ring_nf
  exact le_rfl

end ZeroEstimates.Cone
