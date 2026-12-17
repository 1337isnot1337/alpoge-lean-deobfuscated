/- Reading edition
Establishes cross-energy algebra and integrability, compares Gram pairings of stacked
approximants with cross energies, controls sums, scalings and thresholds of stacks, and
constructs auxiliary moduli with logarithmic size bounds. The name
log_inner_smul_self2 is an archive name. It states cross-energy scaling, with no
logarithm and no inner product. The name hPowerBound15 carries two different power
facts, so it stays.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.I.IndependentSumGram

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.StackedEnergy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0}

theorem sqrt_error_le_decay_one (hT : isAdmissible2 sc) : 60 * √(sc.e * sc.T) ≤ lowDigitSum sc 1 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hThirtySixHundredLeT : (3600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (3600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hPowerBound15 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 : ℝ) ≤ 55 / 3 by norm_num)
    simpa using this
  have he : sc.e * sc.T ≤ sc.T ^ (-19 : ℝ) := by
    have h1 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
      rw [← Real.rpow_add_one (ne_of_gt hTPos4)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right hT.2.2 (le_of_lt hTPos4)
  have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) := by
    rw [← Real.rpow_add hTPos4]; norm_num
  have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg (le_of_lt hTPos4) _
  have key : 3600 * (sc.e * sc.T) ≤ sc.T ^ (-(2 / 3) : ℝ) := by
    rw [hsplit]
    calc 3600 * (sc.e * sc.T) ≤ 3600 * sc.T ^ (-19 : ℝ) := by linarith
      _ ≤ sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) :=
        mul_le_mul_of_nonneg_right (hThirtySixHundredLeT.trans hPowerBound15) hpos
  have hSixtyEqSqrt : (60 : ℝ) = √3600 := by
    rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : √(sc.T ^ (-(2 / 3) : ℝ)) = sc.T ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hTPos4)]; norm_num
  unfold lowDigitSum
  rw [hSixtyEqSqrt, ← Real.sqrt_mul (by norm_num), show (-((1 / 3 : ℝ) ^ 1)) = -(1 / 3) by norm_num, ← hsq]
  exact Real.sqrt_le_sqrt key

theorem gram_stack_near_crossEnergy {a b : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.VanishingWeights sc (Q α) (a α)) (J' : ∀ α, w.VanishingWeights sc (Q α) (b α)) {X : SampleDomain → ∀ α, ZMod (Q α)}
    (hX : Uniform2 X) :
    |pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X) ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y X) -
             ∑ α, crossEnergy sc.n (a α) (b α)| ≤ 100 * sc.e * sc.T * Fintype.card σ := by
  classical
  have hNondegIff := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
  have m1 : ∀ α, (J α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(J α).fix _ (hNondegIff.1 α), (J α).mean _ (hNondegIff.1 α)⟩
  have hYPrimeMem : ∀ α, (J' α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (hNondegIff.1 α), (J' α).mean _ (hNondegIff.1 α)⟩
  have hip : pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X) ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y X) =
      ∑ α, pairing2 ((J α).Y fun o => X o α) ((J' α).Y fun o => X o α) :=
    IndependentSums.gram_boxSum_of_indep hNondegIff.2 m1 hYPrimeMem
  rw [hip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => Setup2.VanishingWeights.abs_inner_sub_le_norm_mul_dist (w := w) (J := J α) (J' := J' α)
    (hX := hNondegIff.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem log_inner_smul_self2 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    crossEnergy n (c • a) (c • a) = (c : ℝ) ^ 2 * crossEnergy n a a := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem crossEnergy_smul_right (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    crossEnergy n a (c • a) = (c : ℝ) * crossEnergy n a a := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem controlledApprox_smul_stack {Q : σ → ℕ} [∀ α, NeZero (Q α)] (c : ℝ≥0) (J : ∀ α, w.VanishingWeights sc (Q α) (p α))
    (J' : ∀ α, w.VanishingWeights sc (Q α) (c • p α)) :
    ControlledApprox (StructuralData.smul c (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)
      ((1 + c) * (10 * √(sc.e * sc.T * Fintype.card σ))) := by
  intro X hX
  have hJDiagBounds := abs_le.1 (gram_stack_near_crossEnergy J J hX)
  have hJPrimeDiagBounds := abs_le.1 (gram_stack_near_crossEnergy J' J' hX)
  have h12 := abs_le.1 (gram_stack_near_crossEnergy J J' hX)
  simp only [log_inner_smul_self2, crossEnergy_smul_right, ← Finset.mul_sum] at hJPrimeDiagBounds h12
  set x := (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X
  set z := (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y X
  set G := ∑ α, crossEnergy sc.n (p α) (p α)
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hc : (0 : ℝ) ≤ c := c.2
  have hd : dist (c • x) z ^ 2 ≤ (1 + (c : ℝ)) ^ 2 * E := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, mul_pow, ← inner_self, ← inner_self, inner_smul_left2]
    nlinarith [mul_le_mul_of_nonneg_left hJDiagBounds.2 (sq_nonneg (c : ℝ)), mul_le_mul_of_nonneg_left h12.1 hc]
  have hE : √E = 10 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show E = 10 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hE] at h
  exact h

theorem integrableOn_mul_div_of_support {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ μ, f μ ≤ 1) (hg1 : ∀ μ, g μ ≤ 1) {L : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < L) :
    IntegrableOn (fun μ => (f μ : ℝ) * g μ / μ) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 L) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' (g := (Set.Ioo 1 L).indicator fun _ => (1 : ℝ))
    (hI.integrable_indicator measurableSet_Ioo).integrableOn
    ((hf.coe_nnreal_real.mul hg.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h0 : f μ = 0
  · simp only [h0, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · obtain ⟨h1, h2⟩ := hs μ h0
    rw [Set.indicator_of_mem (show μ ∈ Set.Ioo 1 L from ⟨h1, h2⟩), Real.norm_eq_abs]
    have hf' : (f μ : ℝ) ≤ 1 := by exact_mod_cast hf1 μ
    have hg' : (g μ : ℝ) ≤ 1 := by exact_mod_cast hg1 μ
    have hFNonneg : (0 : ℝ) ≤ f μ := (f μ).2
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hFNonneg hg0) (by linarith)), div_le_one (by linarith)]
    nlinarith

theorem crossEnergy_add_left (n : ℕ) {a b c : ℕ → ℝ → ℝ≥0}
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0))
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * c m μ / μ) (Set.Ioi 0)) :
    crossEnergy n (a + b) c = crossEnergy n a c + crossEnergy n b c := by
  unfold crossEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_add (ha m) (hb m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem crossEnergy_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : crossEnergy n a b = crossEnergy n b a := by
  unfold crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only
  ring

theorem integrableOn_of_approximants {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {a c : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc Q a) (J' : w.VanishingWeights sc Q' c) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0) :=
  integrableOn_mul_div_of_support (J.toBoundedStep.1 m) (J'.toBoundedStep.1 m) (J.le_one m) (J'.le_one m) (J.supp m)

theorem stack_add_controlled_approx {p' : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.VanishingWeights sc (Q α) (p α)) (J' : ∀ α, w.VanishingWeights sc (Q α) (p' α))
    (weightFamily : ∀ α, w.VanishingWeights sc (Q α) ((p + p') α)) :
    ControlledApprox (add (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))
      (StructuralData.stack fun α => (weightFamily α).toRationalApproximantFamily.toStructuralData) (30 * √(sc.e * sc.T * Fintype.card σ)) := by
  intro X hX
  have hJDiagBounds2 := abs_le.1 (gram_stack_near_crossEnergy J J hX)
  have hJPrimeDiagBounds2 := abs_le.1 (gram_stack_near_crossEnergy J' J' hX)
  have hab := abs_le.1 (gram_stack_near_crossEnergy J J' hX)
  have hss := abs_le.1 (gram_stack_near_crossEnergy weightFamily weightFamily hX)
  have hsa := abs_le.1 (gram_stack_near_crossEnergy weightFamily J hX)
  have hMixedBounds := abs_le.1 (gram_stack_near_crossEnergy weightFamily J' hX)
  have e1 : ∑ α, crossEnergy sc.n ((p + p') α) ((p + p') α) =
      ∑ α, crossEnergy sc.n ((p + p') α) (p α) + ∑ α, crossEnergy sc.n ((p + p') α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [crossEnergy_comm, crossEnergy_comm sc.n _ (p α), crossEnergy_comm sc.n _ (p' α)]
    exact crossEnergy_add_left sc.n (integrableOn_of_approximants (J α) (weightFamily α)) (integrableOn_of_approximants (J' α) (weightFamily α))
  have e2 : ∑ α, crossEnergy sc.n ((p + p') α) (p α) =
      ∑ α, crossEnergy sc.n (p α) (p α) + ∑ α, crossEnergy sc.n (p α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [crossEnergy_comm sc.n (p α) (p' α)]
    exact crossEnergy_add_left sc.n (integrableOn_of_approximants (J α) (J α)) (integrableOn_of_approximants (J' α) (J α))
  have hSumAddLeft : ∑ α, crossEnergy sc.n ((p + p') α) (p' α) =
      ∑ α, crossEnergy sc.n (p α) (p' α) + ∑ α, crossEnergy sc.n (p' α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact crossEnergy_add_left sc.n (integrableOn_of_approximants (J α) (J' α)) (integrableOn_of_approximants (J' α) (J' α))
  set x := (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X
  set y := (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y X
  set z := (StructuralData.stack fun α => (weightFamily α).toRationalApproximantFamily.toStructuralData).Y X
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hXYZEstimate := inner_box_left_of_compatible z x y
  have hd : dist (x ⊞₂ y) z ^ 2 ≤ 9 * E := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, ← inner_self, ← inner_self, ← inner_self, inner_comm (x ⊞₂ y) z]
    linarith
  have hE : √(9 * E) = 30 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show 9 * E = 30 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, hE] at h
  exact h

theorem stack_threshold_controlled_approx {θ : ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {E : ℝ} (hE : 0 ≤ E)
    (J : ∀ α, w.VanishingWeights sc (Q α) (p α)) (J' : ∀ α, w.VanishingWeights sc (Q α) (fun m μ => p α m μ - θ))
    (hCut3 : ∀ α, ControlledApprox (cutOutInWeight θ (J α).toRationalApproximantFamily.toStructuralData) (J' α).toRationalApproximantFamily.toStructuralData E) :
    ControlledApprox (cutOutInWeight θ (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)
      (E * √(Fintype.card σ)) := by
  classical
  intro X hX
  have hNondegIff := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
  rw [zeroSet_stack_comm θ _ X hX]
  set u : σ → w.A.M.F := fun α => (cutOutInWeight θ (J α).toRationalApproximantFamily.toStructuralData).Y fun o => X o α
  set v : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α
  have mu : ∀ α, u α ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(cutOutInWeight θ (J α).toRationalApproximantFamily.toStructuralData).fix _ (hNondegIff.1 α), (cutOutInWeight θ (J α).toRationalApproximantFamily.toStructuralData).mean _ (hNondegIff.1 α)⟩
  have mv : ∀ α, v α ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (hNondegIff.1 α), (J' α).mean _ (hNondegIff.1 α)⟩
  have hUUBounds := IndependentSums.gram_boxSum_of_indep hNondegIff.2 mu mu
  have hVVBounds := IndependentSums.gram_boxSum_of_indep hNondegIff.2 mv mv
  have huv := IndependentSums.gram_boxSum_of_indep hNondegIff.2 mu mv
  have hCoordDistLe : ∀ α, dist (u α) (v α) ≤ E := fun α => hCut3 α _ (hNondegIff.1 α)
  have hsum : dist (coneSum Finset.univ u) (coneSum Finset.univ v) ^ 2 ≤ (E * √(Fintype.card σ)) ^ 2 := by
    rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, hUUBounds, hVVBounds, huv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ α, pairing2 (u α) (u α) + pairing2 (v α) (v α) - 2 * pairing2 (u α) (v α) ≤ E ^ 2 := fun α => by
      rw [inner_self, inner_self, ← dist_sq_eq_norm_sq_sub_inner]
      exact pow_le_pow_left₀ dist_nonneg (hCoordDistLe α) 2
    calc ∑ α, pairing2 (u α) (u α) + ∑ α, pairing2 (v α) (v α) - 2 * ∑ α, pairing2 (u α) (v α)
        = ∑ α, (pairing2 (u α) (u α) + pairing2 (v α) (v α) - 2 * pairing2 (u α) (v α)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _α : σ, E ^ 2 := Finset.sum_le_sum fun α _ => this α
      _ = E ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsum

theorem exists_divisor_modulus_pair {T lo U : ℝ} {c₀ : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hLoNonneg : 0 ≤ lo)
    (hlo : lo + (c₀ + 30) * Real.log T ≤ U) {qBase : ℕ} (hOneLeQa : 1 ≤ qBase) (hQa : Real.log qBase ≤ U - 10 * Real.log T) :
    ∃ q' Q₀ : ℕ, 0 < q' ∧ q' ∣ Q₀ ∧ lo ≤ Real.log q' ∧ Real.log q' ≤ lo + 1 ∧ (q' : ℝ) * T ^ c₀ ≤ Q₀ ∧
      (qBase : ℝ) * T ^ 4 ≤ Q₀ ∧ Real.log Q₀ ≤ U - 5 * Real.log T := by
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have hFiveLeT : (5 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (5 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg (le_trans (by norm_num) hFiveLeT)
  have hPowerBound15 : ∀ n : ℕ, T ^ n = Real.exp (n * Real.log T) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log hTPos4]
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp hLoNonneg
  have hExpLeCeil : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilLt : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  set q' : ℕ := ⌈Real.exp lo⌉₊ with hq'
  have hQPrimeRealPos : (0 : ℝ) < q' := lt_of_lt_of_le (by norm_num) (he1.trans hExpLeCeil)
  have hQPrimePos : 0 < q' := by exact_mod_cast hQPrimeRealPos
  have hLoLeLogQPrime : lo ≤ Real.log q' := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) hExpLeCeil
  have hq3 : (q' : ℝ) ≤ 2 * Real.exp lo := by linarith
  have hLogQPrimeLeLoAddOne : Real.log q' ≤ lo + 1 := by
    have hTwoLeExpOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (q' : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    calc Real.log q' ≤ Real.log (Real.exp (lo + 1)) := Real.log_le_log hQPrimeRealPos this
      _ = lo + 1 := Real.log_exp _
  set A : ℝ := (qBase : ℝ) * T ^ 4 + q' * T ^ c₀ with hA
  have hTPowPos : 0 < T ^ c₀ := pow_pos hTPos4 _
  have hQBaseMulTFourthNonneg : 0 ≤ (qBase : ℝ) * T ^ 4 := by positivity
  have hAPos : 0 < A := by have := mul_pos hQPrimeRealPos hTPowPos; linarith
  have hDivLeCeil : A / q' ≤ (⌈A / q'⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilLtDivAddOne : (⌈A / q'⌉₊ : ℝ) < A / q' + 1 := Nat.ceil_lt_add_one (by positivity)
  set k : ℕ := ⌈A / q'⌉₊ with hk
  have hALeQPrimeMulK : A ≤ (q' : ℝ) * k := by
    rw [div_le_iff₀ hQPrimeRealPos] at hDivLeCeil; linarith
  have hQPrimeMulKLe : (q' : ℝ) * k ≤ A + q' := by
    have := mul_lt_mul_of_pos_left hCeilLtDivAddOne hQPrimeRealPos
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hQPrimeRealPos)] at this; linarith
  refine ⟨q', q' * k, hQPrimePos, dvd_mul_right _ _, hLoLeLogQPrime, hLogQPrimeLeLoAddOne, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; have := mul_pos hQPrimeRealPos hTPowPos; linarith
  · push_cast
    have hpos : (0 : ℝ) < q' * k := lt_of_lt_of_le hAPos hALeQPrimeMulK
    rw [Real.log_le_iff_le_exp hpos]
    have hQaPos : (0 : ℝ) < qBase := by exact_mod_cast hOneLeQa
    have hQaLeExp : (qBase : ℝ) ≤ Real.exp (U - 10 * Real.log T) := by
      rw [← Real.exp_log hQaPos]; exact Real.exp_le_exp.2 hQa
    have hQBaseMulTFourthLeExp : (qBase : ℝ) * T ^ 4 ≤ Real.exp (U - 6 * Real.log T) := by
      rw [hPowerBound15 4, show U - 6 * Real.log T = (U - 10 * Real.log T) + (4 : ℕ) * Real.log T by push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right hQaLeExp (Real.exp_pos _).le
    have hc0 : (0 : ℝ) ≤ c₀ * Real.log T := by positivity
    have hQPrimeMulTPowLeExp : (q' : ℝ) * T ^ c₀ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      rw [hPowerBound15 c₀]
      calc (q' : ℝ) * Real.exp (c₀ * Real.log T) ≤ 2 * Real.exp lo * Real.exp (c₀ * Real.log T) :=
            mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
        _ = 2 * Real.exp (lo + c₀ * Real.log T) := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
            gcongr; linarith
    have hQPrimeLeTwiceExp : (q' : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      refine hq3.trans ?_
      gcongr; linarith
    have hExpThirtyLeExpSix : Real.exp (U - 30 * Real.log T) ≤ Real.exp (U - 6 * Real.log T) := by
      gcongr; linarith
    have hExpFiveEqTMulExpSix : Real.exp (U - 5 * Real.log T) = T * Real.exp (U - 6 * Real.log T) := by
      rw [show U - 5 * Real.log T = Real.log T + (U - 6 * Real.log T) by ring, Real.exp_add, Real.exp_log hTPos4]
    rw [hExpFiveEqTMulExpSix]
    have hExpSixNonneg : 0 ≤ Real.exp (U - 6 * Real.log T) := (Real.exp_pos _).le
    have h5 : (q' : ℝ) * k ≤ 5 * Real.exp (U - 6 * Real.log T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hFiveLeT hExpSixNonneg]


theorem ceil_mul_pow_bounds {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (k : ℕ) :
    x * T ^ k ≤ (⌈x * T ^ k⌉₊ : ℝ) ∧ Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log x + k * Real.log T + 1 := by
  have hy1 : 1 ≤ x * T ^ k := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hT)
  have hy0 : 0 < x * T ^ k := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hc : (⌈x * T ^ k⌉₊ : ℝ) ≤ 2 * (x * T ^ k) := by
    have := Nat.ceil_lt_add_one (le_of_lt hy0); linarith
  have hcpos : (0 : ℝ) < ⌈x * T ^ k⌉₊ := lt_of_lt_of_le hy0 (Nat.le_ceil _)
  calc Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log (2 * (x * T ^ k)) := Real.log_le_log hcpos hc
    _ = Real.log 2 + (Real.log x + k * Real.log T) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_mul (by linarith) (by positivity), Real.log_pow]
    _ ≤ Real.log x + k * Real.log T + 1 := by
        have := Real.log_two_lt_d9; linarith

end ZetaTheory.StackedEnergy
