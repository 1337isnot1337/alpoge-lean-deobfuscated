/- Reading edition
Uses midpoint profiles and controlled approximation to scale a graded family and transfer
valuation domination with a shortened interval and explicit error.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.R.RegularScalingApprox
public import P.Zeta.V.ValuationDominationOperations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private def mapProfile (f : ℝ≥0 → ℝ≥0) (P : WeightSystem) : WeightSystem := fun j k => f (P j k)

private theorem to_bounded_step_map_profile {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : WeightSystem) (h η : ℝ) :
    (mapProfile f P).toBoundedStep h η = fun j μ => f (P.toBoundedStep h η j μ) := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, mapProfile]; split_ifs <;> simp [hf]

private def midpointScaledWeights {σ : Type} (κ : ℝ≥0) (P : σ → WeightSystem) (α : σ) : WeightSystem :=
  mapProfile (fun x => (1 / 2 : ℝ≥0) * (x + κ * x)) (P α)

private theorem to_bounded_step_scale_weights {σ : Type} (κ : ℝ≥0) (P : σ → WeightSystem) (α : σ) (h η : ℝ) :
    (scaleWeights2 κ P α).toBoundedStep h η = κ • (P α).toBoundedStep h η := by
  have e := to_bounded_step_map_profile (f := fun x => κ * x) (by simp) (P α) h η
  funext j μ
  show (mapProfile (fun x => κ * x) (P α)).toBoundedStep h η j μ = κ * (P α).toBoundedStep h η j μ
  rw [e]

private theorem to_bounded_step_midpoint_scaled {σ : Type} (κ : ℝ≥0) (P : σ → WeightSystem) (α : σ) (h η : ℝ) :
    (midpointScaledWeights κ P α).toBoundedStep h η = (1 / 2 : ℝ≥0) • ((P α).toBoundedStep h η + (scaleWeights2 κ P α).toBoundedStep h η) := by
  rw [to_bounded_step_scale_weights]
  funext j μ
  simp only [midpointScaledWeights, mapProfile, WeightSystem.toBoundedStep, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem midpoint_scaled_within_bounds {σ : Type} {κ : ℝ≥0} {P : σ → WeightSystem} {α : σ} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : (P α).withinBounds m k₀ k₁) (hκ : (scaleWeights2 κ P α).withinBounds m k₀ k₁) : (midpointScaledWeights κ P α).withinBounds m k₀ k₁ := by
  obtain ⟨ha, hl, hz, hs⟩ := hP
  obtain ⟨ha', hl', -, -⟩ := hκ
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hContra => hs j k fun h0 => hContra ?_⟩
  · simp only [midpointScaledWeights, mapProfile]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha k hab) (ha' k hab)) zero_le
  · simp only [midpointScaledWeights, mapProfile]
    calc (1 / 2 : ℝ≥0) * (P α j k + κ * P α j k) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hl j k) (hl' j k)) zero_le
      _ = 1 := by norm_num
  · simp [midpointScaledWeights, mapProfile, hz j k hj]
  · simp [midpointScaledWeights, mapProfile, h0]

private theorem controlled_approx_scaled_cell {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q]
    {a b mm : ℕ → ℝ → ℝ≥0} {c : ℝ≥0} (hb : b = c • a) (hm : mm = (1 / 2 : ℝ≥0) • (a + b))
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : PrimePowerApproximation.isAdmissible2 sc)
    (ballData : w.VanishingWeights sc Q a) (cellFamily : w.VanishingWeights sc Q b) (hVanishMid : w.VanishingWeights sc Q mm) {hLower7 : CellStableFamily w sc q mm}
    (hLowerApprox2 : PrimePowerApproximation.CellApproximationBounds hLower7) {baseFamily : CellStableFamily w sc q a} {auxFamily : CellStableFamily w sc q b} (ha : PrimePowerApproximation.CellApproximationBounds baseFamily)
    (hb' : PrimePowerApproximation.CellApproximationBounds auxFamily) : ControlledApprox (StructuralData.smul c baseFamily.toStructuralData) auxFamily.toStructuralData ((1 + c) * PrimePowerApproximation.lowDigitSum sc 2) := by
  subst hm; subst hb
  exact ZetaTheory.PrimePowerApproximation.smul_regular_approx c hQ hLogQBound4 hT ballData cellFamily hVanishMid hLowerApprox2 ha hb'

private theorem scaled_low_digit_sum_le_stage_error {sc : InfiniteDepthScaling} {κ : ℝ≥0} (hT : 1 ≤ sc.T)
    (hκ : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (1 + (κ : ℝ)) * PrimePowerApproximation.lowDigitSum sc k ≤ o₁ sc := by
  have hTPos4 : 0 < sc.T := by linarith
  have he : 0 ≤ PrimePowerApproximation.lowDigitSum sc k := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hp : (1 / 3 : ℝ) ^ 2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  have h5 : (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
  calc (1 + (κ : ℝ)) * PrimePowerApproximation.lowDigitSum sc k ≤ sc.T ^ (1 / 100 : ℝ) * PrimePowerApproximation.lowDigitSum sc k :=
        mul_le_mul_of_nonneg_right hκ he
    _ = sc.T ^ ((1 / 100 : ℝ) + -((1 / 3 : ℝ) ^ k)) := by unfold PrimePowerApproximation.lowDigitSum; rw [Real.rpow_add hTPos4]
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = o₁ sc := rfl

private def ceilExp2 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem ceil_exp_pos3 (x : ℝ) : 0 < ceilExp2 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem le_log_ceil_exp3 (x : ℝ) : x ≤ Real.log (ceilExp2 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast ceil_exp_pos3 x)]
  exact Nat.le_ceil _

private theorem log_ceil_exp_le_add_one3 {x : ℝ} (hx : 0 ≤ x) : Real.log (ceilExp2 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast ceil_exp_pos3 x), Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((ceilExp2 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

theorem scale_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (κ : ℝ≥0),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (scaleWeights2 κ P α).withinBounds m k₀ k₁) → (κ : ℝ) ≤ S₁ → 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → 1 ≤ Fintype.card σ →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (scaleWeights2 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + deltaR) (κ * o + deltaR)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR κ hT _ hS hP hInput hz hHeightCoordinate hcz hr hR hCzLe hD hSizeEstimate
    hlo _ hLogBound43 hPrime17 hKappaBound16 hParams15 _ s
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos4]
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 :=
      le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hThreeLeT : (3 : ℝ) ≤ sc.T := h3.trans hT.1
    linarith [Real.exp_one_lt_d9]
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have hLogQUpper : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hSizeEstimate α]
  have hLoAddLogLeU : lo + 30 * Real.log sc.T ≤ U := by push_cast at hlo; linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hHeightCoordinate) hcz
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have hMNonneg : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (hOneLeQ α)) (by linarith))
  obtain ⟨qFn, hQf⟩ : ∃ qFn : σ → ℕ, ∀ α, qFn α = ceilExp2 (M α) := ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (qFn α) := fun α => ⟨by rw [hQf]; exact (ceil_exp_pos3 _).ne'⟩
  have hExpTenLogT : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hTPos4]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ qFn α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [hOneLeQ α]), hExpTenLogT]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ qFn α := by rw [hQf]; exact Nat.le_ceil _
  have hLoLeLogQ : ∀ α, lo ≤ Real.log (qFn α) := fun α => by
    rw [hQf]; exact le_trans (by rw [hM]; exact le_max_left _ _) (le_log_ceil_exp3 (M α))
  have hLogScaleQLeUAdd : ∀ α, Real.log (qFn α) ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hQf]
    refine le_trans (log_ceil_exp_le_add_one3 (hMNonneg α)) ?_
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [hSizeEstimate α]
    · rw [max_eq_left hle]; linarith
  have hLogQBound4 : ∀ α, Real.log (qFn α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogScaleQLeUAdd α).trans hLogBound43
  choose ζ' hζ' using fun α => (hS _ (hPrime17 α)).2 (q α) (hInput α) (hLogQUpper α)
  choose hLower7 hLowerApprox2 using fun α => (hS _ (midpoint_scaled_within_bounds (hP α) (hPrime17 α))).2 (q α) (hInput α) (hLogQUpper α)
  have hcell : ∀ α, ControlledApprox (StructuralData.smul κ (s.ζ α).toStructuralData) (ζ' α).toStructuralData ((1 + κ) * PrimePowerApproximation.lowDigitSum sc 2) := fun α =>
    controlled_approx_scaled_cell (to_bounded_step_scale_weights κ P α h η) (to_bounded_step_midpoint_scaled κ P α h η) (hQ α) (hLogQBound4 α) hT
      ((hS _ (hP α)).1 (qFn α) (hLoLeLogQ α) (hLogScaleQLeUAdd α)).some
      ((hS _ (hPrime17 α)).1 (qFn α) (hLoLeLogQ α) (hLogScaleQLeUAdd α)).some
      ((hS _ (midpoint_scaled_within_bounds (hP α) (hPrime17 α))).1 (qFn α) (hLoLeLogQ α) (hLogScaleQLeUAdd α)).some
      (hLowerApprox2 α) (s.good α) (hζ' α)
  have hpi := TransferCertificate.ControlledApprox.stack hcell
  have hScaledLowDigitSumNonneg : 0 ≤ (1 + (κ : ℝ)) * PrimePowerApproximation.lowDigitSum sc 2 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hsq : Real.sqrt (∑ _α : σ, ((1 + (κ : ℝ)) * PrimePowerApproximation.lowDigitSum sc 2) ^ 2) =
      (1 + (κ : ℝ)) * PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hScaledLowDigitSumNonneg, mul_comm]
  have hKappaAtTwo := scaled_low_digit_sum_le_stage_error hOneLeT hParams15 (k := 2) le_rfl
  have hStackSmulEq : ∀ X : SampleDomain → (∀ α, ZMod (q α)),
      ((StructuralData.stack fun α => (s.ζ α).toStructuralData).smul κ).Y X = (StructuralData.stack fun α => StructuralData.smul κ (s.ζ α).toStructuralData).Y X :=
    fun X => AuxiliaryTheory.PrimeCoordinates.smul_box_sum κ Finset.univ _
  refine ⟨⟨ζ', hζ', s.y.smul κ, ?_, ?_⟩, rfl, ?_⟩
  · exact TransferCertificate.smul_compatibility hr κ hKappaBound16 (by linarith [hr.hBase3])
      (le_trans hD (div_le_div_of_nonneg_left (by linarith [hr.hHundredLe7]) (by norm_num) (by norm_num)))
      s.rat
  · intro X hX
    have a1 := ControlledApprox.smul κ s.controlled_approx_of_same_point X hX
    have a2 := hpi X hX
    rw [hsq, ← hStackSmulEq X] at a2
    have t := dist_triangle ((s.y.smul κ).Y X) (((StructuralData.stack fun α => (s.ζ α).toStructuralData).smul κ).Y X)
      ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X)
    have hs0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right hKappaAtTwo hs0
    nlinarith
  · intro δ hA
    have h1 := PrimePowerApproximation.dominates_valuation_smul hT hcard hLogBound43 κ s.y
      (fun Q _ _ hl α => (hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2) hA
    have heq : boundedStepFamily h η (scaleWeights2 κ P) = fun α => κ • boundedStepFamily h η P α :=
      funext fun α => to_bounded_step_scale_weights κ P α h η
    have hKappaAtOne := scaled_low_digit_sum_le_stage_error hOneLeT hParams15 (k := 1) (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact TransferCertificate.le_mono_error2 (h1 Q hQ' (fun α => ⟨(hl α).1, (hl α).2.trans (by linarith)⟩) J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ZetaTheory.WeightedStepFiberCompatibility
