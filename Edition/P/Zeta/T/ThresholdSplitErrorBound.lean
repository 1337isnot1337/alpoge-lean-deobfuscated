/- Reading edition
Establishes a threshold-split approximation bound with an explicit error estimate
combining low-digit scaling terms, base error, and scaled tail bounds in terms of the
index cardinality.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.S.SumIndexedRightShiftActions
public import P.Zeta.B.BoxProductRightActionBound
public import P.Zeta.S.StepMapCompositionAndModuli
public import P.Zeta.M.ModularWrapOverflowBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WeightThresholdSplit

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem threshold_split_error_bound : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → WeightSystem} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s : ℝ} (θ : ℝ≥0) (u : StructuralData w (∀ α, ZMod (q α))),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).withinBounds m k₀ k₁) → (∀ α, (P' α).withinBounds m k₀ k₁) → (∀ α, (P α).withinBounds m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η K α),
      ControlledApprox u (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (ε * Real.sqrt (Fintype.card σ))) →
    HasUniformPathApproximation u R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η K) u lo U δ →
    (∀ ζ : ∀ α, CellStableFamily w sc (q₁ α) (boundedStepFamily h η P' α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd u (StructuralData.stack fun α => (ζ α).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AsympMonotone u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ApproxRegime auxScale S₁ deltaR → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ auxScale / 10 ^ 9 →
    (∀ baseParam2 : ∀ i, CellStableFamily w sc (q₃ i) (boundedStepFamily h η P i), (∀ i, PrimePowerApproximation.CellApproximationBounds (baseParam2 i)) →
        Le shiftRightHalf (PrimePowerApproximation.reweightedSumFamily θ qx u) (StructuralData.stack fun i => (baseParam2 i).toStructuralData)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * hKBound6 ((sc.T ^ 9)⁻¹) S +
              PrimePowerApproximation.lowDigitSum sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨cc, hcc⟩ := PrimePowerApproximation.exists_le_of_weights_mono
  refine ⟨max cc 4, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _
    R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s θ u
    hT _ hsup _ hPPrimeAdmissible hWithinBounds hθ₀ hθ _ hShiftEq6 hScale17 hU hlo _ hLt hLogQUpper4 hLogSumLe7 hEvalQ2 hq₁ hQxLower hqOnePrimeScaleLeqOne hThirdAux
    _ _ _ _ _ hle hLiftComparison hSBound2 hApproxBound4 _ _ _ _ _ _ baseParam2 hQTwoAux
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hn : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hFourLeC : 4 ≤ c := le_trans (le_max_right _ _) hc
  have hccLe2 : cc ≤ c := le_trans (le_max_left _ _) hc
  obtain ⟨Q₀, Q₂, hQZeroSpec3, hQTwoSpec, hQZeroAux, hQTwoAux3, hQZeroBounds, hQTwoBounds⟩ := exists_separated_modulus_pair hTenLeT q hlo hLogQUpper4
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hQZeroSpec3 α).ne'⟩
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(hQTwoSpec α).ne'⟩
  have hLogQZeroLeTPow : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hQZeroBounds α).2.trans hU
  have hLogQTwoLeTPow : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hQTwoBounds α).2.trans hU
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => by exact_mod_cast NeZero.pos r
  have hDropTPow : ∀ {x y : ℝ}, 0 ≤ x → x * sc.T ^ 10 ≤ y → x ≤ y := fun hx hxy =>
    le_trans (le_mul_of_one_le_right hx hOneLeTPowTen) hxy
  have hQOneLeQ : ∀ α, (q₁ α : ℝ) ≤ q α := fun α => hDropTPow (hpos _).le (hq₁ α)
  have hQOnePrimeLeQOne : ∀ α, (q₁' α : ℝ) ≤ q₁ α := fun α => hDropTPow (hpos _).le (hqOnePrimeScaleLeqOne α)
  have hQThreeLeQOnePrime : ∀ α, (q₃ α : ℝ) ≤ q₁' α := fun α =>
    le_trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ hOneLeT)) (hThirdAux α)
  have hqLeQZero : ∀ α, (q α : ℝ) ≤ Q₀ α := fun α => by exact_mod_cast hQZeroAux α
  have hqOneScaleLeQZero : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hq₁ α).trans (hqLeQZero α)
  have hqOnePrimeScaleLeQZero : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α =>
    (mul_le_mul_of_nonneg_right (hQOnePrimeLeQOne α) (by positivity)).trans (hqOneScaleLeQZero α)
  have hqOnePrimeFourthLeqOne : ∀ α, (q₁' α : ℝ) * sc.T ^ 4 ≤ q₁ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (hpos _).le) (hqOnePrimeScaleLeqOne α)
  have hLogQUpper : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQUpper4 α]
  have hLogqOnePrimeLower : ∀ α, zc ≤ Real.log (q₁' α) := fun α =>
    (hLogSumLe7 α).trans (Real.log_le_log (hpos _) (hQThreeLeQOnePrime α))
  have hLogqOnePrimeUpper : ∀ α, Real.log (q₁' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) ((hQOnePrimeLeQOne α).trans (hQOneLeQ α))).trans (hLogQUpper α)
  have hZcLeLogQOne : ∀ α, zc ≤ Real.log (q₁ α) := fun α =>
    (hLogqOnePrimeLower α).trans (Real.log_le_log (hpos _) (hQOnePrimeLeQOne α))
  have hLogQOneUpper : ∀ α, Real.log (q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) (hQOneLeQ α)).trans (hLogQUpper α)
  have hMonotoneControl : ∀ (g : ℝ≥0 → ℝ≥0), g 0 = 0 → Monotone g → (∀ x, x ≤ 1 → g x ≤ 1) → ∀ α,
      (∀ (r : ℕ) [NeZero r], lo ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        Nonempty (w.VanishingWeights sc r fun j μ => g (boundedStepFamily h η P' α j μ))) ∧
      ∀ (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        ∃ ζ : CellStableFamily w sc r (fun j μ => g (boundedStepFamily h η P' α j μ)), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro g hg0 hgm hg1 α
    have := hsup _ (within_bounds_map2 (hPPrimeAdmissible α) g hg0 hgm hg1)
    rw [to_bounded_step_comp_map _ h η g hg0] at this
    exact this
  have hCongr : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      (∃ ζ : CellStableFamily w sc r f, PrimePowerApproximation.CellApproximationBounds ζ) → ∃ ζ : CellStableFamily w sc r g, PrimePowerApproximation.CellApproximationBounds ζ := by
    rintro r _ f g rfl hf
    exact hf
  have hCongr2 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      Nonempty (w.VanishingWeights sc r f) → Nonempty (w.VanishingWeights sc r g) := by
    rintro r _ f g rfl hf
    exact hf
  have hAverageLeOne : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → (1 / 2 : ℝ≥0) * (x + y) ≤ 1 := fun x y hx hy =>
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) zero_le).trans (by norm_num)
  have hMinMono := hMonotoneControl (fun x => min x θ) (by simp) (fun a b hab => min_le_min_right θ hab)
    (fun x hx => (min_le_left _ _).trans hx)
  have auxScale := hMonotoneControl (fun x => x - θ) (by simp) (fun a b hab => tsub_le_tsub_right hab θ)
    (fun x hx => tsub_le_self.trans hx)
  have S0 := hMonotoneControl (fun x => (1 / 2 : ℝ≥0) * x) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left hab zero_le)
    (fun x hx => by simpa using hAverageLeOne x 0 hx zero_le_one)
  have S1 := hMonotoneControl (fun x => (1 / 2 : ℝ≥0) * (x + min x θ)) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (min_le_min_right θ hab)) zero_le)
    (fun x hx => hAverageLeOne x _ hx ((min_le_left _ _).trans hx))
  have hHalfSumMono := hMonotoneControl (fun x => (1 / 2 : ℝ≥0) * (x + (x - θ))) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (tsub_le_tsub_right hab θ)) zero_le)
    (fun x hx => hAverageLeOne x _ hx (tsub_le_self.trans hx))
  have hHalfMulEqSmul : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * boundedStepFamily h η P' α j μ) = (1 / 2 : ℝ≥0) • boundedStepFamily h η P' α :=
    fun α => by funext j μ; simp
  have heq1 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * (boundedStepFamily h η P' α j μ + min (boundedStepFamily h η P' α j μ) θ)) =
      (1 / 2 : ℝ≥0) • (boundedStepFamily h η P' α + fun m μ => min (boundedStepFamily h η P' α m μ) θ) :=
    fun α => by funext j μ; simp
  have heq2 : ∀ α, (fun j μ => (1 / 2 : ℝ≥0) * (boundedStepFamily h η P' α j μ + (boundedStepFamily h η P' α j μ - θ))) =
      (1 / 2 : ℝ≥0) • (boundedStepFamily h η P' α + fun m μ => boundedStepFamily h η P' α m μ - θ) :=
    fun α => by funext j μ; simp
  have hPairingEq : ∀ α, boundedStepFamily h η P α = fun j μ => boundedStepFamily h η P' α j μ - θ := fun α => by
    have hPEqSubTheta : P α = fun j k => P' α j k - θ := by funext j k; exact (hShiftEq6 α j k).symm
    simp only [boundedStepFamily]
    rw [hPEqSubTheta, to_bounded_step_comp_map _ h η (fun x => x - θ) (by simp)]
  choose ζ hζ using fun α => (hsup (P' α) (hPPrimeAdmissible α)).2 (q₁ α) (hZcLeLogQOne α) (hLogQOneUpper α)
  choose hLower7 hLowerApprox2 using fun α => (hMinMono α).2 (q₁ α) (hZcLeLogQOne α) (hLogQOneUpper α)
  choose upperFamily hRangeAux3 using fun α => (auxScale α).2 (q₁' α) (hLogqOnePrimeLower α) (hLogqOnePrimeUpper α)
  choose residualFamily hResidualFamily using fun α => (auxScale α).2 (q₁ α) (hZcLeLogQOne α) (hLogQOneUpper α)
  choose hFamilyLeft hFamilyBound4 using fun α => hCongr (hHalfMulEqSmul α) ((S0 α).2 (q₁ α) (hZcLeLogQOne α) (hLogQOneUpper α))
  choose hFamilyRight hFamilyBoundAux using fun α => hCongr (heq1 α) ((S1 α).2 (q₁ α) (hZcLeLogQOne α) (hLogQOneUpper α))
  choose hFamilyAux3 hFamilyProps using fun α => hCongr (heq2 α) ((hHalfSumMono α).2 (q₁ α) (hZcLeLogQOne α) (hLogQOneUpper α))
  have hQZeroApprox := PrimePowerApproximation.thresholdLift_approx_box (Q := Q₀) (a := boundedStepFamily h η P') hθ₀ hθ hT hn ζ hLower7 upperFamily residualFamily
    hζ hLowerApprox2 hRangeAux3 hResidualFamily
    hFamilyLeft hFamilyRight hFamilyAux3 hFamilyBound4 hFamilyBoundAux hFamilyProps hqOnePrimeFourthLeqOne hqOneScaleLeQZero hLogQZeroLeTPow
    (fun α => ⟨(hsup (P' α) (hPPrimeAdmissible α)).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2,
      (hMinMono α).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2, (auxScale α).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2⟩)
    (fun α => ⟨hCongr2 (hHalfMulEqSmul α) ((S0 α).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2),
      hCongr2 (heq1 α) ((S1 α).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2),
      hCongr2 (heq2 α) ((hHalfSumMono α).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2)⟩)
    Q₂ hQTwoAux3 hLogQTwoLeTPow (fun α => (hMinMono α).1 (Q₂ α) (hQTwoBounds α).1 (hQTwoBounds α).2)
  have hLowDigitSumLe : ∀ α,
      Le (PrimePowerApproximation.addLiftedResidue (q₁' α) (q₃ α)) (upperFamily α).toStructuralData (baseParam2 α).toStructuralData (PrimePowerApproximation.lowDigitSum sc 2) := fun α =>
    hcc (a := fun m μ => boundedStepFamily h η P' α m μ - θ) (b := boundedStepFamily h η P α)
      (fun m μ => (congrFun (congrFun (hPairingEq α) m) μ).ge)
      ((auxScale α).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2).some
      ((hsup (P α) (hWithinBounds α)).1 (Q₀ α) (hQZeroBounds α).1 (hQZeroBounds α).2).some
      ((auxScale α).1 (Q₂ α) (hQTwoBounds α).1 (hQTwoBounds α).2).some (hRangeAux3 α) (hQTwoAux α)
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT hccLe2) (hpos _).le) (hThirdAux α))
      (hqOnePrimeScaleLeQZero α) (hQTwoAux3 α) (hLogQTwoLeTPow α) (hLogQZeroLeTPow α) hT
  have hpi := TransferCertificate.le_stack (act := fun α => PrimePowerApproximation.addLiftedResidue (q₁' α) (q₃ α)) (F := fun α => (upperFamily α).toStructuralData)
    (G := fun α => (baseParam2 α).toStructuralData) (δ := fun _ => PrimePowerApproximation.lowDigitSum sc 2) hLowDigitSumLe
  have hFamilyProduct := le_box_right_action (StructuralData.stack fun α => (hLower7 α).toStructuralData) hpi
  have h1 := PrimePowerApproximation.le_thresholdLift (q' := qx) (q₁' := q₁') θ u (StructuralData.stack fun α => (ζ α).toStructuralData)
    (hle ζ hζ) hLiftComparison hT hn hq₁ hQxLower hqOnePrimeScaleLeqOne
  have h2 := TransferCertificate.le_of_close_right h1 hQZeroApprox
  have h3 := TransferCertificate.le_comap_equiv_left h2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))
  have hM := TransferCertificate.asympMonotone_comap
    (TransferCertificate.uniform_fibers_equiv (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s)))
    (PrimePowerApproximation.asympMonotone_thresholdLift hθ hLiftComparison hSBound2 hApproxBound4)
  have hCardMulInvNonneg : (0 : ℝ) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hTFourPos : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [mul_inv_le_iff₀ hTFourPos, one_mul]
    linarith
  have hBijectiveAtD : ∀ d, Function.Bijective fun a => shiftRightHalf (P := Sum.elim q qx) (Q := q₃) a d := fun d =>
    Finite.injective_iff_bijective.mp fun a b hab => by
      funext s
      have := congrFun hab s
      cases s with
      | inl i => simpa [shiftRightHalf] using this
      | inr i => exact add_right_cancel (by simpa [shiftRightHalf] using this)
  refine TransferCertificate.le_mono_error2 (TransferCertificate.le_compose_of_mostly_eq (combine3 := shiftRightHalf) (τ := (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹)
    h3 hFamilyProduct hBijectiveAtD hCardMulInvNonneg hτ1 ?_ hM) ?_
  · have hFilterSpec : ∀ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) ≤
        (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := fun i => by
      have hIndexSpec :=
        card_carry_mul_modulus_le (Γ := ∀ s, ZMod (Sum.elim q qx s)) (Δ₁ := ∀ α, ZMod (q₁ α)) q₁' q₃ i
      have hq : (q₃ i : ℝ) ≤ (sc.T ^ 4)⁻¹ * q₁' i := by
        rw [inv_mul_eq_div, le_div_iff₀ hTFourPos]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT hFourLeC) (hpos _).le) (hThirdAux i)
      refine le_of_mul_le_mul_right ?_ (hpos (q₁' i))
      calc _ ≤ (q₃ i : ℝ) * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
            ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := by
              exact_mod_cast hIndexSpec
        _ ≤ _ := by
          nlinarith [hq, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card
            ((∀ s, ZMod (Sum.elim q qx s)) ×
              ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))))]
    calc _ ≤ ((Finset.univ.biUnion fun i =>
          Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
          by_contra hno
          simp only [not_exists, not_le] at hno
          apply hp
          funext s
          cases s with
          | inl i => simp [shiftRightHalf, PrimePowerApproximation.pairShift, liftAdd, Equiv.sumPiEquivProdPi]
          | inr i =>
            simp only [Sum.elim_inr, Equiv.sumPiEquivProdPi, Sum.elim_inl, Equiv.symm_mk,
              PrimePowerApproximation.pairShift, Equiv.coe_fn_mk, shiftRightHalf, liftAdd, ZMod.natCast_val, PrimePowerApproximation.addLiftedResidue]
            simp only [← ZMod.natCast_val]
            rw [zmod_val_add_cast_of_lt _ _ (hno i)]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      _ ≤ ∑ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : σ, (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) :=
          Finset.sum_le_sum fun i _ => hFilterSpec i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_prod]
          push_cast
          ring
  · have hsq :
        Real.sqrt (∑ _α : σ, PrimePowerApproximation.lowDigitSum sc 2 ^ 2) = PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul hCardSigmaNonneg,
        Real.sqrt_sq (by unfold PrimePowerApproximation.lowDigitSum; positivity), mul_comm]
    apply le_of_eq
    simp only [PrimePowerApproximation.thirdOrderTolerance]
    rw [hsq]
    ring

end ZetaTheory.SieveParams.WeightThresholdSplit
