/- Reading edition
Shows truncation at θ preserves index bounds, that doubled lower and upper halves recover
the split profile, gives logarithm facts for powers of two, and proves a halving split
transfer with error 2δ+4o1.
-/

module

public import P.Zeta.D.DyadicGridProfileLayers
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.S.ScaledProfileTransfer
public import P.Zeta.D.DyadicLayerWeightAndEnergyBounds
public import P.Zeta.T.ThresholdWeightSplitTransfer
public import P.Zeta.R.RestrictionValuationTransfer
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IntegralDifferentialLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

private theorem withinBounds_truncate {σ : Type} {P : σ → WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).withinBounds m k₀ k₁) (α : σ) : (cappedWeights θ P α).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k hIndex => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => hIndex ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

private theorem double_truncate_split_eq {σ : Type} (P : σ → WeightSystem) :
    scaleWeights2 2 (Sum.elim (cappedWeights (1 / 2) P) (excessWeights (1 / 2) P)) = splitHalfWeights P := by
  funext x
  cases x <;> rfl

private theorem log_two_pow (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

private theorem log_two_pow_mono {k l : ℕ} (hkLeLam : k ≤ l) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ l : ℕ) : ℝ) := by
  rw [log_two_pow, log_two_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkLeLam) (Real.log_nonneg (by norm_num))

private theorem two_pow_mul_le_two_pow {T : ℝ} {a b j : ℕ} (hT : 1 ≤ T) (hTPowLe12 : T ^ 10 ≤ (2 : ℝ) ^ j)
    (hab : a + j ≤ b) : ((2 ^ a : ℕ) : ℝ) * T ^ 4 ≤ ((2 ^ b : ℕ) : ℝ) := by
  push_cast
  have h4 : T ^ 4 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
  calc (2 : ℝ) ^ a * T ^ 4 ≤ 2 ^ a * 2 ^ j := mul_le_mul_of_nonneg_left (h4.trans hTPowLe12) (by positivity)
    _ = 2 ^ (a + j) := (pow_add 2 a j).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem halving_split_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {D R o ε S S₁ deltaR : ℝ} (e j : ℕ),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR →
    2 * (Fintype.card σ : ℝ) * z ≤ S₁ → 10 ^ 5 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → R ≤ S₁ / 8 → D ≤ S / 10 ^ 11 →
    e * Real.log 2 + 60 * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j ≤ e →
    ∀ s : HasLocalProductExpansion w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (splitHalfWeights P) (fun _ => 2 ^ (e - 2 * j)) (2 * D + 50 * S₁ ^ 6 * Real.log S)
          (2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + deltaR) (2 * o + 70 * deltaR)
          (2 * ε + 4 * o₁ sc),
        s'.y = restrict2 1 (fun _ => 2 ^ (e - 2 * j))
          ((PrimePowerApproximation.reweightedSumFamily (1 / 2) (fun _ : σ => 2 ^ (e - j)) s.y).smul 2) ∧
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (splitHalfWeights P)) s'.y lo (U - 30 * Real.log sc.T) (2 * δ + 4 * o₁ sc) := by
  obtain ⟨c₁, hsplit⟩ := ZetaTheory.WeightedStepFiberCompatibility.exists_threshold_split_transfer
  obtain ⟨c₂, hSecondEstimate⟩ := scaled_profile_transfer
  obtain ⟨c₃, hres⟩ := ZetaTheory.WeightedStepFiberCompatibility.exists_restriction_transfer
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ deltaR e j hT hce hSup hP hZcLe hExponentBound hCoordinateHeight hcard hRadius
    hCardEq hSqrtLe hS hR hD hU hlo hUBound11 hCardPos6 hUT hTPowLe12 hjT hTwoPowJLeW s
  rw [← double_truncate_split_eq P]
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hErrorLeInvPow : ∀ c, c ≤ max c₁ (max c₂ c₃) → sc.e ≤ (sc.T ^ c)⁻¹ := fun c hc =>
    hce.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hc))
  have hRadiusBound := hRadius.hHundredLe7
  have hBase := hRadius.hBase3
  have hδ1 := hRadius.lo_le2
  have hδ2 := hRadius.hInvLeOne
  have hDeltaRNonneg : 0 ≤ deltaR := le_trans (by positivity) hδ1
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogSOneNonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogSNonneg
  have hx0 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hLogSOneNonneg
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hCardSum : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hσ2 : 1 ≤ Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_sum]; omega
  have hloc : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      lo + (c' + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T := fun c' hc' => by
    have hm := mul_le_mul_of_nonneg_right
      (show (c' : ℝ) ≤ ((max c₁ (max c₂ c₃) : ℕ) : ℝ) by exact_mod_cast hc') hL
    linarith
  have hSqrtCardSum : Real.sqrt (Fintype.card (σ ⊕ σ) * z) = Real.sqrt 2 * Real.sqrt (Fintype.card σ * z) := by
    rw [hCardSum, mul_assoc, Real.sqrt_mul (by norm_num)]
  have hSqrtTwoLe : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hx2 : Real.sqrt 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) ≤
      3 / 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) := mul_le_mul_of_nonneg_right hSqrtTwoLe hx0
  have hLogTwoPowLe : ∀ {k : ℕ}, k ≤ e → Real.log ((2 ^ k : ℕ) : ℝ) ≤ e * Real.log 2 := fun hk =>
    (log_two_pow_mono hk).trans (le_of_eq (log_two_pow e))
  have hZcLeLogPow2 : zc ≤ Real.log ((2 ^ (e - j) : ℕ) : ℝ) := hZcLe.trans (log_two_pow_mono (by omega))
  have hZcLeLogTwoPow : zc ≤ Real.log ((2 ^ e : ℕ) : ℝ) := hZcLe.trans (log_two_pow_mono (by omega))
  have hZcLeLogSum : ∀ α : σ ⊕ σ,
      zc ≤ Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) := by
    rintro (a | a)
    exacts [hZcLeLogTwoPow, hZcLeLogPow2]
  have hLogModulusLe : ∀ α : σ ⊕ σ,
      Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (a | a)
    exacts [hLogTwoPowLe le_rfl, hLogTwoPowLe (by omega)]
  have hP' : ∀ α, (Sum.elim (cappedWeights (1 / 2) P) (excessWeights (1 / 2) P) α).withinBounds m k₀ k₁ := by
    rintro (a | a)
    exacts [withinBounds_truncate _ hP a, excess_weights_within_bounds _ hP a]
  have hκ : ∀ α i k, (2 : ℝ≥0) * Sum.elim (cappedWeights (1 / 2) P) (excessWeights (1 / 2) P) α i k ≤ 1 := by
    rintro (a | a) i k
    · show 2 * min (P a i k) (1 / 2) ≤ 1
      calc (2 : ℝ≥0) * min (P a i k) (1 / 2) ≤ 2 * (1 / 2) := by gcongr; exact min_le_right _ _
        _ = 1 := by norm_num
    · show 2 * (P a i k - 1 / 2) ≤ 1
      have h1 : P a i k - 1 / 2 ≤ 1 / 2 := by
        rw [tsub_le_iff_right, add_halves]
        exact (hP a).2.1 i k
      calc (2 : ℝ≥0) * (P a i k - 1 / 2) ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hθ : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  obtain ⟨s₁, hy₁, hab₁⟩ := hsplit (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U) (zc := zc) (z := z) (P := P) (q := fun _ => 2 ^ e) (1 / 2)
    (fun _ => 2 ^ (e - j)) hT (hErrorLeInvPow c₁ (le_max_left _ _)) hSup hP (fun _ => hZcLeLogTwoPow)
    (fun _ => (hLogTwoPowLe le_rfl).trans hExponentBound) hCoordinateHeight (by linarith) hRadius (by linarith) (by linarith)
    (by linarith) (fun _ => by linarith [hLogTwoPowLe (le_refl e)]) (by linarith [hloc c₁ (le_max_left _ _)]) hUBound11 hUT hθ
    (by norm_num) (fun _ => two_pow_mul_le_two_pow hOneLeT hTPowLe12 (by omega)) (fun _ => hZcLeLogPow2) hCardPos6 (by linarith) s
  obtain ⟨s₂, hy₂, hab₂⟩ := hSecondEstimate (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := Sum.elim (cappedWeights (1 / 2) P) (excessWeights (1 / 2) P))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (2 : ℝ≥0) hT
    (hErrorLeInvPow c₂ (le_trans (le_max_left _ _) (le_max_right _ _))) (HasUniformWeightApproximations.mono (by linarith) hSup) hP' hZcLeLogSum
    (fun α => (hLogModulusLe α).trans hExponentBound) hCoordinateHeight (by rw [hCardSum]; linarith) hRadius (by push_cast; linarith)
    (by rw [hCardSum]; linarith) (by push_cast; linarith) (fun α => by linarith [hLogModulusLe α])
    (by linarith [hloc c₂ (le_trans (le_max_left _ _) (le_max_right _ _))]) hUBound11 hσ2
    (by linarith) (by norm_num) (by norm_num) hκ s₁
  obtain ⟨s₃, hResBound, hResSpec⟩ := hres (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := scaleWeights2 2 (Sum.elim (cappedWeights (1 / 2) P) (excessWeights (1 / 2) P)))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (fun _ => 2 ^ (e - 2 * j)) hT
    (hErrorLeInvPow c₃ (le_trans (le_max_right _ _) (le_max_right _ _))) (HasUniformWeightApproximations.mono (by linarith) hSup)
    (fun α => by rw [double_truncate_split_eq P]; exact splitHalfWeights_withinBounds hP α) hZcLeLogSum (fun α => (hLogModulusLe α).trans hExponentBound) hCoordinateHeight
    (by rw [hCardSum]; linarith) hRadius (by push_cast; linarith) (by rw [hCardSum]; linarith)
    (by push_cast; linarith) (fun α => by linarith [hLogModulusLe α])
    (by linarith [hloc c₃ (le_trans (le_max_right _ _) (le_max_right _ _))]) hUBound11 (by linarith)
    (by
      rintro (a | a)
      exacts [two_pow_mul_le_two_pow hOneLeT hTPowLe12 (by omega), two_pow_mul_le_two_pow hOneLeT hTPowLe12 (by omega)])
    (fun _ => hZcLe) hσ2 s₂
  obtain ⟨s₄, hEnlargedBound⟩ := HasLocalProductExpansion.mono (D' := 2 * D + 50 * S₁ ^ 6 * Real.log S)
    (R' := 2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + deltaR) (o' := 2 * o + 70 * deltaR)
    (ε' := 2 * ε + 4 * o₁ sc) (by push_cast; linarith) (by rw [hSqrtCardSum]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s₃
  refine ⟨s₄, ?_, fun δ hδ => ?_⟩
  · rw [hEnlargedBound, hResBound, hy₂, hy₁]
  · rw [hEnlargedBound]
    exact dominance_mono_upper_error (by linarith) (by push_cast; linarith) (hResSpec _ (hab₂ _ (hab₁ δ hδ)))

end ZetaTheory.SieveParams.IntegralDifferentialLift
