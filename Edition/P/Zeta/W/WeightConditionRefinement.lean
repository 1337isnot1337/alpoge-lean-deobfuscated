/- Reading edition
Shows the weight condition is monotone in its upper parameter, and combines scale and
weight hypotheses to transfer domination bounds to a refined family with a controlled
loss.
-/

module

public import P.Zeta.D.DyadicSplittingTransfer
public import P.Zeta.D.DyadicRefinementTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.IntegralDifferentialLift

theorem weightCondition_mono_upper {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hULe5 : U' ≤ U)
    (hS : HasUniformWeightApproximations w sc h η m k₀ k₁ lo U zc) : HasUniformWeightApproximations w sc h η m k₀ k₁ lo U' zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ a b => h1 Q a (b.trans hULe5), fun q _ a b => h2 q a (b.trans hULe5)⟩

theorem refinement_dominance_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {D R o ε S S₁ deltaR : ℝ} (e j h₀ : ℕ),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + (c + 30) * Real.log sc.T ≤ U - (30 * h₀ + 5) * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR) ≤ S₁ / 8 →
    sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 → 2 * j * h₀ ≤ e →
    ∀ s : HasLocalProductExpansion w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (binaryDyadicLayers h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR))
          (2 ^ h₀ * (o + 70 * deltaR))
          (2 ^ h₀ * (ε + 4 * o₁ sc) + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (binaryDyadicLayers h₀ P)) s'.y lo (U - (30 * h₀ + 5) * Real.log sc.T)
            (2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + PrimePowerApproximation.thirdOrderTolerance sc) := by
  obtain ⟨c₁, hI⟩ := dyadic_split_transfer
  obtain ⟨c₂, hC2Spec⟩ := dyadic_refinement_transfer
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ deltaR e j h₀ hT he hS hP hh hη hk hLoBound hUBound hHeightBound hCLogT hRadius
    hHeightLe32 hsq hSqrt hR hD hU hUT hlo hCardPos7 hcard hNondegUpdated hGoodScale hj1 hj2 hJLt4 s
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hEpsBound : ∀ c' ≤ max c₁ c₂, sc.e ≤ (sc.T ^ c')⁻¹ := fun c' hc' =>
    he.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hOneLeT hc'))
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hH0LogNonneg : 0 ≤ (h₀ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm1 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hC2LeMax : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hC1Gap : lo + (c₁ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm1 hLogTNonneg]
  have hC2Gap : lo + (c₂ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hC2LeMax hLogTNonneg]
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hLogPowTwo : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) = ((e - 2 * j * h₀ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hSubLe : ((e - 2 * j * h₀ : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e (2 * j * h₀)
  have hlq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rw [hLogPowTwo]; exact mul_le_mul_of_nonneg_right hSubLe hLogTwoNonneg
  obtain ⟨s₁, hA₁⟩ := hI e j h₀ hT (hEpsBound c₁ (le_max_left _ _)) hS hP hLoBound hUBound hHeightBound hCLogT hRadius hHeightLe32 hsq hSqrt hR hD
    (by linarith) hC1Gap hCardPos7 hcard hNondegUpdated hGoodScale hj1 hj2 hJLt4 s
  have h2p : (0 : ℝ) < 2 ^ h₀ := by positivity
  have hPowLeSucc : (2 : ℝ) ^ h₀ ≤ 2 ^ (h₀ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hCardMulLe5 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc] at hCLogT ⊢; exact (mul_le_mul_of_nonneg_right hPowLeSucc hcz).trans hCLogT
  have hProdLeS1 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ := by
    rw [mul_assoc] at hHeightLe32 ⊢; exact (mul_le_mul_of_nonneg_right hPowLeSucc hcz).trans hHeightLe32
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hRadius.hBase3
  have hδr : deltaR ≤ 1 := hRadius.hInvLeOne
  have hLogSOneNonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hSqrtLogNonneg : 0 ≤ Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hLogSOneNonneg
  have hRh : 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + deltaR) ≤ S₁ / 2 := by
    linarith
  have hBoundS : 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 10 := by
    have : (0 : ℝ) ≤ S := by linarith [hRadius.hHundredLe7]
    linarith
  have hSup := weightCondition_mono_upper (show U - 30 * h₀ * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T by
    have : (0 : ℝ) ≤ 30 * h₀ * Real.log sc.T := by positivity
    linarith) hS
  obtain ⟨s₂, -, hA₂⟩ := hC2Spec (q := fun _ => 2 ^ (e - 2 * j * h₀)) (U := U - 30 * h₀ * Real.log sc.T) hT
    (hEpsBound c₂ (le_max_right _ _)) hSup hP hh hη hk (fun _ => hLoBound) (fun _ => hlq.trans hUBound) hHeightBound hCardMulLe5 hRadius hRh hProdLeS1
    hBoundS (fun _ => by nlinarith) hC2Gap hCardPos7 hcard (by linarith) (by nlinarith) s₁
  refine ⟨s₂, fun δ hδ => ?_⟩
  have key := hA₂ _ (hA₁ δ hδ)
  have e1 : U - 30 * h₀ * Real.log sc.T - 5 * Real.log sc.T = U - (30 * h₀ + 5) * Real.log sc.T := by ring
  have e2 : 2 * (2 ^ h₀ * (δ + 4 * o₁ sc)) + PrimePowerApproximation.thirdOrderTolerance sc = 2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + PrimePowerApproximation.thirdOrderTolerance sc := by
    ring
  rw [e1, e2] at key
  exact key

end ZetaTheory.SieveParams
