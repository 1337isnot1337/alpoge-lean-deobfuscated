/- Reading edition
Elementary real inequalities relating degree, height, scale and modulus parameters,
assembled to show that sphere-cap inputs with compatible rescaling yield the required
modulus slack and height lower bounds.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.P.PrimeCountingCardinalityBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.ModulusBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem slack_le_tau_mul_modulus {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (hPowDvdPow : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have hB1 : 1 ≤ β * T := by nlinarith
  have hTwoLeCMulSucc : 2 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul hc (show 2 ≤ n + 1 by omega)
    omega
  have hBetaTSqLePow : (β * T) ^ 2 ≤ (β * T) ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hTwoLeCMulSucc
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : T * T * β ≤ (β * T) ^ 2 := by
    have : β ≤ β * β := by nlinarith
    have hTMulTNonneg : 0 ≤ T * T := by positivity
    nlinarith
  have hTenDBetaLePow : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) := by nlinarith
  have hBetaPos : 0 < β := by linarith
  have hYPowNonneg4 : 0 ≤ Y ^ n := by linarith
  have hQNonneg : 0 ≤ q := le_trans (mul_nonneg hYPowNonneg4 (pow_nonneg (by linarith) _)) hq
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * (Y ^ n * (β * T) ^ (c * (n + 1))) := by gcongr
    _ ≤ β⁻¹ * q := by gcongr
    _ ≤ τ * q := by gcongr

theorem height_le_shifted_quotient {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (hOneLeGamma : 1 ≤ Γ)
    (hGammaLe14 : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hGammaPowPos : 0 < Γ ^ j := pow_pos (by linarith) _
  have hGammaPowJLeBPow : Γ ^ j ≤ B ^ (8 * n + 4) := by
    calc Γ ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ (by linarith) hGammaLe14 _
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have hGammaPowNAddThreeLeBPow : Γ ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc Γ ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ (by linarith) hGammaLe14 _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hBHeightPowMulLe : B ^ (30 * cH) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have hBGammaPowersMulLe : B ^ (4 * n + 12) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have hBPowNonneg : 0 ≤ B ^ (30 * cH + 12 * n + 16) := pow_nonneg hB0 _
  have hTwoBPowLeBPow : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (c * (n + 1)) := by
    have h1 : B ^ (30 * cH + 12 * n + 16 + 1) ≤ B ^ (c * (n + 1)) := by
      apply pow_le_pow_right₀ hB1
      have : 12 * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
      have : c * (n + 1) = c * n + c := by ring
      omega
    have h2 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (30 * cH + 12 * n + 16 + 1) := by
      rw [pow_succ B (30 * cH + 12 * n + 16), mul_comm (B ^ (30 * cH + 12 * n + 16)) B]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) hBPowNonneg
    exact h2.trans h1
  have hYPowNonneg4 : 0 ≤ Y ^ n := by linarith
  have hAMulGammaPowLe : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH) * B ^ (8 * n + 4) := by
          apply mul_le_mul hA hGammaPowJLeBPow hGammaPowPos.le (mul_nonneg hYPowNonneg4 (pow_nonneg hB0 _))
      _ = Y ^ n * (B ^ (30 * cH) * B ^ (8 * n + 4)) := by ring
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by gcongr
  have hGammaPowersMulLe : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc Γ ^ (n + 3) * Γ ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul hGammaPowNAddThreeLeBPow hGammaPowJLeBPow hGammaPowPos.le (pow_nonneg hB0 _)
      _ ≤ B ^ (30 * cH + 12 * n + 16) := hBGammaPowersMulLe
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := le_mul_of_one_le_left hBPowNonneg hY
  have hTwoMulYPowBPowLeQ : 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) ≤ q := by
    calc 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) = Y ^ n * (2 * B ^ (30 * cH + 12 * n + 16)) := by ring
      _ ≤ Y ^ n * B ^ (c * (n + 1)) := by gcongr
      _ ≤ q := hq
  have key : A * Γ ^ j ≤ sd * Γ ^ j := by linarith
  exact le_of_mul_le_mul_right key hGammaPowPos

theorem log_bound_of_le_modulus {d T : ℝ} {sd q : ℕ} (hPowDvdPow : 0 ≤ d) (hle : sd ≤ q) (hq : d * Real.log q ≤ T) (hT : 1 ≤ T) :
    d * Real.log sd ≤ T ^ 30 := by
  have hTLeTThirty : T ≤ T ^ 30 := le_self_pow₀ hT (by norm_num)
  rcases Nat.eq_zero_or_pos sd with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero]; linarith
  · have hLogSdLeLogQ : Real.log (sd : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
    nlinarith [mul_le_mul_of_nonneg_left hLogSdLeLogQ hPowDvdPow]

theorem exists_rescaled_modulus_bounds (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ sc₂ : InfiniteDepthScaling, IsCompatibleRescaling w sc sc₂ g c₂ cF →
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (CopyIndex2 κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  refine ⟨30 * cH + 40, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ Θ _ _ X V Ps s h hContext sc₂ hI
  obtain ⟨⟨⟨_, _⟩, _, _, hTPowLeBeta, hWidthAux2, _, _, _, _⟩, _, _, hWidthPowLeT⟩ := h.hGood14
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hLoLeY : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
      have h1 := sc.ω.weightSum3
      rw [hNonzero, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2
  have hY : (100 : ℝ) ≤ sc.Y := by
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hB1 (by omega)
    linarith
  have hOneLeYPow : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have hHundredLeWidth : (100 : ℝ) ≤ w.supportedSet := w.reduction8.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hWidthLeT : w.supportedSet ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans hWidthPowLeT
  have hCardLeT : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hWidthLeT
  have hPowDvdPow : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have hAutCardEqCardD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hn : (sc.n : ℝ) ≤ sc.T := by
    have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    have hl : (1 : ℝ) ≤ Real.log sc.Y := by
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := sc.depthBound2
    nlinarith
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => slack_le_tau_mul_modulus hHundredLeT hOneLeBeta hCardLeT hPowDvdPow (by omega) sc.one_le_n hOneLeYPow (h.side α) hτ₂, ?_, ?_, ?_⟩
  · rintro ⟨p, α, j⟩
    have hP2 : 2 ≤ underlyingPrime p.1 := (p.1.1.P).2.two_le
    have hPSizeLeT : ((underlyingPrime p.1 : ℕ) : ℝ) ≤ sc.T := h.prime_le_T p.1 p.2
    have hX1 : 1 < copyScale g sc.T := by
      unfold copyScale
      have : g.β * sc.T ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ hB1 (by norm_num)
      linarith
    obtain ⟨hXLeApprox, hApproxAux, -⟩ := power_ceiling_bounds_and_dvd hP2 hX1
    have hOneLeGamma : (1 : ℝ) ≤ powerCeiling (underlyingPrime p.1) (copyScale g sc.T) := le_trans hX1.le hXLeApprox
    have hGammaLe14 : (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
      have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
      have h1 : ((underlyingPrime p.1 : ℕ) : ℝ) * copyScale g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
        unfold copyScale
        exact mul_le_mul_of_nonneg_right (hPSizeLeT.trans hTLeBetaT) (pow_nonneg (by linarith) _)
      have h2 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
      linarith
    have hq : copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr (p, α, j)) =
        stageModulus (underlyingPrime p.1) (copyScale g sc.T) sc.n (q α) (j.1 + 1) := rfl
    rw [hq]
    obtain ⟨hb1, hb2⟩ := scaled_stage_modulus_bounds (underlyingPrime p.1) (copyScale g sc.T) sc.n (q α) (j.1 + 1)
    have hS : (stageDivisor (underlyingPrime p.1) (copyScale g sc.T) sc.n : ℝ) =
        (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) ^ (sc.n + 3) := by
      simp [stageDivisor]
    rw [hS] at hb2
    have hj : j.1 + 1 ≤ 2 * sc.n + 1 := j.2
    refine ⟨?_, ?_⟩
    · have hBetaTTwoPowLeBetaTPow : (g.β * sc₂.T) ^ cH ≤ (g.β * sc.T) ^ (30 * cH) := by
        rw [hT₂, pow_mul]
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        have : g.β ≤ g.β ^ 30 := le_self_pow₀ hOneLeBeta (by norm_num)
        calc g.β * sc.T ^ 30 ≤ g.β ^ 30 * sc.T ^ 30 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          _ = (g.β * sc.T) ^ 30 := (mul_pow g.β sc.T 30).symm
      have hA : sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cH) :=
        mul_le_mul_of_nonneg_left hBetaTTwoPowLeBetaTPow (by linarith)
      push_cast at hb2
      exact height_le_shifted_quotient hB hOneLeYPow hOneLeGamma hGammaLe14 hj hc hA (h.side α) hb2
    · rw [hT₂]
      have hle : stageModulus (underlyingPrime p.1) (copyScale g sc.T) sc.n (q α) (j.1 + 1) ≤ q α := by
        have hpos : 0 < powerCeiling (underlyingPrime p.1) (copyScale g sc.T) := by exact_mod_cast (lt_of_lt_of_le one_pos hOneLeGamma)
        have : 1 ≤ powerCeiling (underlyingPrime p.1) (copyScale g sc.T) ^ (j.1 + 1) := Nat.one_le_pow _ _ hpos
        exact (Nat.le_mul_of_pos_right _ this).trans hb1
      exact log_bound_of_le_modulus hPowDvdPow hle (hContext α) hOneLeT
  · have hTenPowTwentyLeT : (10 : ℝ) ^ 20 ≤ sc.T := by
      have : (100 : ℝ) ^ 10 ≤ w.supportedSet ^ 10 := pow_le_pow_left₀ (by norm_num) hHundredLeWidth 10
      norm_num at this ⊢
      linarith
    have hdr : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
      have hc0 : (0 : ℝ) ≤ w.supportedSet := by linarith
      have h1 : w.supportedSet = (w.supportedSet ^ 10) ^ ((1 : ℝ) / 10) := by
        have := Real.pow_rpow_inv_natCast hc0 (n := 10) (by norm_num)
        rw [Nat.cast_ofNat] at this
        rw [one_div]; exact this.symm
      rw [← hcf]
      calc (Fintype.card w.D : ℝ) ≤ w.supportedSet := hdc
        _ = (w.supportedSet ^ 10) ^ ((1 : ℝ) / 10) := h1
        _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg hc0 _) hWidthPowLeT (by norm_num)
    rw [hAutCardEqCardD, hcf]
    exact h.finrank_mul_card_le_T_pow_five hTenPowTwentyLeT hdr hn
  · rw [hAutCardEqCardD]; exact hCardLeT

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.ModulusBounds
