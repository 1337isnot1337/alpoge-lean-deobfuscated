/- Reading edition
Sets up the main subtraction estimate for families indexed by prime power moduli, with
monotone profile pair, approximation hypotheses, and an auxiliary high level correction
family.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.S.ShiftedAssembledSumComparison
public import P.Zeta.S.ShiftedAssembledSumGramApprox

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem star : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ι → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      let β := E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂
        E.combinedOutput b (fun _ => E.P ^ e) T
      dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ Y ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
          (E.S.reduce2 β) ≤ (E.Z ^ k)⁻¹ ∧
        |pairing2 (E.S.stepFiber X) (E.S.reduce2 β) - totalWeightSum m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := AssembledProfileSwap.transfer_shifted_assembled_bound (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := AssembledProfileSwap.gram_shifted_assembled_sum_approx (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr hTailBound hs f₁ f₂ f₃ f₄ fb r₀ r₁ channelSide channelData hChannel hU
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hδ : ∀ k₀, k₀ ≤ max k₁ k₂ → (E.Z ^ max k₁ k₂)⁻¹ ≤ (E.Z ^ k₀)⁻¹ := fun k₀ hk =>
    inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hOneLeZ) _) (pow_le_pow_right₀ hOneLeZ hk)
  have hR : ∀ (a : GaloisWeightFamily L) (k₀ : ℕ), k₀ ≤ max k₁ k₂ → E.liftStable m r (E.Z ^ max k₁ k₂)⁻¹ a →
      E.liftStable m r (E.Z ^ k₀)⁻¹ a := fun a k₀ hk h => liftStable.mono le_rfl le_rfl (hδ k₀ hk) h
  have hk₁ : k₁ ≤ max k₁ k₂ := le_max_left _ _
  have hk₂ : k₂ ≤ max k₁ k₂ := le_max_right _ _
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) m r e s₀ s₁ b X Y H T hι hr hTailBound hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₁ r₀) (hR _ _ hk₁ r₁) (fun z => hR _ _ hk₁ (channelSide z)) channelData hChannel hU,
    h₂ E (hE.mono (le_max_right _ _)) m r e s₀ s₁ b X Y H T hι hr hTailBound hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₂ r₀) (hR _ _ hk₂ r₁) (fun z => hR _ _ hk₂ (channelSide z)) channelData hChannel hU⟩

end ZetaTheory.ZeroDensityData2

end
