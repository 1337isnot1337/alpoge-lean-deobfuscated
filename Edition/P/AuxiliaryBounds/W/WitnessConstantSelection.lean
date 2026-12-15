/- Reading edition
Under explicit numerical hypotheses on T, Λ and supported prime weights, chooses constants
guaranteeing witnesses at all compatible scales and balanced witnesses for every index up
to a bound.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.E.ElementaryPowerBoundsForScales

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.WitnessConstants

theorem exists_witness_constants {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)
    (ω : PrimeWeights2) {height5 m : ℕ} {T η : ℝ} {K expA2 powerBound globalExponent W zetaExponent : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ expA2)
    (hAB : 4 * (expA2 + 1) ≤ powerBound) (hALeB : expA2 ≤ zetaExponent) (hBg : 1 ≤ globalExponent) (hm : 1 ≤ m)
    (hSupported12 : ω.SupportedIn height5 (2 * height5)) (hMLogLeT : ((2 * m : ℕ) : ℝ) * Real.log (2 * (height5 : ℝ)) ≤ T)
    (hLogLeT2 : Real.log (2 * (height5 : ℝ)) ≤ T) (hΛ : T ^ ((globalExponent + expA2) * 20) ≤ ω.Λ) (hEtaPos16 : 0 < η)
    (hEtaSmall5 : η ≤ 1 / 50) (hKLeT : (K : ℝ) ≤ T) (hExpLeT : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (height5 : ℝ))
    (hTPowLeLambda2 : T ^ W ≤ ω.Λ) (hRegular32 : w.HasVanishingLift ω height5 (T ^ zetaExponent)⁻¹) (hWLe14 : w.supportedSet ^ 10 ≤ T) :
    ∃ (sc sc₁ : InfiniteDepthScaling) (g : ExtendedGridPoint), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ expA2)⁻¹ ∧
      sc.τ = (T ^ powerBound)⁻¹ ∧ sc.G = T ^ globalExponent ∧ sc.lo = height5 ∧ sc.Y = 2 * height5 ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ expA2)⁻¹ ∧ sc₁.τ = (T ^ powerBound)⁻¹ ∧ sc₁.G = T ^ globalExponent ∧
      sc₁.lo = height5 ∧ sc₁.Y = 2 * height5 ∧ g.β = T ^ powerBound ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ powerBound → (T ^ powerBound * T₀) ^ j ≤ T ^ W →
        (T ^ zetaExponent)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.HasWitnessAtScale j sc g T₀) ∧
      ∀ j : ℕ, j ≤ expA2 → (T ^ powerBound * T) ^ j ≤ T ^ W → w.HasBalancedWitness j sc g := by
  have hOneLeT : 1 ≤ T := by linarith
  have hTPos2 : 0 < T := by linarith
  have hTPowMono : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ hOneLeT h
  have hTPowPos : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos hTPos2 n
  have hTLeTPow : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := hTPowMono 1 n h; rwa [pow_one] at this
  have hTLePow : T ≤ T ^ globalExponent := hTLeTPow globalExponent hBg
  have hInvPowLeDivT : (T ^ expA2)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hTPos2 (hTLeTPow expA2 hA1)
  have hInvPowLeFourthPow : (T ^ powerBound)⁻¹ ≤ ((T ^ expA2)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (hTPowPos _) (hTPowMono _ _ (by omega))
  have hRatioPowLeLambda : (T ^ globalExponent / (T ^ expA2)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, hScaleData, hScaleC, hTLarge, hELeInvPow, hScaleTau, hScaleAux2, hScaleLo, hScaleY⟩ := exists_scaling_of_params ω hSupported12 (by omega)
    hMLogLeT (by linarith) hTLePow (inv_pos.2 (hTPowPos expA2)) hInvPowLeDivT (inv_pos.2 (hTPowPos powerBound)) hInvPowLeFourthPow hRatioPowLeLambda
  obtain ⟨sc₁, hScaleOneData, hScaleOneC, hOneLeTPow, hScaleOneError, hScaleOneTau, hScaleOneAux, hScaleOneLo, hScaleOneY⟩ := exists_scaling_of_params ω hSupported12 le_rfl
    (by rw [Nat.cast_one, one_mul]; exact hLogLeT2) (by linarith) hTLePow (inv_pos.2 (hTPowPos expA2)) hInvPowLeDivT
    (inv_pos.2 (hTPowPos powerBound)) hInvPowLeFourthPow hRatioPowLeLambda
  obtain ⟨g, hGridBetaEq, hGridEtaEq, hGridKEq⟩ : ∃ g : ExtendedGridPoint, g.β = T ^ powerBound ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ powerBound, η, K, hTPowPos powerBound, hEtaPos16, hEtaSmall5⟩, rfl, rfl, rfl⟩
  have hWideScaleFor : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ powerBound → (T ^ powerBound * T₀) ^ j ≤ T ^ W →
      (T ^ zetaExponent)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.HasWitnessAtScale j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have hMonoBound := Setup2.HasVanishingLift.mono w h4 hRegular32
    refine ⟨?_, ?_, hWLe14.trans h1⟩
    · unfold GridSizeBounds
      rw [hGridKEq, hGridEtaEq, hGridBetaEq, hScaleLo, hScaleData, hScaleY, Nat.floor_natCast]
      exact ⟨hKLeT.trans h1, hExpLeT.trans h1, h2, h3.trans hYW, h3.trans hTPowLeLambda2, rfl, hMonoBound.1, le_rfl⟩
    · rw [hScaleData, hScaleLo, Nat.floor_natCast]; exact hMonoBound
  refine ⟨sc, sc₁, g, hScaleData, hScaleC, hTLarge, hELeInvPow, hScaleTau, hScaleAux2, hScaleLo, hScaleY, hScaleOneData, hScaleOneC, hOneLeTPow, hScaleOneError, hScaleOneTau, hScaleOneAux,
    hScaleOneLo, hScaleOneY, hGridBetaEq, hGridEtaEq, hGridKEq, hWideScaleFor, fun j hj h3 => ?_⟩
  have hwl : w.HasWitnessAtScale j sc g sc.T := by
    rw [hTLarge]
    exact hWideScaleFor j T le_rfl (hTPowMono _ _ (by omega)) h3 (inv_anti₀ (hTPowPos j) (hTPowMono _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [hELeInvPow, hTLarge]; exact inv_anti₀ (hTPowPos j) (hTPowMono _ _ hj)
  · rw [hGridBetaEq, hScaleTau]

end ZeroEstimates.Field.Quantitative2.WitnessConstants
