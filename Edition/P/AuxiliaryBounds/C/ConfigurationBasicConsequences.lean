/- Reading edition
Proves that for large enough constants every good configuration yields support, height,
scale, locality, nondegeneracy, and logarithmic cardinality bounds needed in later
assembly steps.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinateVectors : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    w.Support2 sc.ω ∧ w.supportedSet ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ Uniform2 (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → ResidueVector w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, hValid⟩, hWidthConditions⟩ := K.hGood14
  obtain ⟨_, hScaleCond, hDBound⟩ := hWidthConditions
  obtain ⟨_, _, hTPowLeBeta, hBetaLeLo, -⟩ := hValid
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hHundredLeCardBound : (100 : ℝ) ≤ cardBound := K.cardBound_ge_hundred
  refine ⟨hScaleCond.supported4, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total w.supportedSet 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num)).trans hDBound
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans hTPowLeBeta)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans hBetaLeLo)
  · exact Loc.comp hG.nondegeneratePair.1 Prod.snd
  · exact Uniform2.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.nondegeneratePair
  · have hCardBoundSqLeG : cardBound ^ 2 ≤ sc.G := by
      have h2 : cardBound ^ 2 ≤ cardBound ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.threshold_le_half
      rw [K.T_eq] at h3
      linarith
    have hGNonneg : (0 : ℝ) ≤ sc.G := (sq_nonneg cardBound).trans hCardBoundSqLeG
    have hcard : (Fintype.card (κ → ResidueVector w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact hGNonneg
    · have hOneLeOmega : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have hLogOmegaNonneg : 0 ≤ Real.log ω :=  Real.log_nonneg hOneLeOmega
      obtain ⟨hQNeZero, -, hQCompat⟩ := hG.contextCondition.2 (pos α)
      have hSide := hG.side α
      have hTPos : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        have he1 : sc.e / sc.T ≤ 1 :=   by
          have h4 : 1 / sc.T ≤ 1 :=     by rw [div_le_one hTPos]; linarith
          rw [div_le_one hTPos]
          have := sc.power_bound
          have h5 : 1 / sc.T ≤ sc.T     := h4.trans (by linarith)
          linarith
        calc sc.τ ≤ (sc.e / sc.T) ^     4 := sc.tLe
          _ ≤ 1 := pow_le_one₀ (div_nonneg sc.tPowInvPos.le hTPos.le) he1
      have hQPos : (0 : ℝ) < AlgNumbers (pos α) := by exact_mod_cast Nat.pos_of_ne_zero hQNeZero
      have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ cardBound := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have hOmegaLeQ : (ω : ℝ) ≤ AlgNumbers (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) hQPos.le,
              mul_nonneg (sub_nonneg.2  hOneLeCardD) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (AlgNumbers (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hOmegaLeQ) hCardDNonneg
            _ ≤ cardBound := hQCompat
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ cardBound * cardBound :=
            mul_le_mul K.card hdl (mul_nonneg hCardDNonneg hLogOmegaNonneg) (by linarith)
        _ = cardBound ^ 2 := by ring
        _ ≤ sc.G := hCardBoundSqLeG

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
