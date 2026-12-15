/- Reading edition
Shows height upper bounds are monotone in the constant, defines an Ackermann-type growth
condition on component constants, and combines it with the theta, model and torsion inputs
to bound heights by ack 40.
-/

module
public import P.AbelianHeights.T.ThetaModelHeightBoundAssembly
public import Mathlib.Computability.Ackermann

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open NumberField Module

theorem height_upper_bound_mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : HeightUpperBound2 C)
    (hC : ∀ g n d, C g n d ≤ C' g n d) : HeightUpperBound2 C' := by
  intro g n d K _ A hd hg hBound S hS m hm
  refine (h g n d K A hd hg hBound S hS m hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have : (C g n d : ℝ) ≤ C' g n d := by exact_mod_cast hC g n d
  linarith

def shiftedAck (r x : ℕ) : ℕ := ack r (x + 5)

def HeightConstantAckermannBound : Prop :=
  ∀ (r : ℕ) (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (L₁ L₂ R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ)
    (b : ℕ → ℕ → ℝ), r ≤ 26 → (∀ g n, M₁ g n ≤ shiftedAck r (g + n)) →
    (∀ g n M d, C₁ g n M d ≤ shiftedAck r (g + n + M + d)) → (∀ g, L₁ g ≤ shiftedAck r g) →
    (∀ g, L₂ g ≤ shiftedAck r g) → (∀ g, R g ≤ shiftedAck r g) →
    (∀ g M, N g M ≤ shiftedAck r (g + M)) → (∀ g M, δ g M ≤ shiftedAck r (g + M)) →
    (∀ g M, 1 ≤ b g M * shiftedAck r (g + M)) → ∀ g n d,
      heightBoundConstant (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
        (fun g n M d => C₁ g n M d + ⌈thetaHeightConstant N δ b g M d⌉₊) torsionFieldDegreeBound2
        discriminantErrorTerm g n d ≤ ack 40 (g + n + d + 5)

theorem height_upper_bound_ack_forty (hA : HeightConstantAckermannBound) {r : ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : thetaHeightBoundWith M₁ C₁) (hP : HasQuarticRefNormalization L₁ N) (hT : ThetaNondegeneracyLevel L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → constantFunctionsRational g M hM)
    (hD : TorsionFieldInstance) (hb : ThetaRatioFunctionExpansion) (hgen : FunctionsAreThetaRatios)
    (hBase61 : uniformizationHitsOpens) (hr : r ≤ 26) (hMFirstBound : ∀ g n, M₁ g n ≤ shiftedAck r (g + n))
    (hCLower3 : ∀ g n M d, C₁ g n M d ≤ shiftedAck r (g + n + M + d))
    (hLFirstBound : ∀ g, L₁ g ≤ shiftedAck r g) (hLSecondBound : ∀ g, L₂ g ≤ shiftedAck r g)
    (hRBound23 : ∀ g, R g ≤ shiftedAck r g) (bN : ∀ g M, N g M ≤ shiftedAck r (g + M))
    (hDeltaBound26 : ∀ g M, δ g M ≤ shiftedAck r (g + M)) (finBasis2 : ∀ g M, 1 ≤ b g M * shiftedAck r (g + M)) :
    HeightUpperBound2 fun g n d => ack 40 (g + n + d + 5) :=
  height_upper_bound_mono (height_upper_bound_of_parts hθ hP hT hR hC hD hb hgen hBase61)
    (hA r M₁ C₁ L₁ L₂ R N δ b hr hMFirstBound hCLower3 hLFirstBound hLSecondBound hRBound23 bN hDeltaBound26 finBasis2)

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
