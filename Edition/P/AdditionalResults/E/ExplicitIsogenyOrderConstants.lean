/- Reading edition
Specializes the conditional isogeny order bound to the height estimate with multiplicative
constant 10¹⁸⁰⁰ and exponent 180.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds

noncomputable section

def isogenyHeightConstant : ℝ := 10 ^ 1800

def isogenyHeightExponent : ℝ := 180

def ExplicitIsogenyHeightBound : Prop := IsogenyHeightBound isogenyHeightConstant isogenyHeightExponent

def ExplicitIsogenyOrderBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → UniformHeightInequality A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ HasNonScalarRationalEndomorphism W → HasStableCyclicSubgroup W N →
        (N : ℝ) ≤ 6 * isogenyHeightConstant ^ 2 * (2 * isogenyHeightExponent * (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) ^ (k1_2 + 2)) ^ (2 * isogenyHeightExponent)

theorem explicit_order_bound_of_height_bound (hA : ConditionalIsogenyOrderBound) (hIE : ExplicitIsogenyHeightBound) : ExplicitIsogenyOrderBound := by
  intro A B hA1 hU K _ _ W _ N hNBound hs
  exact hA A B isogenyHeightConstant isogenyHeightExponent hA1 hU (by unfold isogenyHeightConstant; exact one_le_pow₀ (by norm_num)) (by unfold isogenyHeightExponent; norm_num) hIE K W N hNBound hs

end

end CyclicIsogenyBounds
