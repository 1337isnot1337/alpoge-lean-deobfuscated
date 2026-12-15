/- Reading edition
Combines all differential-algebra ingredients with an elementary extended-natural
inequality to derive the differential modular rank dichotomy, the inequality giving k ≤ 3c
from a failed lower bound on a + b.
-/

import Mathlib
import P.AdditionalResults.D.DifferentialFrameDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.S

theorem le_three_mul_of_not_succ_le (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem main_holds : ModularFiniteness.S.MainStatement := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hTPowEq _ _ _ _ _ _ _ hAuxBound hScaleLower13 hScaleUpper8 hS5Lower hLeSix hSeventhPowerBound
    C F _ _ _ _ _ D hD ι _ _ t P Q R hDNe hQR hRam
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ growthRate C (Set.range t) + growthRate C (Set.range (jInvariantFromQR Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, hThetaConj, hReductionInput, hrk, ht, hx⟩ :=
      hTPowEq C F D hD ι t P Q R hDNe hQR hRam
    have hDimLe : growthRate C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      le_three_mul_of_not_succ_le _ _ _ _ h1 hrk
    have hAux := hAuxBound C K ι t' l s r hThetaConj hReductionInput
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      hLeSix C ι (constantSolutions C t' l s r) (hScaleLower13 C K ι t' l s r hThetaConj hReductionInput) (hScaleUpper8 C K ι t' l s r hThetaConj hReductionInput hDimLe)
        (hS5Lower C K ι t' l s r hThetaConj hReductionInput hAux)
    obtain ⟨hBoundLeft, hBoundRight⟩ := hSeventhPowerBound C K ι t' l s r hThetaConj hReductionInput hAux i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans hBoundRight⟩
    rw [← ht i k]
    exact hBoundLeft

end ModularFiniteness.S
