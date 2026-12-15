/- Reading edition
Defines a bound saying the height of a curve-with-points pair is at most (1 + ε) times its
conductor plus G(s), and derives it from a joint input hypothesis.
-/

import P.Curves.M.MinimalPairHeightExistence

namespace ArithmeticCore.SmoothCurveData
open Module NumberField

def SharpMordellExplicit2 (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsFamilyHeight γ n discHeight2 ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus2 = γ → P.degree3 = n - 1 → discHeight2 F P ≤ (1 + ε) * P.normalizedLogConductor2 + G s

theorem conductor_height_bound_of_joint_input {G : ℕ → ℕ} (additional_joint_input_proof : DiscMordell2 G) : SharpMordellExplicit2 G := by
  refine fun γ n hn hyp => ⟨importedDiscIsPsi γ n hn hyp, fun r s ε hr hs hε F _ _ deg P gen e => ?_⟩
  have h₁ := disc_height_bound_of_disc_mordell importedComplete importedWeilOfDiscs additional_joint_input_proof s F P (deg.trans hr) (by omega) (by omega)
  have h₂ : 1 / ((s : ℝ) + 1) ≤ ε := by rwa [div_le_iff₀ (by positivity)]
  nlinarith [P.arithmetic_term_nonneg]

end ArithmeticCore.SmoothCurveData
