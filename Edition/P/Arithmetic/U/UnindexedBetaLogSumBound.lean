/- Reading edition
Applies the coordinate power estimate to bound the local logarithmic sum for the unindexed
β component below by the number field degree times J.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

theorem unindexed_beta_log_sum_lower_bound : UnindexedBetaLogSumLowerBound := by
  intro productConfig F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hApprox, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have hKey6 : ∀ κ, κ.IsAdmissible12 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := productConfig F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.integerShift d.κ₁ S ch.shape
    (d.infinitePlaceClass ch) (d.finitePlaceClass ch) ch.l₁ e d.t hApprox.ne_zero hK
    (fun w => hKey6 _ (hK.2.1 w).1 _) (fun w => hKey6 _ (hK.2.2.1 w).1 _)
  have hIndexJ : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left hIndexJ hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end ArithmeticCore.FixedDegree2
