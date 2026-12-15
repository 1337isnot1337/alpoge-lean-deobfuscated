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
  intro hSetup F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hSlot, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have hShapeCls : ∀ κ, κ.IsAdmissible12 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := hSetup F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.integerShift d.κ₁ S ch.shape
    (d.infinitePlaceClass ch) (d.finitePlaceClass ch) ch.l₁ e d.t hSlot.ne_zero hK
    (fun w => hShapeCls _ (hK.2.1 w).1 _) (fun w => hShapeCls _ (hK.2.2.1 w).1 _)
  have hJLe : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left hJLe hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end ArithmeticCore.FixedDegree2
