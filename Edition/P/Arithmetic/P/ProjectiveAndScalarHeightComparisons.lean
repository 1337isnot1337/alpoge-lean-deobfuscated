/- Reading edition
Bounds coordinate ratio heights by projective height, bounds projective height by summed
coordinate heights, and relates scalar logarithmic height to normalized height.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Vojta.L.LogHeightSubadditivity

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open NumberField Height Module StatementData

variable {ι F : Type} [Field F] [NumberField F]

theorem log_height_div_le_log_height3 [Finite ι] (y : ι → F) (a b : ι) : logHeight₁ (y a / y b) ≤ logHeight y := by
  rw [logHeight₁_div_eq_logHeight]
  have h := logHeight_comp_le ![a, b] y
  have e : y ∘ ![a, b] = ![y a, y b] := by
    funext i
    fin_cases i <;> simp
  rwa [e] at h

theorem log_height_le_sum_log_heights [Fintype ι] (t : ι → F) : logHeight t ≤ ∑ a, logHeight₁ (t a) := by
  have h := ArithmeticCore.V.Bounded2.log_height_le_sum_log_height_single (t ∘ (Fintype.equivFin ι).symm)
  rw [logHeight_comp_equiv] at h
  exact h.trans_eq (Equiv.sum_comp (Fintype.equivFin ι).symm fun a => logHeight₁ (t a))

theorem log_height_eq_finrank_mul_ht4 (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hd.ne').symm

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
