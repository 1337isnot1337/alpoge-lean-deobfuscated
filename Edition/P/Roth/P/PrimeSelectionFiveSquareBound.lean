/- Reading edition
Proves PrimeSelectionTransferFiveMulSq by applying the hypothesis h with J replaced by 5 * k * J and with τ and γ divided by 5 * k. It uses k ≤ 5 * k ^ 2 and J ≤ 5 * k * J to check the rescaled hypotheses. It transfers the final property back with UniformSelection.Core.null_mono_of_rescale.
-/

module
public import P.Roth.U.UniformPrimeSelectionConditions
public import P.Arithmetic.P.PrimeSelectionByParameterRescaling

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore

theorem prime_selection_transfer : PrimeSelectionTransferFiveMulSq := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M hJ0LeJ hD hz hρ hu hM hFinal
  have hkOne : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hkNe : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJ0LeJ
  have hkLeFiveMulSq : k ≤ 5 * k ^ 2 := by nlinarith
  have hJLe : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, hPrimeProp, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (hJ0LeJ.trans hJLe) (hD.trans hJLe)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans hkLeFiveMulSq, fun a => ((hρ i).2.1 a).trans hJLe, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans hkLeFiveMulSq, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hFinal.trans (mul_le_mul (Nat.cast_le.2 hkLeFiveMulSq) hJLe hJNonneg (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, hPrimeProp, hkLeFiveMulSq.trans_lt hkp, hσ, fun G hG' =>
    hG G (UniformSelection.Core.null_mono_of_rescale p _ n hkLeFiveMulSq hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end ArithmeticCore.Roth2.Subspace2
